import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PacketPoisson
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DispersionMain
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.D2Dispersion
import Mathlib.NumberTheory.Harmonic.Bounds
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.FourierMass
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ShortSieve
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DivisorBound

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter ArithmeticFunction

theorem apPacket_short {M : ℝ} {q : ℤ} (hm : 0 < M) (hq : M ≤ (q:ℝ)) (r : ℤ) :
    ‖apPacket M q r‖ ≤ 5 := by
  let T := (smoothBox M).filter fun m => q ∣ m-r
  have hq₀ := hm.trans_le hq
  have hcard : T.card ≤ 5 := by
    by_cases ht : T.Nonempty
    · obtain ⟨m,hm'⟩ := ht
      obtain ⟨hm₁,hm₂⟩ := mem_filter.mp hm'
      obtain ⟨hl,hu⟩ := box_mem.mp hm₁
      let g := fun n : ℤ => (n-m)/q
      have h (n : ℤ) (hn : n ∈ T) : q*g n = n-m := by
        apply Int.mul_ediv_cancel'
        rw [show n-m = (n-r)-(m-r) by ring]
        exact dvd_sub (mem_filter.mp hn).2 hm₂
      apply le_trans (b := (Icc (-2:ℤ) 2).card) _ (by decide)
      apply card_le_card_of_injOn g
      · intro n hn
        obtain ⟨hl',hu'⟩ := box_mem.mp (mem_filter.mp hn).1
        have he : (q:ℝ)*g n = (n:ℝ)-m := by exact_mod_cast h n hn
        have h₁ : (-2:ℝ) ≤ g n := le_of_mul_le_mul_left (by linarith) hq₀
        have h₂ : (g n:ℝ) ≤ 2 := le_of_mul_le_mul_left (by linarith) hq₀
        exact mem_Icc.mpr ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩
      intro x hx y hy he
      have h' := h x hx
      rw [he,h y hy] at h'
      exact (sub_left_inj.mp h').symm
    simp [not_nonempty_iff_eq_empty.mp ht]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _m ∈ T, (1:ℝ))
  · apply sum_le_sum
    intro m _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (bump_bounds _).1]
    exact (bump_bounds _).2
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hcard

theorem apPacket_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ} {q : ℤ}, 0 < M → 0 < q → ∀ r : ℤ,
      ‖apPacket M q r - ((M/q:ℝ):ℂ)*packetHat 0‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := apPacket_cut 0
  refine ⟨8+C,by positivity,?_⟩
  intro M q hm hq r
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  rcases le_total M (q:ℝ) with h₁ | h₁
  · apply (norm_sub_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hm hq')]
    have h₂ := (mul_le_of_le_one_left (norm_nonneg (packetHat 0)) ((div_le_one hq').mpr h₁)).trans
      (packetHat_norm _)
    linarith only [apPacket_short hm h₁ r,h₂,hC]
  have hh : (1:ℝ) ≤ (((0:ℕ):ℝ)+1)*(M/q) := by simpa using (one_le_div hq').mpr h₁
  have he := h hm hq (by norm_num) hh r
  simp only [Nat.cast_zero,neg_zero,Icc_self,sum_singleton,packetMode,Int.cast_zero,zero_mul,
    circle,mul_zero,Complex.ofReal_zero,Complex.exp_zero,mul_one,pow_zero,one_mul] at he
  exact (he.trans (div_le_self hC.le ((one_le_div hq').mpr h₁))).trans (by linarith)

theorem apPacket_difference :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ} {q : ℤ}, 0 < M → 0 < q → ∀ r s : ℤ,
      ‖apPacket M q r - apPacket M q s‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := apPacket_uniform
  refine ⟨2*C,by positivity,?_⟩
  intro M q hm hq r s
  let Z := ((M/q:ℝ):ℂ)*packetHat 0
  rw [show apPacket M q r - apPacket M q s = (apPacket M q r-Z)-(apPacket M q s-Z) by ring]
  apply (norm_sub_le _ _).trans
  exact (add_le_add (h hm hq r) (h hm hq s)).trans_eq (two_mul _).symm

noncomputable def apMultiple (M : ℝ) (q e r : ℤ) :=
  ∑ m ∈ (smoothBox M).filter (fun m => q ∣ m-r ∧ e ∣ m), (bump (m/M):ℂ)

theorem apMultiple_unit {q e u v : ℤ} (h : u*q+v*e = 1) (M : ℝ) (r : ℤ) :
    apMultiple M q e r = apPacket M (q*e) (r*v*e) := by
  have he (m : ℤ) : (q ∣ m-r ∧ e ∣ m) ↔ q*e ∣ m-r*v*e := by
    constructor
    · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
      refine ⟨i*v+j*u,?_⟩
      linear_combination (e*v)*hi + (q*u)*hj - m*h
    rintro ⟨l,hl⟩
    refine ⟨⟨e*l-r*u,?_⟩,⟨q*l+r*v,?_⟩⟩
    · linear_combination hl+r*h
    linear_combination hl
  simp only [apMultiple,apPacket,he]

theorem apMultiple_zero {q e r : ℤ} (h : ¬ IsCoprime q e) (hr : IsCoprime r q)
    (M : ℝ) : apMultiple M q e r = 0 := by
  obtain ⟨u,v,hu⟩ := hr
  apply sum_eq_zero
  intro m hm
  obtain ⟨_,⟨i,hi⟩,⟨j,hj⟩⟩ := mem_filter.mp hm
  exfalso
  apply h
  refine ⟨v-u*i,u*j,?_⟩
  linear_combination hu + u*hi - u*hj

noncomputable def unitAP (M : ℝ) (q b : ℕ) (r : ℤ) :=
  ∑ m ∈ (smoothBox M).filter (fun m => (q:ℤ) ∣ m-r), unitFlag b m.natAbs * (bump (m/M):ℂ)

noncomputable def allUnits (M : ℝ) (b : ℕ) :=
  ∑ m ∈ smoothBox M, unitFlag b m.natAbs * (bump (m/M):ℂ)

noncomputable def principalMass (M : ℝ) (b : ℕ) :=
  (M:ℂ) * packetHat 0 * (b.totient:ℂ) / b

theorem allUnits_integral :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ} {b : ℕ} [NeZero b], 0 < M →
      ‖allUnits M b - principalMass M b‖ ≤ C*b.divisors.card := by
  obtain ⟨C,hC,h⟩ := apPacket_uniform
  refine ⟨C,hC,?_⟩
  intro M b inst hm
  have he : allUnits M b = ∑ e ∈ b.divisors, (moebius e:ℂ)*apPacket M e 0 := by
    simp only [allUnits,unitFlag,unit_expansion,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    have hd (m : ℤ) : e ∣ m.natAbs ↔ (e:ℤ) ∣ m := by
      rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    simp only [apPacket,hd,ite_mul,zero_mul,← sum_filter,sub_zero,mul_sum]
  have hp : principalMass M b = ∑ e ∈ b.divisors,
      (moebius e:ℂ)*(((M/(e:ℤ):ℝ):ℂ)*packetHat 0) := by
    rw [principalMass,← unit_period,unit_prefix,mul_sum,sum_div]
    apply sum_congr rfl
    intro e he'
    have h₀ : (e:ℂ)*((b/e:ℕ):ℂ) = b := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he')
    have hb : (b:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
    have he₀ : (e:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors he').ne'
    push_cast
    field_simp
    linear_combination (M:ℂ)*packetHat 0*(moebius e:ℂ)*h₀
  rw [he,hp,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _e ∈ b.divisors,C)
  · apply sum_le_sum
    intro e he'
    rw [← mul_sub,norm_mul]
    have hμ : ‖(moebius e:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast,← Int.cast_abs]
      exact_mod_cast (abs_moebius_le_one (n := e))
    exact (mul_le_of_le_one_left (norm_nonneg _) hμ).trans
      (h hm (by exact_mod_cast Nat.pos_of_mem_divisors he') 0)
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem unitAP_expand (M : ℝ) (q b : ℕ) [NeZero b] (r : ℤ) :
    unitAP M q b r =
      ∑ e ∈ b.divisors, (moebius e:ℂ)*apMultiple M q e r := by
  simp only [unitAP,unitFlag,unit_expansion,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  have hd (m : ℤ) : e ∣ m.natAbs ↔ (e:ℤ) ∣ m := by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  simp only [apMultiple,hd,ite_mul,zero_mul,← sum_filter,filter_filter,mul_sum]

theorem unitAP_difference :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ} {q b : ℕ} [NeZero q] [NeZero b] {r s : ℤ},
      0 < M → IsCoprime r (q:ℤ) → IsCoprime s (q:ℤ) →
      ‖unitAP M q b r - unitAP M q b s‖ ≤ C*b.divisors.card := by
  obtain ⟨C,hC,h⟩ := apPacket_difference
  refine ⟨C,hC,?_⟩
  intro M q b inst₁ inst₂ r s hm hr hs
  rw [unitAP_expand,unitAP_expand,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _e ∈ b.divisors, C)
  · apply sum_le_sum
    intro e he
    rw [← mul_sub,norm_mul]
    have hμ : ‖(moebius e:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast,← Int.cast_abs]
      exact_mod_cast (abs_moebius_le_one (n := e))
    apply (mul_le_of_le_one_left (norm_nonneg _) hμ).trans
    by_cases hu : IsCoprime (q:ℤ) (e:ℤ)
    · obtain ⟨u,v,hu⟩ := hu
      have hq := NeZero.pos q
      have he' := Nat.pos_of_mem_divisors he
      rw [apMultiple_unit hu,apMultiple_unit hu]
      exact h hm (by positivity) _ _
    rw [apMultiple_zero hu hr,apMultiple_zero hu hs,sub_self,norm_zero]
    exact hC.le
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem unitAP_partition (M : ℝ) (q b : ℕ) [NeZero q] :
    (∑ r ∈ (range q).filter (fun r => r.Coprime q), unitAP M q b r) = allUnits M (q*b) := by
  have hu (r : ℕ) : unitAP M q b r = ∑ m ∈ smoothBox M,
      if (q:ℤ) ∣ m-r then unitFlag b m.natAbs * (bump (m/M):ℂ) else 0 := by
    rw [unitAP,sum_filter]
  simp_rw [hu]
  rw [sum_comm,allUnits]
  apply sum_congr rfl
  intro m _
  let r := (m:ZMod q).val
  have hr : r ∈ range q := mem_range.mpr (ZMod.val_lt _)
  have he (j : ℕ) (hj : j ∈ range q) : (q:ℤ) ∣ m-j ↔ j = r := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub,Int.cast_natCast]
    constructor
    · intro h
      unfold r
      rw [← h,ZMod.val_natCast_of_lt (mem_range.mp hj)]
    intro h
    rw [h]
    exact ZMod.natCast_zmod_val (m:ZMod q)
  have hc : r.Coprime q ↔ m.natAbs.Coprime q := by
    rw [← ZMod.isUnit_iff_coprime,show (r : ZMod q) = m from ZMod.natCast_zmod_val _,
      ZMod.isUnit_intCast_iff_isCoprime,isCoprime_comm,Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
  rw [sum_filter,sum_eq_single_of_mem r hr]
  · simp only [he r hr,ite_true,hc,unitFlag,Nat.coprime_mul_iff_right]
    split_ifs <;> grind
  intro j hj hne
  simp [he j hj,hne]

theorem unitAP_center :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ} {q b : ℕ} [NeZero q] [NeZero b] {r : ℤ},
      0 < M → IsCoprime r (q:ℤ) →
      ‖unitAP M q b r - allUnits M (q*b)/(q.totient:ℂ)‖ ≤ C*b.divisors.card := by
  obtain ⟨C,hC,h⟩ := unitAP_difference
  refine ⟨C,hC,?_⟩
  intro M q b inst₁ inst₂ r hm hr
  let U := (range q).filter fun j => j.Coprime q
  have hU : U.card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    simp only [U,Nat.coprime_comm]
  have hp : 0 < q.totient := Nat.totient_pos.mpr (NeZero.pos q)
  have he : (q.totient:ℂ)*(unitAP M q b r - allUnits M (q*b)/(q.totient:ℂ)) =
      ∑ j ∈ U, (unitAP M q b r - unitAP M q b j) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hU,unitAP_partition,mul_sub,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne')]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < q.totient)
  rw [← Complex.norm_natCast,← norm_mul,he,Complex.norm_natCast]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _j ∈ U, C*b.divisors.card)
  · apply sum_le_sum
    intro j hj
    apply h hm hr
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact (mem_filter.mp hj).2
  rw [sum_const,nsmul_eq_mul,hU]

noncomputable def mixedAP (M : ℝ) (q b : ℕ) (a n : ℤ) :=
  ∑ m ∈ (smoothBox M).filter (fun m => (q:ℤ) ∣ m*n-a ∧ m.natAbs.Coprime b),
    (bump (m/M):ℂ)

-- In the small-divisor range the uniform O of tau error beats the
-- tolerance after summation; no large-prime support is needed here.
theorem mixedAP_center :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ} {q b : ℕ} [NeZero q] [NeZero b] {a n : ℤ},
      0 < M → IsCoprime a (q:ℤ) → IsCoprime n (q:ℤ) →
      ‖mixedAP M q b a n - allUnits M (q*b)/(q.totient:ℂ)‖ ≤ C*b.divisors.card := by
  obtain ⟨C,hC,h⟩ := unitAP_center
  refine ⟨C,hC,?_⟩
  intro M q b inst₁ inst₂ a n hm ha hn
  obtain ⟨w,z,hw⟩ := hn
  have hw' : IsCoprime w (q:ℤ) := ⟨n,z,by rw [mul_comm n]; exact hw⟩
  have hu (m : ℤ) : (q:ℤ) ∣ m*n-a ↔ (q:ℤ) ∣ m-a*w := by
    constructor
    · rintro ⟨t,ht⟩
      refine ⟨w*t+m*z,?_⟩
      linear_combination w*ht - m*hw
    rintro ⟨t,ht⟩
    refine ⟨n*t-a*z,?_⟩
    linear_combination n*ht + a*hw
  have he : mixedAP M q b a n = unitAP M q b (a*w) := by
    simp only [mixedAP,unitAP,hu,unitFlag,ite_mul,zero_mul,one_mul,← sum_filter,filter_filter]
  rw [he]
  exact h hm (IsCoprime.mul_left_iff.mpr ⟨ha,hw'⟩)

-- true selects the mixed minus unit term, false the unit minus integral term.
noncomputable def blockResidual (i : Bool) (M : ℝ) (q b : ℕ) (a n : ℤ) :=
  if i then mixedAP M q b a n - allUnits M (q*b)/(q.totient:ℂ)
  else (allUnits M (q*b)-principalMass M (q*b))/(q.totient:ℂ)

theorem blockResidual_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {M B : ℝ} {q b : ℕ} [NeZero q] [NeZero b] {a n : ℤ},
      0 < M → 0 < B → IsCoprime a (q:ℤ) → IsCoprime n (q:ℤ) →
      (b.divisors.card:ℝ) ≤ B → ((q*b).divisors.card:ℝ) ≤ B → ∀ i : Bool,
      ‖blockResidual i M q b a n‖ ≤ C*B := by
  obtain ⟨C,hC,h⟩ := mixedAP_center
  obtain ⟨D,hD,g⟩ := allUnits_integral
  refine ⟨C+D,by positivity,?_⟩
  intro M B q b inst₁ inst₂ a n hm hB ha hn hb hq i
  unfold blockResidual
  split
  · exact (h hm ha hn).trans (mul_le_mul (by linarith) hb (by positivity) (by positivity))
  have ht : 1 ≤ (q.totient:ℝ) := by
    exact_mod_cast (show 1 ≤ q.totient from Nat.totient_pos.mpr (NeZero.pos q))
  rw [norm_div,Complex.norm_natCast]
  apply (div_le_self (norm_nonneg _) ht).trans
  exact (g hm).trans (mul_le_mul (by linarith) hq (by positivity) (by positivity))

namespace SmallRow

theorem totient_lower {m : ℕ} (hm : 0 < m) :
    (m:ℝ) ≤ (m.divisors.card:ℝ)*m.totient := by
  have h : m ≤ m.divisors.card*m.totient := by
    calc
      _ = ∑ d ∈ m.divisors, d.totient := (Nat.sum_totient m).symm
      _ ≤ ∑ _d ∈ m.divisors, m.totient := by
        apply sum_le_sum
        intro d hd
        exact Nat.le_of_dvd (Nat.totient_pos.mpr hm)
          (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = _ := by rw [sum_const,smul_eq_mul]
  exact_mod_cast h

theorem mixed_divisors {t : ℝ} (ht : 0 < t) :
    ∀ᶠ x : ℝ in atTop, ∀ m : ℕ, 0 < m → (m:ℝ) ≤ x^8 →
      (m.divisors.card:ℝ) ≤ x^(t/32) := by
  obtain ⟨C,hC,h⟩ := divisor_bound (t/512) (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (by positivity : 0 < t/64)).eventually (eventually_ge_atTop C)]
      with x hx h₁
  intro m hm hm'
  apply (h m hm).trans
  apply le_trans (b := x^(t/64)*(x^8)^(t/512))
  · exact mul_le_mul h₁ (Real.rpow_le_rpow (by positivity) hm' (by positivity))
      (by positivity) (by positivity)
  rw [← Real.rpow_natCast_mul hx.le,← Real.rpow_add hx]
  push_cast
  exact le_of_eq (by ring_nf)

theorem mixed_budget {t x M N Q R D : ℝ} (ht : 0 < t) (hx : 1 ≤ x)
    (hn : 1 ≤ N) (hq : 1 ≤ Q) (hr : 1 ≤ R) (hd : 0 < D)
    (hd' : D ≤ x^(t/16)) (hmn : x ≤ 8*(M*N)) (hs : N^6*Q^7*R^8 ≤ x^(4-12*t)) :
    D^2*(Q*R)*(x^(t/32))^6*x^(t/4) ≤ 8*M := by
  have hx₀ : 0 < x := by linarith
  have hn₀ : 0 < N := by linarith
  have hq₀ : 0 < Q := by linarith
  have hr₀ : 0 < R := by linarith
  have huv : N*(Q*R)*x^t ≤ x := by
    apply le_of_pow_le_pow_left₀ (by decide : (6:ℕ) ≠ 0) hx₀.le
    have hp : (N*(Q*R))^6 ≤ N^6*Q^7*R^8 := by
      rw [mul_pow,mul_pow,← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by decide)) (by positivity))
        (pow_le_pow_right₀ hr (by decide)) (by positivity) (by positivity)
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_right (hp.trans hs) (by positivity : 0 ≤ (x^t)^6)).trans
    rw [← Real.rpow_mul_natCast hx₀.le,← Real.rpow_add hx₀,← Real.rpow_natCast x 6]
    apply Real.rpow_le_rpow_of_exponent_le hx
    push_cast
    linarith
  have he : D^2*(x^(t/32))^6*x^(t/4) ≤ x^t := by
    apply le_trans (b := (x^(t/16))^2*(x^(t/32))^6*x^(t/4))
    · gcongr
    rw [← Real.rpow_mul_natCast hx₀.le,← Real.rpow_mul_natCast hx₀.le,
      ← Real.rpow_add hx₀,← Real.rpow_add hx₀]
    apply Real.rpow_le_rpow_of_exponent_le hx
    push_cast
    linarith
  apply le_of_mul_le_mul_right _ hn₀
  linarith only [hmn,huv,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ N*(Q*R))]

noncomputable def mixedColumn (i : Bool) (M : ℝ) (a d y b : ℤ) (A : Finset (ℤ × ℤ)) (α : ℤ → ℂ) : ℂ := by
  classical
  let q := (d*y).natAbs
  let v := (d*b).natAbs
  exact ∑ z ∈ A,
    if IsCoprime a (d*y) ∧ IsCoprime a (d*b) ∧ IsCoprime z.1 (d*y) ∧ IsCoprime z.2 (d*b) then
      α z.1 * star (α z.2) / v.totient *
        blockResidual i M q b.natAbs a z.1
    else 0

noncomputable def mixedBlock (i : Bool) (a : ℤ) (M : ℝ) (J I V : Finset ℤ) (A : Finset (ℤ × ℤ))
    (w : ℤ → ℂ) (c : ℤ → ℤ × ℤ → ℂ) (α : ℤ → ℂ) :=
  ∑ d ∈ J, w d * ∑ b ∈ productSet I V, ∑ y ∈ productSet I V,
    convolution I V (c d) y * star (convolution I V (c d) b) * mixedColumn i M a d y b A α

set_option maxHeartbeats 400000 in
theorem mixedColumn_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {M T B : ℝ} {a d y b : ℤ} {A : Finset (ℤ × ℤ)} {α : ℤ → ℂ},
      0 < M → 0 < T → 0 < B → 0 < d → 0 < y → T ≤ (b:ℝ) →
      (b.natAbs.divisors.card:ℝ) ≤ B → ((d*b).natAbs.divisors.card:ℝ) ≤ B →
      (∀ z ∈ A, ‖α z.1‖ ≤ B ∧ ‖α z.2‖ ≤ B) →
      (((d*y).natAbs*b.natAbs).divisors.card:ℝ) ≤ B → ∀ i : Bool,
      ‖mixedColumn i M a d y b A α‖ ≤ A.card*(C*B^4/T) := by
  obtain ⟨C,hC,h⟩ := blockResidual_bound
  refine ⟨C,hC,?_⟩
  intro M T B a d y b A α hm ht hB hd hy hb h₁ h₂ hα h₃ i
  have hb' : 0 < b := by exact_mod_cast ht.trans_le hb
  let q := (d*y).natAbs
  let v := (d*b).natAbs
  let _ : NeZero q := ⟨Int.natAbs_ne_zero.mpr (mul_pos hd hy).ne'⟩
  let _ : NeZero b.natAbs := ⟨Int.natAbs_ne_zero.mpr hb'.ne'⟩
  have hv : 0 < v := Int.natAbs_pos.mpr (mul_pos hd hb').ne'
  have hp : (0:ℝ) < v.totient := by exact_mod_cast Nat.totient_pos.mpr hv
  have hcost : T ≤ B*(v.totient:ℝ) := by
    have hu : T ≤ (v:ℝ) := by
      have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
      rw [show v = _ from rfl,Nat.cast_natAbs,Int.cast_abs,
        abs_of_pos (by exact_mod_cast mul_pos hd hb' : 0 < ((d*b:ℤ):ℝ)),Int.cast_mul]
      exact hb.trans (le_mul_of_one_le_left (ht.trans_le hb).le hd₁)
    exact (hu.trans (totient_lower hv)).trans (mul_le_mul_of_nonneg_right h₂ hp.le)
  unfold mixedColumn
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _z ∈ A,C*B^4/T)
  · apply sum_le_sum
    intro z hz
    split
    · rename_i hg
      have hr : IsCoprime a (q:ℤ) := by
        rw [show (q:ℤ) = d*y from Int.natAbs_of_nonneg (mul_pos hd hy).le]
        exact hg.1
      have hn : IsCoprime z.1 (q:ℤ) := by
        rw [show (q:ℤ) = d*y from Int.natAbs_of_nonneg (mul_pos hd hy).le]
        exact hg.2.2.1
      have he := h (b := b.natAbs) hm hB hr hn h₁ h₃ i
      rw [norm_mul,norm_div,norm_mul,norm_star,Complex.norm_natCast]
      apply le_trans (b := B^2/v.totient*(C*B))
      · exact mul_le_mul (div_le_div_of_nonneg_right
          ((mul_le_mul (hα z hz).1 (hα z hz).2 (norm_nonneg _) hB.le).trans_eq (sq B).symm) hp.le)
          he (norm_nonneg _) (by positivity)
      rw [div_mul_eq_mul_div,div_le_div_iff₀ hp ht]
      linarith only [mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ C*B^3)]
    rw [norm_zero]
    positivity
  rw [sum_const,nsmul_eq_mul]

set_option maxHeartbeats 680000 in
theorem mixedBlock_bound {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {M Q N R D : ℝ} {J I V : Finset ℤ} {A : Finset (ℤ × ℤ)}
        {w : ℤ → ℂ} {c : ℤ → ℤ × ℤ → ℂ} {α : ℤ → ℂ},
      1 ≤ Q → 1 ≤ N → 1 ≤ R → Q ≤ x → R ≤ x → 0 < M →
      0 < D → D ≤ x → J ⊆ positives (4*D) →
      (∀ q ∈ I, central Q q) → (∀ s ∈ V, central R s) →
      (∀ z ∈ A, central N z.1 ∧ central N z.2) →
      (∀ d ∈ J, ‖w d‖ ≤ 1) → (∀ d ∈ J, ∀ z ∈ I ×ˢ V, ‖c d z‖ ≤ x^(t/32)) →
      (∀ z ∈ A, ‖α z.1‖ ≤ x^(t/32) ∧ ‖α z.2‖ ≤ x^(t/32)) →
      D^2*(Q*R)*(x^(t/32))^6*x^(t/4) ≤ 8*M → ∀ a : ℤ, ∀ i : Bool,
      D*‖mixedBlock i a M J I V A w c α‖ ≤ C*(M*N^2)/x^(t/4) := by
  obtain ⟨C,hC,h⟩ := mixedColumn_bound
  refine ⟨131072*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (16:ℝ),mixed_divisors ht] with x hx he
  intro M Q N R D J I V A w c α hq hn hr hq' hr' hm hd hd₀ hj hi hv ha hw hc hα hcost a i
  have hx₀ : 0 < x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have hq₀ : 0 < Q := by linarith
  have hn₀ : 0 < N := by linarith
  have hr₀ : 0 < R := by linarith
  let T := Q*R
  let B := x^(t/32)
  let U := I ×ˢ V
  let Y := B^2*(A.card*(C*B^4/T))
  have ht₀ : 0 < T := mul_pos hq₀ hr₀
  have hb : 0 < B := by unfold B; positivity
  have hj₀ : (J.card:ℝ) ≤ 4*D := by
    apply (Nat.cast_le.mpr (card_le_card hj)).trans
    rw [pos_card]
    exact Nat.floor_le (by positivity)
  have hu : (U.card:ℝ) ≤ 16*T := by
    unfold U T
    rw [card_product,Nat.cast_mul]
    have h₁ := short_box_card hq (show I ⊆ smoothBox Q from fun _ h' => central_mem hq₀ (hi _ h'))
    have h₂ := short_box_card hr (show V ⊆ smoothBox R from fun _ h' => central_mem hr₀ (hv _ h'))
    exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans (le_of_eq (by ring))
  have ha₀ : (A.card:ℝ) ≤ 16*N^2 := by
    have ha' : A ⊆ smoothBox N ×ˢ smoothBox N := fun z h' =>
      mem_product.mpr ⟨central_mem hn₀ (ha z h').1,central_mem hn₀ (ha z h').2⟩
    apply (Nat.cast_le.mpr (card_le_card ha')).trans
    rw [card_product,Nat.cast_mul]
    have hh := short_box_card hn (Subset.refl _)
    exact (mul_le_mul hh hh (by positivity) (by positivity)).trans (le_of_eq (by ring))
  have hz : ∀ z ∈ U, 0 < z.1*z.2 ∧ T ≤ ((z.1*z.2:ℤ):ℝ) ∧ ((z.1*z.2:ℤ):ℝ) ≤ 4*x^2 := by
    intro z h'
    obtain ⟨h₁,h₂⟩ := mem_product.mp h'
    obtain ⟨ha₁,ha₂⟩ := hi _ h₁
    obtain ⟨hb₁,hb₂⟩ := hv _ h₂
    have hp := hq₀.trans_le ha₁
    have hp' := hr₀.trans_le hb₁
    rw [Int.cast_mul]
    refine ⟨by exact_mod_cast mul_pos hp hp',mul_le_mul ha₁ hb₁ hr₀.le hp.le,?_⟩
    apply le_trans (b := (2*x)*(2*x))
    · exact mul_le_mul (ha₂.trans (by gcongr)) (hb₂.trans (by gcongr)) hp'.le (by positivity)
    exact le_of_eq (by ring)
  have herror : ‖mixedBlock i a M J I V A w c α‖ ≤ ∑ _d ∈ J, ∑ _v ∈ U, ∑ _z ∈ U, Y := by
    unfold mixedBlock
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro d hd₁
    have hd₂ : 1 ≤ d := (mem_Icc.mp (hj hd₁)).1
    have hd₃ : 0 < d := by omega
    have hd₄ : (d:ℝ) ≤ 4*x := by
      have h₀ : d ≤ (⌊4*D⌋₊:ℤ) := (mem_Icc.mp (hj hd₁)).2
      exact (show (d:ℝ) ≤ (⌊4*D⌋₊:ℝ) by exact_mod_cast h₀).trans
        ((Nat.floor_le (by positivity)).trans (by gcongr))
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (hw d hd₁)).trans
    rw [convolution_pair]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro v hv'
    let b := v.1*v.2
    obtain ⟨hp,hb₁,hb₂⟩ := hz v hv'
    have hdb := mul_pos hd₃ hp
    have h₃ : ((d*b).natAbs:ℝ) ≤ x^4 := by
      rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos (by exact_mod_cast hdb : 0 < ((d*b:ℤ):ℝ)),
        Int.cast_mul]
      apply (mul_le_mul hd₄ hb₂ (by exact_mod_cast hp.le) (by positivity)).trans
      linarith only [mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ x^3)]
    have h₄ : (b.natAbs:ℝ) ≤ x^4 := by
      have hc' : (1:ℝ) ≤ d.natAbs := by exact_mod_cast (by omega : 1 ≤ d.natAbs)
      rw [Int.natAbs_mul,Nat.cast_mul] at h₃
      exact (le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) b.natAbs) hc').trans h₃
    have hx₄ : x^4 ≤ x^8 := pow_le_pow_right₀ hx₁ (by decide)
    have h₅ := he _ (Int.natAbs_pos.mpr hp.ne') (h₄.trans hx₄)
    have h₆ := he _ (Int.natAbs_pos.mpr hdb.ne') (h₃.trans hx₄)
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro z hz'
    have hp' := mul_pos hd₃ (hz z hz').1
    have h₇ : ((d*(z.1*z.2)).natAbs:ℝ) ≤ x^4 := by
      rw [Nat.cast_natAbs,Int.cast_abs,
        abs_of_pos (by exact_mod_cast hp' : 0 < ((d*(z.1*z.2):ℤ):ℝ)),Int.cast_mul]
      apply (mul_le_mul hd₄ (hz z hz').2.2 (by exact_mod_cast (hz z hz').1.le)
        (by positivity)).trans
      linarith only [mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ x^3)]
    have h₈ := he _ (Nat.mul_pos (Int.natAbs_pos.mpr hp'.ne') (Int.natAbs_pos.mpr hp.ne')) (by
      rw [Nat.cast_mul]
      exact (mul_le_mul h₇ h₄ (by positivity) (by positivity)).trans_eq (by ring))
    rw [norm_mul,norm_mul,norm_star]
    exact mul_le_mul ((mul_le_mul (hc d hd₁ z hz') (hc d hd₁ v hv') (norm_nonneg _) hb.le).trans_eq
      (sq B).symm) (h hm ht₀ hb hd₃ (hz z hz').1 hb₁ h₅ h₆ hα h₈ i) (norm_nonneg _) (sq_nonneg _)
  apply (mul_le_mul_of_nonneg_left herror hd.le).trans
  simp only [sum_const,nsmul_eq_mul]
  apply le_trans (b := D*(4*D*(16*T*(16*T*(B^2*(16*N^2*(C*B^4/T)))))))
  · unfold Y
    gcongr
  apply le_trans (b := 16384*C*N^2*(D^2*T*B^6))
  · exact le_of_eq (by field_simp; ring)
  rw [le_div_iff₀ (by positivity)]
  unfold T B
  linarith only [mul_le_mul_of_nonneg_right hcost (by positivity : 0 ≤ 16384*C*N^2)]


noncomputable def pairedAP (M : ℝ) (a d y b n₁ n₂ : ℤ) :=
  ∑ m ∈ (smoothBox M).filter (fun m => d*y ∣ m*n₁-a ∧ d*b ∣ m*n₂-a), (bump (m/M):ℂ)

theorem pairedAP_lift {d y b n₁ n₂ w z : ℤ}
    (hc : IsCoprime d b) (hd : d ∣ n₁-n₂)
    (hw : w*(n₂*(d*y))+z*(n₁*b) = 1) (a m : ℤ) :
    (d*y ∣ m*n₁-a ∧ d*b ∣ m*n₂-a) ↔ d*y*b ∣ m-a*(z*b+w*(d*y)) := by
  constructor
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    refine ⟨z*i+w*d*j,?_⟩
    linear_combination (z*b)*hi + (w*(d*y))*hj - m*hw
  rintro ⟨l,hl⟩
  have ha : d*y ∣ m*n₁-a := by
    refine ⟨a*w*(n₁-n₂)+n₁*b*l,?_⟩
    linear_combination n₁*hl + a*hw
  refine ⟨ha,hc.mul_dvd ?_ ?_⟩
  · have hd' : d ∣ m*n₁-a := dvd_trans (dvd_mul_right _ _) ha
    rw [show m*n₂-a = (m*n₁-a)-m*(n₁-n₂) by ring]
    exact dvd_sub hd' (dvd_mul_of_dvd_right hd _)
  refine ⟨a*z*(n₂-n₁)+n₂*(d*y)*l,?_⟩
  linear_combination n₂*hl + a*hw

noncomputable def pairedMode (M : ℝ) (a d y b n₁ n₂ k : ℤ) :=
  packetHat ((k:ℝ)*M / ((d:ℝ)*y*b)) *
    (exponential (a*k) (n₁*b) (d*y).natAbs * exponential (a*k) (n₂*(d*y)) b.natAbs)

theorem pairedMode_eq {d y b n₁ n₂ w z : ℤ}
    (hd : 0 < d*y) (hb : 0 < b) (hw : w*(n₂*(d*y))+z*(n₁*b) = 1)
    (M : ℝ) (a k : ℤ) :
    packetMode (M/((d*y*b:ℤ):ℝ)) (((a*(z*b+w*(d*y)):ℤ):ℝ)/((d*y*b:ℤ):ℝ)) k =
      ((M:ℂ)/(((d:ℝ):ℂ)*((y:ℝ):ℂ)*((b:ℝ):ℂ))) * pairedMode M a d y b n₁ n₂ k := by
  have hz : z*(n₁*b)+(w*n₂)*(d*y) = 1 := by linear_combination hw
  have hw' : w*(n₂*(d*y))+(z*n₁)*b = 1 := by linear_combination hw
  have he : circle ((k:ℝ)*(((a*(z*b+w*(d*y)):ℤ):ℝ)/((d*y*b:ℤ):ℝ))) =
      exponential (a*k) (n₁*b) (d*y).natAbs * exponential (a*k) (n₂*(d*y)) b.natAbs := by
    rw [exponential_repr hd hz,exponential_repr hb hw',circle_mul]
    congr 1
    have hA : (0:ℝ) < ((d*y:ℤ):ℝ) := by exact_mod_cast hd
    have hB : (0:ℝ) < b := by exact_mod_cast hb
    rw [Int.cast_mul a,Int.cast_add,Int.cast_mul z,Int.cast_mul w,Int.cast_mul (d*y),
      Int.cast_mul a]
    field_simp
  rw [packetMode,pairedMode,he,mul_assoc]
  simp only [Int.cast_mul,Complex.ofReal_div,Complex.ofReal_mul,mul_div_assoc]

theorem pairedAP_poisson {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x M : ℝ} {d y b n₁ n₂ : ℤ} {H : ℕ},
      1 ≤ x → 1 ≤ M → 0 < d*y → 0 < b → dispersionGate d y b n₁ n₂ →
      ((d*y*b:ℤ):ℝ) ≤ x^8 → ((d*y*b:ℤ):ℝ)*x^ε ≤ ((H:ℝ)+1)*M → ∀ a : ℤ,
      ‖pairedAP M a d y b n₁ n₂ -
        ((M:ℂ)/(((d:ℝ):ℂ)*((y:ℝ):ℂ)*((b:ℝ):ℂ))) *
        (packetHat 0 + ∑ k ∈ (Icc (-(H:ℤ)) (H:ℤ)).erase 0, pairedMode M a d y b n₁ n₂ k)‖
          ≤ C/x^A := by
  obtain ⟨C,hC,h⟩ := apPacket_power hε A
  refine ⟨C,hC,?_⟩
  intro x M d y b n₁ n₂ H hx hm hd hb hg hu hh a
  obtain ⟨hy,hb',hn,hu',ht,hΔ⟩ := hg
  have hc : IsCoprime (n₂*(d*y)) (n₁*b) := by
    exact IsCoprime.mul_left_iff.mpr ⟨IsCoprime.mul_right_iff.mpr
      ⟨ht.symm,(IsCoprime.mul_right_iff.mp hu').2⟩,IsCoprime.mul_right_iff.mpr
      ⟨hn.symm,IsCoprime.mul_left_iff.mpr ⟨hb'.symm,hy⟩⟩⟩
  obtain ⟨w,z,hw⟩ := hc
  have he : pairedAP M a d y b n₁ n₂ = apPacket M (d*y*b) (a*(z*b+w*(d*y))) := by
    unfold pairedAP apPacket
    simp only [pairedAP_lift hb'.symm hΔ hw]
  have hzero : (0:ℤ) ∈ Icc (-(H:ℤ)) (H:ℤ) := mem_Icc.mpr ⟨by omega,by omega⟩
  have h₀ : packetMode (M/((d*y*b:ℤ):ℝ))
      (((a*(z*b+w*(d*y)):ℤ):ℝ)/((d*y*b:ℤ):ℝ)) 0 =
      ((M:ℂ)/(((d:ℝ):ℂ)*((y:ℝ):ℂ)*((b:ℝ):ℂ))) * packetHat 0 := by
    simp [packetMode,circle]
  have h' := h hx hm (mul_pos hd hb) hu hh (a*(z*b+w*(d*y)))
  rw [← add_sum_erase _ _ hzero,h₀] at h'
  rw [he,mul_add _ (packetHat 0),mul_sum]
  simpa only [pairedMode_eq hd hb hw] using h'

noncomputable def centeredColumn (a d : ℤ) (M : ℝ) (A : Finset (ℤ × ℤ))
    (α : ℤ → ℂ) (y b : ℤ) : ℂ := by
  classical
  exact ∑ t ∈ A, if dispersionGate d y b t.1 t.2 then
    α t.1 * star (α t.2) * (pairedAP M a d y b t.1 t.2 -
      (M:ℂ)/(((d:ℝ):ℂ)*((y:ℝ):ℂ)*((b:ℝ):ℂ)) * packetHat 0) else 0

theorem centeredColumn_error {ε : ℝ} (hε : 0 < ε) (L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x M B : ℝ} {d y b : ℤ} {H : ℕ} {A : Finset (ℤ × ℤ)} {α : ℤ → ℂ},
      1 ≤ x → 1 ≤ M → 0 < d*y → 0 < b → 0 < B →
      (∀ z ∈ A, ‖α z.1‖ ≤ B ∧ ‖α z.2‖ ≤ B) →
      ((d*y*b:ℤ):ℝ) ≤ x^8 → ((d*y*b:ℤ):ℝ)*x^ε ≤ ((H:ℝ)+1)*M → ∀ a : ℤ,
      ‖centeredColumn a d M A α y b -
        (M:ℂ)*e2Column a d M A ((Icc (-(H:ℤ)) (H:ℤ)).erase 0) α y b‖ ≤
        A.card*(B^2*(C/x^L)) := by
  classical
  obtain ⟨C,hC,h⟩ := pairedAP_poisson hε L
  refine ⟨C,hC,?_⟩
  intro x M B d y b H A α hx hm hd hb hB hα hu hh a
  have hx' : 0 < x := by linarith
  let K := (Icc (-(H:ℤ)) (H:ℤ)).erase 0
  let S := (M:ℂ)/(((d:ℝ):ℂ)*((y:ℝ):ℂ)*((b:ℝ):ℂ))
  simp only [centeredColumn,e2Column,mul_sum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _t ∈ A, B^2*(C/x^L))
  · apply sum_le_sum
    intro t ht
    by_cases hg : dispersionGate d y b t.1 t.2
    · let W := α t.1 * star (α t.2)
      have hf (k : ℤ) :
          (M:ℂ)*(α t.1 * star (α t.2) / (((d:ℝ):ℂ)*((y:ℝ):ℂ)*((b:ℝ):ℂ)) *
            packetHat ((k:ℝ)*M / ((d:ℝ)*y*b)) *
            (exponential (a*k) (t.1*b) (d*y).natAbs * exponential (a*k) (t.2*(d*y)) b.natAbs))
          = W*S*pairedMode M a d y b t.1 t.2 k := by
        unfold W S pairedMode
        ring
      simp only [hg,ite_true,hf,← mul_sum]
      let P := ∑ k ∈ K, pairedMode M a d y b t.1 t.2 k
      have he : W*(pairedAP M a d y b t.1 t.2-S*packetHat 0) - W*S*P =
          W*(pairedAP M a d y b t.1 t.2-S*(packetHat 0+P)) := by ring
      change ‖W*(pairedAP M a d y b t.1 t.2-S*packetHat 0) - W*S*P‖ ≤ _
      rw [he,norm_mul]
      refine mul_le_mul ?_ (h hx hm hd hb hg hu hh a) (norm_nonneg _) (sq_nonneg _)
      rw [show W = _ from rfl,norm_mul,norm_star,sq]
      exact mul_le_mul (hα t ht).1 (hα t ht).2 (norm_nonneg _) hB.le
    simp only [hg,ite_false,mul_zero,sum_const_zero,sub_zero,norm_zero]
    positivity
  rw [sum_const,nsmul_eq_mul]

noncomputable def centeredSlice (a d : ℤ) (M : ℝ) (I V : Finset ℤ) (A : Finset (ℤ × ℤ))
    (c : ℤ × ℤ → ℂ) (α : ℤ → ℂ) :=
  ∑ b ∈ productSet I V, ∑ y ∈ productSet I V,
    convolution I V c y * star (convolution I V c b) * centeredColumn a d M A α y b

noncomputable def centeredBlock (a : ℤ) (M : ℝ) (J I V : Finset ℤ) (A : Finset (ℤ × ℤ))
    (b : ℤ → ℂ) (c : ℤ → ℤ × ℤ → ℂ) (α : ℤ → ℂ) :=
  ∑ d ∈ J, b d * centeredSlice a d M I V A (c d) α

theorem centeredBlock_error {ε : ℝ} (hε : 0 < ε) (L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x M B : ℝ} {J I V : Finset ℤ} {H : ℕ} {A : Finset (ℤ × ℤ)}
      {b : ℤ → ℂ} {c : ℤ → ℤ × ℤ → ℂ} {α : ℤ → ℂ},
      1 ≤ x → 1 ≤ M → 0 < B → (∀ d ∈ J, 0 < d) →
      (∀ z ∈ I ×ˢ V, 0 < z.1*z.2) →
      (∀ d ∈ J, ∀ z ∈ I ×ˢ V, ∀ w ∈ I ×ˢ V,
        ((d*(z.1*z.2)*(w.1*w.2):ℤ):ℝ) ≤ x^8 ∧
          ((d*(z.1*z.2)*(w.1*w.2):ℤ):ℝ)*x^ε ≤ ((H:ℝ)+1)*M) →
      (∀ d ∈ J, ‖b d‖ ≤ 1) → (∀ d ∈ J, ∀ z ∈ I ×ˢ V, ‖c d z‖ ≤ B) →
      (∀ z ∈ A, ‖α z.1‖ ≤ B ∧ ‖α z.2‖ ≤ B) → ∀ a : ℤ,
      ‖centeredBlock a M J I V A b c α -
          (M:ℂ)*smallE2 a M J I V A ((Icc (-(H:ℤ)) (H:ℤ)).erase 0) b c α‖ ≤
        J.card*(((I ×ˢ V).card:ℝ)^2)*A.card*B^4*(C/x^L) := by
  obtain ⟨C,hC,h⟩ := centeredColumn_error hε L
  refine ⟨C,hC,?_⟩
  intro x M B J I V H A b c α hx hm hB hd hz hscale hb hc hα a
  let U := B^2*(A.card*(B^2*(C/x^L)))
  let T := I ×ˢ V
  rw [centeredBlock,smallE2,mul_sum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _d ∈ J, ∑ _w ∈ T, ∑ _z ∈ T, U)
  · apply sum_le_sum
    intro d hd'
    rw [mul_left_comm (M:ℂ),← mul_sub,norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (hb d hd')).trans
    rw [centeredSlice,e2Slice,convolution_pair,convolution_pair]
    simp only [mul_sum,← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro w hw
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro z hz'
    obtain ⟨hu,hh⟩ := hscale d hd' z hz' w hw
    have h₀ := h hx hm (mul_pos (hd d hd') (hz z hz')) (hz w hw) hB hα hu hh a
    rw [mul_left_comm (M:ℂ),← mul_sub,norm_mul,norm_mul,norm_star]
    exact mul_le_mul ((mul_le_mul (hc d hd' z hz') (hc d hd' w hw) (norm_nonneg _) hB.le).trans
      (le_of_eq (sq B).symm)) h₀ (norm_nonneg _) (sq_nonneg _)
  simp only [sum_const,nsmul_eq_mul,U,T]
  exact le_of_eq (by ring)

noncomputable def packetLimit (D Q R M X : ℝ) :=
  ⌊64*D*Q^2*R^2*X/M⌋₊

theorem packetLimit_scale {x D Q R M X : ℝ} (hx : 64 ≤ x)
    (hd : 0 < D) (hq : 0 < Q) (hr : 0 < R) (hm : 0 < M) (hX : 0 < X)
    (hd' : D ≤ x) (hq' : Q ≤ x) (hr' : R ≤ x)
    {d : ℤ} (hj : d ∈ positives (4*D)) {z w : ℤ × ℤ}
    (hz : central Q z.1 ∧ central R z.2) (hw : central Q w.1 ∧ central R w.2) :
    ((d*(z.1*z.2)*(w.1*w.2):ℤ):ℝ) ≤ x^8 ∧
      ((d*(z.1*z.2)*(w.1*w.2):ℤ):ℝ)*X ≤ ((packetLimit D Q R M X:ℝ)+1)*M := by
  have hx' : 0 < x := by linarith
  have hd₂ : (d:ℝ) ≤ 4*D := by
    have h₀ : d ≤ (⌊4*D⌋₊:ℤ) := (mem_Icc.mp hj).2
    exact (show (d:ℝ) ≤ (⌊4*D⌋₊:ℝ) by exact_mod_cast h₀).trans
      (Nat.floor_le (by positivity))
  have hy : ((d*(z.1*z.2)*(w.1*w.2):ℤ):ℝ) ≤ 64*D*Q^2*R^2 := by
    have h₁ := hq.trans_le hz.1.1
    have h₂ := hr.trans_le hz.2.1
    have h₃ := hq.trans_le hw.1.1
    have h₄ := hr.trans_le hw.2.1
    push_cast
    apply le_trans (b := 4*D*(2*Q*(2*R))*(2*Q*(2*R)))
    · exact mul_le_mul (mul_le_mul hd₂ (mul_le_mul hz.1.2 hz.2.2 h₂.le (by positivity))
        (by positivity) (by positivity)) (mul_le_mul hw.1.2 hw.2.2 h₄.le (by positivity))
        (by positivity) (by positivity)
    exact le_of_eq (by ring)
  constructor
  · apply hy.trans
    calc
      _ ≤ x^3*x*x^2*x^2 := by
        have hc : 64 ≤ x^3 := hx.trans (le_self_pow₀ (by linarith) (by decide))
        gcongr
      _ = _ := by ring
  apply (mul_le_mul_of_nonneg_right hy hX.le).trans
  exact ((div_lt_iff₀ hm).mp (Nat.lt_floor_add_one _)).le

theorem packetLimit_budget {x D Q R M N X : ℝ} (hd : 0 < D) (hn : 0 < N)
    (hm : 0 < M) (hmn : x ≤ 8*(M*N))
    (hX : 512 ≤ X) (hlog : 1 ≤ Real.log x) :
    (packetLimit D Q R M X:ℝ)*x ≤ D*X^2*Q^2*R^2*N*(Real.log x)^5 := by
  have hX₀ : 0 < X := by linarith
  have h₁ : (packetLimit D Q R M X:ℝ)*M ≤ 64*D*Q^2*R^2*X :=
    (le_div_iff₀ hm).mp (Nat.floor_le (by positivity))
  calc
    _ ≤ (packetLimit D Q R M X:ℝ)*(8*(M*N)) := mul_le_mul_of_nonneg_left hmn (by positivity)
    _ = (packetLimit D Q R M X:ℝ)*M*(8*N) := by ring
    _ ≤ 64*D*Q^2*R^2*X*(8*N) := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = D*X*Q^2*R^2*N*512 := by ring
    _ ≤ D*X*Q^2*R^2*N*X := mul_le_mul_of_nonneg_left hX (by positivity)
    _ = D*X^2*Q^2*R^2*N := by ring
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlog)

theorem centeredBlock_budget {x t D Q R M N B C : ℝ} {J I V : Finset ℤ}
    {A : Finset (ℤ × ℤ)} (hx : 1 ≤ x) (ht : t ≤ 1) (hd : 0 < D) (hd' : D ≤ x)
    (hq : 1 ≤ Q) (hq' : Q ≤ x) (hr : 1 ≤ R) (hr' : R ≤ x) (hm : 1 ≤ M)
    (hn : 1 ≤ N) (hb : B^4 ≤ x) (hc : 0 < C)
    (hj : J ⊆ positives (4*D)) (hi : ∀ q ∈ I, central Q q) (hv : ∀ r ∈ V, central R r)
    (ha : ∀ z ∈ A, central N z.1 ∧ central N z.2 ∧ z.1 ≠ z.2 ∧ IsCoprime z.1 z.2) :
    D*(J.card*(((I ×ˢ V).card:ℝ)^2)*A.card*B^4*(C/x^(10:ℝ))) ≤
      16384*C*(M*N^2)/x^(t/4) := by
  have hx₀ : 0 < x := by linarith
  have hn₀ : 0 < N := by linarith
  have hq₀ : 0 < Q := by linarith
  have hr₀ : 0 < R := by linarith
  have hj₀ : (J.card:ℝ) ≤ 4*x := by
    apply (Nat.cast_le.mpr (card_le_card hj)).trans
    rw [pos_card]
    exact (Nat.floor_le (by positivity)).trans (by gcongr)
  have ht₀ : ((I ×ˢ V).card:ℝ) ≤ 16*x*x := by
    rw [card_product,Nat.cast_mul]
    have h₁ := short_box_card hq (show I ⊆ smoothBox Q from fun _ h => central_mem hq₀ (hi _ h))
    have h₂ := short_box_card hr (show V ⊆ smoothBox R from fun _ h => central_mem hr₀ (hv _ h))
    apply le_trans (b := 4*x*(4*x))
    · exact mul_le_mul (h₁.trans (by gcongr)) (h₂.trans (by gcongr)) (by positivity) (by positivity)
    exact le_of_eq (by ring)
  have ha₀ : (A.card:ℝ) ≤ 16*N^2 := by
    have hs : A ⊆ smoothBox N ×ˢ smoothBox N := fun z h =>
      mem_product.mpr ⟨central_mem hn₀ (ha z h).1,central_mem hn₀ (ha z h).2.1⟩
    apply (Nat.cast_le.mpr (card_le_card hs)).trans
    rw [card_product,Nat.cast_mul]
    have h := short_box_card hn (Subset.refl _)
    exact (mul_le_mul h h (by positivity) (by positivity)).trans (le_of_eq (by ring))
  rw [show (10:ℝ) = ((10:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  calc
    _ ≤ x*(4*x*((16*x*x)^2)*(16*N^2)*x*(C/x^10)) := by gcongr
    _ = 16384*C*N^2/x^3 := by field_simp; ring
    _ ≤ _ := by
      refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
      · exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg N) hm) (by positivity)
      rw [← Real.rpow_natCast x 3]
      apply Real.rpow_le_rpow_of_exponent_le hx
      push_cast
      linarith

-- The conclusion is on the actual two simultaneous progressions,
-- before Fourier expansion and without any cutoff hypothesis.
set_option maxHeartbeats 620000 in
theorem centeredBlock_bound {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) {a : ℤ} (ha : a ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {M Q N R D B : ℝ} {J I V : Finset ℤ} {A : Finset (ℤ × ℤ)}
        {b : ℤ → ℂ} {c : ℤ → ℤ × ℤ → ℂ} {α : ℤ → ℂ},
      1 ≤ Q → 1 ≤ N → 1 ≤ R → Q ≤ x → N ≤ x → R ≤ x →
      1 ≤ M → x ≤ 8*(M*N) → M*N ≤ 8*x → 0 < D → D ≤ x^(t/16) →
      0 < B → B^4 ≤ x^(t/8) →
      J ⊆ positives (4*D) → (∀ d ∈ J, D ≤ 2*(d:ℝ)) →
      (∀ q ∈ I, central Q q) → (∀ s ∈ V, central R s) →
      (∀ z ∈ A, central N z.1 ∧ central N z.2 ∧ z.1 ≠ z.2 ∧ IsCoprime z.1 z.2) →
      (∀ d ∈ J, ‖b d‖ ≤ 1) → (∀ d ∈ J, ∀ z ∈ I ×ˢ V, ‖c d z‖ ≤ B) →
      (∀ z ∈ A, ‖α z.1‖ ≤ B ∧ ‖α z.2‖ ≤ B) →
      Q^2*R ≤ x^(1-6*t)*N → N^6*Q^7*R^8 ≤ x^(4-12*t) →
      D*‖centeredBlock a M J I V A b c α‖ ≤ C*(M*N^2)/x^(t/4) := by
  obtain ⟨C,hC,h⟩ := smallE2_bound ht ht' ha
  obtain ⟨F,hF,hf⟩ := centeredBlock_error (by positivity : 0 < t/32) 10
  refine ⟨16384*F+C,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (64:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (tendsto_rpow_atTop (by positivity : 0 < t/32)).eventually (eventually_ge_atTop 512)]
    with x he hx hlog hx'
  intro M Q N R D B J I V A b c α hq hn hr hq' hn' hr' hm hmn hm' hd hd' hB hB' hJ
    hJ' hi hv hA hb hc hα h₁ h₂
  have hx₀ : 0 < x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have hq₀ : 0 < Q := by linarith
  have hn₀ : 0 < N := by linarith
  have hr₀ : 0 < R := by linarith
  have hm₀ : 0 < M := by linarith
  let X := x^(t/32)
  let H := packetLimit D Q R M X
  let K := (Icc (-(H:ℤ)) (H:ℤ)).erase 0
  have hX : 0 < X := by unfold X; positivity
  have hd₁ := hd'.trans (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith : t/16 ≤ t/8))
  have hx₂ : x^(t/8) ≤ x := by
    exact (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith : t/8 ≤ 1)).trans_eq (Real.rpow_one _)
  have hE : D*X^2 ≤ x^(t/8) := by
    apply (mul_le_mul_of_nonneg_right hd' (sq_nonneg X)).trans
    unfold X
    rw [← Real.rpow_mul_natCast hx₀.le,← Real.rpow_add hx₀]
    push_cast
    exact le_of_eq (by ring_nf)
  have hlim := packetLimit_budget (Q := Q) (R := R) hd hn₀ hm₀ hmn hx' hlog
  have hk : ∀ k ∈ K, k ≠ 0 ∧ (k.natAbs:ℝ) ≤ (H:ℝ) := by
    intro k h'
    obtain ⟨hk₁,hk₂⟩ := mem_erase.mp h'
    have h₀ : |k| ≤ (H:ℤ) := abs_le.mpr (mem_Icc.mp hk₂)
    refine ⟨hk₁,?_⟩
    rw [Nat.cast_natAbs]
    exact_mod_cast h₀
  have hmain := he hq hn hr (Nat.cast_nonneg H) hq' hn' hr' hm₀.le hm' hd hd₁
    (by positivity) hE hlim hB hB' hJ hJ' hi hv hA hk hb hc hα h₁ h₂
  have hpair : ∀ z ∈ I ×ˢ V, central Q z.1 ∧ central R z.2 := fun z hz =>
    ⟨hi _ (mem_product.mp hz).1,hv _ (mem_product.mp hz).2⟩
  have hd₂ := hd₁.trans hx₂
  have herr := hf (J := J) (I := I) (V := V) (H := H) hx₁ hm hB
    (fun d h' => show 0 < d from lt_of_lt_of_le (by norm_num : (0:ℤ) < 1) (mem_Icc.mp (hJ h')).1)
    (fun z h' => mul_pos (central_natAbs hq₀ (hpair z h').1).1 (central_natAbs hr₀ (hpair z h').2).1)
    (fun d h' z hz w hw => packetLimit_scale hx hd hq₀ hr₀ hm₀ hX hd₂ hq' hr'
      (hJ h') (hpair z hz) (hpair w hw)) hb hc hα a
  have hcost := (mul_le_mul_of_nonneg_left herr hd.le).trans
    (centeredBlock_budget hx₁ ht' hd hd₂ hq hq' hr hr' hm hn (hB'.trans hx₂) hF hJ hi hv hA)
  let Z := smallE2 a M J I V A K b c α
  have hnorm : ‖(M:ℂ)*Z‖ = M*‖Z‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm₀]
  have htri := mul_le_mul_of_nonneg_left
    (norm_sub_norm_le (centeredBlock a M J I V A b c α) ((M:ℂ)*Z)) hd.le
  rw [hnorm] at htri
  change D*‖Z‖ ≤ _ at hmain
  change D*‖centeredBlock a M J I V A b c α - (M:ℂ)*Z‖ ≤ _ at hcost
  calc
    _ = D*(‖centeredBlock a M J I V A b c α‖ - M*‖Z‖) + M*(D*‖Z‖) := by ring
    _ ≤ _ := add_le_add (htri.trans hcost) (mul_le_mul_of_nonneg_left hmain hm₀.le)
    _ = _ := by ring

end SmallRow

end FactorRow
end MaynardReduction

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

namespace SmallRow

open scoped Classical

def roughAt (Z : ℝ) (n : ℤ) :=
  ∀ e : ℕ, 1 < e → (e:ℤ) ∣ n → Z ≤ (e:ℝ)

theorem rough_common {Z : ℝ} {n u : ℤ} (hn : n ≠ 0) (hr : roughAt Z n)
    (h : ¬ IsCoprime n u) : ∃ e : ℕ, Z ≤ (e:ℝ) ∧ (e:ℤ) ∣ n ∧ (e:ℤ) ∣ u := by
  have h₁ := Int.gcd_pos_of_ne_zero_left u hn
  have h₂ : Int.gcd n u ≠ 1 := by
    rw [Int.isCoprime_iff_nat_coprime,Nat.coprime_iff_gcd_eq_one] at h
    exact h
  exact ⟨_,hr _ (by omega : 1 < Int.gcd n u) (Int.gcd_dvd_left _ _),
    Int.gcd_dvd_left _ _,Int.gcd_dvd_right _ _⟩

theorem coprime_ap {m u a q : ℤ} (ha : IsCoprime a q) (h : q ∣ m*u-a) :
    IsCoprime m q := by
  obtain ⟨w,z,hw⟩ := ha
  obtain ⟨t,ht⟩ := h
  refine ⟨w*u,z-w*t,?_⟩
  linear_combination hw + w*ht

def badFiber (Z : ℝ) (a m d n u : ℤ) :=
  ∃ y b : ℤ, b ≠ 0 ∧ roughAt Z b ∧ IsCoprime a (d*b) ∧
    IsCoprime n (d*y) ∧ IsCoprime u (d*b) ∧ d*y ∣ m*n-a ∧ d*b ∣ m*u-a ∧
    (n = u ∨ ¬ dispersionGate d y b n u)

noncomputable def badDivisors (Z : ℝ) (a m n : ℤ) :=
  (n.natAbs.divisors ∪ (m*n-a).natAbs.divisors).filter fun e : ℕ => Z ≤ (e:ℝ)

-- Common divisors of b and either d or y give the second progression.
-- The modulus really is d*e even when e and d have common factors.
theorem badFiber_witness {Z : ℝ} {a m d n u : ℤ} (hn : n ≠ 0) (ha : m*n ≠ a)
    (hr : roughAt Z n) (h : badFiber Z a m d n u) :
    n = u ∨ ∃ e ∈ badDivisors Z a m n,
      d*(e:ℤ) ∣ n-u ∨ d*(e:ℤ) ∣ m*u-a ∧ IsCoprime m (d*(e:ℤ)) := by
  obtain ⟨y,b,hb,hb',ha',hn',hu',h₁,h₂,hbad⟩ := h
  rcases hbad with he | hbad
  · exact Or.inl he
  right
  have hcop := coprime_ap ha' h₂
  by_cases hc : IsCoprime b (d*y)
  · have hdm := (IsCoprime.mul_right_iff.mp hcop).1
    have hdu : d ∣ n-u := by
      apply hdm.symm.dvd_of_dvd_mul_left
      rw [show m*(n-u) = (m*n-a)-(m*u-a) by ring]
      exact dvd_sub ((dvd_mul_right d y).trans h₁) ((dvd_mul_right d b).trans h₂)
    have hnu : ¬ IsCoprime n u := by
      intro h'
      obtain ⟨h₃,h₄⟩ := IsCoprime.mul_right_iff.mp hc
      exact hbad ⟨h₄.symm,h₃,hn',hu',h',hdu⟩
    obtain ⟨e,he,hen,heu⟩ := rough_common hn hr hnu
    refine ⟨e,mem_filter.mpr ⟨mem_union_left _ (Nat.mem_divisors.mpr
      ⟨?_,Int.natAbs_ne_zero.mpr hn⟩),he⟩,Or.inl ?_⟩
    · simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hen
    have hde := (IsCoprime.mul_right_iff.mp hn').1.symm.of_isCoprime_of_dvd_right hen
    exact hde.mul_dvd hdu (dvd_sub hen heu)
  obtain ⟨e,he,heb,hey⟩ := rough_common hb hb' hc
  have hev := hey.trans h₁
  have hed := mul_dvd_mul_left d heb
  refine ⟨e,mem_filter.mpr ⟨mem_union_right _ (Nat.mem_divisors.mpr
    ⟨?_,Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr ha)⟩),he⟩,
    Or.inr ⟨hed.trans h₂,hcop.of_isCoprime_of_dvd_right hed⟩⟩
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hev

theorem progression_card {T N : ℝ} {I : Finset ℤ} {q : ℤ}
    (ht : 0 < T) (hn : 0 < N) (hq : T ≤ (q:ℝ))
    (hi : ∀ i ∈ I, central N i) (hd : ∀ i ∈ I, ∀ j ∈ I, q ∣ i-j) :
    (I.card:ℝ) ≤ N/T+1 := by
  have hq' := ht.trans_le hq
  by_cases h : I.Nonempty
  · let u := I.min' h
    have hu : u ∈ I := min'_mem _ _
    let g := fun i : ℤ => (i-u)/q
    have he (i : ℤ) (hi' : i ∈ I) : q*g i = i-u := Int.mul_ediv_cancel' (hd i hi' u hu)
    have hc : I.card ≤ (Icc (0:ℤ) (⌊N/T⌋₊:ℤ)).card := by
      apply card_le_card_of_injOn g
      · intro i hi'
        have h₀ : u ≤ i := min'_le _ _ hi'
        have h₁ : (u:ℝ) ≤ i := by exact_mod_cast h₀
        have h₂ : (q:ℝ)*g i = (i:ℝ)-u := by exact_mod_cast he i hi'
        have h₃ : (0:ℝ) ≤ g i := le_of_mul_le_mul_left (by linarith) hq'
        have h₄ : (g i:ℝ) ≤ N/T := by
          rw [le_div_iff₀ ht]
          linarith only [h₂,mul_le_mul_of_nonneg_right hq h₃,(hi i hi').2,(hi u hu).1]
        have h₅ : 0 ≤ g i := by exact_mod_cast h₃
        have hf : (g i).toNat ≤ ⌊N/T⌋₊ := by
          apply Nat.le_floor
          rw [← Int.cast_natCast,Int.toNat_of_nonneg h₅]
          exact h₄
        exact mem_Icc.mpr ⟨h₅,by omega⟩
      intro i hi' j hj' hg
      have h₀ := he i hi'
      rw [hg,he j hj'] at h₀
      omega
    have hc' : I.card ≤ ⌊N/T⌋₊+1 := by
      rw [Int.card_Icc] at hc
      omega
    apply (Nat.cast_le.mpr hc').trans
    push_cast
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
  positivity

set_option maxHeartbeats 460000 in
theorem badFiber_card {D Z N : ℝ} {I : Finset ℤ} {a m d n : ℤ}
    (hd : 0 < D) (hz : 0 < Z) (hn : 0 < N) (hd' : D ≤ (d:ℝ))
    (hn' : n ≠ 0) (ha : m*n ≠ a) (hr : roughAt Z n)
    (hi : ∀ i ∈ I, central N i) (hbad : ∀ i ∈ I, badFiber Z a m d n i) :
    (I.card:ℝ) ≤ 1 + (n.natAbs.divisors.card + ((m*n-a).natAbs.divisors.card:ℝ)) *
      (2*(N/(D*Z)+1)) := by
  classical
  let F := badDivisors Z a m n
  let P := fun e : ℕ => I.filter fun i => d*(e:ℤ) ∣ n-i
  let Q := fun e : ℕ => I.filter fun i => d*(e:ℤ) ∣ m*i-a ∧ IsCoprime m (d*(e:ℤ))
  have hs : I ⊆ {n} ∪ F.biUnion (fun e => P e ∪ Q e) := by
    intro i h
    rcases badFiber_witness hn' ha hr (hbad i h) with rfl | ⟨e,he,he'⟩
    · exact mem_union_left _ (mem_singleton_self _)
    apply mem_union_right _
    refine mem_biUnion.mpr ⟨e,he,?_⟩
    rcases he' with hf | hf
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hf⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h,hf⟩)
  have hF : (F.card:ℝ) ≤ n.natAbs.divisors.card + ((m*n-a).natAbs.divisors.card:ℝ) := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr ((card_filter_le _ _).trans (card_union_le _ _))
  have hU (e : ℕ) (he : e ∈ F) : ((P e ∪ Q e).card:ℝ) ≤ 2*(N/(D*Z)+1) := by
    have he₀ : D*Z ≤ ((d*(e:ℤ):ℤ):ℝ) := by
      rw [Int.cast_mul,Int.cast_natCast]
      exact mul_le_mul hd' (mem_filter.mp he).2 hz.le (hd.trans_le hd').le
    apply (Nat.cast_le.mpr (card_union_le _ _)).trans
    rw [Nat.cast_add,two_mul]
    apply add_le_add
    · apply progression_card (I := P e) (mul_pos hd hz) hn he₀ (fun _ h => hi _ (mem_filter.mp h).1)
      intro i h j h'
      rw [show i-j = (n-j)-(n-i) by ring]
      exact dvd_sub (mem_filter.mp h').2 (mem_filter.mp h).2
    apply progression_card (I := Q e) (mul_pos hd hz) hn he₀ (fun _ h => hi _ (mem_filter.mp h).1)
    intro i h j h'
    apply (mem_filter.mp h).2.2.symm.dvd_of_dvd_mul_left
    rw [show m*(i-j) = (m*i-a)-(m*j-a) by ring]
    exact dvd_sub (mem_filter.mp h).2.1 (mem_filter.mp h').2.1
  apply (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le _ _))).trans
  rw [Nat.cast_add,card_singleton,Nat.cast_one]
  apply add_le_add le_rfl
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum hU).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hF (by positivity)

abbrev Incidence := ℤ × ℤ × ℤ

noncomputable def incidenceSet (I J : Finset ℤ) (P : ℤ → ℤ → ℤ → Prop) : Finset Incidence := by
  classical
  exact (I ×ˢ I ×ˢ J).filter fun t => P t.1 t.2.1 t.2.2

noncomputable def incidenceFiber (I : Finset ℤ) (P : ℤ → ℤ → ℤ → Prop)
    (n d : ℤ) : Finset ℤ := by
  classical
  exact I.filter fun u => P n u d

theorem incidence_sum (I J : Finset ℤ) (P : ℤ → ℤ → ℤ → Prop) (G : ℤ → ℝ) :
    ∑ t ∈ incidenceSet I J P, G t.1 =
      ∑ n ∈ I, G n * ∑ d ∈ J, ((incidenceFiber I P n d).card:ℝ) := by
  classical
  simp only [incidenceSet,sum_filter,sum_product]
  apply sum_congr rfl
  intro n _
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro d _
  unfold incidenceFiber
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

noncomputable def shiftTau (m a n : ℤ) := ((m*n-a).natAbs.divisors.card:ℝ)

theorem incidence_le {I J : Finset ℤ} {P : ℤ → ℤ → ℤ → Prop} {G L : ℤ → ℝ}
    {a m : ℤ} (hj : ∀ d ∈ J, 0 < d) (ha : ∀ n ∈ I, m*n ≠ a)
    (hd : ∀ n u d, P n u d → d ∣ m*n-a)
    (hg : ∀ n ∈ I, 0 ≤ G n) (hl : ∀ n ∈ I, 0 ≤ L n)
    (hc : ∀ n ∈ I, ∀ d ∈ J, ((incidenceFiber I P n d).card:ℝ) ≤ L n) :
    ∑ t ∈ incidenceSet I J P, G t.1 ≤ ∑ n ∈ I, G n*(shiftTau m a n*L n) := by
  classical
  rw [incidence_sum]
  apply sum_le_sum
  intro n hn
  apply mul_le_mul_of_nonneg_left _ (hg n hn)
  let U := J.filter (fun d => d ∣ m*n-a)
  have hU : U.card ≤ (m*n-a).natAbs.divisors.card := by
    apply card_le_card_of_injOn Int.natAbs
    · intro d h
      exact Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr (mem_filter.mp h).2,
        Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr (ha n hn))⟩
    intro d hd' e he' h
    have h₁ := hj d (mem_filter.mp hd').1
    have h₂ := hj e (mem_filter.mp he').1
    omega
  have he : ∑ d ∈ U, ((incidenceFiber I P n d).card:ℝ) =
      ∑ d ∈ J, ((incidenceFiber I P n d).card:ℝ) := by
    apply sum_subset (filter_subset _ _)
    intro d h h'
    have hf : incidenceFiber I P n d = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      exact h' (mem_filter.mpr ⟨h,hd n u d (mem_filter.mp hu).2⟩)
    rw [hf,card_empty,Nat.cast_zero]
  rw [← he]
  apply le_trans (b := ∑ _d ∈ U, L n)
  · exact sum_le_sum (fun d h => hc n hn d (mem_filter.mp h).1)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hU) (hl n hn)

def broadPair (a m n u d : ℤ) := d ∣ m*n-a ∧ d ∣ m*u-a ∧ d ∣ n-u

theorem bad_broad {Z : ℝ} {a m d n u : ℤ} (h : badFiber Z a m d n u) :
    broadPair a m n u d := by
  obtain ⟨y,b,_,_,ha,_,_,h₁,h₂,_⟩ := h
  have hd := (dvd_mul_right d y).trans h₁
  have hd' := (dvd_mul_right d b).trans h₂
  refine ⟨hd,hd',?_⟩
  apply (IsCoprime.mul_right_iff.mp (coprime_ap ha h₂)).1.symm.dvd_of_dvd_mul_left
  rw [show m*(n-u) = (m*n-a)-(m*u-a) by ring]
  exact dvd_sub hd hd'

theorem broad_symm (I J : Finset ℤ) (m a : ℤ) (G : ℤ → ℝ) :
    ∑ t ∈ incidenceSet I J (broadPair a m), G t.2.1 =
      ∑ t ∈ incidenceSet I J (broadPair a m), G t.1 := by
  classical
  have hs (n u d : ℤ) (h : broadPair a m n u d) : broadPair a m u n d := by
    refine ⟨h.2.1,h.1,?_⟩
    rw [← neg_sub]
    exact dvd_neg.mpr h.2.2
  simp only [incidenceSet,sum_filter,sum_product]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro d _
  simp only [show broadPair a m u n d ↔ broadPair a m n u d from ⟨hs u n d,hs n u d⟩]

theorem broad_energy {D N : ℝ} {a m : ℤ} {I J : Finset ℤ}
    (hd : 0 < D) (hn : 0 < N) (hj : ∀ d ∈ J, D ≤ (d:ℝ))
    (hi : ∀ n ∈ I, central N n) (ha : ∀ n ∈ I, m*n ≠ a) (G : ℤ → ℝ) :
    ∑ t ∈ incidenceSet I J (broadPair a m), (G t.1)^2 ≤
      ∑ n ∈ I, G n^2 * (shiftTau m a n * (N/D+1)) := by
  have hj' : ∀ d ∈ J, 0 < d := fun d h => by exact_mod_cast hd.trans_le (hj d h)
  apply incidence_le (P := broadPair a m) (G := fun n => G n^2) (L := fun _ => N/D+1)
    hj' ha (fun _ _ _ h => h.1) (fun _ _ => sq_nonneg _)
    (fun _ _ => by positivity)
  intro n _ d h
  apply progression_card (I := incidenceFiber I (broadPair a m) n d) hd hn (hj d h) (fun _ hu => hi _ (mem_filter.mp hu).1)
  intro i h₁ j h₂
  rw [show i-j = (n-j)-(n-i) by ring]
  exact dvd_sub (mem_filter.mp h₂).2.2.2 (mem_filter.mp h₁).2.2.2

noncomputable def badWindow (I J : Finset ℤ) (Z : ℝ) (a m : ℤ) :=
  incidenceSet I J (fun n u d => badFiber Z a m d n u)

noncomputable def rowCharge (N D Z : ℝ) (a m n : ℤ) :=
  1 + ((n.natAbs.divisors.card:ℝ)+shiftTau m a n)*(2*(N/(D*Z)+1))

theorem badWindow_count {D Z N : ℝ} {a m : ℤ} {I J : Finset ℤ}
    (hd : 0 < D) (hz : 0 < Z) (hn : 0 < N) (hj : ∀ d ∈ J, D ≤ (d:ℝ))
    (hi : ∀ n ∈ I, central N n) (ha : ∀ n ∈ I, m*n ≠ a) (hr : ∀ n ∈ I, roughAt Z n) :
    ((badWindow I J Z a m).card:ℝ) ≤ ∑ n ∈ I, shiftTau m a n * rowCharge N D Z a m n := by
  have hj' : ∀ d ∈ J, 0 < d := fun d h => by exact_mod_cast hd.trans_le (hj d h)
  let P := fun n u d => badFiber Z a m d n u
  have hc : ∀ n ∈ I, ∀ d ∈ J, ((incidenceFiber I P n d).card:ℝ) ≤ rowCharge N D Z a m n := by
    intro n h d h'
    have hp : 0 < n := by exact_mod_cast hn.trans_le (hi n h).1
    exact badFiber_card (I := incidenceFiber I P n d) hd hz hn (hj d h') hp.ne' (ha n h) (hr n h)
      (fun _ hu => hi _ (mem_filter.mp hu).1) (fun _ hu => (mem_filter.mp hu).2)
  have he := incidence_le (P := P) (G := fun _ => 1) (L := rowCharge N D Z a m) hj' ha
    (fun _ _ _ h => (bad_broad h).1) (fun _ _ => zero_le_one)
    (fun _ _ => by unfold rowCharge shiftTau; positivity) hc
  simpa only [P,badWindow,sum_const,nsmul_eq_mul,mul_one,one_mul] using he

theorem badWindow_energy {D Z N : ℝ} {a m : ℤ} {I J : Finset ℤ}
    (hd : 0 < D) (hz : 0 < Z) (hn : 0 < N) (hj : ∀ d ∈ J, D ≤ (d:ℝ))
    (hi : ∀ n ∈ I, central N n) (ha : ∀ n ∈ I, m*n ≠ a) (hr : ∀ n ∈ I, roughAt Z n)
    (W : Incidence → ℂ) (G : ℤ → ℝ)
    (hw : ∀ t ∈ badWindow I J Z a m, ‖W t‖^2 ≤ G t.1*G t.2.1) :
    ‖∑ t ∈ badWindow I J Z a m, W t‖^2 ≤
      (∑ n ∈ I, shiftTau m a n * rowCharge N D Z a m n) *
        ∑ n ∈ I, G n^2 * (shiftTau m a n * (N/D+1)) := by
  let T := badWindow I J Z a m
  let U := incidenceSet I J (broadPair a m)
  have hs : T ⊆ U := by
    intro t ht
    exact mem_filter.mpr ⟨(mem_filter.mp ht).1,bad_broad (mem_filter.mp ht).2⟩
  have hcs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun t => ‖W t‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  apply hcs.trans
  refine mul_le_mul (badWindow_count hd hz hn hj hi ha hr) ?_
    (sum_nonneg fun _ _ => sq_nonneg _) ?_
  · have h₂ : 2*(∑ t ∈ T, ‖W t‖^2) ≤ ∑ t ∈ U, ((G t.1)^2 + (G t.2.1)^2) := by
      rw [mul_sum]
      apply le_trans (b := ∑ t ∈ T, ((G t.1)^2 + (G t.2.1)^2))
      · apply sum_le_sum
        intro t ht
        linarith only [hw t ht,sq_nonneg (G t.1-G t.2.1)]
      exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    rw [sum_add_distrib,broad_symm I J m a (fun n => G n^2)] at h₂
    exact (show ∑ t ∈ T, ‖W t‖^2 ≤ ∑ t ∈ U, (G t.1)^2 by linarith only [h₂]).trans
      (broad_energy hd hn hj hi ha G)
  apply sum_nonneg
  intro n _
  unfold rowCharge shiftTau
  positivity

-- The harmonic recurrence behind the divisor moment is the same as
-- AkenoGap.sum_divisors_pow_div_le in the pinned repository.  Here the
-- divisor antidiagonals are disjoint, avoiding the sieve dependencies.
theorem card_submul (n m : ℕ) : (n*m).divisors.card ≤ n.divisors.card*m.divisors.card := by
  have hs : (n*m).divisors ⊆ (n.divisors ×ˢ m.divisors).image (fun z => z.1*z.2) := by
    intro d hd
    obtain ⟨hd',hnm⟩ := Nat.mem_divisors.mp hd
    obtain ⟨u,v,hu,hv,he⟩ := exists_dvd_and_dvd_of_dvd_mul hd'
    exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu,left_ne_zero_of_mul hnm⟩,
      Nat.mem_divisors.mpr ⟨hv,right_ne_zero_of_mul hnm⟩⟩,he.symm⟩
  exact (card_le_card hs).trans (card_image_le.trans (le_of_eq (card_product _ _)))

theorem harmonic_tau (k X : ℕ) :
    ∑ n ∈ Icc 1 X, (n.divisors.card:ℝ)^k / n ≤ (1+Real.log X)^(2^k) := by
  induction k with
  | zero =>
    simpa only [pow_zero,pow_one,one_div,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,
      Rat.cast_natCast] using harmonic_le_one_add_log X
  | succ k ih =>
    let S := Icc 1 X
    let W := fun n : ℕ => (n.divisors.card:ℝ)^k/n
    have hw : ∀ n, 0 ≤ W n := by intro n; unfold W; positivity
    have hd : Set.PairwiseDisjoint (S:Set ℕ) Nat.divisorsAntidiagonal := by
      intro n _ m _ hnm
      apply disjoint_left.mpr
      intro z hz hz'
      exact hnm ((Nat.mem_divisorsAntidiagonal.mp hz).1.symm.trans
        (Nat.mem_divisorsAntidiagonal.mp hz').1)
    have hs : S.biUnion Nat.divisorsAntidiagonal ⊆ S ×ˢ S := by
      intro z hz
      obtain ⟨n,hn,hz'⟩ := mem_biUnion.mp hz
      have ht (d : ℕ) (h : d ∈ n.divisors) : d ∈ S :=
        mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,
          (Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.dvd_of_mem_divisors h)).trans (mem_Icc.mp hn).2⟩
      exact mem_product.mpr ⟨ht _ (Nat.fst_mem_divisors_of_mem_antidiagonal hz'),
        ht _ (Nat.snd_mem_divisors_of_mem_antidiagonal hz')⟩
    apply le_trans (b := ∑ z ∈ S.biUnion Nat.divisorsAntidiagonal, W z.1*W z.2)
    · rw [sum_biUnion hd]
      apply sum_le_sum
      intro n _
      have hc : n.divisorsAntidiagonal.card = n.divisors.card := by
        rw [← Nat.map_div_right_divisors,card_map]
      have he : (n.divisors.card:ℝ)^(k+1)/n =
          ∑ _z ∈ n.divisorsAntidiagonal, (n.divisors.card:ℝ)^k/n := by
        rw [sum_const,nsmul_eq_mul,hc,pow_succ',mul_div_assoc]
      rw [he]
      apply sum_le_sum
      intro z hz
      obtain ⟨he',_⟩ := Nat.mem_divisorsAntidiagonal.mp hz
      rw [← he']
      unfold W
      rw [div_mul_div_comm,Nat.cast_mul,← mul_pow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast card_submul z.1 z.2) _
    apply (sum_le_sum_of_subset_of_nonneg hs
      (f := fun z => W z.1*W z.2) (fun z _ _ => mul_nonneg (hw _) (hw _))).trans
    rw [sum_product,← sum_mul_sum,← sq,pow_succ 2 k,pow_mul]
    exact pow_le_pow_left₀ (sum_nonneg fun n _ => hw n) ih _

theorem tau_moment (k X : ℕ) :
    ∑ n ∈ Icc 1 X, (n.divisors.card:ℝ)^k ≤ X*(1+Real.log X)^(2^k) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic_tau k X) (Nat.cast_nonneg X))
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n from (mem_Icc.mp hn).1)
  have hu : (n:ℝ) ≤ X := by exact_mod_cast (mem_Icc.mp hn).2
  rw [← mul_div_assoc,le_div_iff₀ hp,mul_comm]
  exact mul_le_mul_of_nonneg_right hu (by positivity)

noncomputable def rowProduct (a m n : ℤ) := (n.natAbs.divisors.card:ℝ)*shiftTau m a n

structure ShiftBox (a : ℤ) (S I : Finset ℤ) (X : ℕ) : Prop where
  pos : ∀ n ∈ I, 0 < n
  range : ∀ m ∈ S, ∀ n ∈ I, 0 < m*n ∧ m*n ≤ X ∧ 0 < m*n-a ∧ m*n-a ≤ X

theorem product_pair_power {A B p : ℝ} (hp : 0 ≤ p) (h : p ≤ A)
    (hb : 0 ≤ B) (k : ℕ) :
    A*(p*B)^k ≤ A^(2*k+1) + B^(2*k+1) := by
  have ha := hp.trans h
  rcases le_total B A with hx | hx
  · apply le_trans _ (le_add_of_nonneg_right (pow_nonneg hb (2*k+1)))
    rw [pow_succ',pow_mul,sq]
    gcongr
  apply le_trans _ (le_add_of_nonneg_left (pow_nonneg ha (2*k+1)))
  rw [pow_succ',pow_mul,sq]
  have hy := h.trans hx
  gcongr

set_option maxHeartbeats 640000 in
theorem rectangular_tau {a : ℤ} {S I : Finset ℤ} {X : ℕ} (h : ShiftBox a S I X) (k : ℕ) :
    (∑ m ∈ S, ∑ n ∈ I, (rowProduct a m n)^k) ≤
      2*X*(1+Real.log X)^(2^(2*k+1)) := by
  let T := S ×ˢ I
  let f := fun z : ℤ × ℤ => (z.1*z.2).natAbs
  let U := T.image f
  let V := Icc 1 X
  let g := fun s : ℕ => ((s:ℤ)-a).natAbs
  let W := fun s : ℕ => (s.divisors.card:ℝ)^(2*k+1)
  have hw (s : ℕ) : 0 ≤ W s := by unfold W; positivity
  have hu (s : ℕ) (hs : s ∈ U) : s ∈ V ∧ g s ∈ V ∧ 0 < (s:ℤ)-a := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
    obtain ⟨hm,hn⟩ := mem_product.mp hz
    obtain ⟨hp,hq,hr,ht⟩ := h.range _ hm _ hn
    simp only [V,g,f,mem_Icc]
    omega
  have hg : Set.InjOn g U := by
    intro s hs t ht he
    have h₁ := (hu s hs).2.2
    have h₂ := (hu t ht).2.2
    unfold g at he
    omega
  have hU : U ⊆ V := fun s hs => (hu s hs).1
  have hV : U.image g ⊆ V := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    exact (hu s hs).2.1
  have hval (s : ℕ) (hs : s ∈ U) :
      (∑ z ∈ T.filter (fun z => f z = s), (rowProduct a z.1 z.2)^k) ≤ W s + W (g s) := by
    let F := T.filter fun z => f z = s
    have hs₀ : s ≠ 0 := by have := (mem_Icc.mp (hu s hs).1).1; omega
    have hf (z : ℤ × ℤ) (hz : z ∈ F) : 0 < z.2 ∧ z.2.natAbs ∣ s ∧
        z.1*z.2 = (s:ℤ) := by
      obtain ⟨hz',he⟩ := mem_filter.mp hz
      obtain ⟨hm,hn⟩ := mem_product.mp hz'
      have hp := (h.range _ hm _ hn).1
      rw [← he]
      exact ⟨h.pos _ hn,Int.natAbs_dvd_natAbs.mpr (dvd_mul_left _ _),
        (Int.natAbs_of_nonneg hp.le).symm⟩
    have hcard : F.card ≤ s.divisors.card := by
      apply card_le_card_of_injOn (fun z => z.2.natAbs)
      · intro z hz
        exact Nat.mem_divisors.mpr ⟨(hf z hz).2.1,hs₀⟩
      intro z hz w hw' he
      obtain ⟨hz₁,_,hz₂⟩ := hf z hz
      obtain ⟨hw₁,_,hw₂⟩ := hf w hw'
      change z.2.natAbs = w.2.natAbs at he
      have h₂ : z.2 = w.2 := by omega
      rw [← h₂] at hw₂
      exact Prod.ext (mul_right_cancel₀ hz₁.ne' (hz₂.trans hw₂.symm)) h₂
    apply le_trans (b := ∑ _z ∈ F, ((s.divisors.card:ℝ)*(g s).divisors.card)^k)
    · apply sum_le_sum
      intro z hz
      obtain ⟨_,hd,he⟩ := hf z hz
      have hsub : z.2.natAbs.divisors ⊆ s.divisors := by
        intro d hd'
        exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd').trans hd,hs₀⟩
      unfold rowProduct shiftTau g
      rw [he]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (by positivity)) _
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)).trans
      (product_pair_power (p := (s.divisors.card : ℝ)) (B := ((g s).divisors.card : ℝ))
        (by positivity) le_rfl (by positivity) k)
  have hs : ∀ z ∈ T, f z ∈ U := fun _ hz => mem_image_of_mem _ hz
  rw [← sum_product',← sum_fiberwise_of_maps_to (s := T) (t := U) (g := f) hs]
  apply (sum_le_sum hval).trans
  rw [sum_add_distrib,← sum_image hg]
  apply le_trans (b := (∑ s ∈ V, W s)+(∑ s ∈ V,W s))
  · exact add_le_add (sum_le_sum_of_subset_of_nonneg hU fun s _ _ => hw s)
      (sum_le_sum_of_subset_of_nonneg hV fun s _ _ => hw s)
  exact (add_le_add (tau_moment (2*k+1) X) (tau_moment (2*k+1) X)).trans_eq (by ring)

theorem rowProduct_lower {a m n : ℤ} (hn : 0 < n) (ha : m*n ≠ a) :
    1 ≤ rowProduct a m n ∧ (n.natAbs.divisors.card:ℝ) ≤ rowProduct a m n ∧
      shiftTau m a n ≤ rowProduct a m n := by
  have hp (u : ℤ) (hu : u ≠ 0) : (1:ℝ) ≤ u.natAbs.divisors.card := by
    exact_mod_cast (one_le_card.mpr ⟨1,Nat.one_mem_divisors.mpr (Int.natAbs_ne_zero.mpr hu)⟩ :
      1 ≤ u.natAbs.divisors.card)
  have h₁ := hp _ hn.ne'
  have h₂ := hp _ (sub_ne_zero.mpr ha)
  unfold rowProduct shiftTau
  exact ⟨one_le_mul_of_one_le_of_one_le h₁ h₂,
    le_mul_of_one_le_right (by positivity) h₂,le_mul_of_one_le_left (by positivity) h₁⟩

set_option maxHeartbeats 560000 in
theorem badWindow_weighted {D Z N : ℝ} {a m : ℤ} {I J : Finset ℤ}
    (hd : 0 < D) (hz : 0 < Z) (hn : 0 < N) (hj : ∀ d ∈ J, D ≤ (d:ℝ))
    (hi : ∀ n ∈ I, central N n) (ha : ∀ n ∈ I, m*n ≠ a) (hr : ∀ n ∈ I, roughAt Z n)
    (k : ℕ) (W : Incidence → ℂ)
    (hw : ∀ t ∈ badWindow I J Z a m,
      ‖W t‖ ≤ (rowProduct a m t.1)^k * (rowProduct a m t.2.1)^k) :
    ‖∑ t ∈ badWindow I J Z a m, W t‖ ≤
      3*Real.sqrt ((N/(D*Z)+1)*(N/D+1)) * ∑ n ∈ I, (rowProduct a m n)^(4*k+2) := by
  let L := N/(D*Z)+1
  let P := N/D+1
  let R := rowProduct a m
  let G := fun n => ((R n)^k)^2
  let B := ∑ n ∈ I, (R n)^(4*k+2)
  have hp : 0 ≤ P := by unfold P; positivity
  have hl : 1 ≤ L := le_add_of_nonneg_left (by positivity)
  have hl' : 0 ≤ L := zero_le_one.trans hl
  have hr' (n : ℤ) : 0 ≤ R n := by unfold R rowProduct shiftTau; positivity
  have hb : 0 ≤ B := sum_nonneg fun _ _ => pow_nonneg (hr' _) _
  have hR (n : ℤ) (h : n ∈ I) :=
    rowProduct_lower (show 0 < n by exact_mod_cast hn.trans_le (hi n h).1) (ha n h)
  have h₁ : ∑ n ∈ I, shiftTau m a n * rowCharge N D Z a m n ≤ 5*L*B := by
    unfold B
    rw [mul_sum]
    apply sum_le_sum
    intro n h
    obtain ⟨hr₁,hr₂,hr₃⟩ := hR n h
    have h₀ : 1 ≤ L*R n := one_le_mul_of_one_le_of_one_le hl hr₁
    have he : 0 ≤ shiftTau m a n := by unfold shiftTau; positivity
    calc
      _ ≤ R n * (L*R n + (R n+R n)*(2*L)) := by
        unfold rowCharge
        exact mul_le_mul hr₃ (add_le_add h₀ (mul_le_mul_of_nonneg_right
          (add_le_add hr₂ hr₃) (by positivity))) (by positivity) (hr' n)
      _ = 5*L*(R n)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hr₁ (show 2 ≤ 4*k+2 by omega)) (by positivity)
  have h₂ : ∑ n ∈ I, G n^2 * (shiftTau m a n * (N/D+1)) ≤ P*B := by
    unfold B
    rw [mul_sum]
    apply sum_le_sum
    intro n h
    obtain ⟨hr₁,_,hr₃⟩ := hR n h
    calc
      _ ≤ G n^2 * (R n*P) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hr₃ hp) (sq_nonneg _)
      _ = P*(R n)^(4*k+1) := by
        unfold G
        rw [← pow_mul (R n) k 2,← pow_mul,pow_succ (R n) (4*k),show k*2*2 = 4*k by omega]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hr₁ (show 4*k+1 ≤ 4*k+2 by omega)) hp
  have h₃ := badWindow_energy hd hz hn hj hi ha hr W G (by
    intro t h
    unfold G
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hw t h) _)
  have h₄ : 0 ≤ ∑ n ∈ I, G n^2 * (shiftTau m a n * (N/D+1)) := by
    apply sum_nonneg
    intro n _
    unfold shiftTau
    positivity
  apply le_of_sq_le_sq _ (show 0 ≤ 3*Real.sqrt (L*P)*B by positivity)
  apply h₃.trans
  apply (mul_le_mul h₁ h₂ h₄ (by positivity)).trans
  change 5*L*B * (P*B) ≤ (3*Real.sqrt (L*P)*B)^2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [show 0 ≤ L*P*B^2 by positivity]

theorem badWindow_total {D Z N : ℝ} {a : ℤ} {S I J : Finset ℤ} {X : ℕ}
    (h : ShiftBox a S I X) (hd : 0 < D) (hz : 0 < Z) (hn : 0 < N)
    (hj : ∀ d ∈ J, D ≤ (d:ℝ)) (hi : ∀ n ∈ I, central N n) (hr : ∀ n ∈ I, roughAt Z n)
    (k : ℕ) (W : ℤ → Incidence → ℂ)
    (hw : ∀ m ∈ S, ∀ t ∈ badWindow I J Z a m,
      ‖W m t‖ ≤ (rowProduct a m t.1)^k * (rowProduct a m t.2.1)^k) :
    ‖∑ m ∈ S, ∑ t ∈ badWindow I J Z a m, W m t‖ ≤
      6*X*(1+Real.log X)^(2^(2*(4*k+2)+1))*Real.sqrt ((N/(D*Z)+1)*(N/D+1)) := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun m hm => badWindow_weighted hd hz hn hj hi
    (fun n h' => ne_of_gt (sub_pos.mp (h.range m hm n h').2.2.1)) hr k (W m) (hw m hm))).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (rectangular_tau h (4*k+2))
    (show 0 ≤ 3*Real.sqrt ((N/(D*Z)+1)*(N/D+1)) by positivity)).trans_eq (by ring)

noncomputable def rowSupport (Y : Finset ℤ) (a m n d : ℤ) : Finset ℤ :=
  Y.filter fun y => IsCoprime a (d*y) ∧ IsCoprime n (d*y) ∧ d*y ∣ m*n-a

theorem rowSupport_bound {Y : Finset ℤ} {a m n d : ℤ} {α : ℤ → ℂ} {ℓ : ℤ → ℤ → ℂ}
    {k : ℕ} (hy : ∀ y ∈ Y, 0 < y) (hn : 0 < n) (ha : m*n ≠ a)
    (hα : ‖α n‖ ≤ (n.natAbs.divisors.card:ℝ)^k)
    (hℓ : ∀ y ∈ Y, ‖ℓ d y‖ ≤ ((d*y).natAbs.divisors.card:ℝ)^k) :
    ∑ y ∈ rowSupport Y a m n d, ‖α n * ℓ d y‖ ≤ (rowProduct a m n)^(k+1) := by
  let U := rowSupport Y a m n d
  have hz := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr ha)
  have hcard : U.card ≤ (m*n-a).natAbs.divisors.card := by
    apply card_le_card_of_injOn Int.natAbs
    · intro y h
      exact Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr
        ((dvd_mul_left y d).trans (mem_filter.mp h).2.2.2),hz⟩
    intro y h b h' he
    have h₁ := hy _ (mem_filter.mp h).1
    have h₂ := hy _ (mem_filter.mp h').1
    omega
  apply le_trans (b := ∑ _y ∈ U, (rowProduct a m n)^k)
  · apply sum_le_sum
    intro y h
    have hd := Int.natAbs_dvd_natAbs.mpr (mem_filter.mp h).2.2.2
    have hs : (d*y).natAbs.divisors ⊆ (m*n-a).natAbs.divisors := by
      intro e he
      exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors he).trans hd,hz⟩
    rw [norm_mul,rowProduct,mul_pow]
    apply mul_le_mul hα _ (norm_nonneg _) (by positivity)
    apply (hℓ _ (mem_filter.mp h).1).trans
    exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (card_le_card hs)) _
  rw [sum_const,nsmul_eq_mul,pow_succ']
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard).trans (rowProduct_lower hn ha).2.2)
    (by unfold rowProduct shiftTau; positivity)

noncomputable def badRow (Y : Finset ℤ) (a : ℤ) (w : ℤ → Incidence → ℂ)
    (α : ℤ → ℂ) (ℓ : ℤ → ℤ → ℂ) (m : ℤ) (t : Incidence) : ℂ := by
  classical
  exact w m t * ∑ b ∈ rowSupport Y a m t.2.1 t.2.2, ∑ y ∈ rowSupport Y a m t.1 t.2.2,
    if t.1 = t.2.1 ∨ ¬ dispersionGate t.2.2 y b t.1 t.2.1 then
      (α t.1 * ℓ t.2.2 y) * star (α t.2.1 * ℓ t.2.2 b) else 0

theorem badRow_support {Y : Finset ℤ} {a m : ℤ} {t : Incidence} {Z : ℝ}
    (hy : ∀ y ∈ Y, 0 < y) (w : ℤ → Incidence → ℂ)
    (α : ℤ → ℂ) (ℓ : ℤ → ℤ → ℂ) (hr : ∀ b ∈ Y, ℓ t.2.2 b ≠ 0 → roughAt Z b)
    (h : ¬ badFiber Z a m t.2.2 t.1 t.2.1) :
    badRow Y a w α ℓ m t = 0 := by
  classical
  unfold badRow
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro b hb
  obtain ⟨hb',ha,hu,h₂⟩ := mem_filter.mp hb
  apply sum_eq_zero
  intro y hy'
  by_cases h' : ℓ t.2.2 b = 0
  · simp [h']
  apply ite_eq_right
  intro hbad
  exact h ⟨y,b,(hy _ hb').ne',hr b hb' h',ha,(mem_filter.mp hy').2.2.1,
    hu,(mem_filter.mp hy').2.2.2,h₂,hbad⟩

theorem badRow_bound {Y : Finset ℤ} {a m : ℤ} {t : Incidence}
    {w : ℤ → Incidence → ℂ} {α : ℤ → ℂ} {ℓ : ℤ → ℤ → ℂ} {k : ℕ}
    (hy : ∀ y ∈ Y, 0 < y) (hn : 0 < t.1) (hu : 0 < t.2.1)
    (han : m*t.1 ≠ a) (hau : m*t.2.1 ≠ a)
    (hw : ‖w m t‖ ≤ 1) (hα : ‖α t.1‖ ≤ (t.1.natAbs.divisors.card:ℝ)^k)
    (hα' : ‖α t.2.1‖ ≤ (t.2.1.natAbs.divisors.card:ℝ)^k)
    (hℓ : ∀ y ∈ Y, ‖ℓ t.2.2 y‖ ≤ ((t.2.2*y).natAbs.divisors.card:ℝ)^k) :
    ‖badRow Y a w α ℓ m t‖ ≤
      (rowProduct a m t.1)^(k+1) * (rowProduct a m t.2.1)^(k+1) := by
  classical
  rw [badRow,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) hw).trans
  apply le_trans _ (mul_le_mul (rowSupport_bound hy hn han hα hℓ)
    (rowSupport_bound hy hu hau hα' hℓ) (sum_nonneg fun _ _ => norm_nonneg _)
    (by unfold rowProduct shiftTau; positivity))
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro b _
  rw [sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro y _
  split_ifs
  · rw [norm_mul,norm_star]
  rw [norm_zero]
  positivity

-- Both physical congruences, the diagonal and all failed gates are present.
-- No coprimality is imposed between the two columns.
theorem badDispersion_bound {D Z N : ℝ} {a : ℤ} {S I J Y : Finset ℤ} {X : ℕ}
    {w : ℤ → Incidence → ℂ} {α : ℤ → ℂ} {ℓ : ℤ → ℤ → ℂ} {k : ℕ}
    (h : ShiftBox a S I X) (hd : 0 < D) (hz : 0 < Z) (hn : 0 < N)
    (hj : ∀ d ∈ J, D ≤ (d:ℝ)) (hi : ∀ n ∈ I, central N n) (hr : ∀ n ∈ I, roughAt Z n)
    (hy : ∀ y ∈ Y, 0 < y) (hr' : ∀ d ∈ J, ∀ b ∈ Y, ℓ d b ≠ 0 → roughAt Z b)
    (hw : ∀ m ∈ S, ∀ t ∈ I ×ˢ I ×ˢ J, ‖w m t‖ ≤ 1)
    (hα : ∀ n ∈ I, ‖α n‖ ≤ (n.natAbs.divisors.card:ℝ)^k)
    (hℓ : ∀ d ∈ J, ∀ y ∈ Y, ‖ℓ d y‖ ≤ ((d*y).natAbs.divisors.card:ℝ)^k) :
    ‖∑ m ∈ S, ∑ t ∈ I ×ˢ I ×ˢ J, badRow Y a w α ℓ m t‖ ≤
      6*X*(1+Real.log X)^(2^(2*(4*(k+1)+2)+1))*Real.sqrt ((N/(D*Z)+1)*(N/D+1)) := by
  have he (m : ℤ) : ∑ t ∈ badWindow I J Z a m, badRow Y a w α ℓ m t =
      ∑ t ∈ I ×ˢ I ×ˢ J, badRow Y a w α ℓ m t := by
    apply sum_subset (filter_subset _ _)
    intro t ht ht'
    apply badRow_support hy w α ℓ (hr' _ (mem_product.mp (mem_product.mp ht).2).2)
    exact fun h' => ht' (mem_filter.mpr ⟨ht,h'⟩)
  simp_rw [← he]
  apply badWindow_total h hd hz hn hj hi hr (k+1)
  intro m hm t ht
  have ht' : t ∈ I ×ˢ I ×ˢ J := (mem_filter.mp ht).1
  obtain ⟨hn',hu',hd'⟩ := (show t.1 ∈ I ∧ t.2.1 ∈ I ∧ t.2.2 ∈ J from
    ⟨(mem_product.mp ht').1,mem_product.mp (mem_product.mp ht').2⟩)
  exact badRow_bound hy (h.pos _ hn') (h.pos _ hu')
    (ne_of_gt (sub_pos.mp (h.range m hm _ hn').2.2.1))
    (ne_of_gt (sub_pos.mp (h.range m hm _ hu').2.2.1))
    (hw m hm t ht') (hα _ hn') (hα _ hu') (hℓ _ hd')

end SmallRow

end FactorRow
end MaynardReduction

namespace MaynardReduction
namespace FactorRow
namespace SmallRow
namespace Rotation
open Finset Real
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann

-- Average rotations inside the units, then pass to all classes by positivity.
-- This avoids the induced-character correction in multiplicative BDH.
noncomputable def mean {G : Type*} [Fintype G] (F : G → ℂ) :=
  (∑ r, F r)/(Fintype.card G : ℂ)

theorem sum_norm_sq {G : Type*} [Fintype G] (F : G → ℂ) :
    ‖∑ r, F r‖^2 ≤ (Fintype.card G:ℝ)*∑ r, ‖F r‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ] using
    sum_mul_sq_le_sq_mul_sq univ (fun _ : G => (1:ℝ)) (fun r => ‖F r‖)

theorem mean_rotation {G : Type*} [Fintype G] [Group G] (F : G → ℂ)
    {A : ℝ} (h : ∀ u : G, ∑ r, ‖F r - F (u*r)‖^2 ≤ A) :
    ∑ r, ‖F r - mean F‖^2 ≤ A := by
  let k := Fintype.card G
  have hk : (0:ℝ) < k := by exact_mod_cast Fintype.card_pos
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 from Fintype.card_pos.ne')
  have he (r : G) : (k:ℂ)*(F r-mean F) = ∑ u, (F r-F (u*r)) := by
    have hru : ∑ u, F (u*r) = ∑ u, F u :=
      Fintype.sum_equiv (Equiv.mulRight r) _ _ (fun _ => rfl)
    rw [sum_sub_distrib,hru,sum_const,card_univ,nsmul_eq_mul,mul_sub,mean,mul_div_cancel₀ _ hk']
  have hr (r : G) : (k:ℝ)*‖F r-mean F‖^2 ≤ ∑ u, ‖F r-F (u*r)‖^2 := by
    have hcs := sum_norm_sq (fun u => F r-F (u*r))
    rw [← he,norm_mul,Complex.norm_natCast,mul_pow,sq,mul_assoc] at hcs
    exact le_of_mul_le_mul_left hcs hk
  apply le_of_mul_le_mul_left _ hk
  rw [mul_sum]
  apply (sum_le_sum fun r _ => hr r).trans
  rw [sum_comm]
  apply (sum_le_sum fun u _ => h u).trans
  rw [sum_const,card_univ,nsmul_eq_mul]

noncomputable def table (N : ℕ) (c : ℕ → ℂ) {q : ℕ} (r : ZMod q) :=
  ∑ n ∈ range N, if (n:ZMod q) = r then c n else 0

noncomputable def variance (N : ℕ) (c : ℕ → ℂ) (q : ℕ) : ℝ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    let F := fun r : (ZMod q)ˣ => table N c r.val
    ∑ r, ‖F r-mean F‖^2

noncomputable def amp (N : ℕ) (c : ℕ → ℂ) (q a : ℕ) :=
  ∑ n ∈ range N, c n * sieveHalfPhase (2*(0+(n:ℝ))*((a:ℝ)/q))

theorem amp_table {q : ℕ} [NeZero q] (N : ℕ) (c : ℕ → ℂ) (a : ℕ) :
    amp N c q a = ∑ r : ZMod q, table N c r * ZMod.stdAddChar ((a:ZMod q)*r) := by
  simp only [amp,table,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := (univ:Finset (ZMod q)))]
  apply sum_congr rfl
  intro n _
  rw [sum_ite_eq,ite_eq_left (mem_univ _)]
  congr 1
  rw [← Nat.cast_mul,← Int.cast_natCast (a*n),ZMod.stdAddChar_coe]
  unfold sieveHalfPhase
  push_cast
  ring_nf

set_option maxHeartbeats 550000 in
theorem amp_rotate {q t : ℕ} [NeZero q] (N : ℕ) (c : ℕ → ℂ) (a : ℕ)
    (u : (ZMod q)ˣ) (ht : (t:ZMod q) = u⁻¹.val) :
    amp N c q a - amp N c q (t*a) =
      ∑ r : ZMod q, (table N c r - table N c (u.val*r))*ZMod.stdAddChar ((a:ZMod q)*r) := by
  rw [amp_table,amp_table]
  simp only [sub_mul,sum_sub_distrib]
  refine congrArg (fun z : ℂ =>
    (∑ r : ZMod q, table N c r * ZMod.stdAddChar ((a:ZMod q)*r))-z) ?_
  symm
  refine Fintype.sum_equiv u.mulLeft _ _ fun r => ?_
  rw [u.mulLeft_apply,Nat.cast_mul,ht]
  have he : u⁻¹.val*(a:ZMod q)*(u.val*r) = (a:ZMod q)*r := by
    rw [show u⁻¹.val*(a:ZMod q)*(u.val*r) = (u⁻¹.val*u.val)*((a:ZMod q)*r) by ring,
      u.inv_mul,one_mul]
  rw [he]

theorem sum_cast_eq {q : ℕ} [NeZero q] (F : ZMod q → ℝ) :
    ∑ k : ZMod q, F k = ∑ a ∈ range q, F a := by
  symm
  refine sum_bij (fun a _ => (a:ZMod q)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb he
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp ha),ZMod.val_natCast_of_lt (mem_range.mp hb)]
      using congrArg ZMod.val he
  exact fun r _ => ⟨r.val,mem_range.mpr (ZMod.val_lt r),ZMod.natCast_zmod_val r⟩

theorem rotated_mass {q t : ℕ} [NeZero q] (N : ℕ) (c : ℕ → ℂ)
    (u : (ZMod q)ˣ) (ht : (t:ZMod q) = u⁻¹.val) :
    (q:ℝ)*(∑ r : ZMod q, ‖table N c r-table N c (u.val*r)‖^2) =
      ∑ a ∈ range q, ‖amp N c q a-amp N c q (t*a)‖^2 := by
  let F := fun r : ZMod q => table N c r-table N c (u.val*r)
  rw [← transform_mass univ id F (Set.injOn_id _),sum_cast_eq]
  apply sum_congr rfl
  intro a _
  exact congrArg (fun z : ℂ => ‖z‖^2) (amp_rotate N c a u ht).symm

theorem variance_rotation {q : ℕ} [NeZero q] (N : ℕ) (c : ℕ → ℂ)
    {A : ℝ} (h : ∀ t : ℕ, t.Coprime q → ∑ a ∈ range q, ‖amp N c q a-amp N c q (t*a)‖^2 ≤ A) :
    variance N c q ≤ A/q := by
  rw [variance,dite_eq_right (NeZero.ne q)]
  apply mean_rotation
  intro u
  let t := u⁻¹.val.val
  let F := fun r : ZMod q => ‖table N c r-table N c (u.val*r)‖^2
  apply le_trans (b := ∑ r : ZMod q, F r)
  · have hs : (∑ r : (ZMod q)ˣ, F r.val) =
        ∑ r ∈ (univ:Finset (ZMod q)ˣ).image Units.val, F r :=
      (sum_image Units.val_injective.injOn).symm
    exact hs.trans_le (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sq_nonneg _))
  rw [le_div_iff₀ (show (0:ℝ) < q by exact_mod_cast NeZero.pos q),mul_comm]
  exact (rotated_mass N c u (ZMod.natCast_zmod_val u⁻¹.val)).trans_le
    (h t (ZMod.val_coe_unit_coprime u⁻¹))

def spread (N L : ℕ) (c : ℕ → ℂ) (E : ℝ) :=
  ∀ q ∈ Icc 1 L, ∀ r s : (ZMod q)ˣ,
    ‖table N c r.val-table N c s.val‖ ≤ E

def rough (N L : ℕ) (c : ℕ → ℂ) :=
  ∀ q ∈ Icc 1 L, ∀ n ∈ range N, c n ≠ 0 → Nat.Coprime n q

theorem table_nonunit {N L d : ℕ} {c : ℕ → ℂ}
    (hr : rough N L c) (hd : d ∈ Icc 1 L) {r : ZMod d} (h : ¬ IsUnit r) :
    table N c r = 0 := by
  apply sum_eq_zero
  intro n hn
  split_ifs with he
  · by_contra h'
    apply h
    rw [← he]
    exact (ZMod.isUnit_iff_coprime n d).mpr (hr d hd n hn h')
  rfl

theorem amp_low {N L d t : ℕ} {c : ℕ → ℂ} {E : ℝ} (hE : 0 ≤ E)
    (hr : rough N L c) (hs : spread N L c E) (hd : d ∈ Icc 1 L) (ht : t.Coprime d) (a : ℕ) :
    ‖amp N c d a-amp N c d (t*a)‖ ≤ d*E := by
  let _ : NeZero d := ⟨ne_of_gt (show 0 < d from (mem_Icc.mp hd).1)⟩
  let u := (ZMod.unitOfCoprime t ht)⁻¹
  have hu : (t:ZMod d) = u⁻¹.val := by simp [u]
  rw [amp_rotate N c a u hu]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _r : ZMod d, E)
  · apply sum_le_sum
    intro r _
    rw [norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]
    by_cases h : IsUnit r
    · obtain ⟨v,rfl⟩ := h
      exact hs d hd v (u*v)
    have h' : ¬ IsUnit (u.val*r) := by
      intro hy
      apply h
      have hh := u⁻¹.isUnit.mul hy
      rw [u.inv_mul_cancel_left] at hh
      exact hh
    rw [table_nonunit hr hd h,table_nonunit hr hd h',sub_zero,norm_zero]
    exact hE
  rw [sum_const,card_univ,nsmul_eq_mul,ZMod.card]

def primitive (d : ℕ) := (range d).filter fun a => Nat.Coprime a d

noncomputable def mass (N : ℕ) (c : ℕ → ℂ) (d : ℕ) :=
  ∑ a ∈ primitive d, ‖amp N c d a‖^2

theorem mass_nonneg (N : ℕ) (c : ℕ → ℂ) (d : ℕ) : 0 ≤ mass N c d :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem amp_perm {d t : ℕ} [NeZero d] (ht : t.Coprime d) (N : ℕ) (c : ℕ → ℂ) :
    ∑ a ∈ primitive d, ‖amp N c d (t*a)‖^2 ≤ mass N c d := by
  let f := fun a : ℕ => ((t:ZMod d)*a).val
  have hf : (primitive d).image f ⊆ primitive d := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),?_⟩
    unfold f
    rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val,← Nat.cast_mul,ZMod.isUnit_iff_coprime]
    exact ht.mul_left (mem_filter.mp ha).2
  have hinj : Set.InjOn f (primitive d) := by
    intro a ha b hb he
    have hh := ZMod.val_injective d he
    have h₀ : (a:ZMod d) = (b:ZMod d) := (ZMod.unitOfCoprime t ht).mulLeft.injective hh
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp ha).1),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hb).1)] using congrArg ZMod.val h₀
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun a => ‖amp N c d a‖^2) hf
    (fun _ _ _ => sq_nonneg _))
  rw [sum_image hinj]
  apply sum_le_sum
  intro a _
  rw [amp_table,amp_table,Nat.cast_mul]
  unfold f
  rw [ZMod.natCast_zmod_val]

theorem amp_high {d t : ℕ} [NeZero d] (ht : t.Coprime d) (N : ℕ) (c : ℕ → ℂ) :
    ∑ a ∈ primitive d, ‖amp N c d a-amp N c d (t*a)‖^2 ≤ 4*mass N c d := by
  apply le_trans (b := ∑ a ∈ primitive d, 2*(‖amp N c d a‖^2+‖amp N c d (t*a)‖^2))
  · apply sum_le_sum
    intro a _
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    linarith only [sq_nonneg (‖amp N c d a‖-‖amp N c d (t*a)‖)]
  rw [← mul_sum,sum_add_distrib]
  have h := amp_perm ht N c
  unfold mass at *
  linarith only [h]

def grid (D : Finset ℕ) (Q : ℕ) :=
  (D ×ˢ range Q).filter fun z => z.2 ∈ primitive z.1

theorem grid_sum {D : Finset ℕ} {Q : ℕ} (hd : ∀ d ∈ D, d ≤ Q) (F : ℕ × ℕ → ℝ) :
    (∑ z ∈ grid D Q, F z) = ∑ d ∈ D, ∑ a ∈ primitive d, F (d,a) := by
  rw [grid,sum_filter,sum_product]
  apply sum_congr rfl
  intro d h
  have he : (range Q).filter (fun a => a ∈ primitive d) = primitive d := by
    ext a
    rw [mem_filter]
    exact ⟨And.right,fun ha => ⟨mem_range.mpr
      ((mem_range.mp (mem_filter.mp ha).1).trans_le (hd d h)),ha⟩⟩
  rw [← sum_filter,he]

def reduce (q a : ℕ) := (q / Nat.gcd a q, a / Nat.gcd a q)

theorem reduce_mem {q a : ℕ} (ha : a < q) :
    reduce q a ∈ grid q.divisors q ∧ (a:ℝ)/q = ((reduce q a).2:ℝ)/(reduce q a).1 := by
  let g := Nat.gcd a q
  let d := q/g
  let b := a/g
  have hq : 0 < q := by omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  have hd : d*g = q := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hb : b*g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hl : b < d := lt_of_mul_lt_mul_right (by rw [hd,hb]; exact ha) (Nat.zero_le g)
  have hd' : d ∣ q := ⟨g,hd.symm⟩
  have hd₀ : 0 < d := lt_of_le_of_lt (Nat.zero_le b) hl
  constructor
  · exact mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd',hq.ne'⟩,
      mem_range.mpr (hl.trans_le (Nat.le_of_dvd hq hd'))⟩,
      mem_filter.mpr ⟨mem_range.mpr hl,Nat.coprime_div_gcd_div_gcd hg⟩⟩
  change (a:ℝ)/q = (b:ℝ)/d
  have he : a*d = b*q := by rw [← hb,← hd]; ring
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  exact_mod_cast he

theorem amp_reduce {q a : ℕ} (ha : a < q) (N : ℕ) (c : ℕ → ℂ) (t : ℕ) :
    amp N c q a-amp N c q (t*a) =
      amp N c (reduce q a).1 (reduce q a).2-amp N c (reduce q a).1 (t*(reduce q a).2) := by
  have he := (reduce_mem ha).2
  unfold amp
  simp only [Nat.cast_mul,mul_div_assoc,he]

theorem amp_partition {q : ℕ} (hq : 0 < q) (N : ℕ) (c : ℕ → ℂ) (t : ℕ) :
    (∑ a ∈ range q, ‖amp N c q a-amp N c q (t*a)‖^2) ≤
      ∑ d ∈ q.divisors, ∑ a ∈ primitive d, ‖amp N c d a-amp N c d (t*a)‖^2 := by
  let F := fun z : ℕ × ℕ => ‖amp N c z.1 z.2-amp N c z.1 (t*z.2)‖^2
  have hs : (range q).image (reduce q) ⊆ grid q.divisors q := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact (reduce_mem (mem_range.mp ha)).1
  have hi : Set.InjOn (reduce q) (range q) := by
    intro a ha b hb he
    have ha' := (reduce_mem (mem_range.mp ha)).2
    rw [he,← (reduce_mem (mem_range.mp hb)).2] at ha'
    have h' := (div_left_inj₀ (show (q:ℝ) ≠ 0 by positivity)).mp ha'
    exact_mod_cast h'
  apply le_trans (b := ∑ z ∈ grid q.divisors q, F z)
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (f := F) (fun _ _ _ => sq_nonneg _))
    rw [sum_image hi]
    apply sum_le_sum
    intro a ha
    rw [amp_reduce (mem_range.mp ha)]
  rw [grid_sum (fun _ h => Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors h))]

theorem variance_bound {q N L : ℕ} {c : ℕ → ℂ} {E : ℝ} (hE : 0 ≤ E)
    (hr : rough N L c) (hs : spread N L c E) (hq : 0 < q) :
    variance N c q ≤
      ((q.divisors.card:ℝ)*((L:ℝ)^3*E^2)+
        4*∑ d ∈ q.divisors, if L < d then mass N c d else 0)/q := by
  let _ : NeZero q := ⟨hq.ne'⟩
  apply variance_rotation
  intro t ht
  apply (amp_partition hq N c t).trans
  rw [← nsmul_eq_mul,← sum_const,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  have hd' := Nat.pos_of_mem_divisors hd
  have htd := Nat.Coprime.of_dvd_right (Nat.dvd_of_mem_divisors hd) ht
  split_ifs with h
  · let _ : NeZero d := ⟨hd'.ne'⟩
    exact (amp_high htd N c).trans (le_add_of_nonneg_left (by positivity))
  have hl : d ≤ L := le_of_not_gt h
  have hc : (primitive d).card ≤ L :=
    (card_filter_le _ _).trans ((card_range d).le.trans hl)
  rw [mul_zero,add_zero]
  apply le_trans (b := ∑ _a ∈ primitive d, ((L:ℝ)*E)^2)
  · apply sum_le_sum
    intro a _
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((amp_low hE hr hs (mem_Icc.mpr ⟨hd',hl⟩) htd a).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hE)) _
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (sq_nonneg _)).trans_eq (by ring)

theorem farey_unique {d e a b : ℕ} (h₁ : a ∈ primitive d) (h₂ : b ∈ primitive e)
    {j : ℤ} (he : (a:ℝ)/d = (b:ℝ)/e+j) : d = e ∧ a = b := by
  obtain ⟨ha,hac⟩ := mem_filter.mp h₁
  obtain ⟨hb,hbc⟩ := mem_filter.mp h₂
  have ha' : (a:ℝ) < d := by exact_mod_cast mem_range.mp ha
  have hb' : (b:ℝ) < e := by exact_mod_cast mem_range.mp hb
  have hd : (0:ℝ) < d := lt_of_le_of_lt (by positivity) ha'
  have he' : (0:ℝ) < e := lt_of_le_of_lt (by positivity) hb'
  have hj : j = 0 := by
    have h₀ : (a:ℝ)/d < 1 := (div_lt_one hd).mpr ha'
    have h₃ : (b:ℝ)/e < 1 := (div_lt_one he').mpr hb'
    have h₄ : (0:ℝ) ≤ (a:ℝ)/d := by positivity
    have h₅ : (0:ℝ) ≤ (b:ℝ)/e := by positivity
    have h₆ : (-1:ℤ) < j := by exact_mod_cast (show (-1:ℝ) < j by linarith)
    have h₇ : j < (1:ℤ) := by exact_mod_cast (show (j:ℝ) < 1 by linarith)
    omega
  rw [hj,Int.cast_zero,add_zero] at he
  have h : a*e = b*d := by exact_mod_cast (div_eq_div_iff hd.ne' he'.ne').mp he
  have hde : d ∣ e := hac.symm.dvd_of_dvd_mul_left (by rw [h]; exact dvd_mul_left _ _)
  have hed : e ∣ d := hbc.symm.dvd_of_dvd_mul_left (by rw [← h]; exact dvd_mul_left _ _)
  have hd' := Nat.dvd_antisymm hde hed
  rw [← hd'] at he
  exact ⟨hd',by exact_mod_cast (div_left_inj₀ hd.ne').mp he⟩

theorem farey_separation {Q : ℕ} {p z : ℕ × ℕ}
    (hp : p ∈ grid (Icc 1 Q) Q) (hz : z ∈ grid (Icc 1 Q) Q) (hne : p ≠ z) (j : ℤ) :
    1/(Q:ℝ)^2 ≤ |(p.2:ℝ)/p.1-(z.2:ℝ)/z.1-j| := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).1
  obtain ⟨h₃,h₄⟩ := mem_Icc.mp (mem_product.mp (mem_filter.mp hz).1).1
  have hp' : (0:ℤ) < p.1 := by omega
  have hz' : (0:ℤ) < z.1 := by omega
  have he : (p.2:ℝ)/p.1 ≠ (z.2:ℝ)/z.1+j := by
    intro h
    obtain ⟨ha,hb⟩ := farey_unique (mem_filter.mp hp).2 (mem_filter.mp hz).2 h
    exact hne (Prod.ext ha hb)
  have hgap := fraction_gap (u := p.2) (v := z.2) (by norm_num : (0:ℤ) < 1) hp' hz' j
    (by simpa only [Int.cast_natCast,Int.cast_one,one_mul] using he)
  simp only [Int.cast_natCast,Int.cast_one,one_mul] at hgap
  apply le_trans _ hgap
  apply one_div_le_one_div_of_le
  · have hp₀ : 0 < p.1 := h₁
    have hz₀ : 0 < z.1 := h₃
    positivity
  rw [sq]
  exact_mod_cast Nat.mul_le_mul h₂ h₄

theorem mass_large_sieve {Q : ℕ} (hq : 0 < Q) (N : ℕ) (c : ℕ → ℂ) :
    ∑ d ∈ Icc 1 Q, mass N c d ≤
      ((N:ℝ)+(Q:ℝ)^2)*∑ n ∈ range N, ‖c n‖^2 := by
  let P := grid (Icc 1 Q) Q
  let x := fun p : ↥P => (p.val.2:ℝ)/p.val.1
  have hsep : CircleSeparated x (1/(Q:ℝ)^2) := by
    intro p z hne j
    exact farey_separation p.property z.property (fun he => hne (Subtype.ext he)) j
  have h := separated_additive_sieve x _ (by positivity : 0 < 1/(Q:ℝ)^2) hsep N 0
    (fun i => c i.val)
  have he : (1:ℝ)/(1/(Q:ℝ)^2) = (Q:ℝ)^2 := by simp
  have ht (p : ↥P) : (∑ i : Fin N, c i.val*sieveHalfPhase (2*(0+(i.val:ℝ))*x p)) =
      amp N c p.val.1 p.val.2 :=
    sum_fin_eq_sum_range N (fun n => c n*sieveHalfPhase (2*(0+(n:ℝ))*x p))
  rw [he,sum_fin_eq_sum_range N (fun i => ‖c i‖^2)] at h
  simp_rw [ht] at h
  apply le_trans _ h
  have hs : (∑ z ∈ P, ‖amp N c z.1 z.2‖^2) = ∑ d ∈ Icc 1 Q, mass N c d :=
    grid_sum (fun _ hd => (mem_Icc.mp hd).2) (fun z => ‖amp N c z.1 z.2‖^2)
  rw [← hs,← sum_attach,attach_eq_univ]

theorem divisor_decay (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {d L : ℕ}, 0 < L → L < d →
    (d.divisors.card:ℝ)^k/d ≤ C/Real.sqrt L := by
  let ε : ℝ := 1/(2*((k:ℝ)+1))
  obtain ⟨C,hC,h⟩ := divisor_bound ε (by unfold ε; positivity)
  refine ⟨C^k,by positivity,?_⟩
  intro d L hl hd
  have hd₀ := hl.trans hd
  have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd₀)
  have hε : ε*k ≤ (1:ℝ)/2 := by
    unfold ε
    field_simp
    linarith
  have h₁ : (d.divisors.card:ℝ)^k ≤ C^k*Real.sqrt d := by
    apply (pow_le_pow_left₀ (by positivity) (h d hd₀) k).trans
    rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg d),Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd₁ hε) (by positivity)
  have h₂ := Real.sqrt_le_sqrt (show (L:ℝ) ≤ d by exact_mod_cast hd.le)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans
  rw [mul_assoc,← sq,Real.sq_sqrt (by positivity)]

-- For moduli beyond the square root the Farey denominator cannot
-- simply be discarded. Abel weights every large denominator by its
-- reciprocal. This permits Q as large as N divided by a small power.
noncomputable def screen (k Q : ℕ) :=
  ((Finset.sup (Icc 1 Q) (fun d => d.divisors.card):ℕ):ℝ)^k

noncomputable def capacity (k L Q : ℕ) :=
  min ((Q:ℝ)^2) (Q*Real.sqrt L*screen k Q)

theorem screen_nonneg (k Q : ℕ) : 0 ≤ screen k Q := by unfold screen; positivity

theorem capacity_nonneg (k L Q : ℕ) : 0 ≤ capacity k L Q :=
  le_min (by positivity) (mul_nonneg (by positivity) (screen_nonneg k Q))

theorem screen_bound {k d Q : ℕ} (hd : d ∈ Icc 1 Q) :
    (d.divisors.card:ℝ)^k ≤ screen k Q := by
  unfold screen
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr
    (Finset.le_sup (f := fun n : ℕ => n.divisors.card) hd)) _

theorem charged_abel {A : ℝ} (ha : 0 ≤ A) {f : ℕ → ℝ}
    (hf : ∀ n : ℕ, ∑ d ∈ Icc 1 n, f d ≤ A*(n:ℝ)^2) (Q : ℕ) :
    ∑ d ∈ Icc 1 Q, f d/d ≤ 2*A*Q := by
  let F := fun n : ℕ => ∑ d ∈ Icc 1 n, f d
  have hs (n : ℕ) : F n / n ≤ A + F n / (n+1:ℝ) := by
    by_cases h : n = 0
    · simp [h,F,ha]
    have hn : 0 < n := Nat.pos_of_ne_zero h
    rw [← sub_le_iff_le_add]
    rw [show F n/n-F n/(n+1:ℝ) = F n/((n:ℝ)*(n+1:ℝ)) by field_simp; ring]
    rw [div_le_iff₀ (by positivity)]
    exact (hf n).trans (mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) ha)
  have hw (n : ℕ) : ∑ d ∈ Icc 1 n, f d/d ≤ A*n + F n/n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ n+1), show F (n+1) = F n+f (n+1) from
        sum_Icc_succ_top (by omega) f,Nat.cast_add,Nat.cast_one,add_div]
      linarith only [ih,hs n]
  by_cases h : Q = 0
  · simp [h]
  have hq : 0 < Q := Nat.pos_of_ne_zero h
  have h₁ : F Q/Q ≤ A*Q := (div_le_iff₀ (by positivity)).mpr ((hf Q).trans_eq (by ring))
  linarith only [hw Q,h₁]

theorem farey_sum (N Q : ℕ) (c : ℕ → ℂ) :
    ∑ d ∈ Icc 1 Q, mass N c d ≤
      ((N:ℝ)+(Q:ℝ)^2)*∑ n ∈ range N, ‖c n‖^2 := by
  rcases Q.eq_zero_or_pos with h|h
  · subst Q
    simp only [show Icc 1 (0:ℕ) = ∅ by decide,sum_empty]
    positivity
  exact mass_large_sieve h N c

theorem farey_abel (N Q : ℕ) (c : ℕ → ℂ) :
    ∑ d ∈ Icc 1 Q, (if N < d^2 then mass N c d else 0)/d ≤
      4*Q*∑ n ∈ range N, ‖c n‖^2 := by
  let E := ∑ n ∈ range N, ‖c n‖^2
  have he : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  have hs (n : ℕ) :
      ∑ d ∈ Icc 1 n, (if N < d^2 then mass N c d else 0) ≤ 2*E*(n:ℝ)^2 := by
    by_cases hn : N < n^2
    · apply le_trans (b := ∑ d ∈ Icc 1 n, mass N c d)
      · apply sum_le_sum
        intro d _
        split_ifs
        · exact le_rfl
        exact mass_nonneg _ _ _
      have hn' : (N:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hn.le
      apply (farey_sum N n c).trans
      exact (mul_le_mul_of_nonneg_right (add_le_add hn' le_rfl) he).trans_eq (by ring)
    rw [sum_eq_zero]
    · positivity
    intro d hd
    exact ite_eq_right (not_lt.mpr ((Nat.pow_le_pow_left (mem_Icc.mp hd).2 2).trans (not_lt.mp hn)))
  exact (charged_abel (by positivity) hs Q).trans_eq (by unfold E; ring)

noncomputable def payment (k L N : ℕ) (c : ℕ → ℂ) (d : ℕ) :=
  (d.divisors.card:ℝ)^k/d * (if L < d then mass N c d else 0)

theorem payment_nonneg (k L N : ℕ) (c : ℕ → ℂ) (d : ℕ) : 0 ≤ payment k L N c d := by
  unfold payment
  split_ifs
  · exact mul_nonneg (by positivity) (mass_nonneg _ _ _)
  simp

set_option maxHeartbeats 600000 in
theorem weighted_farey {k Q L : ℕ} {C : ℝ}
    (hC : 0 < C) (hl : 0 < L)
    (hc : ∀ {d : ℕ}, L < d → (d.divisors.card:ℝ)^k/d ≤ C/Real.sqrt L)
    (N : ℕ) (c : ℕ → ℂ) :
    ∑ d ∈ Icc 1 Q, payment k L N c d ≤
      (2*C+4)/Real.sqrt L * (((N:ℝ)+capacity k L Q)*(∑ n ∈ range N, ‖c n‖^2)) := by
  let E := ∑ n ∈ range N, ‖c n‖^2
  have he : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  have hs (A : ℕ) :
      ∑ d ∈ Icc 1 A, payment k L N c d ≤ C/Real.sqrt L * (((N:ℝ)+(A:ℝ)^2)*E) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (farey_sum N A c) (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro d _
    unfold payment
    split_ifs with h
    · exact mul_le_mul_of_nonneg_right (hc h) (mass_nonneg _ _ _)
    rw [mul_zero]
    exact mul_nonneg (by positivity) (mass_nonneg _ _ _)
  unfold capacity
  rcases le_total ((Q:ℝ)^2) (Q*Real.sqrt L*screen k Q) with h|h
  · rw [min_eq_left h]
    exact (hs Q).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) (by positivity)) (by positivity))
  rw [min_eq_right h]
  let V := {d ∈ Icc 1 Q | d^2 ≤ N}
  have hv : V ⊆ Icc 1 (Nat.sqrt N) := by
    intro d hd
    obtain ⟨hd₁,hd₂⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp hd₁).1,Nat.le_sqrt'.mpr hd₂⟩
  have hsqr : ((Nat.sqrt N):ℝ)^2 ≤ N := by exact_mod_cast (Nat.le_sqrt'.mp (le_refl N.sqrt))
  have ha : ∑ d ∈ V, payment k L N c d ≤ C/Real.sqrt L * (((N:ℝ)+N)*E) := by
    apply (sum_le_sum_of_subset_of_nonneg hv (fun _ _ _ => payment_nonneg _ _ _ _ _)).trans
    exact (hs N.sqrt).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hsqr) he) (by positivity))
  have hsc := screen_nonneg k Q
  have hb : ∑ d ∈ Icc 1 Q, payment k L N c d ≤
      (∑ d ∈ V, payment k L N c d) +
      screen k Q*(∑ d ∈ Icc 1 Q, (if N < d^2 then mass N c d else 0)/d) := by
    unfold V
    rw [sum_filter,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    by_cases hd' : d^2 ≤ N
    · rw [ite_eq_left hd',ite_eq_right (not_lt.mpr hd'),zero_div,mul_zero,add_zero]
    rw [ite_eq_right hd',ite_eq_left (not_le.mp hd'),zero_add]
    unfold payment
    split_ifs
    · have hh := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (screen_bound (k := k) hd) (Nat.cast_nonneg d))
        (mass_nonneg N c d)
      exact hh.trans_eq (by ring)
    rw [mul_zero]
    exact mul_nonneg hsc (div_nonneg (mass_nonneg _ _ _) (by positivity))
  apply hb.trans
  apply (add_le_add ha (mul_le_mul_of_nonneg_left (farey_abel N Q c) hsc)).trans
  change C/Real.sqrt L * (((N:ℝ)+N)*E) + screen k Q*(4*Q*E) ≤
    (2*C+4)/Real.sqrt L * (((N:ℝ)+Q*Real.sqrt L*screen k Q)*E)
  have hl' : 0 < Real.sqrt L := by positivity
  apply le_trans (b := C/Real.sqrt L * (((N:ℝ)+N)*E) + screen k Q*(4*Q*E) +
    (4*N*E/Real.sqrt L + 2*C*Q*screen k Q*E))
  · exact le_add_of_nonneg_right (by positivity)
  exact le_of_eq (by field_simp; ring)

set_option maxHeartbeats 520000 in
theorem harmonic_high {k Q L : ℕ} (N : ℕ) (c : ℕ → ℂ) :
    (∑ q ∈ Icc 1 Q, (q.divisors.card:ℝ)^k/q *
      ∑ d ∈ q.divisors, if L < d then mass N c d else 0) ≤
      (∑ d ∈ Icc 1 Q, payment k L N c d)*(1+Real.log Q)^(2^k) := by
  let S := Icc 1 Q
  let W := fun d : ℕ => (d.divisors.card:ℝ)^k/d
  have hw (d : ℕ) : 0 ≤ W d := by unfold W; positivity
  have hd : Set.PairwiseDisjoint (S:Set ℕ) Nat.divisorsAntidiagonal := by
    intro n _ m _ hnm
    apply disjoint_left.mpr
    intro z hz hz'
    exact hnm ((Nat.mem_divisorsAntidiagonal.mp hz).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hz').1)
  have hs : S.biUnion Nat.divisorsAntidiagonal ⊆ S ×ˢ S := by
    intro z hz
    obtain ⟨n,hn,hz'⟩ := mem_biUnion.mp hz
    have ht (d : ℕ) (h : d ∈ n.divisors) : d ∈ S :=
      mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,
        (Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.dvd_of_mem_divisors h)).trans (mem_Icc.mp hn).2⟩
    exact mem_product.mpr ⟨ht _ (Nat.fst_mem_divisors_of_mem_antidiagonal hz'),
      ht _ (Nat.snd_mem_divisors_of_mem_antidiagonal hz')⟩
  let F := fun z : ℕ × ℕ => payment k L N c z.1 * W z.2
  have hf (z : ℕ × ℕ) : 0 ≤ F z :=
    mul_nonneg (payment_nonneg _ _ _ _ _) (hw _)
  apply le_trans (b := ∑ z ∈ S.biUnion Nat.divisorsAntidiagonal, F z)
  · rw [sum_biUnion hd]
    apply sum_le_sum
    intro q _
    rw [← Nat.sum_divisorsAntidiagonal (n := q)
      (fun d _ => if L < d then mass N c d else 0),mul_sum]
    apply sum_le_sum
    intro z hz
    split_ifs with h
    · have he : W q ≤ W z.1*W z.2 := by
        rw [← (Nat.mem_divisorsAntidiagonal.mp hz).1]
        unfold W
        rw [div_mul_div_comm,Nat.cast_mul,← mul_pow]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by exact_mod_cast card_submul z.1 z.2) k)
          (by positivity)
      apply (mul_le_mul_of_nonneg_right he (mass_nonneg N c z.1)).trans
      unfold F W payment
      rw [ite_eq_left h]
      exact le_of_eq (by ring)
    rw [mul_zero]
    exact hf z
  apply (sum_le_sum_of_subset_of_nonneg hs (f := F) (fun z _ _ => hf z)).trans
  unfold F
  rw [sum_product,← sum_mul_sum]
  exact mul_le_mul_of_nonneg_left (harmonic_tau k Q)
    (sum_nonneg fun _ _ => payment_nonneg _ _ _ _ _)

-- For Q approaching N the second term exploits the Abel bound.
-- Only pairwise Siegel-Walfisz spread for moduli up to L is needed.
theorem weighted_bdh (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N Q L : ℕ} {c : ℕ → ℂ} {E : ℝ},
      0 < Q → 0 < L → 0 ≤ E → rough N L c → spread N L c E →
      (∑ q ∈ Icc 1 Q, (q.divisors.card:ℝ)^k*variance N c q) ≤
        (1+Real.log Q)^(2^(k+1))*((L:ℝ)^3*E^2) +
          C/Real.sqrt L * (((N:ℝ)+capacity k L Q)*(∑ n ∈ range N, ‖c n‖^2))*(1+Real.log Q)^(2^k) := by
  obtain ⟨C,hC,h⟩ := divisor_decay k
  refine ⟨4*(2*C+4),by positivity,?_⟩
  intro N Q L c E hq hl hE hr hs
  let A := (L:ℝ)^3*E^2
  let B := fun q : ℕ => ∑ d ∈ q.divisors, if L < d then mass N c d else 0
  let W := fun q : ℕ => (q.divisors.card:ℝ)^k/q*B q
  apply le_trans (b := ∑ q ∈ Icc 1 Q, ((q.divisors.card:ℝ)^(k+1)/q*A + 4*W q))
  · apply sum_le_sum
    intro q hf
    apply (mul_le_mul_of_nonneg_left (variance_bound hE hr hs
      (show 0 < q from (mem_Icc.mp hf).1)) (by positivity : 0 ≤ (q.divisors.card:ℝ)^k)).trans
    change (q.divisors.card:ℝ)^k * (((q.divisors.card:ℝ)*A+4*B q)/q) ≤ _
    unfold W
    rw [pow_succ]
    exact le_of_eq (by ring)
  rw [sum_add_distrib,← sum_mul,← mul_sum]
  apply add_le_add (mul_le_mul_of_nonneg_right (harmonic_tau (k+1) Q)
    (show 0 ≤ A by unfold A; positivity))
  have hlog : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Q from hq))
  have hh := harmonic_high (Q := Q) (L := L) (k := k) N c
  have hm := weighted_farey (Q := Q) (k := k) hC hl (fun {_} hd => h hl hd) N c
  apply (mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_right hm (by positivity))) (by norm_num : (0:ℝ) ≤ 4)).trans
  exact le_of_eq (by ring)

theorem mean_identity {G : Type*} [Fintype G] [Nonempty G] (F : G → ℂ) :
    ((∑ r, ‖F r-mean F‖^2:ℝ):ℂ) =
      (∑ r, F r*star (F r))-(∑ r, F r)*star (∑ r, F r)/(Fintype.card G:ℂ) := by
  have hk : (Fintype.card G:ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := G)).ne'
  have he : ∑ r, star (F r-mean F) = 0 := by
    rw [← star_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mean,mul_div_cancel₀ _ hk,
      sub_self,star_zero]
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,← Complex.mul_conj',← Complex.star_def,sub_mul,
    sum_sub_distrib]
  rw [← mul_sum,he,mul_zero,sub_zero]
  simp only [star_sub,mul_sub,sum_sub_distrib,← sum_mul]
  rw [mean,star_div₀,star_natCast,mul_div_assoc]

theorem collapse {q : ℕ} [NeZero q] (N : ℕ) (c : ℕ → ℂ) (H : ZMod q → ℂ) :
    ∑ r : (ZMod q)ˣ, table N c r.val*H r.val =
      ∑ n ∈ range N, if n.Coprime q then c n*H n else 0 := by
  simp only [table,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  by_cases h : n.Coprime q
  · let v := ZMod.unitOfCoprime n h
    rw [ite_eq_left h,sum_eq_single_of_mem v (mem_univ _)]
    · exact congrArg (fun x : ℂ => x*H v.val) (ite_eq_left (show (n:ZMod q) = v.val from rfl))
    intro u _ hu
    have he : (n:ZMod q) ≠ u.val := fun h' => hu (Units.ext h'.symm)
    rw [ite_eq_right he,zero_mul]
  rw [ite_eq_right h]
  apply sum_eq_zero
  intro u _
  have he : (n:ZMod q) ≠ u.val := fun h' => h ((ZMod.isUnit_iff_coprime n q).mp
    (h'.symm ▸ u.isUnit))
  rw [ite_eq_right he,zero_mul]

noncomputable def total (N : ℕ) (c : ℕ → ℂ) (q : ℕ) :=
  ∑ n ∈ range N, if n.Coprime q then c n else 0

noncomputable def agree (N : ℕ) (c : ℕ → ℂ) (q : ℕ) :=
  ∑ n ∈ range N, if n.Coprime q then
    c n*star (∑ m ∈ range N, if (q:ℤ) ∣ (m:ℤ)-n then c m else 0) else 0

theorem variance_identity {q : ℕ} (hq : 0 < q) (N : ℕ) (c : ℕ → ℂ) :
    (variance N c q:ℂ) =
      agree N c q-total N c q*star (total N c q)/(q.totient:ℂ) := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let F := fun r : (ZMod q)ˣ => table N c r.val
  have ht : ∑ r, F r = total N c q := by
    simpa only [F,total,mul_one] using collapse (q := q) N c (fun _ => 1)
  have ha : ∑ r, F r*star (F r) = agree N c q := by
    unfold F
    rw [collapse N c (fun r => star (table N c r))]
    have he (m n : ℕ) : (m:ZMod q) = n ↔ (q:ℤ) ∣ (m:ℤ)-n := by
      rw [eq_comm]
      simpa only [Int.cast_natCast] using ZMod.intCast_eq_intCast_iff_dvd_sub (n:ℤ) (m:ℤ) q
    simp only [table,he,agree]
  rw [variance,dite_eq_right hq.ne']
  change ((∑ r, ‖F r-mean F‖^2:ℝ):ℂ) = _
  rw [mean_identity,ht,ha,ZMod.card_units_eq_totient]

noncomputable def density (q y b : ℕ) := (q.totient:ℝ)*(q*y*b).totient /
  (((q*y).totient:ℝ)*(q*b).totient*((q*y*b:ℕ):ℝ))

theorem density_bound {q y b : ℕ} (hq : 0 < q) (hy : 0 < y) (hb : 0 < b) :
    ‖(density q y b:ℂ)‖ ≤ (q:ℝ) *
      (((q*y).divisors.card:ℝ)/((q*y:ℕ):ℝ)) *
      (((q*b).divisors.card:ℝ)/((q*b:ℕ):ℝ)) := by
  have hp (n : ℕ) (h : 0 < n) : (0:ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr h
  have hf (n : ℕ) (h : 0 < n) : 1/(n.totient:ℝ) ≤ (n.divisors.card:ℝ)/n := by
    rw [div_le_div_iff₀ (hp n h) (by positivity),one_mul]
    exact totient_lower h
  have ht := hp (q*y) (by positivity)
  have hu := hp (q*b) (by positivity)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold density; positivity)]
  apply le_trans (b := (q:ℝ)*(1/((q*y).totient:ℝ))*(1/((q*b).totient:ℝ)))
  · unfold density
    rw [div_le_iff₀ (by positivity)]
    apply le_trans (b := (q:ℝ)*((q*y*b:ℕ):ℝ))
    · exact mul_le_mul (Nat.cast_le.mpr (Nat.totient_le _)) (Nat.cast_le.mpr (Nat.totient_le _))
        (by positivity) (by positivity)
    exact le_of_eq (by field_simp)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hf _ (mul_pos hq hy)) (by positivity))
    (hf _ (mul_pos hq hb)) (by positivity) (by positivity)

theorem coefficient_bound {q y b k : ℕ} {u v : ℂ} (hq : 0 < q) (hy : 0 < y) (hb : 0 < b)
    (hu : ‖u‖ ≤ ((q*y).divisors.card:ℝ)^k) (hv : ‖v‖ ≤ ((q*b).divisors.card:ℝ)^k) :
    q*‖u*star v*(density q y b:ℂ)‖ ≤ (q.divisors.card:ℝ)^(2*(k+1))*
      (((y.divisors.card:ℝ)^(k+1)/y)*((b.divisors.card:ℝ)^(k+1)/b)) := by
  rw [norm_mul,norm_mul,norm_star]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul hu hv (norm_nonneg _) (by positivity)) (density_bound hq hy hb)
    (norm_nonneg _) (by positivity)) (Nat.cast_nonneg q)).trans
  calc
    _ = (((q*y).divisors.card:ℝ)^(k+1)/y)*(((q*b).divisors.card:ℝ)^(k+1)/b) := by
      rw [Nat.cast_mul,Nat.cast_mul,pow_succ,pow_succ _ k]
      field_simp
    _ ≤ (((q.divisors.card:ℝ)*y.divisors.card)^(k+1)/y)*
        (((q.divisors.card:ℝ)*b.divisors.card)^(k+1)/b) := by
      have h₁ : ((q*y).divisors.card:ℝ) ≤ (q.divisors.card:ℝ)*y.divisors.card := by
        exact_mod_cast card_submul q y
      have h₂ : ((q*b).divisors.card:ℝ) ≤ (q.divisors.card:ℝ)*b.divisors.card := by
        exact_mod_cast card_submul q b
      gcongr
    _ = _ := by
      rw [mul_pow,mul_pow,pow_mul,sq,mul_pow]
      ring

noncomputable def kernel (Y : Finset ℕ) (ℓ : ℕ → ℕ → ℂ) (q : ℕ) :=
  ∑ y ∈ Y, ∑ b ∈ Y, ℓ q y * star (ℓ q b) * (density q y b:ℂ)

theorem kernel_bound {q k R : ℕ} {Y : Finset ℕ} {ℓ : ℕ → ℕ → ℂ}
    (hq : 0 < q) (hy : Y ⊆ Icc 1 R)
    (hℓ : ∀ y ∈ Y, ‖ℓ q y‖ ≤ ((q*y).divisors.card:ℝ)^k) :
    q*‖kernel Y ℓ q‖ ≤ (q.divisors.card:ℝ)^(2*(k+1))*
      ((1+Real.log R)^(2^(k+1)))^2 := by
  let F := fun y : ℕ => (y.divisors.card:ℝ)^(k+1)/y
  have hF : ∑ y ∈ Y, F y ≤ (1+Real.log R)^(2^(k+1)) :=
    (sum_le_sum_of_subset_of_nonneg hy (f := F)
      (fun _ _ _ => by unfold F; positivity)).trans (harmonic_tau (k+1) R)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => by unfold F; positivity) hF 2)
    (show 0 ≤ (q.divisors.card:ℝ)^(2*(k+1)) by positivity))
  unfold kernel
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg q)).trans
  rw [sq (∑ y ∈ Y, F y),sum_mul_sum,mul_sum,mul_sum]
  apply sum_le_sum
  intro y h
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg q)).trans
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro b h'
  exact coefficient_bound hq (mem_Icc.mp (hy h)).1 (mem_Icc.mp (hy h')).1 (hℓ y h) (hℓ b h')

noncomputable def mainPair (J Y : Finset ℕ) (w : ℕ → ℂ) (ℓ : ℕ → ℕ → ℂ) (A : ℕ → ℂ) :=
  ∑ q ∈ J, w q*kernel Y ℓ q*A q

theorem main_difference {J Y : Finset ℕ} {w : ℕ → ℂ} {ℓ : ℕ → ℕ → ℂ}
    {Q N R k : ℕ} {D : ℝ} (c : ℕ → ℂ)
    (hd : 0 ≤ D) (hj : J ⊆ Icc 1 Q) (hj' : ∀ q ∈ J, D ≤ (q:ℝ))
    (hy : Y ⊆ Icc 1 R) (hw : ∀ q ∈ J, ‖w q‖ ≤ 1)
    (hℓ : ∀ q ∈ J, ∀ y ∈ Y, ‖ℓ q y‖ ≤ ((q*y).divisors.card:ℝ)^k) :
    D*‖mainPair J Y w ℓ (agree N c) -
      mainPair J Y w ℓ (fun q => total N c q*star (total N c q)/(q.totient:ℂ))‖ ≤
      ((1+Real.log R)^(2^(k+1)))^2 *
        ∑ q ∈ Icc 1 Q, (q.divisors.card:ℝ)^(2*(k+1))*variance N c q := by
  have hv (q : ℕ) : 0 ≤ variance N c q := by
    unfold variance
    split
    · exact le_rfl
    exact sum_nonneg fun _ _ => sq_nonneg _
  unfold mainPair
  rw [← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hd).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hj
      (f := fun q => (q.divisors.card:ℝ)^(2*(k+1))*variance N c q)
      (fun q _ _ => mul_nonneg (by positivity) (hv q))) (sq_nonneg _))
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro q h
  have hq : 0 < q := (mem_Icc.mp (hj h)).1
  rw [← mul_sub,← variance_identity hq,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (hv q),← mul_assoc]
  have hh : D*(‖w q‖*‖kernel Y ℓ q‖) ≤ (q.divisors.card:ℝ)^(2*(k+1))*
      ((1+Real.log R)^(2^(k+1)))^2 := by
    apply le_trans _ (kernel_bound hq hy (hℓ q h))
    exact mul_le_mul (hj' q h) (mul_le_of_le_one_left (norm_nonneg _) (hw q h))
      (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_right hh (hv q)).trans_eq (by ring)

-- This is the actual difference after restoring all pairs in the two
-- principal terms. No variance or large-sieve estimate is an input.
theorem principal_compare (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N Q R L : ℕ} {c w : ℕ → ℂ} {ℓ : ℕ → ℕ → ℂ}
      {E D : ℝ} {J Y : Finset ℕ},
      0 < Q → 0 < L → 0 ≤ E → rough N L c → spread N L c E →
      0 ≤ D → J ⊆ Icc 1 Q → (∀ q ∈ J, D ≤ (q:ℝ)) → Y ⊆ Icc 1 R →
      (∀ q ∈ J, ‖w q‖ ≤ 1) →
      (∀ q ∈ J, ∀ y ∈ Y, ‖ℓ q y‖ ≤ ((q*y).divisors.card:ℝ)^k) →
      D*‖mainPair J Y w ℓ (agree N c) -
        mainPair J Y w ℓ (fun q => total N c q*star (total N c q)/(q.totient:ℂ))‖ ≤
        ((1+Real.log R)^(2^(k+1)))^2 *
        ((1+Real.log Q)^(2^(2*(k+1)+1))*((L:ℝ)^3*E^2) +
          C/Real.sqrt L * (((N:ℝ)+capacity (2*(k+1)) L Q)*(∑ n ∈ range N, ‖c n‖^2))*
            (1+Real.log Q)^(2^(2*(k+1)))) := by
  obtain ⟨C,hC,h⟩ := weighted_bdh (2*(k+1))
  refine ⟨C,hC,?_⟩
  intro N Q R L c w ℓ E D J Y hq hl hE hr hs hd hj hj' hy hw hℓ
  exact (main_difference (N := N) c hd hj hj' hy hw hℓ).trans
    (mul_le_mul_of_nonneg_left (h hq hl hE hr hs) (sq_nonneg _))

end Rotation
end SmallRow
end FactorRow
end MaynardReduction
