import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PhysicalDispersion

/- A reduced class modulo q, with an extra unit condition modulo b.
The variables q and b need not be coprime. The order of summation is
chosen so that only e coprime to q can survive the zero frequency. -/

namespace MaynardReduction.FactorRow.SmallRow.Zhang
open Finset ArithmeticFunction
open scoped Classical
noncomputable section

lemma unit_blocks (q t : ℕ) :
    ∑ n ∈ range (q*t), unitFlag q n = (t:ℂ) * q.totient := by
  have hp : ∑ n ∈ range q, unitFlag q n = (q.totient:ℂ) := by
    rw [Nat.totient_eq_card_coprime]
    simp only [unitFlag, Nat.coprime_comm, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  induction t with
  | zero => simp
  | succ t ih =>
    have hs (n : ℕ) : unitFlag q (q*t+n) = unitFlag q n := by
      rw [add_comm]
      simp only [unitFlag, Nat.coprime_add_mul_left_left]
    rw [Nat.mul_succ, sum_range_add, ih]
    simp only [hs, hp, Nat.cast_succ, add_mul, one_mul]

lemma unit_slice (q b e : ℕ) (he : e ∈ b.divisors) :
    (∑ n ∈ (range (q*b)).filter (fun n => e ∣ n), unitFlag q n) =
      if e.Coprime q then ((b/e:ℕ):ℂ) * q.totient else 0 := by
  have he₀ := Nat.pos_of_mem_divisors he
  have hprod : e * (q*(b/e)) = q*b := by
    rw [mul_left_comm, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he)]
  have hs : (∑ n ∈ range (q*(b/e)), unitFlag q (e*n)) =
      ∑ n ∈ (range (q*b)).filter (fun n => e ∣ n), unitFlag q n := by
    refine sum_bij (fun n _ => e*n) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro n hn
      exact mem_filter.mpr ⟨mem_range.mpr
        ((Nat.mul_lt_mul_of_pos_left (mem_range.mp hn) he₀).trans_eq hprod), dvd_mul_right _ _⟩
    · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left he₀ h
    intro n hn
    obtain ⟨h, m, rfl⟩ := mem_filter.mp hn
    refine ⟨m, mem_range.mpr ?_, rfl⟩
    apply lt_of_mul_lt_mul_left' (a := e)
    exact (mem_range.mp h).trans_eq hprod.symm
  rw [← hs]
  by_cases h : e.Coprime q
  · have hu (n : ℕ) : unitFlag q (e*n) = unitFlag q n := by
      unfold unitFlag
      by_cases hn : n.Coprime q
      · have hp : (e*n).Coprime q := Nat.coprime_mul_iff_left.mpr ⟨h,hn⟩
        rw [ite_eq_left hp, ite_eq_left hn]
      have hp : ¬(e*n).Coprime q := fun h' => hn (Nat.coprime_mul_iff_left.mp h').2
      rw [ite_eq_right hp, ite_eq_right hn]
    simp only [ite_eq_left h, hu, unit_blocks]
  simp [unitFlag, Nat.coprime_mul_iff_left, h]

lemma joint_totient (q b : ℕ) [NeZero b] :
    ((q*b).totient:ℂ) =
      ∑ e ∈ b.divisors, if e.Coprime q then
        (moebius e:ℂ) * (((b/e:ℕ):ℂ) * q.totient) else 0 := by
  have hu : ∑ n ∈ range (q*b), unitFlag (q*b) n = ((q*b).totient:ℂ) := by
    simpa only [mul_one, Nat.cast_one, one_mul] using unit_blocks (q*b) 1
  have hs (n : ℕ) : unitFlag (q*b) n = unitFlag b n * unitFlag q n := by
    unfold unitFlag
    by_cases hc : n.Coprime q
    · by_cases hd : n.Coprime b
      · have hp : n.Coprime (q*b) := Nat.coprime_mul_iff_right.mpr ⟨hc,hd⟩
        rw [ite_eq_left hp, ite_eq_left hd, ite_eq_left hc, one_mul]
      have hp : ¬n.Coprime (q*b) := fun h' => hd (Nat.coprime_mul_iff_right.mp h').2
      rw [ite_eq_right hp, ite_eq_right hd, zero_mul]
    have hp : ¬n.Coprime (q*b) := fun h' => hc (Nat.coprime_mul_iff_right.mp h').1
    rw [ite_eq_right hp, ite_eq_right hc, mul_zero]
  have hb (n : ℕ) : unitFlag b n =
      ∑ e ∈ b.divisors, if e ∣ n then (moebius e:ℂ) else 0 := unit_expansion n
  rw [← hu]
  simp only [hs, hb, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  calc
    _ = (moebius e:ℂ) * ∑ n ∈ (range (q*b)).filter (fun n => e ∣ n), unitFlag q n := by
      simp only [sum_filter, mul_sum, mul_ite, ite_mul, zero_mul, mul_zero]
    _ = _ := by rw [unit_slice q b e he]; split <;> simp

theorem mass_eq (M : ℝ) (q b : ℕ) [NeZero q] [NeZero b] :
    principalMass M (q*b)/(q.totient:ℂ) =
      ∑ e ∈ b.divisors, if e.Coprime q then
        (moebius e:ℂ) * (((M:ℂ) / (e * (q:ℂ))) * packetHat 0) else 0 := by
  rw [principalMass, joint_totient, Nat.cast_mul, mul_sum, sum_div, sum_div]
  refine sum_congr rfl fun e he => ?_
  by_cases h : e.Coprime q
  · have hq : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    have hb : (b:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
    have ht : (q.totient:ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
    have he₀ : (e:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors he).ne'
    have hd : ((b/e:ℕ):ℂ) = (b:ℂ)/e := by
      apply (eq_div_iff he₀).mpr
      exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors he)
    simp only [ite_eq_left h, hd]
    field_simp
  simp [h]

/- Strip out the zero mode before estimating any signed sum.
The divisor e occurs in the archimedean scale and in the inverse,
but it does not enlarge the modulus of the additive phase. -/
def strip (M : ℝ) (a n : ℤ) (q e H : ℕ) : ℂ :=
  if e.Coprime q ∧ IsCoprime n (q:ℤ) then
    (M:ℂ) / (e * (q:ℂ)) *
      ∑ h ∈ (Icc (-(H:ℤ)) (H:ℤ)).erase 0,
        packetHat ((h:ℝ)*M / ((e:ℝ)*q)) * exponential (a*h) ((e:ℤ)*n) q
  else 0

lemma strip_mode {q e : ℕ} {n w z : ℤ}
    (hq : 0 < q) (he : 0 < e) (hw : w*((e:ℤ)*n) + z*q = 1)
    (M : ℝ) (a h : ℤ) :
    packetMode (M/(((e:ℤ)*q:ℤ):ℝ))
      (((a*w*e:ℤ):ℝ)/(((e:ℤ)*q:ℤ):ℝ)) h =
    (M:ℂ) / (e * (q:ℂ)) *
      (packetHat ((h:ℝ)*M / ((e:ℝ)*q)) * exponential (a*h) ((e:ℤ)*n) q) := by
  have hrepr := exponential_repr (by exact_mod_cast hq : (0:ℤ) < q) hw (a*h)
  rw [Int.natAbs_natCast] at hrepr
  have hphase : circle ((h:ℝ)*(((a*w*e:ℤ):ℝ)/(((e:ℤ)*q:ℤ):ℝ))) =
      exponential (a*h) ((e:ℤ)*n) q := by
    rw [hrepr]
    congr 1
    push_cast
    have he₀ : (0:ℝ) < e := Nat.cast_pos.mpr he
    have hq₀ : (0:ℝ) < q := Nat.cast_pos.mpr hq
    field_simp
  rw [packetMode, hphase, mul_assoc]
  simp only [Int.cast_mul, Int.cast_natCast, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_natCast, mul_div_assoc]

lemma strip_sum {q e : ℕ} {n w z : ℤ} (hq : 0 < q) (he : 0 < e)
    (hc : e.Coprime q) (hn : IsCoprime n (q:ℤ))
    (hw : w*((e:ℤ)*n) + z*q = 1) (M : ℝ) (a : ℤ) (H : ℕ) :
    (∑ h ∈ Icc (-(H:ℤ)) (H:ℤ),
      packetMode (M/(((e:ℤ)*q:ℤ):ℝ))
        (((a*w*e:ℤ):ℝ)/(((e:ℤ)*q:ℤ):ℝ)) h) =
      (M:ℂ) / (e * (q:ℂ)) * packetHat 0 + strip M a n q e H := by
  have hzero : (0:ℤ) ∈ Icc (-(H:ℤ)) (H:ℤ) := mem_Icc.mpr ⟨by omega,by omega⟩
  have h₀ : packetMode (M/(((e:ℤ)*q:ℤ):ℝ))
      (((a*w*e:ℤ):ℝ)/(((e:ℤ)*q:ℤ):ℝ)) 0 =
      (M:ℂ) / (e * (q:ℂ)) * packetHat 0 := by
    simp [packetMode, circle]
  have hlive : e.Coprime q ∧ IsCoprime n (q:ℤ) := ⟨hc,hn⟩
  rw [← add_sum_erase _ _ hzero, h₀, strip, ite_eq_left hlive, mul_sum]
  exact congrArg (fun s : ℂ => (M:ℂ) / (e * (q:ℂ)) * packetHat 0 + s)
    (sum_congr rfl fun h _ => strip_mode hq he hw M a h)

lemma strip_lift {q b : ℕ} [NeZero b] {a n w z : ℤ}
    (hw : w*n+z*q = 1) (M : ℝ) :
    mixedAP M q b a n =
      ∑ e ∈ b.divisors, (moebius e:ℂ) * apMultiple M q e (a*w) := by
  have hu (m : ℤ) : (q:ℤ) ∣ m*n-a ↔ (q:ℤ) ∣ m-a*w := by
    constructor
    · rintro ⟨t,ht⟩
      refine ⟨w*t+m*z,?_⟩
      linear_combination w*ht - m*hw
    rintro ⟨t,ht⟩
    refine ⟨n*t-a*z,?_⟩
    linear_combination n*ht + a*hw
  rw [← unitAP_expand]
  simp only [mixedAP, unitAP, hu, unitFlag, ite_mul, zero_mul, one_mul,
    ← sum_filter, filter_filter]

set_option maxHeartbeats 650000 in
theorem mixed_strip {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x M : ℝ} {a n : ℤ} {q b : ℕ} {H : ℕ → ℕ}
      [NeZero q] [NeZero b], 1 ≤ x → 1 ≤ M →
      IsCoprime a (q:ℤ) → IsCoprime n (q:ℤ) →
      (∀ e ∈ b.divisors, (e:ℝ)*q ≤ x^8) →
      (∀ e ∈ b.divisors, (e:ℝ)*q*x^η ≤ ((H e:ℝ)+1)*M) →
      ‖blockResidual true M q b a n -
        ∑ e ∈ b.divisors, (moebius e:ℂ)*strip M a n q e (H e)‖ ≤
          C*b.divisors.card/x^10 +
          ‖allUnits M (q*b) - principalMass M (q*b)‖/(q.totient:ℝ) := by
  obtain ⟨C,hC,h⟩ := apPacket_power hη (10:ℝ)
  refine ⟨C,hC,?_⟩
  intro x M a n q b H iq ib hx hm ha hn hu hh
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hq := NeZero.pos q
  obtain ⟨w,z,hw⟩ := hn
  have hn' : IsCoprime n (q:ℤ) := ⟨w,z,hw⟩
  let T (e : ℕ) : ℂ := if e.Coprime q then
    (M:ℂ) / (e * (q:ℂ)) * packetHat 0 else 0
  have ht : principalMass M (q*b)/(q.totient:ℂ) =
      ∑ e ∈ b.divisors, (moebius e:ℂ)*T e := by
    rw [mass_eq]
    simp only [T, mul_ite, mul_zero]
  have hlocal (e : ℕ) (he : e ∈ b.divisors) :
      ‖apMultiple M q e (a*w) - (T e + strip M a n q e (H e))‖ ≤ C/x^10 := by
    have he₀ := Nat.pos_of_mem_divisors he
    have heq : IsCoprime (q:ℤ) (e:ℤ) ↔ e.Coprime q := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast,
        Nat.coprime_comm]
    by_cases hc : e.Coprime q
    · obtain ⟨u,v,hv⟩ := heq.mpr hc
      have hw' : v*w*((e:ℤ)*n) + (u+v*e*z)*q = 1 := by
        linear_combination (v*(e:ℤ))*hw + hv
      have hp : (0:ℤ) < (e:ℤ)*q := by exact_mod_cast Nat.mul_pos he₀ hq
      have hu' : (((e:ℤ)*q:ℤ):ℝ) ≤ x^8 := by
        simpa only [Int.cast_mul, Int.cast_natCast] using hu e he
      have hh' : (((e:ℤ)*q:ℤ):ℝ)*x^η ≤ ((H e:ℝ)+1)*M := by
        simpa only [Int.cast_mul, Int.cast_natCast] using hh e he
      have hr := h hx hm hp hu' hh' (a*(v*w)*e)
      rw [strip_sum hq he₀ hc hn' hw' M a (H e)] at hr
      rw [apMultiple_unit hv, mul_comm (q:ℤ) (e:ℤ),
        show a*w*v*e = a*(v*w)*(e:ℤ) by ring]
      simpa only [T, ite_eq_left hc, show x^(10:ℝ) = x^(10:ℕ) by
        simpa only [Nat.cast_ofNat] using Real.rpow_natCast x 10] using hr
    have hinv : IsCoprime w (q:ℤ) := ⟨n,z,by rw [mul_comm n]; exact hw⟩
    have hr : IsCoprime (a*w) (q:ℤ) := IsCoprime.mul_left_iff.mpr ⟨ha,hinv⟩
    rw [apMultiple_zero (mt heq.mp hc) hr]
    simp only [T, strip, hc, false_and, ↓reduceIte, add_zero, sub_zero, norm_zero]
    positivity
  let F := ∑ e ∈ b.divisors, (moebius e:ℂ)*strip M a n q e (H e)
  have hsum : ‖mixedAP M q b a n - (principalMass M (q*b)/(q.totient:ℂ) + F)‖ ≤
      C*b.divisors.card/x^10 := by
    unfold F
    rw [strip_lift hw, ht, ← sum_add_distrib, ← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply le_trans (b := ∑ _e ∈ b.divisors, C/x^10)
    · refine sum_le_sum fun e he => ?_
      have hμ : ‖(moebius e:ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast, ← Int.cast_abs]
        exact_mod_cast (abs_moebius_le_one (n:=e))
      rw [← mul_add, ← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hμ).trans (hlocal e he)
    rw [sum_const, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have heq : blockResidual true M q b a n - F =
      (mixedAP M q b a n - (principalMass M (q*b)/(q.totient:ℂ) + F)) -
      (allUnits M (q*b) - principalMass M (q*b))/(q.totient:ℂ) := by
    simp only [blockResidual, ↓reduceIte]
    ring
  change ‖blockResidual true M q b a n - F‖ ≤ _
  rw [heq]
  apply (norm_sub_le _ _).trans
  rw [norm_div, Complex.norm_natCast]
  exact add_le_add hsum le_rfl

open Filter

def lone (M : ℝ) (a d : ℤ) (e : ℕ) (V K : Finset ℤ)
    (γ : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑ y ∈ V, ∑ h ∈ K, if IsCoprime ((e:ℤ)*n) (d*y) then
    γ y / ((d:ℂ)*(y:ℂ)) * packetHat ((h:ℝ)*M / ((e:ℝ)*d*y)) *
      exponential (a*h) ((e:ℤ)*n) (d*y).natAbs
  else 0

def depth (x ε M D R : ℝ) (e : ℕ) : ℕ :=
  ⌊16*(e:ℝ)*D*R*x^(ε/100)/M⌋₊

def band (x ε M D R : ℝ) (e : ℕ) : Finset ℤ :=
  (Icc (-(depth x ε M D R e:ℤ)) (depth x ε M D R e:ℤ)).erase 0

def LoneSaving (a : ℤ) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    ∀ {M N R D : ℝ} {J V X : Finset ℤ},
      M*N = x → 1 ≤ M → 1 ≤ N → 1 ≤ D → 1 ≤ R →
      D*x^(ε/2) ≤ N → N*D ≤ x^(1-5*ε) →
      x^(1/2-3*ε/4) ≤ D*R → D*R ≤ x^(11/21+ε/10) → R^12*D^7 ≤ x^(4-18*ε) →
      J ⊆ positives (4*D) → (∀ d ∈ J, D ≤ (d:ℝ)) → (∀ r ∈ V, central R r) →
      (∀ n ∈ X, central N n) →
      ∀ (γ : ℤ → ℤ → ℂ), (∀ d ∈ J, ∀ y ∈ V, ‖γ d y‖ ≤ 1) →
        ∀ e : ℕ, 0 < e → (e:ℝ) ≤ 2*R →
          ∑ d ∈ J, ∑ n ∈ X, ‖lone M a d e V (band x ε M D R e) (γ d) n‖ ≤
            C*e*N/x^(ε/5)

def MixedSaving (a : ℤ) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    ∀ {M N R D : ℝ} {J V X : Finset ℤ} {c : ℤ → ℤ × ℤ → ℂ} {α : ℤ → ℂ},
      M*N = x → 1 ≤ M → 1 ≤ N → 1 ≤ D → 1 ≤ R →
      D*x^(ε/2) ≤ N → N*D ≤ x^(1-5*ε) →
      x^(1/2-3*ε/4) ≤ D*R → D*R ≤ x^(11/21+ε/10) → R^12*D^7 ≤ x^(4-18*ε) →
      J ⊆ positives (4*D) → (∀ d ∈ J, D ≤ (d:ℝ)) → (∀ r ∈ V, central R r) →
      (∀ n ∈ X, central N n) →
      (∀ d ∈ J, ∀ z ∈ ({1}:Finset ℤ) ×ˢ V, ‖c d z‖ ≤ 1) →
      (∀ n ∈ X, ‖α n‖ ≤ x^(ε/100/32)) →
      ∀ i : Bool, D*‖mixedBlock i a M J {1} V (X ×ˢ X) (fun _ => 1) c α‖ ≤
        C*(M*N^2)/x^(ε/100/4)

lemma split_coprime (e : ℕ) {n q : ℤ} (hq : 0 < q) :
    (e.Coprime q.natAbs ∧ IsCoprime n (q.natAbs:ℤ)) ↔
      IsCoprime ((e:ℤ)*n) q := by
  rw [Int.natAbs_of_nonneg hq.le, IsCoprime.mul_left_iff]
  have he : e.Coprime q.natAbs ↔ IsCoprime (e:ℤ) q := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
  rw [he]

lemma strip_sum_column (M : ℝ) (a d n : ℤ) (e H : ℕ) (V : Finset ℤ)
    (γ : ℤ → ℂ) (hd : 0 < d) (hv : ∀ y ∈ V, 0 < y) :
    (∑ y ∈ V, γ y * strip M a n (d*y).natAbs e H) =
      ((M:ℂ)/e) * lone M a d e V ((Icc (-(H:ℤ)) (H:ℤ)).erase 0) γ n := by
  rw [lone, mul_sum]
  refine sum_congr rfl fun y hy => ?_
  have hp := mul_pos hd (hv y hy)
  have hr : ((d*y).natAbs:ℝ) = (d:ℝ)*y := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hp.le, Int.cast_mul]
  have hc : ((d*y).natAbs:ℂ) = (d:ℂ)*y := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hp.le, Int.cast_mul]
  by_cases h : IsCoprime ((e:ℤ)*n) (d*y)
  · simp only [strip, ite_eq_left ((split_coprime e hp).mpr h), ite_eq_left h, mul_sum, hr, hc]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_assoc (e:ℝ) (d:ℝ) (y:ℝ)]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  simp only [strip, ite_eq_right (mt (split_coprime e hp).mp h), ite_eq_right h, sum_const_zero, mul_zero]

def mask (a : ℤ) (c : ℤ → ℤ × ℤ → ℂ) (d y : ℤ) : ℂ :=
  if IsCoprime a (d*y) then c d (1,y) else 0

def active (i : Bool) (M : ℝ) (a d b n y : ℤ) : ℂ :=
  if IsCoprime n (d*y) then blockResidual i M (d*y).natAbs b.natAbs a n else 0

def batch (i : Bool) (M : ℝ) (a d b n : ℤ) (V : Finset ℤ)
    (c : ℤ → ℤ × ℤ → ℂ) : ℂ :=
  ∑ y ∈ V, mask a c d y * active i M a d b n y

def flank (a d b n u : ℤ) (c : ℤ → ℤ × ℤ → ℂ) (α : ℤ → ℂ) : ℂ :=
  if IsCoprime a (d*b) ∧ IsCoprime u (d*b) then
    star (c d (1,b)) * α n * star (α u) / ((d*b).natAbs.totient:ℂ)
  else 0

lemma split_block (i : Bool) (M : ℝ) (a : ℤ) (J V X : Finset ℤ)
    (c : ℤ → ℤ × ℤ → ℂ) (α : ℤ → ℂ) :
    mixedBlock i a M J {1} V (X ×ˢ X) (fun _ => 1) c α =
      ∑ b ∈ V, ∑ d ∈ J, ∑ n ∈ X, ∑ u ∈ X,
        flank a d b n u c α * batch i M a d b n V c := by
  unfold mixedBlock
  simp only [one_mul]
  rw [sum_comm (s:=V) (t:=J)]
  refine sum_congr rfl fun d _ => ?_
  rw [convolution_pair]
  simp only [sum_product, sum_singleton, one_mul]
  refine sum_congr rfl fun b _ => ?_
  simp only [mixedColumn, batch, sum_product, mul_sum]
  rw [sum_comm (s:=V) (t:=X)]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm (s:=V) (t:=X)]
  refine sum_congr rfl fun u _ => sum_congr rfl fun y _ => ?_
  by_cases h₁ : IsCoprime a (d*y) <;> by_cases h₂ : IsCoprime a (d*b) <;>
    by_cases h₃ : IsCoprime n (d*y) <;> by_cases h₄ : IsCoprime u (d*b) <;>
      simp [mask, flank, active, h₁, h₂, h₃, h₄]
  all_goals ring

lemma reciprocal_cost {T B : ℝ} {q : ℕ} (ht : 0 < T) (hq : 0 < q)
    (hl : T ≤ (q:ℝ)) (hu : (q.divisors.card:ℝ) ≤ B) :
    1/(q.totient:ℝ) ≤ B/T := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)) ht, one_mul]
  exact hl.trans ((totient_lower hq).trans
    (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)))

lemma flank_bound {T B : ℝ} {a d b n u : ℤ} {c : ℤ → ℤ × ℤ → ℂ} {α : ℤ → ℂ}
    (ht : 0 < T) (hd : 0 < d*b) (hl : T ≤ ((d*b).natAbs:ℝ))
    (hdv : ((d*b).natAbs.divisors.card:ℝ) ≤ B)
    (hc : ‖c d (1,b)‖ ≤ 1) (hn : ‖α n‖ ≤ B) (hu : ‖α u‖ ≤ B) :
    ‖flank a d b n u c α‖ ≤ B^3/T := by
  have hb := (norm_nonneg _).trans hn
  unfold flank
  split
  · rw [norm_div, norm_mul, norm_mul, norm_star, norm_star, Complex.norm_natCast]
    rw [div_eq_mul_one_div]
    apply (mul_le_mul (mul_le_mul (mul_le_mul hc hn (norm_nonneg _) zero_le_one)
      hu (norm_nonneg _) (by positivity))
      (reciprocal_cost ht (Int.natAbs_pos.mpr hd.ne') hl hdv)
      (by positivity) (by positivity)).trans_eq
    ring
  rw [norm_zero]
  positivity

lemma mask_bound {a d y : ℤ} {c : ℤ → ℤ × ℤ → ℂ} (hc : ‖c d (1,y)‖ ≤ 1) :
    ‖mask a c d y‖ ≤ 1 := by
  unfold mask
  split
  · exact hc
  rw [norm_zero]
  exact zero_le_one

lemma unit_fee {T B K : ℝ} {q b : ℕ} {M : ℝ}
    (ht : 0 < T) (hq : 0 < q) (hk : 0 ≤ K)
    (htq : T ≤ (q:ℝ)) (hqb : (q.divisors.card:ℝ) ≤ B)
    (hh : ((q*b).divisors.card:ℝ) ≤ B)
    (hu : ‖allUnits M (q*b) - principalMass M (q*b)‖ ≤ K*(q*b).divisors.card) :
    ‖allUnits M (q*b) - principalMass M (q*b)‖/(q.totient:ℝ) ≤ K*B^2/T := by
  have hb := (Nat.cast_nonneg _).trans hqb
  rw [div_eq_mul_one_div]
  apply (mul_le_mul (hu.trans (mul_le_mul_of_nonneg_left hh hk))
    (reciprocal_cost ht hq htq hqb) (by positivity) (by positivity)).trans_eq
  ring

def approx (i : Bool) (M : ℝ) (a n : ℤ) (q b : ℕ) (H : ℕ → ℕ) : ℂ :=
  if i then ∑ e ∈ b.divisors, (moebius e:ℂ) * strip M a n q e (H e) else 0

def StripLaw (x η M C : ℝ) : Prop :=
  ∀ {a n : ℤ} {q b : ℕ} {H : ℕ → ℕ} [NeZero q] [NeZero b],
    IsCoprime a (q:ℤ) → IsCoprime n (q:ℤ) →
    (∀ e ∈ b.divisors, (e:ℝ)*q ≤ x^8) →
    (∀ e ∈ b.divisors, (e:ℝ)*q*x^η ≤ ((H e:ℝ)+1)*M) →
    ‖blockResidual true M q b a n -
      ∑ e ∈ b.divisors, (moebius e:ℂ)*strip M a n q e (H e)‖ ≤
        C*b.divisors.card/x^10 +
        ‖allUnits M (q*b) - principalMass M (q*b)‖/(q.totient:ℝ)

lemma local_charge {x η M C K B T : ℝ} {q b : ℕ} [NeZero q] [NeZero b]
    {a n : ℤ} {H : ℕ → ℕ}
    (hc : 0 < C) (hk : 0 < K) (ht : 0 < T) (hB : 1 ≤ B)
    (hx : T ≤ x^10) (hq : T ≤ (q:ℝ))
    (htq : (q.divisors.card:ℝ) ≤ B) (htb : (b.divisors.card:ℝ) ≤ B)
    (htm : ((q*b).divisors.card:ℝ) ≤ B)
    (hu : ‖allUnits M (q*b) - principalMass M (q*b)‖ ≤ K*(q*b).divisors.card)
    (h : StripLaw x η M C) (ha : IsCoprime a (q:ℤ)) (hn : IsCoprime n (q:ℤ))
    (h₁ : ∀ e ∈ b.divisors, (e:ℝ)*q ≤ x^8)
    (h₂ : ∀ e ∈ b.divisors, (e:ℝ)*q*x^η ≤ ((H e:ℝ)+1)*M) (i : Bool) :
    ‖blockResidual i M q b a n - approx i M a n q b H‖ ≤ (C+K)*B^2/T := by
  have hfee := unit_fee ht (NeZero.pos q) hk.le hq htq htm hu
  have hb := zero_lt_one.trans_le hB
  rw [add_mul, add_div]
  cases i with
  | false =>
    simp only [blockResidual, approx, Bool.false_eq_true, ↓reduceIte, sub_zero,
      norm_div, Complex.norm_natCast]
    exact hfee.trans (le_add_of_nonneg_left (show 0 ≤ C*B^2/T by positivity))
  | true =>
    simp only [approx, ↓reduceIte]
    apply (h ha hn h₁ h₂).trans
    exact add_le_add (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (htb.trans (le_self_pow₀ hB (by decide : 2 ≠ 0))) hc.le)
      ht hx) hfee

lemma masked_charge {x η M C K B T : ℝ} {d y b n a : ℤ}
    {c : ℤ → ℤ × ℤ → ℂ} {H : ℕ → ℕ}
    (hc : 0 < C) (hk : 0 < K) (ht : 0 < T) (hB : 1 ≤ B)
    (hx : T ≤ x^10) (hp : 0 < d*y) (hb : 0 < b)
    (hq : T ≤ ((d*y).natAbs:ℝ)) (htq : ((d*y).natAbs.divisors.card:ℝ) ≤ B)
    (htb : (b.natAbs.divisors.card:ℝ) ≤ B)
    (htm : (((d*y).natAbs*b.natAbs).divisors.card:ℝ) ≤ B)
    (hu : ‖allUnits M ((d*y).natAbs*b.natAbs) -
      principalMass M ((d*y).natAbs*b.natAbs)‖ ≤ K*((d*y).natAbs*b.natAbs).divisors.card)
    (h : StripLaw x η M C) (hw : ‖c d (1,y)‖ ≤ 1)
    (h₁ : ∀ e ∈ b.natAbs.divisors, (e:ℝ)*(d*y).natAbs ≤ x^8)
    (h₂ : ∀ e ∈ b.natAbs.divisors, (e:ℝ)*(d*y).natAbs*x^η ≤ ((H e:ℝ)+1)*M)
    (i : Bool) :
    ‖mask a c d y * (active i M a d b n y -
      approx i M a n (d*y).natAbs b.natAbs H)‖ ≤ (C+K)*B^2/T := by
  let _ : NeZero (d*y).natAbs := ⟨Int.natAbs_ne_zero.mpr hp.ne'⟩
  let _ : NeZero b.natAbs := ⟨Int.natAbs_ne_zero.mpr hb.ne'⟩
  by_cases ha : IsCoprime a (d*y)
  · by_cases hn : IsCoprime n (d*y)
    · rw [norm_mul, active, ite_eq_left hn]
      apply (mul_le_of_le_one_left (norm_nonneg _) (mask_bound hw)).trans
      exact local_charge hc hk ht hB hx hq htq htb htm hu h
        (by rw [Int.natAbs_of_nonneg hp.le]; exact ha)
        (by rw [Int.natAbs_of_nonneg hp.le]; exact hn) h₁ h₂ i
    have hn' : ¬IsCoprime n ((d*y).natAbs:ℤ) := by
      rw [Int.natAbs_of_nonneg hp.le]
      exact hn
    simp only [active, hn, approx, strip, hn', and_false, ↓reduceIte, mul_zero,
      sum_const_zero, ite_self, sub_zero, norm_zero]
    positivity
  rw [mask, ite_eq_right ha, zero_mul, norm_zero]
  positivity

lemma batch_pay {x ε M D R E : ℝ} {a d b n : ℤ} {V : Finset ℤ}
    {c : ℤ → ℤ × ℤ → ℂ} {i : Bool}
    (hm : 0 ≤ M) (hd : 0 < d) (hv : ∀ y ∈ V, 0 < y)
    (h : ∀ y ∈ V, ‖mask a c d y * (active i M a d b n y -
      approx i M a n (d*y).natAbs b.natAbs (depth x ε M D R))‖ ≤ E) :
    ‖batch i M a d b n V c‖ ≤ (V.card:ℝ)*E +
      ∑ e ∈ b.natAbs.divisors, M/e *
        ‖lone M a d e V (band x ε M D R e) (mask a c d) n‖ := by
  let H := depth x ε M D R
  let S := ∑ y ∈ V, mask a c d y * approx i M a n (d*y).natAbs b.natAbs H
  apply (norm_le_norm_sub_add _ S).trans
  apply add_le_add
  · unfold batch S
    rw [← sum_sub_distrib, ← nsmul_eq_mul, ← sum_const]
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun y hy => ?_
    rw [← mul_sub]
    exact h y hy
  unfold S
  cases i with
  | false =>
    simp only [approx, Bool.false_eq_true, ↓reduceIte, mul_zero, sum_const_zero, norm_zero]
    exact sum_nonneg fun _ _ => by positivity
  | true =>
    simp only [approx, ↓reduceIte, mul_sum]
    rw [sum_comm]
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun e _ => ?_
    have heq : (∑ y ∈ V, mask a c d y *
        ((moebius e:ℂ)*strip M a n (d*y).natAbs e (H e))) =
        (moebius e:ℂ) * ∑ y ∈ V, mask a c d y * strip M a n (d*y).natAbs e (H e) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [heq, strip_sum_column M a d n e (H e) V (mask a c d) hd hv,
      norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm,
      Complex.norm_natCast]
    have hμ : ‖(moebius e:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast, ← Int.cast_abs]
      exact_mod_cast (abs_moebius_le_one (n:=e))
    exact mul_le_of_le_one_left (by positivity) hμ

lemma spectral_cost {x ε M N C D R B : ℝ} {a b : ℤ}
    {J V X : Finset ℤ} {γ : ℤ → ℤ → ℂ}
    (hx : 0 < x) (hm : 0 < M) (hn : 0 < N) (hc : 0 < C)
    (hb : (b.natAbs.divisors.card:ℝ) ≤ B)
    (h : ∀ e ∈ b.natAbs.divisors,
      ∑ d ∈ J, ∑ n ∈ X, ‖lone M a d e V (band x ε M D R e) (γ d) n‖ ≤
        C*e*N/x^(ε/5)) :
    (∑ d ∈ J, ∑ n ∈ X, ∑ e ∈ b.natAbs.divisors, M/e *
      ‖lone M a d e V (band x ε M D R e) (γ d) n‖) ≤ B*(C*M*N/x^(ε/5)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (by positivity))
  rw [← nsmul_eq_mul, ← sum_const]
  simp_rw [sum_comm (s:=X) (t:=b.natAbs.divisors)]
  rw [sum_comm (s:=J) (t:=b.natAbs.divisors)]
  refine sum_le_sum fun e he => ?_
  have he₀ : (0:ℝ) < e := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors he)
  simp only [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (h e he) (by positivity : 0 ≤ M/e)).trans_eq
  field_simp

lemma fixed_cost {x ε M N C D R B E : ℝ} {a b : ℤ} {J V X : Finset ℤ}
    {c : ℤ → ℤ × ℤ → ℂ} {i : Bool}
    (hx : 0 < x) (hm : 0 < M) (hn : 0 < N) (hc : 0 < C)
    (hd : 0 < D) (_hr : 0 < R) (he : 0 ≤ E)
    (hj : (J.card:ℝ) ≤ 4*D) (hv : (V.card:ℝ) ≤ 2*R) (hx' : (X.card:ℝ) ≤ 2*N)
    (hb : (b.natAbs.divisors.card:ℝ) ≤ B)
    (hs : ∀ e ∈ b.natAbs.divisors,
      ∑ d ∈ J, ∑ n ∈ X, ‖lone M a d e V (band x ε M D R e) (mask a c d) n‖ ≤
        C*e*N/x^(ε/5))
    (h : ∀ d ∈ J, ∀ n ∈ X,
      ‖batch i M a d b n V c‖ ≤ (V.card:ℝ)*E +
        ∑ e ∈ b.natAbs.divisors, M/e *
          ‖lone M a d e V (band x ε M D R e) (mask a c d) n‖) :
    ∑ d ∈ J, ∑ n ∈ X, ‖batch i M a d b n V c‖ ≤
      4*D*(2*N*(2*R*E)) + B*(C*M*N/x^(ε/5)) := by
  apply (sum_le_sum fun d hd' => sum_le_sum (h d hd')).trans
  simp only [sum_add_distrib]
  refine add_le_add ?_ (spectral_cost hx hm hn hc hb hs)
  simp only [sum_const, nsmul_eq_mul]
  gcongr

lemma outer_cost {M N D R B U : ℝ} {a : ℤ} {J V X : Finset ℤ}
    {c : ℤ → ℤ × ℤ → ℂ} {α : ℤ → ℂ} {i : Bool}
    (hd : 0 < D) (hr : 0 < R) (hn : 0 < N) (hb : 0 < B) (hu : 0 ≤ U)
    (hv : (V.card:ℝ) ≤ 2*R) (hx : (X.card:ℝ) ≤ 2*N)
    (hf : ∀ b ∈ V, ∀ d ∈ J, ∀ n ∈ X, ∀ u ∈ X,
      ‖flank a d b n u c α‖ ≤ B^3/(D*R))
    (hs : ∀ b ∈ V, ∑ d ∈ J, ∑ n ∈ X, ‖batch i M a d b n V c‖ ≤ U) :
    ‖mixedBlock i a M J {1} V (X ×ˢ X) (fun _ => 1) c α‖ ≤
      2*R*(2*N*(B^3/(D*R)*U)) := by
  rw [split_block]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hv (by positivity))
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun b h => ?_
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hx (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hs b h) (by positivity : 0 ≤ B^3/(D*R)))
    (Nat.cast_nonneg X.card))
  simp only [mul_sum]
  refine sum_le_sum fun d hd' => ?_
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun n hn' => ?_
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun u hu' => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hf b h d hd' n hn' u hu') (norm_nonneg _)

lemma ledger {M N D R C K B Y Z : ℝ}
    (hd : 0 < D) (hr : 0 < R) (hm : 0 < M) (hn : 0 < N)
    (hc : 0 < C) (hk : 0 < K) (hy : 0 < Y) (hz : 0 < Z)
    (he : B^5*Z ≤ M) (hs : B^4*Z ≤ Y) :
    D*(2*R*(2*N*(B^3/(D*R)*
      (4*D*(2*N*(2*R*(K*B^2/(D*R)))) + B*(C*M*N/Y))))) ≤
      (64*K+4*C)*(M*N^2)/Z := by
  calc
    _ = 64*K*N^2*B^5 + 4*C*M*N^2*B^4/Y := by field_simp; ring
    _ ≤ _ := by
      rw [le_div_iff₀ hz, add_mul]
      calc
        _ = 64*K*N^2*(B^5*Z) + 4*C*M*N^2*(B^4*Z)/Y := by ring
        _ ≤ 64*K*N^2*M + 4*C*M*N^2*Y/Y := by
          exact add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) hy.le)
        _ = _ := by rw [mul_div_cancel_right₀ _ hy.ne']; ring

structure Layout (x M D R B : ℝ) (J V : Finset ℤ) : Prop where
  hx : 16 ≤ x
  hm : 1 ≤ M
  hd : 1 ≤ D
  hr : 1 ≤ R
  hb : 1 ≤ B
  level : D*R ≤ x
  hj : J ⊆ positives (4*D)
  low : ∀ d ∈ J, D ≤ (d:ℝ)
  mid : ∀ y ∈ V, central R y
  cost : ∀ m : ℕ, 0 < m → (m:ℝ) ≤ x^8 → (m.divisors.card:ℝ) ≤ B

lemma zero_central_card {R : ℝ} {V : Finset ℤ} (hr : 0 < R) (h : ∀ y ∈ V, central R y) :
    (V.card:ℝ) ≤ 2*R := by
  have hs : V ⊆ positives (2*R) := by
    intro y hy
    have hp := (central_natAbs hr (h y hy)).1
    have hh := Nat.le_floor (central_natAbs hr (h y hy)).2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  rw [pos_card]
  exact Nat.floor_le (by positivity)

namespace Layout
variable {x M D R B : ℝ} {J V : Finset ℤ}
variable (g : Layout x M D R B J V)

include g

lemma positive_d {d : ℤ} (hd : d ∈ J) : 0 < d := by
  exact_mod_cast (zero_lt_one.trans_le (g.hd.trans (g.low _ hd)))

lemma positive_v {b : ℤ} (hb : b ∈ V) : 0 < b :=
  (central_natAbs (zero_lt_one.trans_le g.hr) (g.mid _ hb)).1

lemma arch {d y : ℤ} (hd : d ∈ J) (hy : y ∈ V) :
    D*R ≤ ((d*y).natAbs:ℝ) ∧ ((d*y).natAbs:ℝ) ≤ 8*(D*R) := by
  have hd₀ := zero_lt_one.trans_le g.hd
  have hr₀ := zero_lt_one.trans_le g.hr
  have hu : (d:ℝ) ≤ 4*D := by
    have h₁ : d ≤ (⌊4*D⌋₊:ℤ) := (mem_Icc.mp (g.hj hd)).2
    exact (show (d:ℝ) ≤ (⌊4*D⌋₊:ℝ) by exact_mod_cast h₁).trans (Nat.floor_le (by positivity))
  have hy' := g.mid _ hy
  have hp := mul_pos (g.positive_d hd) (g.positive_v hy)
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg hp.le, Int.cast_mul]
  exact ⟨mul_le_mul (g.low _ hd) hy'.1 hr₀.le (hd₀.le.trans (g.low _ hd)),
    (mul_le_mul hu hy'.2 (hr₀.le.trans hy'.1) (by positivity)).trans_eq (by ring)⟩

lemma safe : 8*(D*R)*(2*R) ≤ x^8 := by
  have hx := g.hx
  have hx₁ : 1 ≤ x := by linarith
  have hr₀ := zero_lt_one.trans_le g.hr
  have hr : R ≤ x := (le_mul_of_one_le_left hr₀.le g.hd).trans g.level
  calc
    _ ≤ 8*x*(2*x) := mul_le_mul (mul_le_mul_of_nonneg_left g.level (by norm_num))
      (mul_le_mul_of_nonneg_left hr (by norm_num)) (by positivity) (by positivity)
    _ = 16*x^2 := by ring
    _ ≤ x*x^2 := by gcongr
    _ = x^3 := by ring
    _ ≤ x^8 := pow_le_pow_right₀ hx₁ (by decide)

lemma product_budget {d y b : ℤ} (hd : d ∈ J) (hy : y ∈ V) (hb : b ∈ V) :
    (((d*y).natAbs*b.natAbs:ℕ):ℝ) ≤ x^8 := by
  have hd₀ := zero_lt_one.trans_le g.hd
  have hr₀ := zero_lt_one.trans_le g.hr
  rw [Nat.cast_mul]
  exact (mul_le_mul (g.arch hd hy).2 (central_natAbs hr₀ (g.mid _ hb)).2
    (Nat.cast_nonneg _) (by positivity)).trans g.safe

lemma divisor_budget {b : ℤ} (hb : b ∈ V) : (b.natAbs.divisors.card:ℝ) ≤ B := by
  have ht := one_le_mul_of_one_le_of_one_le g.hd g.hr
  have h := (central_natAbs (zero_lt_one.trans_le g.hr) (g.mid _ hb)).2
  exact g.cost _ (Int.natAbs_pos.mpr (g.positive_v hb).ne')
    (h.trans ((le_mul_of_one_le_left (by linarith [g.hr] : 0 ≤ 2*R)
      (by linarith : 1 ≤ 8*(D*R))).trans g.safe))

lemma modulus_budget {d y : ℤ} (hd : d ∈ J) (hy : y ∈ V) :
    ((d*y).natAbs.divisors.card:ℝ) ≤ B := by
  have hp := mul_pos (g.positive_d hd) (g.positive_v hy)
  have hq := g.arch hd hy
  have ht : 1 ≤ D*R := one_le_mul_of_one_le_of_one_le g.hd g.hr
  exact g.cost _ (Int.natAbs_pos.mpr hp.ne') (hq.2.trans
    ((le_mul_of_one_le_right (by linarith : 0 ≤ 8*(D*R))
      (by linarith [g.hr] : 1 ≤ 2*R)).trans g.safe))

lemma cut {d y : ℤ} (hd : d ∈ J) (hy : y ∈ V) (e : ℕ) (ε : ℝ) :
    (e:ℝ)*(d*y).natAbs*x^(ε/100) ≤ ((depth x ε M D R e:ℝ)+1)*M := by
  have hm := zero_lt_one.trans_le g.hm
  have hx : 0 < x := by linarith [g.hx]
  have hv : 1 ≤ D*R := one_le_mul_of_one_le_of_one_le g.hd g.hr
  have hu := Nat.lt_floor_add_one (16*(e:ℝ)*D*R*x^(ε/100)/M)
  apply le_trans _ ((div_lt_iff₀ hm).mp hu).le
  have hz : ((d*y).natAbs:ℝ) ≤ 16*(D*R) := (g.arch hd hy).2.trans (by linarith)
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg e))
    (by positivity : 0 ≤ x^(ε/100))).trans_eq (by ring)

end Layout

lemma batch_error {x ε M D R B C K : ℝ} {J V : Finset ℤ}
    {a d b : ℤ} {c : ℤ → ℤ × ℤ → ℂ}
    (g : Layout x M D R B J V) (hc : 0 < C) (hk : 0 < K)
    (h : StripLaw x (ε/100) M C)
    (hu : ∀ m : ℕ, 0 < m →
      ‖allUnits M m - principalMass M m‖ ≤ K*m.divisors.card)
    (hd : d ∈ J) (hb : b ∈ V) (hw : ∀ y ∈ V, ‖c d (1,y)‖ ≤ 1)
    (i : Bool) (n : ℤ) :
    ‖batch i M a d b n V c‖ ≤ (V.card:ℝ)*((C+K)*B^2/(D*R)) +
      ∑ e ∈ b.natAbs.divisors, M/e *
        ‖lone M a d e V (band x ε M D R e) (mask a c d) n‖ := by
  have hx₁ : 1 ≤ x := by linarith [g.hx]
  have ht := mul_pos (zero_lt_one.trans_le g.hd) (zero_lt_one.trans_le g.hr)
  refine batch_pay (zero_le_one.trans g.hm) (g.positive_d hd) (fun _ => g.positive_v) ?_
  intro y hy
  have hp := mul_pos (g.positive_d hd) (g.positive_v hy)
  have hq := Int.natAbs_pos.mpr hp.ne'
  have hm := Nat.mul_pos hq (Int.natAbs_pos.mpr (g.positive_v hb).ne')
  have hl := g.product_budget hd hy hb
  refine masked_charge hc hk ht g.hb (g.level.trans (le_self_pow₀ hx₁ (by decide : 10 ≠ 0)))
    hp (g.positive_v hb) (g.arch hd hy).1 (g.modulus_budget hd hy) (g.divisor_budget hb)
    (g.cost _ hm hl) (hu _ hm) h (hw y hy) ?_ (fun e _ => g.cut hd hy e ε) i
  intro e he
  rw [mul_comm]
  rw [Nat.cast_mul] at hl
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (Nat.le_of_dvd (Int.natAbs_pos.mpr (g.positive_v hb).ne')
      (Nat.dvd_of_mem_divisors he))) (Nat.cast_nonneg _)).trans hl

lemma absorb {x ε M N D : ℝ} (hx : 1 ≤ x) (hε : 0 < ε)
    (hn : 1 ≤ N) (hd : 1 ≤ D) (hmn : M*N = x) (hl : N*D ≤ x^(1-5*ε)) :
    (x^(ε/100/32))^5*x^(ε/100/4) ≤ M ∧
    (x^(ε/100/32))^4*x^(ε/100/4) ≤ x^(ε/5) := by
  have hx₀ := zero_lt_one.trans_le hx
  have hN := zero_lt_one.trans_le hn
  constructor
  · have hm : x^(5*ε) ≤ M := by
      apply le_of_mul_le_mul_right _ hN
      rw [hmn]
      apply (mul_le_mul_of_nonneg_left
        ((le_mul_of_one_le_right hN.le hd).trans hl) (by positivity : 0 ≤ x^(5*ε))).trans_eq
      rw [← Real.rpow_add hx₀, show 5*ε+(1-5*ε)=1 by ring, Real.rpow_one]
    apply le_trans _ hm
    rw [← Real.rpow_mul_natCast hx₀.le, ← Real.rpow_add hx₀]
    apply Real.rpow_le_rpow_of_exponent_le hx
    push_cast
    linarith
  rw [← Real.rpow_mul_natCast hx₀.le, ← Real.rpow_add hx₀]
  apply Real.rpow_le_rpow_of_exponent_le hx
  push_cast
  linarith

set_option maxHeartbeats 950000 in
lemma uniform_cell {x ε M N D R B A K C : ℝ} {J V X : Finset ℤ}
    {a : ℤ} {c : ℤ → ℤ × ℤ → ℂ} {α : ℤ → ℂ}
    (g : Layout x M D R B J V) (hn : 1 ≤ N)
    (ha : 0 < A) (hk : 0 < K) (hc : 0 < C)
    (h : StripLaw x (ε/100) M A)
    (hu : ∀ m : ℕ, 0 < m →
      ‖allUnits M m - principalMass M m‖ ≤ K*m.divisors.card)
    (hw : ∀ d ∈ J, ∀ y ∈ V, ‖c d (1,y)‖ ≤ 1)
    (hα : ∀ n ∈ X, ‖α n‖ ≤ B) (hX : ∀ n ∈ X, central N n)
    (hs : ∀ e : ℕ, 0 < e → (e:ℝ) ≤ 2*R →
      ∑ d ∈ J, ∑ n ∈ X, ‖lone M a d e V (band x ε M D R e) (mask a c d) n‖ ≤
        C*e*N/x^(ε/5))
    (h₁ : B^5*x^(ε/100/4) ≤ M) (h₂ : B^4*x^(ε/100/4) ≤ x^(ε/5))
    (i : Bool) :
    D*‖mixedBlock i a M J {1} V (X ×ˢ X) (fun _ => 1) c α‖ ≤
      (64*(A+K)+4*C)*(M*N^2)/x^(ε/100/4) := by
  have hd := zero_lt_one.trans_le g.hd
  have hr := zero_lt_one.trans_le g.hr
  have hx : 0 < x := by linarith [g.hx]
  have hn₀ := zero_lt_one.trans_le hn
  have hm := zero_lt_one.trans_le g.hm
  have hb := zero_lt_one.trans_le g.hb
  have hv := zero_central_card hr g.mid
  have hX' := zero_central_card hn₀ hX
  have hj : (J.card:ℝ) ≤ 4*D := by
    apply (Nat.cast_le.mpr (card_le_card g.hj)).trans
    rw [pos_card]
    exact Nat.floor_le (by positivity)
  apply le_trans _ (ledger hd hr hm hn₀ hc (add_pos ha hk)
    (by positivity) (by positivity) h₁ h₂)
  apply mul_le_mul_of_nonneg_left _ hd.le
  refine outer_cost hd hr hn₀ hb (by positivity) hv hX' ?_ ?_
  · intro b hb' d hd' n hn' u hu'
    exact flank_bound (mul_pos hd hr) (mul_pos (g.positive_d hd') (g.positive_v hb'))
      (g.arch hd' hb').1 (g.modulus_budget hd' hb') (hw d hd' b hb')
      (hα n hn') (hα u hu')
  intro b hb'
  refine fixed_cost hx hm hn₀ hc hd hr (by positivity) hj hv hX'
    (g.divisor_budget hb') ?_ ?_
  · intro e he
    exact hs e (Nat.pos_of_mem_divisors he) ((Nat.cast_le.mpr
      (Nat.le_of_dvd (Int.natAbs_pos.mpr (g.positive_v hb').ne')
        (Nat.dvd_of_mem_divisors he))).trans (central_natAbs hr (g.mid _ hb')).2)
  intro d hd' n _
  exact batch_error g ha hk h hu hd' hb' (hw d hd') i n

set_option maxHeartbeats 750000 in
theorem mixed_of_lone {a : ℤ} {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (h : LoneSaving a ε) : MixedSaving a ε := by
  obtain ⟨C,hC,hcol⟩ := h
  obtain ⟨A,hA,hstrip⟩ := mixed_strip (show 0 < ε/100 by positivity)
  obtain ⟨K,hK,hunit⟩ := allUnits_integral
  refine ⟨64*(A+K)+4*C,by positivity,?_⟩
  filter_upwards [hcol, eventually_ge_atTop (16:ℝ),
    mixed_divisors (show 0 < ε/100 by positivity)] with x hh hx hcost
  intro M N R D J V X c α hmn hm hn hd hr h₁ h₂ h₃ h₄ h₅ hj hj' hv hX hw hα i
  let B := x^(ε/100/32)
  have hx₁ : 1 ≤ x := by linarith
  have hB : 1 ≤ B := Real.one_le_rpow hx₁ (by positivity)
  have hlevel : D*R ≤ x := h₄.trans ((Real.rpow_le_rpow_of_exponent_le hx₁
    (by linarith : 11/21+ε/10 ≤ 1)).trans_eq (Real.rpow_one _))
  have g : Layout x M D R B J V := ⟨hx,hm,hd,hr,hB,hlevel,hj,hj',hv,hcost⟩
  have hw' : ∀ d ∈ J, ∀ y ∈ V, ‖c d (1,y)‖ ≤ 1 :=
    fun d hd' y hy => hw d hd' (1,y) (mem_product.mpr ⟨mem_singleton_self _,hy⟩)
  have hs := hh hmn hm hn hd hr h₁ h₂ h₃ h₄ h₅ hj hj' hv hX
    (mask a c) (fun d hd' y hy => mask_bound (hw' d hd' y hy))
  obtain ⟨h₆,h₇⟩ := absorb hx₁ hε hn hd hmn h₂
  refine uniform_cell g hn hA hK hC ?_ ?_ hw' hα hX hs h₆ h₇ i
  · intro a' n' q b H iq ib ha' hn' hu hh'
    exact hstrip hx₁ hm ha' hn' hu hh'
  intro m hpos
  let _ : NeZero m := ⟨hpos.ne'⟩
  exact hunit (zero_lt_one.trans_le hm)

end
end MaynardReduction.FactorRow.SmallRow.Zhang
