import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleCRT
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PhaseLaw
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/- Section 18. Switch the modulus of the positive difference term
c - d n, including the coprimality restriction on q and the small
archimedean factor from reciprocity. The switch is an involution on
the original support, without relaxing either of its moving endpoints. -/
namespace MaynardReduction.TripleCRT
open Finset FactorRow
open scoped Classical
noncomputable section

structure Entry where
  e : ℕ
  n : ℕ
  h : ℤ

def Live (c k d e n : ℕ) : Prop :=
  c.Coprime (k*e) ∧ c.Coprime (d*n) ∧ (d*n).Coprime (k*e) ∧ d*n ≡ c [MOD k*e]

def row (c k d : ℕ) [NeZero c] (a : ℤ) (i : Entry) : ℂ :=
  if Live c k d i.e i.n then recip c a i.h (k*i.e) d i.n else 0

def correction (a h : ℤ) (q c : ℕ) : ℂ := circle (((a*h:ℤ):ℝ) / ((q:ℝ) * c))

theorem correction_le (a h : ℤ) (q c : ℕ) :
    ‖correction a h q c - 1‖ ≤ 2 * Real.pi * |(a:ℝ) * h| / ((q:ℝ) * c) := by
  unfold correction circle
  rw [mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
    abs_div, Int.cast_mul, abs_of_nonneg (by positivity : 0 ≤ (q:ℝ) * c), mul_div_assoc]

theorem circle_add (x y : ℝ) : circle (x+y) = circle x * circle y := by
  unfold circle
  rw [mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

set_option maxHeartbeats 800000 in
theorem reciprocity {q c d n r e : ℕ} [NeZero c] (hq : 0 < q) (hcq : c.Coprime q)
    (hcd : c.Coprime (d*n)) (heq : q * (r*e) + d*n = c) (a h : ℤ) :
    exponential (a*h) c q = correction a h q c * recip c a h (r*e) d n := by
  have hcq' : IsCoprime (c:ℤ) (q:ℤ) := by
    simpa only [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast] using hcq
  obtain ⟨u,v,hu⟩ := hcq'
  have hqv : (v:ZMod c) * (q:ZMod c) = 1 := by
    have h := congrArg (fun z : ℤ => (z:ZMod c)) hu
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,
      mul_zero,zero_add,Int.cast_one] using h
  have hs : ((d*n:ℕ):ZMod c) = -((q:ZMod c) * ((r*e:ℕ):ZMod c)) := by
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm,← Nat.cast_mul,← Nat.cast_add,heq,ZMod.natCast_self]
  have he : ((a*h*(-v):ℤ):ZMod c) =
      (((a*h:ℤ):ZMod c) * ((r*e:ℕ):ZMod c)) * ((d*n:ℕ):ZMod c)⁻¹ := by
    have hi := (ZMod.isUnit_iff_coprime _ c).mpr hcd.symm
    apply hi.mul_right_cancel
    rw [mul_assoc _ ((d*n:ℕ):ZMod c)⁻¹ ((d*n:ℕ):ZMod c), ZMod.inv_mul_of_unit _ hi, mul_one,
      Int.cast_mul (a*h) (-v), Int.cast_neg, hs]
    calc
      _ = ((a*h:ℤ):ZMod c) * ((r*e:ℕ):ZMod c) * ((v:ZMod c)*(q:ZMod c)) := by ring
      _ = _ := by rw [hqv,mul_one]
  have ht : recip c a h (r*e) d n = circle (((a*h*(-v):ℤ):ℝ) / (c:ℝ)) := by
    rw [recip,← he,ZMod.stdAddChar_coe]
    unfold circle
    push_cast
    ring_nf
  have hx := exponential_repr (show 0 < (q:ℤ) by exact_mod_cast hq) hu (a*h)
  rw [Int.natAbs_natCast] at hx
  rw [hx,ht,correction,← circle_add]
  apply congrArg circle
  have hqR : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hcR : (0:ℝ) < c := Nat.cast_pos.mpr (NeZero.pos c)
  have huR : (u:ℝ) * c + v * (q:ℝ) = 1 := by exact_mod_cast hu
  push_cast
  field_simp
  linear_combination (a:ℝ) * h * huR

def mate (g c d e n q : ℕ) := g * ((c-d*n) / (q*e))

theorem mate_spec {q c d e n g : ℕ} (_hq : 0 < q) (he : 0 < e)
    (hg : 0 < g) (hdiv : g ∣ q) (hlt : d*n < c) (hl : Live c q d e n) :
    0 < mate g c d e n q ∧ mate g c d e n q ≤ c ∧
    g ∣ mate g c d e n q ∧ Live c (mate g c d e n q) d e n ∧
    mate g c d e n (mate g c d e n q) = q ∧ q * (((c-d*n) / (q*e))*e) + d*n = c := by
  have hd := (Nat.modEq_iff_dvd' hlt.le).mp hl.2.2.2
  let u := (c-d*n) / (q*e)
  have hu : q*e*u = c-d*n := Nat.mul_div_cancel' hd
  have hu' : 0 < u := Nat.pos_of_ne_zero (fun h => by
    rw [h,mul_zero] at hu
    exact (Nat.sub_pos_of_lt hlt).ne hu)
  have hk : 0 < mate g c d e n q := Nat.mul_pos hg hu'
  have hm : (mate g c d e n q * e) * (q/g) = c-d*n := by
    calc
      _ = (q/g*g) * e * u := by unfold mate u; ring
      _ = _ := by rw [Nat.div_mul_cancel hdiv,hu]
  have hw : mate g c d e n q * e ∣ c-d*n := ⟨q/g,hm.symm⟩
  refine ⟨hk,?_,dvd_mul_right _ _,?_,?_,?_⟩
  · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt)
      (dvd_trans (dvd_mul_right _ _) hw)).trans (Nat.sub_le _ _)
  · exact ⟨((Nat.coprime_self_sub_right hlt.le).mpr hl.2.1).coprime_dvd_right hw,hl.2.1,
      ((Nat.coprime_sub_self_right hlt.le).mpr hl.2.1.symm).coprime_dvd_right hw,
      (Nat.modEq_iff_dvd' hlt.le).mpr hw⟩
  · have ht : (c-d*n) / (mate g c d e n q * e) = q/g := by
      calc
        _ = ((mate g c d e n q * e) * (q/g)) / (mate g c d e n q * e) :=
          congrArg (fun z => z / (mate g c d e n q * e)) hm.symm
        _ = _ := Nat.mul_div_cancel_left _ (Nat.mul_pos hk he)
    exact (congrArg (fun z => g*z) ht).trans (Nat.mul_div_cancel' hdiv)
  · change q * (u*e) + d*n = c
    rw [show q * (u*e) = q*e*u by ring,hu,Nat.sub_add_cancel hlt.le]

theorem recip_scale {c g : ℕ} [NeZero c] {a : ℤ} (ha : g ∣ a.natAbs)
    (h : ℤ) (u e d n : ℕ) :
    recip c (a/(g:ℤ)) h (g*u*e) d n = recip c a h (u*e) d n := by
  have ht : (a/(g:ℤ)) * h * ((g*u*e:ℕ):ℤ) = a * h * ((u*e:ℕ):ℤ) := by
    push_cast
    calc
      _ = (a/(g:ℤ) * (g:ℤ)) * h * ((u:ℤ) * e) := by ring
      _ = _ := by rw [Int.ediv_mul_cancel (Int.natCast_dvd.mpr ha)]
  have ht' := congrArg (fun z : ℤ => (z:ZMod c)) ht
  unfold recip
  simp only [Int.cast_mul,Int.cast_natCast,Nat.cast_mul] at ht' ⊢
  rw [ht']

set_option maxHeartbeats 900000 in
theorem switch_g {c d e n g X : ℕ} [NeZero c] {a : ℤ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, 0 < q) (he : 0 < e) (hg : 0 < g) (hga : g ∣ a.natAbs)
    (hlt : d*n < c) (hc : c ≤ X) (h : ℤ) (W : ℕ → ℂ) :
    (∑ q ∈ Q.filter (fun q => g ∣ q ∧ Live c q d e n),
        W q * exponential (a*h) c q) =
    ∑ k ∈ (Icc 1 X).filter (fun k : ℕ => g ∣ k ∧ mate g c d e n k ∈ Q),
      W (mate g c d e n k) * correction a h (mate g c d e n k) c *
        row c k d (a/(g:ℤ)) ⟨e,n,h⟩ := by
  simp only [row,mul_ite,mul_zero]
  rw [← sum_filter]
  refine sum_bij' (fun q _ => mate g c d e n q) (fun k _ => mate g c d e n k) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hq',hdiv,hl⟩ := mem_filter.mp hq
    obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := mate_spec (hQ _ hq') he hg hdiv hlt hl
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_Icc.mpr ⟨h₁,h₂.trans hc⟩,h₃,h₅.symm ▸ hq'⟩,h₄⟩
  · intro k hk
    obtain ⟨hk',hl⟩ := mem_filter.mp hk
    obtain ⟨hb,hdiv,hkQ⟩ := mem_filter.mp hk'
    have ht := mate_spec (mem_Icc.mp hb).1 he hg hdiv hlt hl
    exact mem_filter.mpr ⟨hkQ,ht.2.2.1,ht.2.2.2.1⟩
  · intro q hq
    obtain ⟨hq',hdiv,hl⟩ := mem_filter.mp hq
    exact (mate_spec (hQ _ hq') he hg hdiv hlt hl).2.2.2.2.1
  · intro k hk
    obtain ⟨hk',hl⟩ := mem_filter.mp hk
    obtain ⟨hb,hdiv,_⟩ := mem_filter.mp hk'
    exact (mate_spec (mem_Icc.mp hb).1 he hg hdiv hlt hl).2.2.2.2.1
  · intro q hq
    obtain ⟨hq',hdiv,hl⟩ := mem_filter.mp hq
    have ht := (mate_spec (hQ _ hq') he hg hdiv hlt hl).2.2.2.2
    rw [ht.1, reciprocity (hQ _ hq') hl.1.coprime_mul_right_right hl.2.1 ht.2]
    unfold mate
    rw [recip_scale hga, mul_assoc]

theorem moebius_mask {a : ℤ} (ha : a ≠ 0) (q : ℕ) :
    (if q.Coprime a.natAbs then (1:ℂ) else 0) =
      ∑ g ∈ a.natAbs.divisors, if g ∣ q then (ArithmeticFunction.moebius g:ℂ) else 0 := by
  have hp := Int.natAbs_ne_zero.mpr ha
  have hp' := (Nat.gcd_pos_of_pos_right q (Nat.pos_of_ne_zero hp)).ne'
  have he : (a.natAbs.divisors.filter fun g => g ∣ q) = (Nat.gcd q a.natAbs).divisors := by
    ext g
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,hp,hp',ne_eq,not_false_eq_true,
      true_and,and_comm]
  rw [← sum_filter,he,← Int.cast_sum,← ArithmeticFunction.coe_zeta_mul_apply,
    ArithmeticFunction.coe_zeta_mul_moebius,ArithmeticFunction.one_apply]
  by_cases h : Nat.gcd q a.natAbs = 1 <;> simp [Nat.Coprime,h]

set_option maxHeartbeats 1000000 in
theorem switch_modulus {c d e n X : ℕ} [NeZero c] {a : ℤ} {Q : Finset ℕ}
    (ha : a ≠ 0) (hQ : ∀ q ∈ Q, 0 < q) (he : 0 < e)
    (hlt : d*n < c) (hc : c ≤ X) (h : ℤ) (W : ℕ → ℂ) :
    (∑ q ∈ Q.filter (fun q => q.Coprime a.natAbs ∧ Live c q d e n),
        W q * exponential (a*h) c q) =
    ∑ g ∈ a.natAbs.divisors, (ArithmeticFunction.moebius g:ℂ) *
      ∑ k ∈ (Icc 1 X).filter (fun k : ℕ => g ∣ k ∧ mate g c d e n k ∈ Q),
        W (mate g c d e n k) * correction a h (mate g c d e n k) c *
          row c k d (a/(g:ℤ)) ⟨e,n,h⟩ := by
  trans ∑ g ∈ a.natAbs.divisors, (ArithmeticFunction.moebius g:ℂ) *
      ∑ q ∈ Q.filter (fun q => g ∣ q ∧ Live c q d e n),
        W q * exponential (a*h) c q
  · simp_rw [sum_filter,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    by_cases hl : Live c q d e n
    · have hq := congrArg (fun u : ℂ => u * (W q * exponential (a*h) c q)) (moebius_mask ha q)
      simpa only [hl,and_true,sum_mul,ite_mul,mul_ite,one_mul,zero_mul,mul_zero] using hq
    · simp [hl]
  · apply sum_congr rfl
    intro g hg
    have hga := Nat.dvd_of_mem_divisors hg
    have hp := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (Int.natAbs_ne_zero.mpr ha) hga)
    rw [switch_g hQ he hp hga hlt hc]

end
end MaynardReduction.TripleCRT
