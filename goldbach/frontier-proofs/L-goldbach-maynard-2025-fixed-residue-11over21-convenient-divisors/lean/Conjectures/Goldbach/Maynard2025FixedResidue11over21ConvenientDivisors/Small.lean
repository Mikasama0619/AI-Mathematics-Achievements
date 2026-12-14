import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Reduction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace MaynardReduction
open Finset Filter Real
noncomputable section
open scoped Classical

def residue (a : ℤ) (q : ℕ) := (Int.emod a q).natAbs

theorem residue_ok {a : ℤ} {q : ℕ} (hq : 0 < q) (ha : Nat.Coprime q a.natAbs) :
    residue a q < q ∧ Nat.Coprime (residue a q) q := by
  have hp : 0 < (q : ℤ) := by exact_mod_cast hq
  constructor
  · have hlt := Int.emod_lt_of_pos a hp
    have hn := Int.emod_nonneg a hp.ne'
    change Int.emod a q < (q : ℤ) at hlt
    change 0 ≤ Int.emod a q at hn
    unfold residue
    change (Int.emod a q).natAbs < q
    omega
  · have h := Int.gcd_emod a q
    simp only [Int.gcd_eq_natAbs,Int.natAbs_natCast] at h
    exact h.trans ha.symm

def AP (x : ℝ) (q c : ℕ) :=
  ((Icc 1 ⌊x⌋₊).filter fun p : ℕ => p.Prime ∧ Nat.mod p q = c).card

def count (a : ℤ) (x : ℝ) (q : ℕ) :=
  ((Icc 1 ⌊x⌋₊).filter fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ (p : ℤ) - a).card

def total (x : ℝ) := ((Icc 1 ⌊x⌋₊).filter Nat.Prime).card

theorem count_eq (a : ℤ) (x : ℝ) {q : ℕ} (hq : 0 < q) :
    count a x q = AP x q (residue a q) := by
  unfold count AP
  congr 1
  ext p
  simp only [mem_filter]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [← Int.modEq_iff_dvd]
  have hp : 0 < (q : ℤ) := by exact_mod_cast hq
  have hn := Int.emod_nonneg a hp.ne'
  unfold Int.ModEq residue
  rw [← Int.natCast_emod]
  change 0 ≤ Int.emod a q at hn
  change Int.emod a q = ((Nat.mod p q : ℕ) : ℤ) ↔ Nat.mod p q = (Int.emod a q).natAbs
  omega

theorem total_eq (x : ℝ) : total x = AP x 1 0 := by
  unfold total AP
  congr 1
  ext p
  simp only [mem_filter, show Nat.mod p 1 = 0 from Nat.mod_one p, and_true]

def error (a : ℤ) (x : ℝ) (q : ℕ) : ℝ :=
  |(count a x q : ℝ) - total x / (q.totient : ℝ)|

def price (a : ℤ) (x : ℝ) (q : ℕ) : ℝ :=
  if Nat.Coprime q a.natAbs then q.totient * error a x q else 0

def Controls (x L : ℝ) (E : ℕ → ℝ) : Prop :=
  ∀ q c : ℕ, c < q → Nat.Coprime c q →
    |(AP x q c : ℝ) - L / (q.totient : ℝ)| ≤ E q

theorem price_nonneg (a : ℤ) (x : ℝ) (q : ℕ) : 0 ≤ price a x q := by
  unfold price error
  split <;> positivity

theorem price_le (a : ℤ) {x L Q : ℝ} {E : ℕ → ℝ}
    (hc : Controls x L E) (he : ∀ q, 0 ≤ E q)
    {q : ℕ} (hp : 0 < q) (hu : (q : ℝ) ≤ 2*Q) :
    price a x q ≤ 2*Q*E q + E 1 := by
  have h1 := hc 1 0 (by decide) (Nat.coprime_one_right 0)
  rw [← total_eq, Nat.totient_one, Nat.cast_one, div_one] at h1
  have hq : 0 ≤ 2*Q := (Nat.cast_nonneg q).trans hu
  unfold price
  split
  next ha =>
    obtain ⟨ht,hr⟩ := residue_ok hp ha
    have h := hc q _ ht hr
    rw [← count_eq a x hp] at h
    have ht0 : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp
    have htle : (q.totient : ℝ) ≤ 2*Q := (Nat.cast_le.mpr (Nat.totient_le q)).trans hu
    unfold error
    refine le_trans (b := (q.totient : ℝ)*E q + E 1) ?_
      (add_le_add (mul_le_mul_of_nonneg_right htle (he q)) le_rfl)
    rw [show (count a x q : ℝ) - total x / (q.totient : ℝ) =
        (count a x q - L / (q.totient : ℝ)) - (total x - L) / (q.totient : ℝ) by ring]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) ht0.le).trans ?_
    rw [abs_div, abs_of_pos ht0, mul_add, mul_div_cancel₀ _ ht0.ne']
    exact add_le_add (mul_le_mul_of_nonneg_left h ht0.le) h1
  next => exact add_nonneg (mul_nonneg hq (he q)) (he 1)

def window (Q : ℝ) := Icc ⌊Q⌋₊ ⌊2*Q⌋₊

theorem sum_price (a : ℤ) {x L Q : ℝ} {E : ℕ → ℝ}
    (hc : Controls x L E) (he : ∀ q, 0 ≤ E q)
    {D : ℕ} (hq : 1 ≤ Q) (hD : ⌊2*Q⌋₊ ≤ D) :
    ∑ q ∈ window Q, price a x q ≤ 4*Q * ∑ q ∈ Icc 1 D, E q := by
  have hl : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by simpa using hq)
  have h2 : 1 ≤ ⌊2*Q⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hs : window Q ⊆ Icc 1 D := Icc_subset_Icc hl hD
  have hu : (⌊2*Q⌋₊ : ℝ) ≤ 2*Q := Nat.floor_le (by linarith)
  have hcard : ((window Q).card : ℝ) ≤ 2*Q := by
    refine le_trans (Nat.cast_le.mpr ?_) hu
    rw [window, Nat.card_Icc]
    omega
  have h1 : E 1 ≤ ∑ q ∈ Icc 1 D, E q :=
    single_le_sum (f := E) (fun i _ => he i) (mem_Icc.mpr ⟨le_rfl,h2.trans hD⟩)
  calc
    _ ≤ ∑ q ∈ window Q, (2*Q*E q + E 1) := by
      refine sum_le_sum fun q hm => price_le a hc he (mem_Icc.mp (hs hm)).1 ?_
      exact (Nat.cast_le.mpr (mem_Icc.mp hm).2).trans hu
    _ = 2*Q * (∑ q ∈ window Q, E q) + ((window Q).card : ℝ)*E 1 := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ 2*Q * (∑ q ∈ Icc 1 D, E q) + 2*Q*(∑ q ∈ Icc 1 D, E q) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => he q)) (by linarith))
        (mul_le_mul hcard h1 (he _) (by linarith))
    _ = _ := by ring

def GoodWindow (a : ℤ) (δ A x Q : ℝ) : Prop :=
  ∃ B ⊆ window Q, (B.card : ℝ) ≤ 18*δ*Q ∧
    ∀ q ∈ window Q, q ∉ B → Nat.Coprime q a.natAbs →
      error a x q ≤ x / ((q.totient : ℝ) * (log x)^A)

theorem good_of_sum {a : ℤ} {δ A x Q : ℝ} {F : Finset ℕ}
    (hx : 1 < x) (hq : 1 ≤ Q)
    (hf : (F.card : ℝ) ≤ (88/5)*δ*Q)
    (hs : ∑ q ∈ window Q \ F, price a x q ≤ 2/5*δ*Q*(x/(log x)^A)) :
    GoodWindow a δ A x Q := by
  have hl := log_pos hx
  have hx0 : 0 < x := by linarith
  obtain ⟨B,hB,hc,h⟩ := budget _ F δ Q _ _ (by positivity)
    (fun q _ => price_nonneg a x q) hf hs
  refine ⟨B,hB,hc,?_⟩
  intro q hm hb ha
  have hh := h q hm hb
  rw [price, ite_eq_left ha] at hh
  have hp : 0 < q := (show 1 ≤ ⌊Q⌋₊ from Nat.le_floor (by simpa using hq)).trans
    (mem_Icc.mp hm).1
  have ht : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp
  rw [mul_comm (q.totient : ℝ), div_mul_eq_div_div]
  exact (le_div_iff₀' ht).mpr hh

def MeanInput (E : ℝ → ℕ → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    ∑ q ∈ Icc 1 ⌊x ^ (999/2000 : ℝ)⌋₊, E x q ≤ C*x*(log x)^(-A)

theorem small_window (a : ℤ) {δ A : ℝ} (hd : 0 < δ) (ha : 0 < A)
    {L : ℝ → ℝ} {E : ℝ → ℕ → ℝ}
    (hc : ∀ x, 0 ≤ x → Controls x (L x) (E x))
    (he : ∀ x q, 0 ≤ E x q) (hbv : MeanInput E) :
    ∀ᶠ x : ℝ in atTop, ∀ Q : ℝ, 1 ≤ Q → Q ≤ x ^ (499/1000 : ℝ) →
      GoodWindow a δ A x Q := by
  obtain ⟨C,hC,h⟩ := hbv (A+1) (by linarith)
  filter_upwards [h,eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2000)).eventually (eventually_ge_atTop 2),
    tendsto_log_atTop.eventually (eventually_ge_atTop (10*C/δ))] with x hsum hx hr hl
  intro Q hq hupper
  have hx0 : 0 < x := by linarith
  have hlog := log_pos hx
  have hq0 : 0 < Q := by linarith
  have hD : 2*Q ≤ x ^ (999/2000 : ℝ) := by
    rw [show (999/2000:ℝ) = 1/2000 + 499/1000 by norm_num, Real.rpow_add hx0]
    exact mul_le_mul hr hupper hq0.le (by positivity)
  refine good_of_sum (F := ∅) hx hq (by simp; positivity) ?_
  rw [sdiff_empty]
  refine (sum_price a (hc x hx0.le) (he x) hq (Nat.floor_mono hD)).trans ?_
  refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 4*Q)).trans ?_
  rw [Real.rpow_neg hlog.le, Real.rpow_add hlog, Real.rpow_one]
  have hcost := (div_le_iff₀ hd).mp hl
  have hpow := Real.rpow_pos_of_pos hlog A
  field_simp
  nlinarith

end
end MaynardReduction
