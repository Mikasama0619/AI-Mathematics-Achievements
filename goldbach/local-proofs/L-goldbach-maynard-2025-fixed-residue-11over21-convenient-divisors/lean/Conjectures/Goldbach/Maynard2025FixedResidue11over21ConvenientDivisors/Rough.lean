import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace MaynardReduction
open Finset

def Convenient (q : ℕ) (A B : ℝ) : Prop :=
  ∃ d ∈ q.divisors, A ≤ (d : ℝ) ∧ (d : ℝ) ≤ B

def Rough (r : ℕ) (B : ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ r → B < (p : ℝ)

theorem split_modulus {q : ℕ} {A B : ℝ} (hq : 0 < q) (ha : 1 < A)
    (hb : A*A ≤ B) (h : ¬ Convenient q A B) :
    ∃ m r : ℕ, 0 < m ∧ 0 < r ∧ m*r = q ∧ (m : ℝ) < A ∧ Rough r B := by
  let D := q.divisors.filter fun m : ℕ => (m : ℝ) < A
  have h1 : 1 ∈ D := mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨one_dvd _, hq.ne'⟩, by simpa using ha⟩
  have hd : D.Nonempty := ⟨1,h1⟩
  let m := D.max' hd
  have hm : m ∈ D := max'_mem _ _
  obtain ⟨hdq,hma⟩ := mem_filter.mp hm
  obtain ⟨r,hr⟩ := (Nat.mem_divisors.mp hdq).1
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdq).1 hq
  have hr0 : 0 < r := Nat.pos_of_dvd_of_pos (by rw [hr]; exact dvd_mul_left r m) hq
  refine ⟨m,r,hm0,hr0,hr.symm,hma,?_⟩
  intro p hp hpr
  by_contra! hpb
  have hpq : p ∣ q := dvd_trans hpr (by rw [hr]; exact dvd_mul_left _ _)
  have hpa : (p : ℝ) < A := lt_of_not_ge fun hh =>
    h ⟨p,Nat.mem_divisors.mpr ⟨hpq,hq.ne'⟩,hh,hpb⟩
  have hmp : m*p ∈ q.divisors := Nat.mem_divisors.mpr
    ⟨by rw [hr]; exact Nat.mul_dvd_mul_left _ hpr,hq.ne'⟩
  have hsmall : ((m*p : ℕ) : ℝ) < A := by
    by_contra! hh
    apply h
    refine ⟨m*p,hmp,hh,?_⟩
    rw [Nat.cast_mul]
    exact (mul_le_mul hma.le hpa.le (Nat.cast_nonneg _) (by linarith)).trans hb
  have hle : m*p ≤ m := le_max' D _ (mem_filter.mpr ⟨hmp,hsmall⟩)
  have hu := Nat.mul_le_mul_left m hp.two_le
  omega

noncomputable def lo (δ : ℝ) := (2 + 1/200)*δ
noncomputable def hi (δ : ℝ) := 1/10 - (7/5 + 1/200)*δ

theorem powers {x δ : ℝ} (hx : 1 < x) (hd : 0 < δ) (hu : δ < 1/55) :
    1 < x ^ lo δ ∧ x ^ lo δ * x ^ lo δ ≤ x ^ hi δ ∧
    (x ^ hi δ) ^ (7 : ℕ) ≥ x ^ (1/2 + δ) := by
  have hx0 : 0 < x := by linarith
  unfold lo hi
  refine ⟨Real.one_lt_rpow hx (by linarith),?_,?_⟩
  · rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
  · rw [← Real.rpow_mul_natCast hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num; linarith)

noncomputable section
open scoped Classical

def row (Q B : ℝ) (m : ℕ) :=
  (Icc 1 ⌊2*Q⌋₊).filter fun r : ℕ =>
    m*r ∈ Icc ⌊Q⌋₊ ⌊2*Q⌋₊ ∧ Rough r B

def exceptional (Q A B : ℝ) :=
  (Icc ⌊Q⌋₊ ⌊2*Q⌋₊).filter fun q => ¬ Convenient q A B

theorem exception_sum {Q A B : ℝ} (hq : 1 ≤ Q) (ha : 1 < A) (hb : A*A ≤ B) :
    (exceptional Q A B).card ≤ ∑ m ∈ Icc 1 ⌊A⌋₊, (row Q B m).card := by
  let T := (Icc 1 ⌊A⌋₊).sigma (row Q B)
  have hs : exceptional Q A B ⊆ T.image (fun v => v.1*v.2) := by
    intro q h
    obtain ⟨hi,hn⟩ := mem_filter.mp h
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    have hp : 0 < q := (Nat.le_floor (by simpa using hq : ((1 : ℕ) : ℝ) ≤ Q)).trans hl
    obtain ⟨m,r,hm,hr,he,hma,hrough⟩ := split_modulus hp ha hb hn
    have hrq : r ≤ q := Nat.le_of_dvd hp (by rw [← he]; exact dvd_mul_left _ _)
    refine mem_image.mpr ⟨⟨m,r⟩, mem_sigma.mpr ⟨mem_Icc.mpr
      ⟨hm,Nat.le_floor hma.le⟩,mem_filter.mpr ⟨mem_Icc.mpr
      ⟨hr,hrq.trans hu⟩,?_,hrough⟩⟩, he⟩
    exact he.symm ▸ hi
  simpa [T] using (card_le_card hs).trans card_image_le
theorem harmonic_log (n : ℕ) (hn : 1 ≤ n) :
    (∑ m ∈ Icc 1 n, (m : ℝ)⁻¹) ≤ 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    have h := Real.log_le_sub_one_of_pos (div_pos hp (show 0 < (n : ℝ)+1 by linarith))
    rw [Real.log_div hp.ne' (by linarith)] at h
    have eq : (n : ℝ)/(n+1) - 1 = -(n+1 : ℝ)⁻¹ := by
      field_simp
      ring
    rw [eq] at h
    rw [show Icc 1 (n+1) = insert (n+1) (Icc 1 n) by
          ext m; simp only [mem_Icc,mem_insert]; omega,
        sum_insert (by simp),Nat.cast_add,Nat.cast_one]
    linarith

theorem combine_rows {Q A B K : ℝ} (hq : 1 ≤ Q) (ha : 1 < A) (hb : A*A ≤ B)
    (hk : 0 ≤ K)
    (h : ∀ m ∈ Icc 1 ⌊A⌋₊, ((row Q B m).card : ℝ) ≤ K / m) :
    ((exceptional Q A B).card : ℝ) ≤ K * (1 + Real.log A) := by
  have hf : 1 ≤ ⌊A⌋₊ := Nat.le_floor (by simpa using ha.le)
  have hl := Real.log_le_log (show (0 : ℝ) < ⌊A⌋₊ by exact_mod_cast hf)
    (Nat.floor_le (by linarith : 0 ≤ A))
  calc
    _ ≤ ∑ m ∈ Icc 1 ⌊A⌋₊, ((row Q B m).card : ℝ) := by
      exact_mod_cast exception_sum hq ha hb
    _ ≤ ∑ m ∈ Icc 1 ⌊A⌋₊, K / m := sum_le_sum h
    _ = K * ∑ m ∈ Icc 1 ⌊A⌋₊, (m : ℝ)⁻¹ := by simp only [div_eq_mul_inv,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((harmonic_log _ hf).trans
      (add_le_add le_rfl hl)) hk
noncomputable def gap (δ : ℝ) := 499/1000 - lo δ

theorem count_budget {Q x δ : ℝ} (hq : 1 ≤ Q) (hx : 1 < x)
    (hd : 0 < δ) (hu : δ < 1/55) (hbig : 1000 ≤ δ * Real.log x)
    (h : ∀ m ∈ Icc 1 ⌊x ^ lo δ⌋₊,
      ((row Q (x ^ hi δ) m).card : ℝ) ≤
        (4001/1000 * Q / (gap δ * Real.log x)) / m) :
    ((exceptional Q (x ^ lo δ) (x ^ hi δ)).card : ℝ) ≤ (88/5)*δ*Q := by
  obtain ⟨ha,hb,_⟩ := powers hx hd hu
  have hg : 0 < gap δ := by unfold gap lo; linarith
  have hl := Real.log_pos hx
  have hq0 : 0 < Q := by linarith
  refine (combine_rows hq ha hb (by positivity) h).trans ?_
  rw [Real.log_rpow (by linarith : 0 < x), div_mul_eq_mul_div,
    div_le_iff₀ (mul_pos hg hl)]
  have hs : 1 + lo δ * Real.log x ≤ (2006/1000)*(δ * Real.log x) := by
    unfold lo
    linarith
  have ht : (4001/1000 : ℝ)*(2006/1000) ≤ (88/5)*gap δ := by
    unfold gap lo
    linarith
  calc
    _ ≤ 4001/1000 * Q * (2006/1000*(δ * Real.log x)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 4001/1000*(2006/1000)*(Q*(δ*Real.log x)) := by ring
    _ ≤ (88/5)*gap δ*(Q*(δ*Real.log x)) :=
      mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by ring
def roughPrefix (y z : ℝ) := (Icc 1 ⌊y⌋₊).filter
  (fun n : ℕ => ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → ¬ p ∣ n)

theorem row_roughPrefix {Q B z : ℝ} {m : ℕ} (hm : 0 < m) (hz : z ≤ B) :
    (row Q B m).card + (roughPrefix (Q/m) z).card ≤
      (roughPrefix (2*Q/m) z).card + 1 := by
  let T := roughPrefix (Q/m) z
  let R := row Q B m
  have hmp : 0 < (m : ℝ) := by exact_mod_cast hm
  have hsub : R ∪ T ⊆ roughPrefix (2*Q/m) z := by
    intro r hr
    rcases mem_union.mp hr with hr|hr
    · obtain ⟨hi,hj,hs⟩ := mem_filter.mp hr
      have h1 := (mem_Icc.mp hi).1
      have hp : 0 < m*r := Nat.mul_pos hm h1
      have hu := (Nat.le_floor_iff' hp.ne').mp (mem_Icc.mp hj).2
      rw [Nat.cast_mul,mul_comm] at hu
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,Nat.le_floor ((le_div_iff₀ hmp).mpr hu)⟩,
        fun p hpr hle hd => (hs p hpr hd).not_ge (hle.trans hz)⟩
    · obtain ⟨hi,hs⟩ := mem_filter.mp hr
      obtain ⟨h1,h2⟩ := mem_Icc.mp hi
      have hl := (le_div_iff₀ hmp).mp ((Nat.le_floor_iff' (ne_of_gt h1)).mp h2)
      have hpos : 0 ≤ (r : ℝ)*m := by positivity
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,Nat.le_floor
        ((le_div_iff₀ hmp).mpr (by linarith))⟩,hs⟩
  have hsmall : R ∩ T ⊆ {⌊Q⌋₊ / m} := by
    intro r hr
    obtain ⟨hr,ht⟩ := mem_inter.mp hr
    have hl := (mem_Icc.mp (mem_filter.mp hr).2.1).1
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp ht).1
    have hu := (le_div_iff₀ hmp).mp ((Nat.le_floor_iff' (ne_of_gt h1)).mp h2)
    have he : m*r = ⌊Q⌋₊ := le_antisymm
      (Nat.le_floor (by rw [Nat.cast_mul,mul_comm]; exact hu)) hl
    rw [mem_singleton,← he,Nat.mul_div_cancel_left _ hm]
  have hbound := card_le_card hsmall
  rw [card_singleton] at hbound
  exact (card_union_add_card_inter R T).symm.trans_le (Nat.add_le_add (card_le_card hsub) hbound)
theorem large_moduli {Q x δ : ℝ} (hx : 1 < x) (hd : 0 < δ) (hu : δ < 1/55)
    (hbig : 1000 ≤ δ * Real.log x) (hl : x ^ (499/1000 : ℝ) ≤ Q)
    (hh : Q ≤ x ^ (1/2+δ))
    (hcount : ∀ y : ℝ, x ^ gap δ ≤ y →
      let z := y ^ (1/7 : ℝ)
      ((roughPrefix (2*y) z).card : ℝ) + 1 - (roughPrefix y z).card ≤
        4001/1000 * y / Real.log y) :
    ((exceptional Q (x ^ lo δ) (x ^ hi δ)).card : ℝ) ≤ (88/5)*δ*Q := by
  have hx0 : 0 < x := by linarith
  have hq : 1 ≤ Q := (Real.one_le_rpow hx.le (by norm_num : (0:ℝ) ≤ 499/1000)).trans hl
  refine count_budget hq hx hd hu hbig ?_
  intro m hm
  obtain ⟨h1,h2⟩ := mem_Icc.mp hm
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast h1
  have hmp : 0 < (m : ℝ) := by linarith
  have hq0 : 0 < Q := by linarith
  have hlow : x ^ gap δ ≤ Q / m := by
    apply (le_div_iff₀ hmp).mpr
    calc
      _ ≤ x ^ gap δ * x ^ lo δ := mul_le_mul_of_nonneg_left
        ((Nat.le_floor_iff' (ne_of_gt h1)).mp h2) (by positivity)
      _ ≤ Q := by rw [← Real.rpow_add hx0,gap,sub_add_cancel]; exact hl
  have hz : (Q/m) ^ (1/7 : ℝ) ≤ x ^ hi δ := by
    have hle : Q / m ≤ (x ^ hi δ)^ (7 : ℕ) :=
      (div_le_self hq0.le hm1).trans (hh.trans (powers hx hd hu).2.2)
    refine (Real.rpow_le_rpow (by positivity) hle (by norm_num : (0:ℝ) ≤ 1/7)).trans_eq ?_
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ x ^ hi δ)]
    norm_num
  have hr := row_roughPrefix (Q := Q) h1 hz
  have hreal := Nat.cast_le (α := ℝ) |>.mpr hr
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one, mul_div_assoc] at hreal
  have hg : 0 < gap δ := by unfold gap lo; linarith
  have hp := Real.log_pos hx
  have ht := Real.log_le_log (by positivity) hlow
  rw [Real.log_rpow hx0] at ht
  calc
    _ ≤ 4001/1000 * (Q/m) / Real.log (Q/m) := by
      have hc := hcount _ hlow
      dsimp only at hc
      linarith
    _ ≤ 4001/1000 * (Q/m) / (gap δ * Real.log x) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) ht
    _ = _ := by ring
end

end MaynardReduction
