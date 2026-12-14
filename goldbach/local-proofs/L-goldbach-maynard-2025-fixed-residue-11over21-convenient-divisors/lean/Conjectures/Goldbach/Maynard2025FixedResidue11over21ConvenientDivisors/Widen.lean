import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Assembly

namespace MaynardReduction
open Real Filter Finset
noncomputable section

def wide (δ : ℝ) := (2001/2000)*δ
def slack (δ : ℝ) := δ/500
def lower (δ η : ℝ) := 2*δ + η/2
def upper (δ η : ℝ) := min (1/10 - 7*δ/5 - η) (1/2 - 19*δ - η)

theorem admissible {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/55) :
    δ < wide δ ∧ wide δ < 1/42 ∧ 0 < slack δ ∧
    lower (wide δ) (slack δ) < lo δ ∧ lo δ < hi δ ∧
    hi δ < upper (wide δ) (slack δ) := by
  unfold wide slack lower upper lo hi
  simp only [lt_min_iff]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

def region (x δ η : ℝ) (a : ℤ) :=
  (Icc 1 ⌊x ^ (1/2 + δ)⌋₊).filter fun q : ℕ =>
    Nat.Coprime q a.natAbs ∧
    ∃ d ∈ q.divisors, x ^ lower δ η ≤ (d : ℝ) ∧
      (d : ℝ) ≤ min (x ^ (1/10 - 7*δ/5 - η)) (x ^ (1/2 - 19*δ - η))

theorem covers {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/55) :
    ∀ᶠ x : ℝ in atTop, ∀ (Q : ℝ), 1 ≤ Q → Q ≤ x ^ (1/2+δ) →
      ∀ q ∈ window Q \ exceptional Q (x ^ lo δ) (x ^ hi δ),
        ∀ a : ℤ, Nat.Coprime q a.natAbs → q ∈ region x (wide δ) (slack δ) a := by
  classical
  obtain ⟨hw,_,_,hl,_,hr⟩ := admissible hd hu
  obtain ⟨hr1,hr2⟩ := lt_min_iff.mp hr
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hw)).eventually (eventually_ge_atTop 2)]
    with x hx hx2
  intro Q hq hQ q hm a ha
  obtain ⟨hiw,hn⟩ := mem_sdiff.mp hm
  have hc : Convenient q (x ^ lo δ) (x ^ hi δ) := by
    by_contra h
    exact hn (mem_filter.mpr ⟨hiw,h⟩)
  obtain ⟨d,hdv,h1,h2⟩ := hc
  have hbound : 2*Q ≤ x ^ (1/2 + wide δ) := by
    rw [show 1/2 + wide δ = wide δ - δ + (1/2+δ) by ring,
      Real.rpow_add (by linarith : 0 < x)]
    exact mul_le_mul hx2 hQ (by linarith) (by linarith)
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,(mem_Icc.mp hiw).2.trans
    (Nat.floor_mono hbound)⟩,ha,d,hdv,?_,?_⟩
  · exact (Nat.le_floor (by simpa using hq : ((1:ℕ) : ℝ) ≤ Q)).trans (mem_Icc.mp hiw).1
  · exact (Real.rpow_le_rpow_of_exponent_le hx hl.le).trans h1
  · exact le_min (h2.trans (Real.rpow_le_rpow_of_exponent_le hx hr1.le))
      (h2.trans (Real.rpow_le_rpow_of_exponent_le hx hr2.le))
def PrimeMean (a : ℤ) (δ η : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    ∑ q ∈ region x δ η a, error a x q ≤ C*x/(log x)^A

theorem large_of_prime {a : ℤ} {δ A : ℝ} (hd : 0 < δ) (hu : δ < 1/55)
    (ha : 0 < A) (h : PrimeMean a (wide δ) (slack δ)) : LargeMean a δ A := by
  classical
  obtain ⟨C,hC,hm⟩ := h (A+1) (by linarith)
  unfold LargeMean
  filter_upwards [covers hd hu,hm,eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (5*C/δ))] with x hcov hsum hx hl
  intro Q hq hQ
  have hq1 := (one_le_rpow hx.le (by norm_num : (0:ℝ) ≤ 499/1000)).trans hq
  have hp : 0 < Q := by linarith
  have hx0 : 0 < x := by linarith
  let I := window Q \ exceptional Q (x ^ lo δ) (x ^ hi δ)
  let J := I.filter fun q => Nat.Coprime q a.natAbs
  have hs : J ⊆ region x (wide δ) (slack δ) a := by
    intro q hqj
    obtain ⟨hi,hc⟩ := mem_filter.mp hqj
    exact hcov Q hq1 hQ q hi a hc
  have he (q : ℕ) : 0 ≤ error a x q := abs_nonneg _
  calc
    ∑ q ∈ I, price a x q = ∑ q ∈ J, (q.totient : ℝ)*error a x q := by
      rw [show J = I.filter (fun q => Nat.Coprime q a.natAbs) from rfl, sum_filter]
      rfl
    _ ≤ ∑ q ∈ J, 2*Q*error a x q := by
      apply sum_le_sum
      intro q hqj
      have hqt := (mem_Icc.mp (mem_sdiff.mp (mem_filter.mp hqj).1).1).2
      exact mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr ((Nat.totient_le q).trans hqt)).trans
          (Nat.floor_le (by positivity))) (he q)
    _ ≤ 2*Q * (C*x/(log x)^(A+1)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => he q)).trans hsum) (by positivity)
    _ ≤ _ := by
      have hlog := log_pos hx
      have hpw := rpow_pos_of_pos hlog A
      have hcost := (div_le_iff₀ hd).mp hl
      rw [rpow_add hlog, rpow_one]
      field_simp
      nlinarith

end
end MaynardReduction
