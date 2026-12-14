import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Widen

namespace MaynardReduction
open Real Filter Finset
noncomputable section

def Fits (ε u v : ℝ) : Prop :=
  0 ≤ u ∧ 0 ≤ v ∧ u + 2*v < 1 - 100*ε ∧ 12*u + 7*v < 4 - 100*ε ∧
  20*u + 19*v < 10 - 100*ε

def leftExp (η : ℝ) (i : ℕ) := (i:ℝ)*(η/100)
def rightExp (δ η : ℝ) (i : ℕ) := 1/2 + δ - leftExp η i + η/100

def grid (δ η : ℝ) := (Icc 0 ⌈100/η⌉₊).filter fun i =>
  lower δ η ≤ leftExp η i ∧ leftExp η i ≤ upper δ η + η/100

theorem grid_fits {δ η : ℝ} (hd : 0 < δ) (he : 0 < η)
    {i : ℕ} (hi : i ∈ grid δ η) :
    Fits (η/400) (leftExp η i) (rightExp δ η i) := by
  obtain ⟨_,hl,hu⟩ := mem_filter.mp hi
  unfold lower at hl
  unfold upper at hu
  obtain ⟨h1,h2⟩ := le_min_iff.mp (sub_le_iff_le_add.mpr hu)
  unfold Fits rightExp
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem grid_cover {δ η t : ℝ} (hd : 0 < δ) (he : 0 < η)
    (hl : lower δ η ≤ t) (hu : t ≤ upper δ η) :
    ∃ i ∈ grid δ η, t ≤ leftExp η i ∧ leftExp η i ≤ t + η/100 := by
  let i := ⌈t / (η/100)⌉₊
  have hp : 0 < η/100 := by positivity
  have ht : 0 ≤ t := by unfold lower at hl; linarith
  have h1 : t ≤ leftExp η i := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have h2 : leftExp η i ≤ t + η/100 := by
    have h := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (div_nonneg ht hp.le)).le hp.le
    rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at h
    exact h
  have hi : i ≤ ⌈100/η⌉₊ := by
    apply Nat.ceil_mono
    have h := (le_min_iff.mp hu).1
    rw [div_le_div_iff₀ hp he]
    nlinarith
  exact ⟨i,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hi⟩,hl.trans h1,
    h2.trans (add_le_add hu le_rfl)⟩,h1,h2⟩

def box (a : ℤ) (x u v : ℝ) :=
  ((Icc 1 ⌊x ^ u⌋₊) ×ˢ (Icc 1 ⌊x ^ v⌋₊)).filter fun p =>
    Nat.Coprime (p.1*p.2) a.natAbs

def tile (a : ℤ) (x δ η : ℝ) (i : ℕ) :=
  box a x (leftExp η i) (rightExp δ η i)

theorem region_cover {x δ η : ℝ} {a : ℤ} (hx : 1 < x) (hd : 0 < δ) (he : 0 < η)
    {q : ℕ} (hq : q ∈ region x δ η a) :
    ∃ d ∈ q.divisors, (d,q/d) ∈ (grid δ η).biUnion (tile a x δ η) := by
  obtain ⟨hq',hc,d,hdv,hlo,hhi⟩ := mem_filter.mp hq
  have hp : 0 < q := (mem_Icc.mp hq').1
  have hdp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdv).1 hp
  have hx0 : 0 < x := by linarith
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hdp
  have hlog := Real.log_pos hx
  let t := log d / log x
  have hl : lower δ η ≤ t := by
    have h := log_le_log (rpow_pos_of_pos hx0 _) hlo
    rw [log_rpow hx0] at h
    exact (le_div_iff₀ hlog).mpr h
  have hu : t ≤ upper δ η := by
    obtain ⟨ha,hb⟩ := le_min_iff.mp hhi
    apply le_min
    · apply (div_le_iff₀ hlog).mpr
      simpa only [log_rpow hx0] using log_le_log hd0 ha
    · apply (div_le_iff₀ hlog).mpr
      simpa only [log_rpow hx0] using log_le_log hd0 hb
  obtain ⟨i,hi,h1,h2⟩ := grid_cover hd he hl hu
  have hxt : x ^ t = d := by
    rw [Real.rpow_def_of_pos hx0,show log x * t = log d from
      mul_div_cancel₀ _ hlog.ne',Real.exp_log hd0]
  have hqle := (Nat.le_floor_iff' hp.ne').mp (mem_Icc.mp hq').2
  have heq : d*(q/d) = q := Nat.mul_div_cancel' (Nat.mem_divisors.mp hdv).1
  have hr : 0 < q/d := Nat.pos_of_dvd_of_pos (show q/d ∣ q from ⟨d,heq.symm.trans (Nat.mul_comm _ _)⟩) hp
  refine ⟨d,hdv,mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Icc.mpr ⟨hdp,Nat.le_floor ?_⟩,mem_Icc.mpr ⟨hr,Nat.le_floor ?_⟩⟩,?_⟩⟩⟩
  · exact hxt.symm.trans_le (rpow_le_rpow_of_exponent_le hx.le h1)
  · apply le_of_mul_le_mul_left _ hd0
    rw [← Nat.cast_mul,heq]
    refine hqle.trans ?_
    conv_rhs => lhs; rw [← hxt]
    rw [← rpow_add hx0]
    apply rpow_le_rpow_of_exponent_le hx.le
    unfold rightExp
    linarith
  · change Nat.Coprime (d*(q/d)) _
    rwa [heq]

def boxSum (a : ℤ) (x u v : ℝ) (f : ℕ → ℝ) :=
  ∑ p ∈ box a x u v, f (p.1*p.2)


theorem union_bound {ι α : Type} [DecidableEq α] (I : Finset ι) (F : ι → Finset α)
    (g : α → ℝ) (hg : ∀ p, 0 ≤ g p) :
    ∑ p ∈ I.biUnion F, g p ≤ ∑ i ∈ I, ∑ p ∈ F i, g p := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [biUnion_insert,sum_insert hi]
    have h0 : 0 ≤ ∑ p ∈ F i ∩ I.biUnion F, g p := sum_nonneg (fun p _ => hg p)
    refine (le_add_of_nonneg_right h0).trans ?_
    rw [sum_union_inter]
    exact add_le_add le_rfl ih

theorem sum_cover (a : ℤ) {x δ η : ℝ} (hx : 1 < x) (hd : 0 < δ) (he : 0 < η)
    (f : ℕ → ℝ) (hf : ∀ q, 0 ≤ f q) :
    ∑ q ∈ region x δ η a, f q ≤
      ∑ i ∈ grid δ η, boxSum a x (leftExp η i) (rightExp δ η i) f := by
  exact (factor_majorant _ _ f hf (fun _ h => region_cover hx hd he h)).trans
    (union_bound (grid δ η) (tile a x δ η) (fun p => f (p.1*p.2)) (fun _ => hf _))

def BoxEstimate (a : ℤ) (f : ℝ → ℕ → ℝ) : Prop :=
  ∀ ε A : ℝ, 0 < ε → 0 < A → ∃ C : ℝ, 0 < C ∧
    ∀ x : ℝ, 3 ≤ x → ∀ u v : ℝ, Fits ε u v →
      boxSum a x u v (f x) ≤ C*x/(log x)^A

theorem convenient_estimate {a : ℤ} {f : ℝ → ℕ → ℝ}
    (hf : ∀ x q, 0 ≤ f x q) (hb : BoxEstimate a f)
    {δ η A : ℝ} (hd : 0 < δ) (he : 0 < η) (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      ∑ q ∈ region x δ η a, f x q ≤ C*x/(log x)^A := by
  obtain ⟨C,hC,h⟩ := hb (η/400) A (by positivity) ha
  refine ⟨((grid δ η).card + 1 : ℝ)*C,by positivity,?_⟩
  intro x hx
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx1
  refine (sum_cover a hx1 hd he (f x) (hf x)).trans ?_
  calc
    _ ≤ ∑ _i ∈ grid δ η, C*x/(log x)^A :=
      sum_le_sum (fun _ hi => h x hx _ _ (grid_fits hd he hi))
    _ = ((grid δ η).card : ℝ) * (C*x/(log x)^A) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ((grid δ η).card + 1 : ℝ) * (C*x/(log x)^A) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end
end MaynardReduction
