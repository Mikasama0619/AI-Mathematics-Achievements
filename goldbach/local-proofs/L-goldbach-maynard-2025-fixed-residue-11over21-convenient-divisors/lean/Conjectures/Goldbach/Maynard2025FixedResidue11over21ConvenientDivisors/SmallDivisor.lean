import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmallDivisorLog
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleBDH

open scoped Classical

namespace MaynardReduction.TripleDispersion
open Finset Filter
open TripleBDH (SiegelWalfiszAt)
open FactorRow FactorRow.SmallRow FactorRow.SmallRow.Physical
open FactorRow.SmallRow.Physical.SmoothTail

noncomputable def bilinearDisc (a : ℤ) (q : ℕ) (M N : ℝ) (α β : ℕ → ℂ) : ℂ :=
  ∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N, α n*β m*apWeightC a q (m*n)

-- Section 16.2 uses the same AP and SW conventions as Section 18.
-- The target statement follows the public Interface at Goldbach commit
-- 10ed3398bc0117481174ea2782e043bb1e15d31a by Meredith2328.
-- Its proof below uses the private signed small-divisor estimates.
def PropSmallDivisorHyp : Prop :=
  ∀ (a : ℤ), a ≠ 0 →
    ∀ (ε A B c₁ c₂ : ℝ) (Csw : ℝ → ℝ),
      0 < ε → ε ≤ 1/1000 → 0 < A → 1 ≤ B → 0 < c₁ → c₁ ≤ c₂ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (x N M U W : ℝ), 16 ≤ x →
          1/2 ≤ U → 1/2 ≤ W → 3 ≤ N → 1 ≤ M →
          x^ε ≤ N → x^(1/2-ε/2) ≤ U*W → U*W ≤ x^((11:ℝ)/21) →
          c₁*x ≤ N*M → N*M ≤ c₂*x →
          N^6*U^7*W^8 < x^(4-13*ε) → U^2*W < x^(1-7*ε)*N →
          ∀ (α β : ℕ → ℂ), DivisorBounded B α → DivisorBounded B β →
            RoughSupported (z0Param x) α → SiegelWalfiszAt B Csw N α →
            ∑ u ∈ (dyadicIoc U).filter (fun u => Nat.Coprime u a.natAbs),
              ∑ w ∈ (dyadicIoc W).filter (fun w => Nat.Coprime w a.natAbs),
                ‖bilinearDisc a (u*w) M N α β‖ ≤ C*x/(Real.log x)^A

namespace SmallFactors

def embed (α : ℕ → ℂ) (n : ℤ) := α n.natAbs

noncomputable def asInt (S : Finset ℕ) : Finset ℤ := S.image fun n : ℕ => (n:ℤ)

theorem asInt_mem {S : Finset ℕ} {z : ℤ} (hz : z ∈ asInt S) :
    ∃ n ∈ S, (n:ℤ) = z := by
  change z ∈ S.image (fun n : ℕ => (n:ℤ)) at hz
  exact mem_image.mp hz

noncomputable def active (N : ℝ) (α : ℕ → ℂ) := (dyadicIoc N).filter fun n => α n ≠ 0

noncomputable def pairBox (a : ℤ) (U W : ℝ) :=
  (dyadicIoc U).filter (fun n => Nat.Coprime n a.natAbs) ×ˢ
    (dyadicIoc W).filter (fun n => Nat.Coprime n a.natAbs)

theorem dyadic_pos {n : ℕ} {N : ℝ} (h : n ∈ dyadicIoc N) : 0 < n := by
  have := (mem_Ioc.mp h).1
  omega

theorem integer_sum (S : Finset ℕ) (f : ℤ → ℂ) :
    ∑ n ∈ asInt S, f n = ∑ n ∈ S, f n := by
  unfold asInt
  exact sum_image (f := f) (g := fun n : ℕ => (n:ℤ)) (fun _ _ _ _ h => Int.ofNat_inj.mp h)

theorem active_sum (N : ℝ) (α : ℕ → ℂ) (f : ℕ → ℂ) :
    ∑ n ∈ active N α, α n*f n = ∑ n ∈ dyadicIoc N, α n*f n := by
  apply sum_subset (filter_subset _ _)
  intro n h hn
  have hzero : α n = 0 := Classical.byContradiction fun h' => hn (mem_filter.mpr ⟨h,h'⟩)
  rw [hzero,zero_mul]

theorem weight_eq (a : ℤ) (q n : ℕ) :
    apWeightC a q n = (if (q:ℤ) ∣ (n:ℤ)-a then (1:ℂ) else 0)-
      (if IsCoprime (n:ℤ) (q:ℤ) then (1:ℂ)/((q:ℤ).natAbs.totient:ℂ) else 0) := by
  simpa only [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,one_div]
    using TripleBDH.classWeight_eq a q n

theorem error_eq (a : ℤ) (q : ℕ) (M N : ℝ) (α β : ℕ → ℂ) :
    errorSum a q (asInt (dyadicIoc M)) (asInt (active N α)) (embed α) (embed β) =
      bilinearDisc a q M N α β := by
  rw [errorSum,bilinearDisc,integer_sum]
  apply sum_congr rfl
  intro m _
  rw [integer_sum]
  simp only [embed,Int.natAbs_natCast,weight_eq,Nat.cast_mul,mul_assoc]
  exact active_sum N α _

theorem disc_total (a : ℤ) (M N U W : ℝ) (α β : ℕ → ℂ) :
    (∑ s ∈ pairBox a U W, discCost a (asInt (dyadicIoc M)) (asInt (active N α))
        (embed α) (embed β) (s.1*s.2:ℕ)) =
      ∑ u ∈ (dyadicIoc U).filter (fun n => Nat.Coprime n a.natAbs),
        ∑ w ∈ (dyadicIoc W).filter (fun n => Nat.Coprime n a.natAbs),
          ‖bilinearDisc a (u*w) M N α β‖ := by
  rw [pairBox,sum_product]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro w hw
  have hc : IsCoprime a ((u*w:ℕ):ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Nat.coprime_mul_iff_right]
    exact ⟨(mem_filter.mp hu).2.symm,(mem_filter.mp hw).2.symm⟩
  rw [discCost,ite_eq_left hc,error_eq]

theorem sw_transfer {N B : ℝ} {Csw : ℝ → ℝ} {α : ℕ → ℂ}
    (hn : 1 < N) (hsw : SiegelWalfiszAt B Csw N α) (L : ℕ) {p : ℕ} (hp : 1 < p) :
    unitErrors (asInt (active N α)) (embed α) L (|Csw p| * N/(Real.log N)^p) := by
  intro q hq b hb
  have h := hsw p (by exact_mod_cast hp) 1 q le_rfl (mem_Icc.mp hq).1 b hb
  have hlog := Real.log_pos hn
  have hn₀ : 0 < N := by linarith
  have hu : (dyadicIoc N).filter (fun n : ℕ => Nat.Coprime n 1) = dyadicIoc N := by
    ext n
    exact ⟨fun h₁ => (mem_filter.mp h₁).1,fun h₁ => mem_filter.mpr
      ⟨h₁,(Nat.coprime_one_right_iff n).mpr trivial⟩⟩
  rw [hu] at h
  simp only [Nat.divisors_one,card_singleton,Nat.cast_one,Real.one_rpow,mul_one,Real.rpow_natCast] at h
  rw [integer_sum]
  simp only [embed,Int.natAbs_natCast]
  rw [active_sum]
  simp only [weight_eq,Int.natAbs_natCast] at h
  exact h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self _) hn₀.le) (by positivity))

theorem in_range {N : ℝ} {I : Finset ℕ} (hn : 0 < N) (hi : I ⊆ dyadicIoc N) :
    ∀ n ∈ asInt I, central N n := by
  intro n h
  obtain ⟨v,hv,rfl⟩ := asInt_mem h
  obtain ⟨hl,hu⟩ := dyadic_bounds hn (hi hv)
  rw [central,Int.cast_natCast]
  exact ⟨hl.le,hu⟩

theorem support_transfer {N Z Y : ℝ} {α : ℕ → ℂ}
    (hy : Y ≤ Z) (h : RoughSupported Z α) :
    ∀ n ∈ asInt (active N α), roughAt Y n := by
  intro n hn e he hd
  obtain ⟨u,hu,hun⟩ := asInt_mem hn
  rw [← hun] at hd
  obtain ⟨p,hp,hpe⟩ := Nat.exists_prime_and_dvd (by omega : e ≠ 1)
  exact hy.trans ((h u (mem_filter.mp hu).2 p hp
    (hpe.trans (Int.natCast_dvd_natCast.mp hd))).le.trans
      (Nat.cast_le.mpr (Nat.le_of_dvd (by omega) hpe)))

theorem div_transfer {N B : ℝ} {I : Finset ℕ} {α : ℕ → ℂ}
    (hb : 0 ≤ B) (hi : I ⊆ dyadicIoc N) (h : DivisorBounded B α) :
    ∀ n ∈ asInt I, ‖embed α n‖ ≤ Recovery.tau n.natAbs^⌈B⌉₊ := by
  intro n hn
  obtain ⟨u,hu,rfl⟩ := asInt_mem hn
  have hp := dyadic_pos (hi hu)
  rw [embed,Int.natAbs_natCast]
  exact (h u (Nat.succ_le_of_lt hp)).trans (divisors_rpow_le_pow_ceil hp hb)

theorem box_transfer {U W : ℝ} (hu : 0 < U) (hw : 0 < W) (a : ℤ) :
    supportBox U W (pairBox a U W) := by
  intro s h
  obtain ⟨hu',hw'⟩ := mem_product.mp h
  have h₁ := (mem_filter.mp hu').1
  have h₂ := (mem_filter.mp hw').1
  exact ⟨dyadic_pos h₁,dyadic_pos h₂,(dyadic_bounds hu h₁).2,(dyadic_bounds hw h₂).2⟩

-- A finite envelope disposes of x below the asymptotic threshold
-- without any uniformity assumption on the variable coefficients.
noncomputable def reserve (a : ℤ) (J H k : ℕ) :=
  ∑ u ∈ Icc 1 J, ∑ w ∈ Icc 1 J,
    ∑ m ∈ Icc 1 H, ∑ n ∈ Icc 1 H,
      Recovery.tau n^k*Recovery.tau m^k*‖apWeightC a (u*w) (m*n)‖

theorem reserve_nonneg (a : ℤ) (J H k : ℕ) : 0 ≤ reserve a J H k :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (pow_nonneg (Recovery.tau_nonneg _) _)
      (pow_nonneg (Recovery.tau_nonneg _) _)) (norm_nonneg _)

theorem reserve_bound {a : ℤ} {J H : ℕ} {M N U W B : ℝ} {α β : ℕ → ℂ}
    (hb : 0 ≤ B) (hα : DivisorBounded B α) (hβ : DivisorBounded B β)
    (hu : dyadicIoc U ⊆ Icc 1 J) (hw : dyadicIoc W ⊆ Icc 1 J)
    (hm : dyadicIoc M ⊆ Icc 1 H) (hn : dyadicIoc N ⊆ Icc 1 H) :
    (∑ u ∈ (dyadicIoc U).filter (fun n => Nat.Coprime n a.natAbs),
      ∑ w ∈ (dyadicIoc W).filter (fun n => Nat.Coprime n a.natAbs),
        ‖bilinearDisc a (u*w) M N α β‖) ≤ reserve a J H ⌈B⌉₊ := by
  let R := fun u w m n : ℕ =>
    Recovery.tau n^⌈B⌉₊*Recovery.tau m^⌈B⌉₊*‖apWeightC a (u*w) (m*n)‖
  have hr : ∀ u w m n, 0 ≤ R u w m n :=
    fun _ _ _ _ => mul_nonneg (mul_nonneg (pow_nonneg (Recovery.tau_nonneg _) _)
      (pow_nonneg (Recovery.tau_nonneg _) _)) (norm_nonneg _)
  have h' (f : ℕ → ℂ) (hf : DivisorBounded B f) : ∀ n, 0 < n →
      ‖f n‖ ≤ Recovery.tau n^⌈B⌉₊ :=
    fun n hp => (hf n (Nat.succ_le_of_lt hp)).trans (divisors_rpow_le_pow_ceil hp hb)
  apply le_trans (b := ∑ u ∈ (dyadicIoc U).filter (fun n => Nat.Coprime n a.natAbs),
    ∑ w ∈ (dyadicIoc W).filter (fun n => Nat.Coprime n a.natAbs),
      ∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N, R u w m n)
  · apply sum_le_sum
    intro u _
    apply sum_le_sum
    intro w _
    unfold bilinearDisc
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro m h
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro n h₁
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (h' α hα _ (dyadic_pos h₁)) (h' β hβ _ (dyadic_pos h)) (norm_nonneg _)
        (pow_nonneg (Recovery.tau_nonneg _) _)) (norm_nonneg _)
  have h₁ := (filter_subset (fun n => Nat.Coprime n a.natAbs) (dyadicIoc U)).trans hu
  have h₂ := (filter_subset (fun n => Nat.Coprime n a.natAbs) (dyadicIoc W)).trans hw
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg h₁
    (f := fun u => ∑ w ∈ Icc 1 J, ∑ m ∈ Icc 1 H, ∑ n ∈ Icc 1 H, R u w m n)
    (fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hr _ _ _ _))
  apply sum_le_sum
  intro u _
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg h₂
    (f := fun w => ∑ m ∈ Icc 1 H, ∑ n ∈ Icc 1 H, R u w m n)
    (fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hr _ _ _ _))
  apply sum_le_sum
  intro w _
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hm
    (f := fun m => ∑ n ∈ Icc 1 H, R u w m n)
    (fun _ _ _ => sum_nonneg fun _ _ => hr _ _ _ _))
  exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg hn (fun _ _ _ => hr _ _ _ _)

theorem dyadic_subset {N R : ℝ} (h : 2*N ≤ R) : dyadicIoc N ⊆ Icc 1 ⌊R⌋₊ :=
  fun _ hn => mem_Icc.mpr ⟨dyadic_pos hn,(mem_Ioc.mp hn).2.trans (Nat.floor_mono h)⟩

theorem apply_reserve {a : ℤ} {M N U W x X A B c₂ : ℝ} {α β : ℕ → ℂ}
    (hb : 0 ≤ B) (hα : DivisorBounded B α) (hβ : DivisorBounded B β)
    (hx : 16 ≤ x) (hX : x ≤ X) (ha : 0 < A) (hc : 0 < c₂)
    (hu : 1/2 ≤ U) (hw : 1/2 ≤ W) (hn : 3 ≤ N) (hm : 1 ≤ M)
    (huw : U*W ≤ x^((11:ℝ)/21)) (hmn : N*M ≤ c₂*x) :
    (∑ u ∈ (dyadicIoc U).filter (fun n => Nat.Coprime n a.natAbs),
      ∑ w ∈ (dyadicIoc W).filter (fun n => Nat.Coprime n a.natAbs),
        ‖bilinearDisc a (u*w) M N α β‖) ≤
      (reserve a ⌊4*X⌋₊ ⌊2*c₂*X⌋₊ ⌈B⌉₊*(Real.log X)^A)*x/(Real.log x)^A := by
  have h₁ : U*W ≤ X := huw.trans
    ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x)
      (by norm_num : (11:ℝ)/21 ≤ 1)).trans ((Real.rpow_one x).le.trans hX))
  have h₂ := hmn.trans (mul_le_mul_of_nonneg_left hX hc.le)
  have hl := Real.log_pos (by linarith : 1 < x)
  have hl' := Real.log_le_log (by linarith) hX
  apply le_trans (reserve_bound (a := a) hb hα hβ
    (dyadic_subset (by nlinarith : 2*U ≤ 4*X)) (dyadic_subset (by nlinarith : 2*W ≤ 4*X))
    (dyadic_subset (by nlinarith : 2*M ≤ 2*c₂*X)) (dyadic_subset (by nlinarith : 2*N ≤ 2*c₂*X)))
  rw [le_div_iff₀ (by positivity)]
  have hp := reserve_nonneg a ⌊4*X⌋₊ ⌊2*c₂*X⌋₊ ⌈B⌉₊
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl.le hl' ha.le) hp).trans
    (le_mul_of_one_le_right (mul_nonneg hp (Real.rpow_nonneg (hl.le.trans hl') A)) (by linarith))

theorem rescale {ε c₁ c₂ : ℝ} (he : 0 < ε) (he' : ε ≤ 1/1000) (hc : 0 < c₁) :
    ∀ᶠ x : ℝ in atTop, ∀ {N U W y : ℝ}, 1/2 ≤ U → 1/2 ≤ W → x^ε ≤ N →
      U*W ≤ x^((11:ℝ)/21) → c₁*x ≤ y → y ≤ c₂*x →
      U^2*W ≤ x^(1-7*ε)*N → N^6*U^7*W^8 ≤ x^(4-13*ε) →
      2*U ≤ y ∧ 2*W ≤ y ∧ y^(ε/2) ≤ N ∧
      U^2*W ≤ y^(1-7*(ε/2))*N ∧ N^6*U^7*W^8 ≤ y^(4-13*(ε/2)) ∧
      Real.log x ≤ 2*Real.log y ∧ Real.log y ≤ (Real.log x)^2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop c₂,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2:ℝ)),
    (tendsto_rpow_atTop (by positivity : 0 < ε/2)).eventually (eventually_ge_atTop (1/c₁)),
    (tendsto_rpow_atTop (show 0 < 1-ε/2-11/21 by linarith)).eventually
      (eventually_ge_atTop (4:ℝ))] with x hx hc' hl hbig hpow
  intro N U W y hu hw hn huw hy hy' h₁ h₂
  have hx₀ : 0 < x := by linarith
  have hy₀ := (mul_pos hc hx₀).trans_le hy
  have hn₀ : 0 < N := lt_of_lt_of_le (by positivity) hn
  have hlo : x^(1-ε/2) ≤ y := by
    apply le_trans _ hy
    rw [Real.rpow_sub hx₀,Real.rpow_one,div_le_iff₀ (by positivity)]
    have h := (div_le_iff₀ hc).mp hbig
    exact (le_mul_of_one_le_right hx₀.le h).trans_eq (by ring)
  have hhi : y ≤ x^2 := hy'.trans (by nlinarith)
  have hsize : 4*(U*W) ≤ y := by
    apply le_trans _ hlo
    apply le_trans (mul_le_mul hpow huw (by positivity) (by positivity))
    rw [← Real.rpow_add hx₀]
    exact le_of_eq (by ring_nf)
  refine ⟨by nlinarith,by nlinarith,?_,?_,?_,?_,?_⟩
  · apply le_trans _ hn
    apply le_trans (Real.rpow_le_rpow hy₀.le hhi (by positivity : 0 ≤ ε/2))
    rw [← Real.rpow_natCast_mul hx₀.le]
    exact le_of_eq (by norm_num; ring_nf)
  · apply h₁.trans
    apply mul_le_mul_of_nonneg_right _ hn₀.le
    apply le_trans _ (Real.rpow_le_rpow (by positivity) hlo (by linarith : 0 ≤ 1-7*(ε/2)))
    rw [← Real.rpow_mul hx₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hx (by nlinarith)
  · apply h₂.trans
    apply le_trans _ (Real.rpow_le_rpow (by positivity) hlo (by linarith : 0 ≤ 4-13*(ε/2)))
    rw [← Real.rpow_mul hx₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hx (by nlinarith)
  · have h := Real.log_le_log (by positivity) hlo
    rw [Real.log_rpow hx₀] at h
    nlinarith
  have h := Real.log_le_log hy₀ hhi
  rw [Real.log_pow] at h
  push_cast at h
  nlinarith

theorem rescale_price {x y A C c₂ : ℝ} (_hx : 0 < x) (hy : 0 < y) (hC : 0 < C)
    (hxy : y ≤ c₂*x) (hl : 1 ≤ Real.log x) (hl' : Real.log x ≤ 2*Real.log y) :
    C*y/(Real.log y)^⌈A⌉₊ ≤ C*c₂*(2:ℝ)^⌈A⌉₊*x/(Real.log x)^A := by
  have hl₀ : 0 < Real.log x := by linarith
  have hy₀ : 0 < Real.log y := by linarith
  have h : (Real.log x)^A ≤ (2:ℝ)^⌈A⌉₊*(Real.log y)^⌈A⌉₊ := by
    apply (Real.rpow_le_rpow_of_exponent_le hl (Nat.le_ceil A)).trans
    rw [Real.rpow_natCast,← mul_pow]
    exact pow_le_pow_left₀ hl₀.le hl' _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hu := hy.trans_le hxy
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hxy hC.le) h (by positivity)
    (mul_nonneg hC.le hu.le)).trans_eq (by ring)

set_option maxHeartbeats 900000 in
theorem all_large {a : ℤ} (ha : a ≠ 0) {ε B c₁ c₂ : ℝ} (A : ℝ) (Csw : ℝ → ℝ)
    (he : 0 < ε) (he' : ε ≤ 1/1000) (hb : 1 ≤ B) (hc : 0 < c₁) (hc' : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {N M U W : ℝ} {α β : ℕ → ℂ}, 1/2 ≤ U → 1/2 ≤ W → 3 ≤ N → 1 ≤ M →
        x^ε ≤ N → U*W ≤ x^((11:ℝ)/21) → c₁*x ≤ N*M → N*M ≤ c₂*x →
        N^6*U^7*W^8 ≤ x^(4-13*ε) → U^2*W ≤ x^(1-7*ε)*N →
        DivisorBounded B α → DivisorBounded B β →
        RoughSupported (z0Param x) α → SiegelWalfiszAt B Csw N α →
        (∑ u ∈ (dyadicIoc U).filter (fun n => Nat.Coprime n a.natAbs),
          ∑ w ∈ (dyadicIoc W).filter (fun n => Nat.Coprime n a.natAbs),
            ‖bilinearDisc a (u*w) M N α β‖) ≤ C*x/(Real.log x)^A := by
  let k := ⌈B⌉₊
  let p := savingIndex k ⌈A⌉₊
  let K := |Csw ((5*p+1:ℕ):ℝ)|
  have hp : 0 < p := by unfold p savingIndex; omega
  have hk : 1 ≤ k := Nat.ceil_pos.mpr (by linarith)
  have ht : 0 < ε/2 := by positivity
  have hc₂ := hc.trans_le hc'
  obtain ⟨C,hC,h⟩ := full_bound ht (by linarith) ha hk
  obtain ⟨X,hX⟩ := eventually_atTop.1 (h.and
    ((eventually_ge_atTop (1:ℝ)).and ((Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (8:ℝ))).and ((extraction_cut ht hp).and
        (sw_input_price (p := p) ht (show 0 ≤ K from abs_nonneg _))))))
  refine ⟨(40*Real.sqrt C+40*Real.sqrt 24)*c₂*(2:ℝ)^⌈A⌉₊,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (X/c₁),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    support_cut (show 0 < 2*p by omega),rescale (c₂ := c₂) he he' hc]
    with x hx hx' hl hcut hscale
  intro N M U W α β hu hw hn hm hN huw hmn hmn' h₂ h₁ hα hβ hr hsw
  let y := N*M
  have hx₀ : 0 < x := by linarith
  have hN₀ : 0 < N := by linarith
  have hM₀ : 0 < M := by linarith
  have hy₀ : 0 < y := mul_pos hN₀ hM₀
  have hy : X ≤ y := ((div_le_iff₀ hc).mp hx').trans ((mul_comm x c₁).le.trans hmn)
  obtain ⟨hfull,hy₁,hly,hb',hs⟩ := hX y hy
  obtain ⟨hu',hw',hn',hu₁,hu₂,hlog,hlog'⟩ := hscale hu hw hN huw hmn hmn' h₁ h₂
  let D := (Real.log y)^p
  have hd : 2 < D := hb'.1
  have hd' : (⌈D^2⌉₊:ℝ) < D^3 := by
    apply (Nat.ceil_lt_add_one (by positivity)).trans_le
    have h₀ : 1 ≤ D^2 := one_le_pow₀ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hd.le (sq_nonneg D)]
  have hzy : D^3 ≤ z0Param x := by
    apply le_trans _ hcut
    rw [pow_mul (Real.log x) 2 p]
    exact pow_le_pow_left₀ (pow_nonneg (by linarith : 0 ≤ Real.log y) p)
      (pow_le_pow_left₀ (by linarith) hlog' p) 3
  have hmny : M*N ≤ 8*y := by unfold y; nlinarith
  have hnym : y ≤ 8*(M*N) := by unfold y; nlinarith
  have hact : active N α ⊆ dyadicIoc N := filter_subset _ _
  have hb₀ : 0 ≤ B := by linarith
  have hsw' := sw_transfer (by linarith : 1 < N) hsw ⌈D^2⌉₊ (by omega : 1 < 5*p+1)
  obtain ⟨he₀,he₁⟩ := hs N hn'
  rw [← disc_total]
  apply le_trans _ (rescale_price hx₀ hy₀ (by positivity) hmn' hl hlog)
  apply le_trans _ (account_total k ⌈A⌉₊ hy₁ hly (mul_pos hM₀ hN₀) hmny hC.le)
  exact hfull hu' hw' hn' (le_mul_of_one_le_right hN₀.le hm) hm hnym hmny
    (in_range hN₀ hact) (in_range hM₀ Subset.rfl)
    (box_transfer (by linarith) (by linarith) a)
    (div_transfer hb₀ hact hα) (div_transfer hb₀ Subset.rfl hβ) hu₁ hu₂
    (by linarith : 1 ≤ D) hb'.2.1 hb'.2.2 (Nat.le_ceil _) hd'
    (support_transfer hzy hr) he₀ he₁ hsw'

end SmallFactors

theorem propSmallDivisor : PropSmallDivisorHyp := by
  intro a ha ε A B c₁ c₂ Csw he he' hA hb hc hc'
  obtain ⟨C,hC,h⟩ := SmallFactors.all_large ha A Csw he he' hb hc hc'
  obtain ⟨X,hX⟩ := eventually_atTop.1 h
  let R := SmallFactors.reserve a ⌊4*X⌋₊ ⌊2*c₂*X⌋₊ ⌈B⌉₊*(Real.log X)^A
  refine ⟨max C R,hC.trans_le (le_max_left _ _),?_⟩
  intro x N M U W hx hu hw hn hm hN _ huw hmn hmn' h₂ h₁ α β hα hβ hr hsw
  have hx₀ : 0 < x := by linarith
  have hl := Real.log_pos (by linarith : 1 < x)
  rcases le_total X x with hle|hle
  · apply (hX x hle hu hw hn hm hN huw hmn hmn' h₂.le h₁.le hα hβ hr hsw).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) hx₀.le) (by positivity)
  apply (SmallFactors.apply_reserve (a := a) (by linarith) hα hβ hx hle hA
    (hc.trans_le hc') hu hw hn hm huw hmn').trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right _ _) hx₀.le) (by positivity)

end MaynardReduction.TripleDispersion
