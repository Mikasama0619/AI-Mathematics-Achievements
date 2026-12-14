import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmallDivisor

namespace MaynardReduction.TripleDispersion
open Finset Filter
open TripleBDH
open FactorRow FactorRow.SmallRow FactorRow.SmallRow.Physical
open FactorRow.SmallRow.Physical.SmoothTail

-- The two target statements follow the public Interface at Goldbach
-- commit 10ed3398bc0117481174ea2782e043bb1e15d31a by Meredith2328.
-- The proofs use the finite signed physical-space estimates above.
def PropFouvryHyp : Prop :=
  ∀ (a : ℤ), a ≠ 0 →
    ∀ (ε A B c₁ c₂ : ℝ) (Csw : ℝ → ℝ),
      0 < ε → ε ≤ 1/1000 → 0 < A → 1 ≤ B → 0 < c₁ → c₁ ≤ c₂ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (x N M U W : ℝ), 16 ≤ x →
          1/2 ≤ U → 1 ≤ W → 3 ≤ N → 1 ≤ M →
          x^(1/2-ε) ≤ U*W → U*W ≤ x^((11:ℝ)/21) →
          c₁*x ≤ N*M → N*M ≤ c₂*x →
          x^ε*U < N → N^6*U^3*W^2 < x^(2-15*ε) →
          N^3*U^3*W^3 < x^(2-15*ε) → N^3*U^3*W^4 < x^(5/2-15*ε) →
          U*W < x^(1/2-2*ε)*N^((1:ℝ)/2) →
          ∀ (α β : ℕ → ℂ), DivisorBounded B α → DivisorBounded B β →
            RoughSupported (z0Param x) α → SiegelWalfiszAt B Csw N α →
            ∑ u ∈ (dyadicIoc U).filter (fun u => Nat.Coprime u a.natAbs),
              ∑ w ∈ (dyadicIoc W).filter (fun w => Nat.Coprime w a.natAbs),
                ‖bilinearDisc a (u*w) M N α β‖ ≤ C*x/(Real.log x)^A

def PropZhangHyp : Prop :=
  ∀ (a : ℤ), a ≠ 0 →
    ∀ (ε A B c₁ c₂ : ℝ) (Csw : ℝ → ℝ),
      0 < ε → ε ≤ 1/1000 → 0 < A → 1 ≤ B → 0 < c₁ → c₁ ≤ c₂ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (x N M U W : ℝ), 16 ≤ x →
          1 ≤ U → 1 ≤ W → 3 ≤ N → 1 ≤ M →
          x^(1/2-ε/2) ≤ U*W → U*W ≤ x^((11:ℝ)/21) →
          c₁*x ≤ N*M → N*M ≤ c₂*x →
          U^12*W^7 < x^(4-19*ε) → x^ε*W < N → N < x^(1-6*ε)/W →
          ∀ (α β : ℕ → ℂ), DivisorBounded B α → DivisorBounded B β →
            RoughSupported (z0Param x) α → SiegelWalfiszAt B Csw N α →
            ∑ u ∈ (dyadicIoc U).filter (fun u => Nat.Coprime u a.natAbs),
              ∑ w ∈ (dyadicIoc W).filter (fun w => Nat.Coprime w a.natAbs),
                ‖bilinearDisc a (u*w) M N α β‖ ≤ C*x/(Real.log x)^A

namespace LargeFactors
open SmallFactors

abbrev Input := ℝ → ℝ → ℝ → ℝ → Prop

def fouvry (ε : ℝ) : Input := fun x N U W =>
  x^(1/2-ε) ≤ U*W ∧ N^6*U^3*W^2 ≤ x^(2-15*ε) ∧
  N^3*U^3*W^3 ≤ x^(2-15*ε) ∧ N^3*U^3*W^4 ≤ x^(5/2-15*ε) ∧
  (U*W)^2 ≤ x^(1-4*ε)*N

def zhang (ε : ℝ) : Input := fun x N U W =>
  x^(1/2-ε/2) ≤ U*W ∧ W^12*U^7 ≤ x^(4-19*ε) ∧ N*U ≤ x^(1-6*ε)

def zhangGate (ε : ℝ) : ScaleGate := fun x M N Q R D I =>
  Q = 1 ∧ I = {1} ∧ M*N = x ∧ 1 ≤ D ∧ D*x^(ε/2) ≤ N ∧ N*D ≤ x^(1-5*ε) ∧
    x^(1/2-3*ε/4) ≤ D*R ∧ D*R ≤ x^(11/21+ε/10) ∧ R^12*D^7 ≤ x^(4-18*ε)

theorem zhang_pair {a : ℤ} {ε : ℝ} (h : Zhang.Kernel a ε) :
    PairSaving a (ε/100) (zhangGate ε) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,C,hC,hC,?_⟩
  filter_upwards [h] with x h
  intro M N Q R D Z J I V X c α _ hn hr _ _ _ hm _ _ _ hj hj' _ hv hX hc _ hα hgate _ _ _
  obtain ⟨_,rfl,heq,hd,h₁,h₂,h₃,h₄,h₅⟩ := hgate
  exact h heq hm hn hd hr h₁ h₂ h₃ h₄ h₅ hj hj' hv hX hc hα

structure Shift (ε x y : ℝ) : Prop where
  hx : 1 ≤ x
  hy : 1 ≤ y
  c : 4 ≤ x^(ε/1000)
  low : x^(1-ε/1000) ≤ y
  high : y ≤ x^(1+ε/1000)

theorem shift_exists {ε c₁ c₂ : ℝ} (he : 0 < ε) (hc : 0 < c₁) :
    ∀ᶠ x : ℝ in atTop, ∀ {y : ℝ}, 1 ≤ y → c₁*x ≤ y → y ≤ c₂*x → Shift ε x y := by
  have ht := tendsto_rpow_atTop (by positivity : 0 < ε/1000)
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (eventually_ge_atTop 4),
    ht.eventually (eventually_ge_atTop (1/c₁)),ht.eventually (eventually_ge_atTop c₂)]
      with x hx h₁ h₂ h₃
  intro y hy hlo hhi
  have hx₀ : 0 < x := by linarith
  refine ⟨hx,hy,h₁,?_,?_⟩
  · apply le_trans _ hlo
    rw [Real.rpow_sub hx₀,Real.rpow_one,div_le_iff₀ (by positivity)]
    have h := (div_le_iff₀ hc).mp h₂
    exact (le_mul_of_one_le_right hx₀.le h).trans_eq (by ring)
  apply hhi.trans
  rw [Real.rpow_add hx₀,Real.rpow_one,mul_comm x]
  exact mul_le_mul_of_nonneg_right h₃ hx₀.le

theorem Shift.tilt {ε x y a : ℝ} (h : Shift ε x y) (he : 0 < ε)
    (ha : 0 ≤ a) (ha' : a ≤ 5) :
    x^(a-ε/100) ≤ y^a ∧ y^a ≤ x^(a+ε/100) := by
  have hx₀ := lt_of_lt_of_le zero_lt_one h.hx
  have hy₀ := lt_of_lt_of_le zero_lt_one h.hy
  constructor
  · apply le_trans _ (Real.rpow_le_rpow (by positivity) h.low ha)
    rw [← Real.rpow_mul hx₀.le]
    exact Real.rpow_le_rpow_of_exponent_le h.hx (by nlinarith)
  apply (Real.rpow_le_rpow hy₀.le h.high ha).trans
  rw [← Real.rpow_mul hx₀.le]
  exact Real.rpow_le_rpow_of_exponent_le h.hx (by nlinarith)

theorem Shift.logs {ε x y : ℝ} (h : Shift ε x y) (he : 0 < ε) (he' : ε ≤ 1/1000)
    (hx : 2 ≤ Real.log x) :
    Real.log x ≤ 2*Real.log y ∧ Real.log y ≤ (Real.log x)^2 := by
  have hx₀ := lt_of_lt_of_le zero_lt_one h.hx
  have hy₀ := lt_of_lt_of_le zero_lt_one h.hy
  have h₁ := Real.log_le_log (by positivity) h.low
  have h₂ := Real.log_le_log hy₀ h.high
  rw [Real.log_rpow hx₀] at h₁ h₂
  constructor <;> nlinarith

structure Base (ε x N U W : ℝ) : Prop where
  u : 1/2 ≤ U
  w : 1/2 ≤ W
  size : U*W ≤ x^((11:ℝ)/21)
  n : x^ε*U ≤ N

theorem Shift.base {ε x y N U W t : ℝ} (h : Shift ε x y) (he : 0 < ε)
    (he' : ε ≤ 1/1000) (ht : 0 < t) (ht' : t ≤ ε/50)
    (hbase : Base ε x N U W) :
    2*U ≤ y ∧ 2*W ≤ y ∧ y^t ≤ N ∧ 2*U*y^(t/32) ≤ y := by
  have hx₀ := lt_of_lt_of_le zero_lt_one h.hx
  have hy₀ := lt_of_lt_of_le zero_lt_one h.hy
  have hu : 0 < U := by linarith [hbase.u]
  have hw : 0 < W := by linarith [hbase.w]
  have he₁ : 4*(U*W) ≤ x^(ε/1000)*x^((11:ℝ)/21) :=
    mul_le_mul h.c hbase.size (by positivity) (by positivity)
  have h₁ : 4*(U*W)*y^(t/32) ≤ y := by
    apply (mul_le_mul he₁ (h.tilt he (show 0 ≤ t/32 by positivity) (by linarith)).2
      (by positivity) (by positivity)).trans
    apply le_trans _ h.low
    rw [← Real.rpow_add hx₀,← Real.rpow_add hx₀]
    exact Real.rpow_le_rpow_of_exponent_le h.hx (by linarith)
  have h₂ := (le_mul_of_one_le_right (by positivity : 0 ≤ 4*(U*W))
    (Real.one_le_rpow h.hy (by positivity : 0 ≤ t/32))).trans h₁
  refine ⟨by nlinarith [hbase.w],by nlinarith [hbase.u],?_,?_⟩
  · apply le_trans _ hbase.n
    apply le_of_mul_le_mul_right _ (by norm_num : (0:ℝ) < 4)
    have h₃ : y^t*4 ≤ x^ε := by
      apply (mul_le_mul (h.tilt he ht.le (by linarith)).2 h.c (by norm_num) (by positivity)).trans
      rw [← Real.rpow_add hx₀]
      exact Real.rpow_le_rpow_of_exponent_le h.hx (by linarith)
    exact h₃.trans ((le_mul_of_one_le_right (by positivity : 0 ≤ x^ε)
      (show 1 ≤ U*4 by linarith [hbase.u])).trans_eq (by ring))
  exact (mul_le_mul_of_nonneg_right (by nlinarith [hbase.w] : 2*U ≤ 4*(U*W))
    (by positivity : 0 ≤ y^(t/32))).trans h₁

structure Shell (ε x U W D R : ℝ) : Prop where
  d : 1 ≤ D
  r : 1 ≤ R
  above : D ≤ x^(ε/100)*U
  side : R ≤ x^(ε/100)*W
  below : U*W ≤ x^(ε/100)*(D*R)

theorem shell_of_bounds {t ε x y U W D R : ℝ}
    (h : Shift ε x y) (ht : 0 < t) (ht' : t ≤ ε/50) (he' : ε ≤ 1/1000)
    (hu : 0 ≤ U) (hw : 0 ≤ W) (hd : 1 ≤ D) (hr : 1 ≤ R)
    (h₁ : D ≤ 2*U*y^(t/32)) (h₂ : R ≤ 2*W) (h₃ : U*W ≤ 4*(D*R)) :
    Shell ε x U W D R := by
  have hx₀ := lt_of_lt_of_le zero_lt_one h.hx
  have hy₀ := lt_of_lt_of_le zero_lt_one h.hy
  have hd₀ := zero_le_one.trans hd
  have hr₀ := zero_le_one.trans hr
  have h₄ : 4 ≤ x^(ε/100) := h.c.trans
    (Real.rpow_le_rpow_of_exponent_le h.hx (by linarith))
  refine ⟨hd,hr,h₁.trans ?_,h₂.trans (mul_le_mul_of_nonneg_right (by linarith) hw),
    h₃.trans (mul_le_mul_of_nonneg_right h₄ (by positivity))⟩
  have hv : y^(t/32) ≤ x^(ε/1000) := by
    have hsmall : y ≤ x^((8:ℝ)/5) :=
      h.high.trans (Real.rpow_le_rpow_of_exponent_le h.hx (by linarith))
    apply (Real.rpow_le_rpow hy₀.le hsmall (by positivity : 0 ≤ t/32)).trans
    rw [← Real.rpow_mul hx₀.le]
    exact Real.rpow_le_rpow_of_exponent_le h.hx (by linarith)
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ hu
  apply (mul_le_mul (by linarith [h.c] : 2 ≤ x^(ε/1000)) hv (by positivity) (by positivity)).trans
  rw [← Real.rpow_add hx₀]
  exact Real.rpow_le_rpow_of_exponent_le h.hx (by linarith)

theorem shell_n {ε x y U W D R N : ℝ} (h : Shift ε x y) (he : 0 < ε) (he' : ε ≤ 1/1000)
    (hs : Shell ε x U W D R) (hb : Base ε x N U W) : D*y^(ε/2) ≤ N := by
  have hx₀ := lt_of_lt_of_le zero_lt_one h.hx
  have hy₀ := lt_of_lt_of_le zero_lt_one h.hy
  have hu : 0 < U := by linarith [hb.u]
  apply le_trans _ hb.n
  apply (mul_le_mul hs.above (h.tilt he (by positivity : 0 ≤ ε/2) (by linarith)).2
    (by positivity) (by positivity)).trans
  rw [mul_right_comm,← Real.rpow_add hx₀]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h.hx (by linarith)) hu.le

theorem shell_min {ε x y U W D R a b : ℝ} (h : Shift ε x y) (he : 0 < ε)
    (hs : Shell ε x U W D R) (ha : 0 ≤ a) (ha' : a ≤ 5) (hab : a+ε/100+ε/100 ≤ b)
    (hb : x^b ≤ U*W) : y^a ≤ D*R := by
  have hx₀ := lt_of_lt_of_le zero_lt_one h.hx
  apply le_of_mul_le_mul_left _ (by positivity : 0 < x^(ε/100))
  apply le_trans _ (hb.trans hs.below)
  apply (mul_le_mul_of_nonneg_left (h.tilt he ha ha').2 (by positivity : 0 ≤ x^(ε/100))).trans
  rw [← Real.rpow_add hx₀]
  exact Real.rpow_le_rpow_of_exponent_le h.hx (by linarith)

theorem shell_price {ε x y U W D R C F a b : ℝ} (i j : ℕ)
    (h : Shift ε x y) (he : 0 < ε) (hs : Shell ε x U W D R)
    (hc : 0 ≤ C) (hf : 0 ≤ F) (ha : 0 ≤ a) (ha' : a ≤ 5)
    (hab : ((i:ℝ)+j)*(ε/100)+b ≤ a-ε/100)
    (hb : C*U^i*W^j ≤ x^b*F) :
    C*D^i*R^j ≤ y^a*F := by
  have hx₀ := lt_of_lt_of_le zero_lt_one h.hx
  have hd := zero_le_one.trans hs.d
  have hr := zero_le_one.trans hs.r
  apply le_trans (b := C*(x^(ε/100)*U)^i*(x^(ε/100)*W)^j)
  · have h₁ := pow_le_pow_left₀ hd hs.above i
    have h₂ := pow_le_pow_left₀ hr hs.side j
    exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ hc) h₂ (pow_nonneg hr _)
      (mul_nonneg hc (pow_nonneg (hd.trans hs.above) _))
  rw [mul_pow,mul_pow,show C*((x^(ε/100))^i*U^i)*((x^(ε/100))^j*W^j) =
    ((x^(ε/100))^i*(x^(ε/100))^j)*(C*U^i*W^j) by ring]
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (x^(ε/100))^i*(x^(ε/100))^j)).trans
  rw [← mul_assoc,← Real.rpow_mul_natCast hx₀.le,← Real.rpow_mul_natCast hx₀.le,
    ← Real.rpow_add hx₀,← Real.rpow_add hx₀]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le h.hx
    (show ε/100*i+ε/100*j+b ≤ a-ε/100 by linarith)).trans (h.tilt he ha ha').1) hf

def Admissible (ε : ℝ) (S : Input) (P : ScaleGate) :=
  ∀ {x y M N U W D R : ℝ}, Shift ε x y → Base ε x N U W →
    S x N U W → 1 ≤ N → M*N = y → Shell ε x U W D R → P y M N 1 R D {1}

theorem fouvry_gate {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/1000) :
    Admissible ε (fouvry ε) (twoBranches (ε/50)) := by
  intro x y M N U W D R h hb hi hn _ hs
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hi
  have hn₀ := zero_le_one.trans hn
  apply Or.inr
  rw [show 50*(ε/50) = ε by ring]
  refine ⟨he',rfl,rfl,hs.d,hs.r,shell_n h he he' hs hb,
    shell_min h he hs (by linarith) (by linarith) (by linarith) h₀,?_,?_,?_,?_⟩
  · simpa only [mul_one] using shell_price (C := N^6) (F := 1) (a := 2-14*ε)
      (b := 2-15*ε) 3 2 h he hs (by positivity) zero_le_one
      (by linarith) (by linarith) (by norm_num; linarith) (by rwa [mul_one])
  · simpa only [mul_one] using shell_price (C := N^3) (F := 1) (a := 2-14*ε)
      (b := 2-15*ε) 3 3 h he hs (by positivity) zero_le_one
      (by linarith) (by linarith) (by norm_num; linarith) (by rwa [mul_one])
  · simpa only [mul_one] using shell_price (C := N^3) (F := 1) (a := 5/2-14*ε)
      (b := 5/2-15*ε) 3 4 h he hs (by positivity) zero_le_one
      (by linarith) (by linarith) (by norm_num; linarith) (by rwa [mul_one])
  rw [mul_pow]
  simpa only [one_mul] using shell_price (C := 1) (F := N) (a := 1-7*ε/2)
    (b := 1-4*ε) 2 2 h he hs zero_le_one hn₀ (by linarith) (by linarith)
      (by norm_num; linarith) (by rw [one_mul,← mul_pow]; exact h₄)

theorem zhang_gate {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/1000) :
    Admissible ε (zhang ε) (zhangGate ε) := by
  intro x y M N U W D R h hb hi hn hmn hs
  obtain ⟨h₀,h₁,h₂⟩ := hi
  have hn₀ := zero_le_one.trans hn
  refine ⟨rfl,rfl,hmn,hs.d,shell_n h he he' hs hb,?_,
    shell_min h he hs (by linarith) (by linarith) (by linarith) h₀,?_,?_⟩
  · simpa only [pow_one,pow_zero,mul_one] using shell_price (C := N) (F := 1) (a := 1-5*ε)
      (b := 1-6*ε) 1 0 h he hs hn₀ zero_le_one
      (by linarith) (by linarith) (by norm_num; linarith) (by simpa using h₂)
  · simpa only [one_mul,pow_one,mul_one] using shell_price (C := 1) (F := 1)
      (a := 11/21+ε/10) (b := 11/21) 1 1 h he hs zero_le_one zero_le_one
      (by linarith) (by linarith) (by norm_num; linarith) (by simpa using hb.size)
  rw [mul_comm (R^12)]
  simpa only [one_mul,mul_one] using shell_price (C := 1) (F := 1) (a := 4-18*ε)
    (b := 4-19*ε) 7 12 h he hs zero_le_one zero_le_one
    (by linarith) (by linarith) (by norm_num; linarith)
    (by rw [one_mul,mul_one,mul_comm (U^7)]; exact h₁)

theorem screen_cut {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ∀ᶠ y : ℝ in atTop, ∀ {D : ℝ}, 1 ≤ D → D ≤ y → Rotation.screen k ⌊4*D⌋₊ ≤ y^t := by
  let e := t/(k+1:ℝ)
  have he : 0 < e := by unfold e; positivity
  filter_upwards [eventually_ge_atTop (4:ℝ),mixed_divisors he] with y hy h
  intro D hd hd'
  have hy' : 1 ≤ y := by linarith
  have hp : 1 ≤ ⌊4*D⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hne : (Icc 1 ⌊4*D⌋₊).Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,hp⟩⟩
  obtain ⟨n,hn,hn'⟩ := Finset.exists_mem_eq_sup _ hne (fun n => n.divisors.card)
  have hu : (n:ℝ) ≤ y^8 := by
    apply (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans
    apply (Nat.floor_le (by linarith : 0 ≤ 4*D)).trans
    exact (show 4*D ≤ y^2 by nlinarith).trans (pow_le_pow_right₀ hy' (by decide))
  unfold Rotation.screen
  rw [hn']
  apply (pow_le_pow_left₀ (by positivity) (h n (mem_Icc.mp hn).1 hu) k).trans
  rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ y)]
  apply Real.rpow_le_rpow_of_exponent_le hy'
  unfold e
  field_simp
  nlinarith

theorem large_cap {ε t y D N B : ℝ} {L k : ℕ}
    (hy : 1 ≤ y) (ht : 0 < t) (ht' : t ≤ ε/50)
    (hd : 1 ≤ D) (hdn : D*y^(ε/2) ≤ N)
    (hb : 1 ≤ B) (hb' : B ≤ y^(t/4)) (hl : (L:ℝ) < B^3)
    (hs : Rotation.screen k ⌊4*D⌋₊ ≤ y^t) :
    Rotation.capacity k L ⌊4*D⌋₊ ≤ 16*N ∧ D*B^2 ≤ N := by
  have hy₀ := lt_of_lt_of_le zero_lt_one hy
  have hd₀ := lt_of_lt_of_le zero_lt_one hd
  have hb₀ := lt_of_lt_of_le zero_lt_one hb
  have hu : B^3 ≤ y^t := by
    apply (pow_le_pow_left₀ hb₀.le hb' 3).trans
    rw [← Real.rpow_mul_natCast hy₀.le]
    apply Real.rpow_le_rpow_of_exponent_le hy
    push_cast
    linarith
  have hl' : Real.sqrt L ≤ y^t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    exact (hl.le.trans hu).trans (le_self_pow₀ (Real.one_le_rpow hy ht.le) (by decide))
  have hn₀ : 0 < N := lt_of_lt_of_le (by positivity) hdn
  constructor
  · apply (min_le_right _ _).trans
    apply le_trans (b := 4*D*y^t*y^t)
    · have := Rotation.screen_nonneg k ⌊4*D⌋₊
      have hd' := Nat.floor_le (by positivity : 0 ≤ 4*D)
      gcongr
    rw [mul_assoc,← Real.rpow_add hy₀,mul_assoc]
    have hh := (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hy (by linarith : t+t ≤ ε/2)) hd₀.le).trans hdn
    linarith
  exact (mul_le_mul_of_nonneg_left (((pow_le_pow_right₀ hb (by decide : 2 ≤ (3:ℕ))).trans hu).trans
    (Real.rpow_le_rpow_of_exponent_le hy (by linarith : t ≤ ε/2))) hd₀.le).trans hdn

open scoped Classical

noncomputable def levels (ε x y U W : ℝ) :=
  ((range (Physical.width y)) ×ˢ (range (Physical.width y))).filter
    fun w => Shell ε x U W (scale w.1) (scale w.2) ∧ scale w.2 ≤ 2*W

theorem level_card {ε x y U W : ℝ} :
    (levels ε x y U W).card ≤ (Physical.width y)^3 := by
  unfold levels
  apply (card_filter_le _ _).trans
  rw [card_product,card_range,← sq]
  exact pow_le_pow_right₀ (show 1 ≤ Physical.width y from Nat.succ_pos _) (by decide)

theorem large_assign {ε t x y Z U W B N : ℝ} {s : ℕ × ℕ}
    (hx : Shift ε x y) (he : 0 < ε) (he' : ε ≤ 1/1000) (ht : 0 < t) (ht' : t ≤ ε/50)
    (hb : Base ε x N U W) (h₁ : U < (s.1:ℝ) ∧ (s.1:ℝ) ≤ 2*U)
    (h₂ : W < (s.2:ℝ) ∧ (s.2:ℝ) ≤ 2*W)
    (hz : 1 ≤ Z) (hB : 1 ≤ B) (hu : (Z*B)^Nat.log 2 ⌊B⌋₊ ≤ y^(t/32))
    (hs : ¬ (SmoothTail.exceptional Z B s.1 ∨ SmoothTail.exceptional Z B s.2)) :
    ∃ w ∈ levels ε x y U W,
      splitCover (smallShell (scale w.1)) {1} (roughShell (scale w.2) Z) (castPair s) := by
  have hu₀ : 0 < U := by linarith [hb.u]
  have hw₀ : 0 < W := by linarith [hb.w]
  have hn₁ : 0 < s.1 := by exact_mod_cast hu₀.trans h₁.1
  have hn₂ : 0 < s.2 := by exact_mod_cast hw₀.trans h₂.1
  obtain ⟨v,r,hv,hr,heq,hv',hr'⟩ := split_safe hn₂ hz hB hu (fun h => hs (.inr h))
  let d := (s.1:ℤ)*v
  have hd : 0 < d := by unfold d; positivity
  have hcast : (d:ℝ) = (s.1:ℝ)*v := by simp [d]
  have hd' : (d:ℝ) ≤ 2*U*y^(t/32) := by
    rw [hcast]
    exact mul_le_mul h₁.2 hv' (by positivity) (by positivity)
  obtain ⟨_,hw',_,hu'⟩ := hx.base he he' ht ht' hb
  have hr₁ : ((r:ℤ):ℝ) ≤ 2*W := by
    rw [Int.cast_natCast]
    exact (Nat.cast_le.mpr (show r ≤ s.2 by
      rw [← heq]; exact Nat.le_mul_of_pos_left _ hv)).trans h₂.2
  obtain ⟨i,hi,hdi⟩ := assigned_band hd (hd'.trans hu')
  obtain ⟨j,hj,hrj⟩ := assigned_band (show 0 < (r:ℤ) by exact_mod_cast hr) (hr₁.trans hw')
  have hlow : U*W ≤ 4*(scale i*scale j) := by
    apply (mul_le_mul h₁.1.le h₂.1.le hw₀.le (by positivity)).trans
    have h : (s.1:ℝ)*s.2 = (d:ℝ)*((r:ℤ):ℝ) := by
      rw [hcast,Int.cast_natCast,← heq,Nat.cast_mul,mul_assoc]
    rw [h]
    exact (mul_le_mul hdi.2 hrj.2 (by positivity) (by unfold scale; positivity :
      0 ≤ 2*scale i)).trans_eq (by ring)
  have hi' : 1 ≤ scale i := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hj' : 1 ≤ scale j := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hlev := shell_of_bounds hx ht ht' he' hu₀.le hw₀.le hi' hj'
    (hdi.1.trans hd') (hrj.1.trans hr₁) hlow
  refine ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hlev,hrj.1.trans hr₁⟩,d,?_,s.1,v,rfl,
    1,mem_singleton_self _,r,roughShell_mem (by positivity) hrj hr',mul_one _,?_⟩
  · refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,?_⟩,hdi.1⟩
    have hh := Nat.le_floor (show (d.natAbs:ℝ) ≤ 4*scale i by
      rw [← Int.cast_natCast,Int.natAbs_of_nonneg hd.le]; linarith [hdi.2])
    change d ≤ (⌊4*scale i⌋₊:ℤ)
    omega
  change (v:ℤ)*r = (s.2:ℤ)
  exact_mod_cast heq

theorem single_rough {R Z : ℝ} {y : ℤ}
    (h : y ∈ productSet {1} (roughShell R Z)) : roughAt Z y := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  obtain ⟨hq,hr⟩ := mem_product.mp hz
  rw [mem_singleton.mp hq,one_mul]
  exact (roughShell_range hr).2

set_option maxHeartbeats 1600000 in
theorem wide_sum {t ε : ℝ} (ht : 0 < t) (ht' : t ≤ ε/50)
    (he : 0 < ε) (he' : ε ≤ 1/1000) {a : ℤ} (ha : a ≠ 0)
    {P : ScaleGate} {S : Input} (hP : PairSaving a t P) (hG : Admissible ε S P)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℝ in atTop,
      ∀ {x M N U W E B : ℝ} {L : ℕ} {T X : Finset ℤ} {α β : ℤ → ℂ},
      Shift ε x y → Base ε x N U W → S x N U W → M*N = y → 1 ≤ M → 1 ≤ N →
      (∀ n ∈ X, central N n) → (∀ m ∈ T, central M m) →
      (∀ n ∈ X, ‖α n‖ ≤ Recovery.tau n.natAbs^k) →
      (∀ m ∈ T, ‖β m‖ ≤ Recovery.tau m.natAbs^k) →
      1 ≤ B → B ≤ y^(t/4) → (B^3*B)^Nat.log 2 ⌊B⌋₊ ≤ y^(t/32) →
      B^2 ≤ (L:ℝ) → (L:ℝ) < B^3 → (∀ n ∈ X, roughAt (B^3) n) →
      0 ≤ E → (L:ℝ)^2*(2*E)*B ≤ N → unitErrors X α L E →
      ∑ s ∈ pairBox a U W, discCost a T X α β (s.1*s.2:ℕ) ≤
        (Physical.width y:ℝ)^3*Real.sqrt (C*(major k y)^6*(M*N)^2/B)+
          Real.sqrt (24*(⌊40*y⌋₊:ℝ)^2*(major k y)^6/B) := by
  obtain ⟨C,F,hC,hF,h⟩ := split_bound ht ha hP hk
  refine ⟨8*(C+4419+114*F),by positivity,?_⟩
  filter_upwards [h,screen_cut ht (2*(k+1)),eventually_ge_atTop (16*|(a:ℝ)|)]
    with y h hsieve hya
  intro x M N U W E B L T X α β hshift hbase hsource hmn hm hn hX hT hα hβ
    hb hbt hsafe hl hz hrX he₀ hes hsw
  have hy := hshift.hy
  have hy₀ : 0 < y := by linarith
  have hn₀ : 0 < N := by linarith
  have hm₀ : 0 < M := by linarith
  have hu₀ : 0 < U := by linarith [hbase.u]
  have hw₀ : 0 < W := by linarith [hbase.w]
  have hb₀ : 0 < B := by linarith
  have hz₁ : 1 ≤ B^3 := one_le_pow₀ hb
  have hl₀ : 0 < L := by
    exact_mod_cast (show (0:ℝ) < L from lt_of_lt_of_le (by positivity) hl)
  have hlo : y ≤ 8*(M*N) := by linarith
  have hhi : M*N ≤ 8*y := by linarith
  have hn' : N ≤ y := (le_mul_of_one_le_left hn₀.le hm).trans hmn.le
  obtain ⟨hu,hw,_,_⟩ := hshift.base he he' ht ht' hbase
  let p := fun s : ℕ × ℕ => SmoothTail.exceptional (B^3) B s.1 ∨ SmoothTail.exceptional (B^3) B s.2
  rw [← sum_filter_add_sum_filter_not (pairBox a U W) p,add_comm]
  apply add_le_add
  · let G := (pairBox a U W).filter (fun s => ¬ p s)
    let J := fun w : ℕ × ℕ => smallShell (scale w.1)
    let V := fun w : ℕ × ℕ => roughShell (scale w.2) (B^3)
    let Wt := fun w : ℕ × ℕ => splitCover (J w) {1} (V w)
    let K := 8*(C+4419+114*F)*(major k y)^6*(M*N)^2/B
    have hcov : ∀ s ∈ G.image castPair, ∃ w ∈ levels ε x y U W, Wt w s := by
      intro z hz'
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hz'
      obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hs).1
      exact large_assign (s := s) hshift he he' ht ht' hbase
        (dyadic_bounds hu₀ (mem_filter.mp h₁).1) (dyadic_bounds hw₀ (mem_filter.mp h₂).1)
        hz₁ hb hsafe (mem_filter.mp hs).2
    have hcover := sum_by_filters (G.image castPair) (levels ε x y U W) Wt
      (fun s => discCost a T X α β (s.1*s.2)) (fun _ => discCost_nonneg _ _ _ _ _ _) hcov
    rw [sum_image castPair_inj.injOn] at hcover
    simp only [castPair,← Nat.cast_mul] at hcover
    apply hcover.trans
    apply le_trans (b := ∑ _w ∈ levels ε x y U W, Real.sqrt K)
    · apply sum_le_sum
      intro w hw'
      obtain ⟨hlev,hr'⟩ := (mem_filter.mp hw').2
      have hd := hlev.d
      have hd₀ := lt_of_lt_of_le zero_lt_one hd
      have hdn := shell_n hshift he he' hlev hbase
      have hdy : scale w.1 ≤ y := (le_mul_of_one_le_right hd₀.le
        (Real.one_le_rpow hy (by positivity))).trans (hdn.trans hn')
      obtain ⟨hcap,hdb⟩ := large_cap hy ht ht' hd hdn hb hbt hz (hsieve hd hdy)
      have hj : J w ⊆ positives (4*scale w.1) := filter_subset _ _
      have hj' : ∀ d ∈ J w, scale w.1 ≤ (d:ℝ) := fun _ h' => (mem_filter.mp h').2
      have hi : ∀ q ∈ ({1}:Finset ℤ), central 1 q := by
        intro q hq
        rw [mem_singleton.mp hq]
        norm_num [central]
      have hv : ∀ r ∈ V w, central (scale w.2) r := fun _ h' => (roughShell_range h').1
      have hg := h (S := (G.image castPair).filter (Wt w)) (β := β) le_rfl hn hlev.r hy hn'
        (hr'.trans hw) hm hlo hhi (by linarith) hj hj' hi hv hX hT
        (fun _ h' => (mem_filter.mp h').2) hα (hG hshift hbase hsource hn hmn hlev)
        hl₀ hz hrX (fun _ h' => single_rough h') (by positivity) (unit_spread hn₀ hX hsw)
      have hk' := square_remove hC.le hF.le hy hm hn hn' le_rfl hlev.r hy (hr'.trans hw) hlo hhi
        hd₀ hcap hb hbt hdb (hl.trans hz.le) (by positivity) hl hes hj hT hβ hg
      exact Real.le_sqrt_of_sq_le hk'
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact_mod_cast (level_card (ε := ε) (x := x) (y := y) (U := U) (W := W))
  have hc := shifted_box hy₀ hm₀ hn₀ hya hlo hhi hX
  have hc' : ShiftBox a T X ⌊40*y⌋₊ :=
    ⟨hc.pos,fun _ h' => hc.range _ (central_mem hm₀ (hT _ h'))⟩
  have hlog : Recovery.logs (4*(2*k+1)) ⌊40*y⌋₊ ≤ major k y :=
    major_logs hy (by unfold logIndex; omega) ((Nat.floor_le (by positivity)).trans (by nlinarith))
  exact tail_bound hc' hα hβ ((filter_subset p _).trans
    (box_subset hy hu hw (box_transfer hu₀ hw₀ a))) (major_one k hy) hlog hz₁ hb
    (fun _ h' => (mem_filter.mp h').2)

set_option maxHeartbeats 1300000 in
theorem large_range {t ε : ℝ} (ht : 0 < t) (ht' : t ≤ ε/50)
    (he : 0 < ε) (he' : ε ≤ 1/1000) {a : ℤ} (ha : a ≠ 0)
    {P : ScaleGate} {S : Input} (hP : PairSaving a t P) (hG : Admissible ε S P)
    {B c₁ c₂ : ℝ} (A : ℝ) (Csw : ℝ → ℝ)
    (hb : 1 ≤ B) (hc : 0 < c₁) (hc' : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {N M U W : ℝ} {α β : ℕ → ℂ}, 3 ≤ N → 1 ≤ M →
        Base ε x N U W → S x N U W → c₁*x ≤ N*M → N*M ≤ c₂*x →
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
  have hc₂ := hc.trans_le hc'
  obtain ⟨C,hC,h⟩ := wide_sum ht ht' he he' ha hP hG hk
  obtain ⟨X,hX⟩ := eventually_atTop.1 (h.and
    ((eventually_ge_atTop (1:ℝ)).and ((Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (8:ℝ))).and ((extraction_cut ht hp).and
        (sw_input_price (p := p) ht (show 0 ≤ K from abs_nonneg _))))))
  refine ⟨(40*Real.sqrt C+40*Real.sqrt 24)*c₂*(2:ℝ)^⌈A⌉₊,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (X/c₁),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2:ℝ)),
    support_cut (show 0 < 2*p by omega),shift_exists (ε := ε) (c₂ := c₂) he hc]
    with x hx hx' hl hcut hscale
  intro N M U W α β hn hm hbase hsource hmn hmn' hα hβ hr hsw
  let y := N*M
  have hx₀ : 0 < x := by linarith
  have hN₀ : 0 < N := by linarith
  have hM₀ : 0 < M := by linarith
  have hy₀ : 0 < y := mul_pos hN₀ hM₀
  have hy : X ≤ y := ((div_le_iff₀ hc).mp hx').trans ((mul_comm x c₁).le.trans hmn)
  obtain ⟨hfull,hy₁,hly,hb',hs⟩ := hX y hy
  have hshift := hscale hy₁ hmn hmn'
  have hn' := (hshift.base he he' ht ht' hbase).2.2.1
  obtain ⟨hlog,hlog'⟩ := hshift.logs he he' hl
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
  have hact : active N α ⊆ dyadicIoc N := filter_subset _ _
  have hb₀ : 0 ≤ B := by linarith
  have hsw' := sw_transfer (by linarith : 1 < N) hsw ⌈D^2⌉₊ (by omega : 1 < 5*p+1)
  obtain ⟨he₀,he₁⟩ := hs N hn'
  rw [← disc_total]
  apply le_trans _ (rescale_price hx₀ hy₀ (by positivity) hmn' (by linarith) hlog)
  apply le_trans _ (account_total k ⌈A⌉₊ hy₁ hly (mul_pos hM₀ hN₀) hmny hC.le)
  exact hfull hshift hbase hsource (mul_comm M N) hm (by linarith)
    (in_range hN₀ hact) (in_range hM₀ Subset.rfl)
    (div_transfer hb₀ hact hα) (div_transfer hb₀ Subset.rfl hβ)
    (by linarith : 1 ≤ D) hb'.2.1 hb'.2.2 (Nat.le_ceil _) hd'
    (support_transfer hzy hr) he₀ he₁ hsw'

theorem all_ranges {t ε : ℝ} (ht : 0 < t) (ht' : t ≤ ε/50)
    (he : 0 < ε) (he' : ε ≤ 1/1000) {a : ℤ} (ha : a ≠ 0)
    {P : ScaleGate} {S : Input} (hP : PairSaving a t P) (hG : Admissible ε S P)
    {A B c₁ c₂ : ℝ} (Csw : ℝ → ℝ)
    (hA : 0 < A) (hb : 1 ≤ B) (hc : 0 < c₁) (hc' : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {x N M U W : ℝ} {α β : ℕ → ℂ}, 16 ≤ x → 3 ≤ N → 1 ≤ M →
        Base ε x N U W → S x N U W → c₁*x ≤ N*M → N*M ≤ c₂*x →
        DivisorBounded B α → DivisorBounded B β →
        RoughSupported (z0Param x) α → SiegelWalfiszAt B Csw N α →
        (∑ u ∈ (dyadicIoc U).filter (fun n => Nat.Coprime n a.natAbs),
          ∑ w ∈ (dyadicIoc W).filter (fun n => Nat.Coprime n a.natAbs),
            ‖bilinearDisc a (u*w) M N α β‖) ≤ C*x/(Real.log x)^A := by
  obtain ⟨C,hC,h⟩ := large_range ht ht' he he' ha hP hG A Csw hb hc hc'
  obtain ⟨X,hX⟩ := eventually_atTop.1 h
  let R := reserve a ⌊4*X⌋₊ ⌊2*c₂*X⌋₊ ⌈B⌉₊*(Real.log X)^A
  refine ⟨max C R,hC.trans_le (le_max_left _ _),?_⟩
  intro x N M U W α β hx hn hm hbase hsource hmn hmn' hα hβ hr hsw
  have hx₀ : 0 < x := by linarith
  have hl := Real.log_pos (by linarith : 1 < x)
  rcases le_total X x with hle|hle
  · apply (hX x hle hn hm hbase hsource hmn hmn' hα hβ hr hsw).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) hx₀.le) (by positivity)
  apply (apply_reserve (a := a) (by linarith) hα hβ hx hle hA
    (hc.trans_le hc') hbase.u hbase.w hn hm hbase.size hmn').trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right _ _) hx₀.le) (by positivity)

end LargeFactors

open LargeFactors

theorem propFouvry : PropFouvryHyp := by
  intro a ha ε A B c₁ c₂ Csw he he' hA hb hc hc'
  have ht : 0 < ε/50 := by positivity
  obtain ⟨C,hC,h⟩ := all_ranges ht le_rfl he he' ha (shape_saving ht (by linarith) ha)
    (fouvry_gate he he') Csw hA hb hc hc'
  refine ⟨C,hC,?_⟩
  intro x N M U W hx hu hw hn hm hlo hhi hmn hmn' hN h₁ h₂ h₃ h₄ α β hα hβ hr hsw
  have hu₀ : 0 < U := by linarith
  have hw₀ : 0 < W := by linarith
  have hn₀ : 0 < N := by linarith
  have hx₀ : 0 < x := by linarith
  have hh : (U*W)^2 ≤ x^(1-4*ε)*N := by
    apply (pow_le_pow_left₀ (by positivity) h₄.le 2).trans
    rw [mul_pow,← Real.rpow_mul_natCast hx₀.le,← Real.rpow_mul_natCast hn₀.le]
    push_cast
    exact le_of_eq (by rw [show (1/2-2*ε)*2 = 1-4*ε by ring,
      show (1/2:ℝ)*2 = 1 by norm_num,Real.rpow_one])
  exact h hx hn hm ⟨hu,by linarith,hhi,hN.le⟩ ⟨hlo,h₁.le,h₂.le,h₃.le,hh⟩
    hmn hmn' hα hβ hr hsw

-- Section 17 needs a separate pair of nonzero-frequency estimates.
-- The deduction from them is independent of the Fouvry branch.
theorem propZhang_of_kernel
    (hZ : ∀ {a : ℤ}, a ≠ 0 → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1/1000 → Zhang.Kernel a ε) :
    PropZhangHyp := by
  intro a ha ε A B c₁ c₂ Csw he he' hA hb hc hc'
  have ht : 0 < ε/100 := by positivity
  obtain ⟨C,hC,h⟩ := all_ranges ht (by linarith) he he' ha (zhang_pair (hZ ha he he'))
    (zhang_gate he he') Csw hA hb hc hc'
  refine ⟨C,hC,?_⟩
  intro x N M U W hx hu hw hn hm hlo hhi hmn hmn' h₁ hN h₂ α β hα hβ hr hsw
  have hw₀ : 0 < W := by linarith
  rw [mul_comm U W] at hlo hhi
  have hg := h (U := W) (W := U) hx hn hm ⟨by linarith,by linarith,hhi,hN.le⟩
    ⟨hlo,h₁.le,((lt_div_iff₀ hw₀).mp h₂).le⟩ hmn hmn' hα hβ hr hsw
  rw [sum_comm]
  simpa only [Nat.mul_comm] using hg

end MaynardReduction.TripleDispersion
