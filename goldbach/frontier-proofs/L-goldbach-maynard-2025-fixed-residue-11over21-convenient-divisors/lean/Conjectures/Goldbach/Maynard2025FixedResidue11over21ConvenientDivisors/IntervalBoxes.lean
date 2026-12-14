import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.WindowInputs

/- The full private endpoint consumes one analytic input at the prime
interval scale. Unit faces are estimated by unconditional BV rather than
dropped or promoted to general dyadic rectangles. Abel summation is only
applied after the modulus average. Nontrivial powers are summed by divisors
of n minus a, with the single singular integer charged separately. -/
namespace MaynardReduction.IntervalBoxes
open Finset Filter TripleBDH TripleBoxes TripleDispersion PrimeWindows WindowInputs
open scoped Classical
noncomputable section

def Theorem11PrimeIntervalHyp : Prop :=
  ∀ a : ℤ, a ≠ 0 → ∀ ε A : ℝ, 0 < ε → 0 < A →
    ∃ C : ℝ, 0 < C ∧ ∀ x Q R : ℝ, 16 ≤ x → MaynardModuliRegion x ε Q R →
      ∀ L U : ℕ, ⌊x/2⌋₊ ≤ L → U ≤ ⌊x⌋₊ →
        ∑ q ∈ good a Q, ∑ r ∈ good a R, |primeDisc a (q*r) L U| ≤ C*x/(Real.log x)^A

def faces (a : ℤ) (Q : ℝ) := (Icc 1 ⌊Q⌋₊).filter fun q => q.Coprime a.natAbs

def levels (Q : ℝ) := range (Nat.log 2 ⌊Q⌋₊+1)

lemma on_level {q : ℕ} {Q : ℝ} {a : ℤ} (hq : q ∈ faces a Q) (hn : q ≠ 1) :
    ∃ i ∈ levels Q, q ∈ good a ((2:ℝ)^i) := by
  obtain ⟨h,hc⟩ := mem_filter.mp hq
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp h
  have hp : q-1 ≠ 0 := by omega
  let i := Nat.log 2 (q-1)
  have hi : 2^i ≤ q-1 := Nat.pow_log_le_self 2 hp
  have hj : q-1 < 2*2^i := by rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by norm_num) _
  refine ⟨i,mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b:=2) (by omega : q-1 ≤ ⌊Q⌋₊))),
    mem_filter.mpr ⟨(mem_dyad (by positivity)).mpr ⟨?_,?_⟩,hc⟩⟩
  · exact_mod_cast (by omega : 2^i < q)
  exact_mod_cast (by omega : q ≤ 2*2^i)

lemma level_scale {Q : ℝ} (hq : 1 ≤ Q) {i : ℕ} (hi : i ∈ levels Q) :
    1 ≤ (2:ℝ)^i ∧ (2:ℝ)^i ≤ Q := by
  have hq' : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by simpa using hq)
  have h₁ : (2:ℕ)^i ≤ ⌊Q⌋₊ := (Nat.pow_le_pow_right (by norm_num : 0 < 2)
    (Nat.le_of_lt_succ (mem_range.mp hi))).trans (Nat.pow_log_le_self _ (by omega))
  exact ⟨one_le_pow₀ (by norm_num),
    le_trans (by exact_mod_cast h₁ : (2:ℝ)^i ≤ ⌊Q⌋₊) (Nat.floor_le (by linarith))⟩

lemma level_count {x Q : ℝ} (hx : 16 ≤ x) (hq : 1 ≤ Q) (hu : Q ≤ x) :
    ((levels Q).card:ℝ) ≤ 3*Real.log x := by
  let i := Nat.log 2 ⌊Q⌋₊
  have h₁ := (level_scale hq (show i ∈ levels Q from mem_range.mpr (Nat.lt_succ_self i))).2
  have h₂ := Real.log_le_log (by positivity : (0:ℝ) < 2^i) (h₁.trans hu)
  rw [Real.log_pow] at h₂
  have h₃ : (i:ℝ) ≤ 2*Real.log x := by
    nlinarith [Real.log_two_gt_d9,(show (0:ℝ) ≤ i by positivity)]
  rw [levels,card_range,Nat.cast_add,Nat.cast_one]
  change (i:ℝ)+1 ≤ 3*Real.log x
  linarith [log_floor_bound hx]

lemma merge {α : Type} [DecidableEq α] {S T : Finset α} (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ S ∪ T, f a ≤ (∑ a ∈ S, f a)+(∑ a ∈ T, f a) := by
  rw [←sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun a _ => hf a)

lemma box_grid {a : ℤ} {x u v : ℝ} (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    boxSum a x u v f ≤
      (∑ q ∈ faces a (x^u), f q)+(∑ r ∈ faces a (x^v), f r)+
        ∑ i ∈ levels (x^u), ∑ j ∈ levels (x^v),
          ∑ q ∈ good a ((2:ℝ)^i), ∑ r ∈ good a ((2:ℝ)^j), f (q*r) := by
  let A := faces a (x^u)
  let B := faces a (x^v)
  let I := levels (x^u) ×ˢ levels (x^v)
  let G (p : ℕ × ℕ) := good a ((2:ℝ)^p.1) ×ˢ good a ((2:ℝ)^p.2)
  let F (p : ℕ × ℕ) := f (p.1*p.2)
  have hF (p : ℕ × ℕ) : 0 ≤ F p := hf _
  have hsub : box a x u v ⊆ ((A ×ˢ {1}) ∪ ({1} ×ˢ B)) ∪ I.biUnion G := by
    rintro ⟨q,r⟩ hp
    obtain ⟨h,hc⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    obtain ⟨hc₁,hc₂⟩ := Nat.coprime_mul_iff_left.mp hc
    have hq : q ∈ faces a (x^u) := mem_filter.mpr ⟨h₁,hc₁⟩
    have hr : r ∈ faces a (x^v) := mem_filter.mpr ⟨h₂,hc₂⟩
    by_cases hr' : r = 1
    · exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨hq,mem_singleton.mpr hr'⟩))
    by_cases hq' : q = 1
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨mem_singleton.mpr hq',hr⟩))
    obtain ⟨i,hi,hqi⟩ := on_level hq hq'
    obtain ⟨j,hj,hrj⟩ := on_level hr hr'
    exact mem_union_right _ (mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,mem_product.mpr ⟨hqi,hrj⟩⟩)
  apply (sum_le_sum_of_subset_of_nonneg (f:=F) hsub (fun p _ _ => hF p)).trans
  apply (merge F hF).trans
  apply add_le_add ((merge F hF).trans_eq ?_) ((union_bound I G F hF).trans_eq ?_)
  · simp only [sum_product,sum_singleton,F,mul_one,one_mul,A,B]
  simp only [I,G,F,sum_product]

lemma box_count {a : ℤ} {x u v ε : ℝ} (hx : 1 ≤ x) (he : 0 < ε) (hf : Fits ε u v) :
    ((box a x u v).card:ℝ) ≤ x^((3:ℝ)/5) := by
  obtain ⟨hu,_,_,_,h⟩ := hf
  have hx' : 0 < x := by linarith
  apply (Nat.cast_le.mpr (card_filter_le _ _)).trans
  rw [card_product,Nat.card_Icc,Nat.card_Icc,Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.cast_mul]
  apply (mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
    (Nat.cast_nonneg _) (by positivity)).trans
  rw [←Real.rpow_add hx']
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)

structure Stage (x y e : ℝ) : Prop where
  xlo : 16 ≤ x
  ylo : 16 ≤ y
  below : y ≤ x
  above : x^(1-e) ≤ y
  pos : 0 < e
  small : e ≤ 1/10000

variable {x y e ε u v : ℝ}

lemma Stage.tight (s : Stage x y e) {a U : ℝ} (h : a ≤ 1/2-2*e)
    (hu : U ≤ x^a) : U ≤ y^(1/2-e) := by
  have hx := s.xlo
  have h₁ := s.small
  have h₂ := s.pos
  apply hu.trans
  apply le_trans _ (Real.rpow_le_rpow (by positivity) s.above (by linarith : 0 ≤ 1/2-e))
  rw [←Real.rpow_mul (by linarith : 0 ≤ x)]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)

lemma Stage.controls (s : Stage x y e) (hε : e ≤ ε/100) (hf : Fits ε u v) :
    1 ≤ x^u ∧ x^u ≤ y^(1/2-e) ∧ 1 ≤ x^v ∧ x^v ≤ y^(1/2-e) := by
  obtain ⟨hu,hv,h₁,h₂,_⟩ := hf
  have h := s.pos
  have hx : 1 ≤ x := by linarith [s.xlo]
  exact ⟨Real.one_le_rpow hx hu,s.tight (a:=u) (by linarith) le_rfl,
    Real.one_le_rpow hx hv,s.tight (a:=v) (by linarith) le_rfl⟩

lemma Stage.shrink (s : Stage x y e) (hε : e ≤ ε/100) {a d : ℝ} (ha : a < d-100*ε)
    (hd : 1 ≤ d) (hd' : d ≤ 10) : x^a < y^(d-100*e) := by
  have hx := s.xlo
  have h₁ := s.small
  have h₂ := s.pos
  apply lt_of_lt_of_le _ (Real.rpow_le_rpow (by positivity) s.above (by linarith : 0 ≤ d-100*e))
  rw [←Real.rpow_mul (by linarith : 0 ≤ x)]
  apply Real.rpow_lt_rpow_of_exponent_lt (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hd' h₂.le]

lemma Stage.moduli (s : Stage x y e) (hε : e ≤ ε/100) (hf : Fits ε u v)
    {Q R : ℝ} (hq : 1 ≤ Q) (hr : 1 ≤ R) (hQ : Q ≤ x^u) (hR : R ≤ x^v) :
    MaynardModuliRegion y e Q R := by
  obtain ⟨_,_,h₁,h₂,h₃⟩ := hf
  have hx : 0 < x := by linarith [s.xlo]
  have hq₀ : 0 ≤ Q := by linarith
  have hr₀ : 0 ≤ R := by linarith
  refine ⟨hq,hr,?_,?_,?_⟩
  · apply lt_of_le_of_lt (mul_le_mul hQ (pow_le_pow_left₀ hr₀ hR 2) (by positivity) (by positivity))
    rw [←Real.rpow_mul_natCast hx.le,←Real.rpow_add hx]
    push_cast
    exact s.shrink hε (by linarith) le_rfl (by norm_num)
  · apply lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀ hq₀ hQ 12) (pow_le_pow_left₀ hr₀ hR 7)
      (by positivity) (by positivity))
    rw [←Real.rpow_mul_natCast hx.le,←Real.rpow_mul_natCast hx.le,←Real.rpow_add hx]
    push_cast
    exact s.shrink hε (by linarith) (by norm_num) (by norm_num)
  apply lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀ hq₀ hQ 20) (pow_le_pow_left₀ hr₀ hR 19)
    (by positivity) (by positivity))
  rw [←Real.rpow_mul_natCast hx.le,←Real.rpow_mul_natCast hx.le,←Real.rpow_add hx]
  push_cast
  exact s.shrink hε (by linarith) (by norm_num) (by norm_num)

lemma Stage.log_ratio (s : Stage x y e) {A : ℝ} (ha : 0 < A) :
    1/(Real.log y)^A ≤ 2^A/(Real.log x)^A := by
  have hx : 0 < x := by linarith [s.xlo]
  have hl := Real.log_pos (by linarith [s.xlo] : 1 < x)
  have hy := Real.log_pos (by linarith [s.ylo] : 1 < y)
  have he := Real.log_le_log (Real.rpow_pos_of_pos hx (1-e)) s.above
  rw [Real.log_rpow hx] at he
  have hh : Real.log x ≤ 2*Real.log y := by
    nlinarith [mul_le_mul_of_nonneg_right s.small hl.le]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    ← Real.mul_rpow (by norm_num) hy.le]
  exact Real.rpow_le_rpow hl.le hh ha.le

set_option maxHeartbeats 1100000 in
lemma Stage.grid_bound (s : Stage x y e) (hε : e ≤ ε/100) (hf : Fits ε u v)
    {a : ℤ} {f : ℕ → ℝ} (hne : ∀ q, 0 ≤ f q) {B : ℝ} (hb : 0 ≤ B)
    (h₁ : ∀ Q : ℝ, 1 ≤ Q → Q ≤ y^(1/2-e) → ∑ q ∈ faces a Q, f q ≤ B)
    (h₂ : ∀ Q R : ℝ, MaynardModuliRegion y e Q R →
      ∑ q ∈ good a Q, ∑ r ∈ good a R, f (q*r) ≤ B) :
    boxSum a x u v f ≤ 11*(Real.log x)^2*B := by
  obtain ⟨hu,hu',hv,hv'⟩ := s.controls hε hf
  have hy : y^(1/2-e) ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith [s.ylo] : 1 ≤ y)
      (by linarith [s.pos] : 1/2-e ≤ 1)).trans ((Real.rpow_one y).le.trans s.below)
  have h₃ := level_count s.xlo hu (hu'.trans hy)
  have h₄ := level_count s.xlo hv (hv'.trans hy)
  have hl := log_floor_bound s.xlo
  apply (box_grid f hne).trans
  refine le_trans (b:=B+B+(∑ _i ∈ levels (x^u), ∑ _j ∈ levels (x^v), B))
    (add_le_add (add_le_add (h₁ _ hu hu') (h₁ _ hv hv')) ?_) ?_
  · exact sum_le_sum fun i hi => sum_le_sum fun j hj =>
      h₂ ((2:ℝ)^i) ((2:ℝ)^j) (s.moduli hε hf (level_scale hu hi).1 (level_scale hv hj).1
        (level_scale hu hi).2 (level_scale hv hj).2)
  simp only [sum_const,nsmul_eq_mul,←mul_assoc]
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul h₃ h₄ (by positivity) (by linarith)) hb))
  linarith [mul_le_mul_of_nonneg_right (show 1 ≤ (Real.log x)^2 from one_le_pow₀ hl) hb]

def primeRow (a : ℤ) (q n : ℕ) : ℝ :=
  if n.Prime then apWeightR a q n else 0

def cell (flag : Bool) (a : ℤ) (q L U : ℕ) :=
  ∑ n ∈ Ioc L U, primeFactor flag n * primeRow a q n

def facesBill (a : ℤ) (x e A D : ℝ) : Prop :=
  ∀ y : ℝ, Stage x y e → ∀ L U : ℕ, ⌊y/2⌋₊ ≤ L → U ≤ ⌊y⌋₊ →
    (∀ Q : ℝ, 1 ≤ Q → Q ≤ y^(1/2-e) →
      ∑ q ∈ faces a Q, |primeDisc a q L U| ≤ D*y/(Real.log y)^A) ∧
    (∀ Q R : ℝ, MaynardModuliRegion y e Q R →
      ∑ q ∈ good a Q, ∑ r ∈ good a R, |primeDisc a (q*r) L U| ≤ D*y/(Real.log y)^A)

theorem both_faces (H : Theorem11PrimeIntervalHyp) {a : ℤ} (ha : a ≠ 0)
    {A : ℝ} (hA : 0 < A) (he : 0 < e) (hu : e ≤ 1/10000) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℝ in atTop, facesBill a x e A D := by
  obtain ⟨C,hC,h⟩ := H a ha e A he hA
  obtain ⟨B,hB,g⟩ := uniform_prime_intervals
    (by linarith : 0 < 1/2-e) (by linarith) hA
  obtain ⟨Y,hY⟩ := eventually_atTop.mp g
  refine ⟨C+B,by positivity,?_⟩
  filter_upwards [(tendsto_rpow_atTop (by linarith : 0 < 1-e)).eventually_ge_atTop Y]
    with x hx
  intro y s L U hl hU
  have hy := s.ylo
  have hy' : 0 < y := by linarith
  have hlog := Real.log_pos (by linarith : 1 < y)
  constructor
  · intro Q _hQ hq
    have hsub : faces a Q ⊆ Icc 1 ⌊y^(1/2-e)⌋₊ :=
      (filter_subset _ _).trans (Icc_subset_Icc_right (Nat.floor_mono hq))
    have hl' := le_trans (by apply Nat.le_floor; push_cast; linarith : 1 ≤ ⌊y/2⌋₊) hl
    apply (hY y (hx.trans s.above) a L U _ hl' hU hsub (fun _ hq' => (mem_filter.mp hq').2)).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC.le) hy'.le) (by positivity)
  intro Q R hr
  apply (h y Q R hy hr L U hl hU).trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hB.le) hy'.le) (by positivity)

lemma surcharge {ι : Type} {I : Finset ι} {L U : ℕ} {B : ℝ}
    (hL : 1 ≤ L) (h : L ≤ U) (g : ι → ℕ → ℝ)
    (hc : ∀ k, L ≤ k → k ≤ U → ∑ i ∈ I, |∑ n ∈ Ioc L k, g i n| ≤ B) :
    ∑ i ∈ I, |∑ n ∈ Ioc L U, (Real.log U - Real.log n)*g i n| ≤
      (Real.log U - Real.log L)*B := by
  induction U, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    let t := Real.log ((k+1:ℕ):ℝ) - Real.log (k:ℝ)
    have ht : 0 ≤ t := sub_nonneg.mpr (Real.log_le_log
      (by exact_mod_cast (show 0 < k from hL.trans hk)) (Nat.cast_le.mpr (Nat.le_succ k)))
    have he (i : ι) :
        (∑ n ∈ Ioc L (k+1), (Real.log ((k+1:ℕ):ℝ) - Real.log n)*g i n) =
          (∑ n ∈ Ioc L k, (Real.log k - Real.log n)*g i n) + t*(∑ n ∈ Ioc L k, g i n) := by
      rw [sum_Ioc_succ_top hk,sub_self,zero_mul,add_zero,mul_sum,←sum_add_distrib]
      exact sum_congr rfl fun _ _ => by unfold t; ring
    simp_rw [he]
    apply (sum_le_sum fun i _ => abs_add_le _ _).trans
    simp only [sum_add_distrib,abs_mul,abs_of_nonneg ht,←mul_sum]
    exact (add_le_add (ih (fun j hj hj' => hc j hj (by omega)))
      (mul_le_mul_of_nonneg_left (hc k hk (by omega)) ht)).trans_eq (by unfold t; ring)

lemma weighted_mean {ι : Type} {I : Finset ι} {L U : ℕ} {B : ℝ}
    (hL : 1 ≤ L) (h : L ≤ U) (hb : 0 ≤ B)
    (hu : (U:ℝ) ≤ x) (hx : 16 ≤ x) (g : ι → ℕ → ℝ)
    (hc : ∀ k, L ≤ k → k ≤ U → ∑ i ∈ I, |∑ n ∈ Ioc L k, g i n| ≤ B) (flag : Bool) :
    ∑ i ∈ I, |∑ n ∈ Ioc L U, primeFactor flag n * g i n| ≤ 2*Real.log x*B := by
  have hl := log_floor_bound hx
  cases flag with
  | false =>
    simp only [primeFactor,Bool.false_eq_true,↓reduceIte,one_mul]
    exact (hc U h le_rfl).trans (le_mul_of_one_le_left hb (by linarith))
  | true =>
    have h₀ := Real.log_nonneg (show (1:ℝ) ≤ L by exact_mod_cast hL)
    have h₁ : 1 ≤ (U:ℝ) := by exact_mod_cast hL.trans h
    have h₂ := Real.log_le_log (by linarith : (0:ℝ) < U) hu
    have he (i : ι) :
        (∑ n ∈ Ioc L U, primeFactor true n * g i n) =
          Real.log U*(∑ n ∈ Ioc L U, g i n) -
          (∑ n ∈ Ioc L U, (Real.log U - Real.log n)*g i n) := by
      rw [mul_sum,←sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by simp only [primeFactor,↓reduceIte]; ring
    simp_rw [he]
    apply (sum_le_sum fun i _ => abs_sub _ _).trans
    simp only [sum_add_distrib,abs_mul,abs_of_nonneg (Real.log_nonneg h₁),←mul_sum]
    apply (add_le_add (mul_le_mul_of_nonneg_left (hc U h le_rfl) (Real.log_nonneg h₁))
      (surcharge hL h g hc)).trans
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hb

def slope (x A D : ℝ) := 22*D*2^(A+3)/(Real.log x)^A

set_option maxHeartbeats 1100000 in
lemma cell_level {a : ℤ} {A D : ℝ} {L U : ℕ} (hd : 0 < D) (ha : 0 < A)
    (he : e ≤ ε/100) (hf : Fits ε u v) (hp : facesBill a x e (A+3) D)
    (s : Stage x U e) (hl : 1 ≤ L) (hl' : U/2 ≤ L) (hu : L ≤ U) (flag : Bool) :
    boxSum a x u v (fun q => |cell flag a q L U|) ≤ slope x A D * U := by
  have hx := s.xlo
  have hy := s.ylo
  have hlx := Real.log_pos (by linarith : 1 < x)
  have hly := Real.log_pos (by linarith : 1 < (U:ℝ))
  let B := 11 * (Real.log x)^2 * (D*(U:ℝ)/(Real.log U)^(A+3))
  have hh (k : ℕ) (_hk : L ≤ k) (hk' : k ≤ U) :
      ∑ p ∈ box a x u v, |∑ n ∈ Ioc L k, primeRow a (p.1*p.2) n| ≤ B := by
    have hfo : ⌊(U:ℝ)/2⌋₊ ≤ L+1 := by
      have h₀ : (U:ℝ)/2 ≤ ((L+1:ℕ):ℝ) := by
        rw [div_le_iff₀ (by norm_num)]
        exact_mod_cast (by omega : U ≤ (L+1)*2)
      exact Nat.floor_le_of_le h₀
    obtain ⟨h₁,h₂⟩ := hp _ s _ k hfo (by rwa [Nat.floor_natCast])
    have heq (q : ℕ) : (∑ n ∈ Ioc L k, primeRow a q n) = primeDisc a q (L+1) k := by
      rw [primeDisc,sum_filter]
      rw [show Icc (L+1) k = Ioc L k by ext n; simp only [mem_Icc,mem_Ioc]; omega]
      rfl
    simp_rw [heq]
    exact s.grid_bound he hf (f:=fun q => |primeDisc a q (L+1) k|)
      (fun _ => abs_nonneg _) (by positivity) h₁ h₂
  apply (weighted_mean hl hu (by unfold B; positivity) s.below hx
    (fun p : ℕ × ℕ => primeRow a (p.1*p.2)) hh flag).trans
  have h₀ := mul_le_mul_of_nonneg_left (s.log_ratio (by linarith : 0 < A+3))
    (by positivity : 0 ≤ 22*D*(U:ℝ)*(Real.log x)^3)
  unfold B slope
  rw [Real.rpow_add hlx,Real.rpow_ofNat] at h₀
  convert h₀ using 1 <;> field_simp; ring

set_option maxHeartbeats 1100000 in
lemma cell_bound {a : ℤ} {A D : ℝ} (hd : 0 < D) (ha : 0 < A)
    (he : e ≤ ε/100) (hf : Fits ε u v) (hp : facesBill a x e (A+3) D)
    (he₀ : 0 < e) (he₁ : e ≤ 1/10000) (hx : 16 ≤ x) (h₀ : 16 ≤ x^(1-e))
    (flag : Bool) (U : ℕ) (hu : (U:ℝ) ≤ x) :
    boxSum a x u v (fun q => |cell flag a q ⌊x^(1-e)⌋₊ U|) ≤
      2*slope x A D * U := by
  let M := ⌊x^(1-e)⌋₊
  have hm : 1 ≤ M := Nat.le_floor (by push_cast; linarith)
  have hl := Real.log_pos (by linarith : 1 < x)
  have hs : 0 ≤ slope x A D := by unfold slope; positivity
  induction U using Nat.strong_induction_on with
  | ind U ih =>
    by_cases h : U ≤ M
    · have h' : Ioc ⌊x^(1-e)⌋₊ U = ∅ := Ioc_eq_empty_of_le h
      simp only [boxSum,cell,h',sum_empty,abs_zero,sum_const_zero]
      positivity
    have hm' : M < U := lt_of_not_ge h
    have hy := (Nat.lt_floor_add_one (x^(1-e))).le.trans (by
      exact_mod_cast (show M+1 ≤ U from hm') : (M:ℝ)+1 ≤ U)
    have s : Stage x U e := ⟨hx,h₀.trans hy,hu,hy,he₀,he₁⟩
    let L := max M (U/2)
    have hl₁ : M ≤ L := le_max_left _ _
    have hl₂ : U/2 ≤ L := le_max_right _ _
    have hl₃ : L ≤ U := by unfold L; omega
    have heq (q : ℕ) : cell flag a q M U = cell flag a q M L + cell flag a q L U :=
      (sum_Ioc_consecutive _ hl₁ hl₃).symm
    have hf₁ : boxSum a x u v (fun q => |cell flag a q M L|) ≤ slope x A D * U := by
      rcases le_total M (U/2) with h₁|h₁
      · have h₂ : L = U/2 := max_eq_right h₁
        have h₃ : L < U := by omega
        have hh := ih L h₃ ((Nat.cast_le.mpr h₃.le).trans hu)
        have h₄ : 2*(L:ℝ) ≤ U := by exact_mod_cast (by omega : 2*L ≤ U)
        exact hh.trans ((le_of_eq (by ring : 2*slope x A D*L = slope x A D*(2*L))).trans
          (mul_le_mul_of_nonneg_left h₄ hs))
      have h₂ : L = M := max_eq_left h₁
      simp only [boxSum,cell,h₂,Ioc_self,sum_empty,abs_zero,sum_const_zero]
      positivity
    have hf₂ := cell_level hd ha he hf hp s (hm.trans hl₁) hl₂ hl₃ flag
    change boxSum a x u v (fun q => |cell flag a q M U|) ≤ _
    unfold boxSum
    simp_rw [heq]
    apply (sum_le_sum fun _ _ => abs_add_le _ _).trans
    rw [sum_add_distrib]
    exact (add_le_add hf₁ hf₂).trans_eq (by ring)

def debitWeight (x : ℝ) (M n : ℕ) : ℝ :=
  (if n ≤ M then Real.log x else 0) +
    (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n)

lemma debit_nonneg (hx : 1 ≤ x) (M n : ℕ) : 0 ≤ debitWeight x M n := by
  have h := Real.log_nonneg hx
  have h' := ArithmeticFunction.vonMangoldt_nonneg (n:=n)
  unfold debitWeight
  split_ifs <;> positivity

lemma debit_single (hx : 16 ≤ x) (M : ℕ) {n : ℕ} (hn : n ∈ Ioc 0 ⌊x⌋₊) :
    debitWeight x M n ≤ 2*Real.log x := by
  have hl := log_floor_bound hx
  have h₁ := (Nat.cast_le.mpr (mem_Ioc.mp hn).2).trans (Nat.floor_le (by linarith : 0 ≤ x))
  have h₂ := ArithmeticFunction.vonMangoldt_le_log.trans
    (Real.log_le_log (Nat.cast_pos.mpr (mem_Ioc.mp hn).1) h₁)
  unfold debitWeight
  split_ifs <;> linarith

lemma debit_sum (hx : 16 ≤ x) (he : 0 < e) (hu : e ≤ 1/10000) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, debitWeight x ⌊x^(1-e)⌋₊ n ≤ 3*Real.log x*x^(1-e) := by
  have hx' : 1 ≤ x := by linarith
  have hl := log_floor_bound hx
  have h₀ := Chebyshev.psi_sub_theta_le hx'
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,sum_filter] at h₀
  have h₁ : ∑ n ∈ Ioc 0 ⌊x⌋₊, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) ≤
      2*Real.sqrt x*Real.log x := by simpa only [ite_not] using h₀
  have hm := Real.rpow_le_rpow_of_exponent_le hx' (by linarith : 1-e ≤ 1)
  rw [Real.rpow_one] at hm
  have hh : Real.sqrt x ≤ x^(1-e) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx' (by linarith)
  have hf : (Ioc 0 ⌊x⌋₊).filter (fun n => n ≤ ⌊x^(1-e)⌋₊) = Ioc 0 ⌊x^(1-e)⌋₊ := by
    have h := Nat.floor_mono hm
    ext n
    simp only [mem_filter,mem_Ioc]
    omega
  unfold debitWeight
  rw [sum_add_distrib,←sum_filter,hf,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
  apply (add_le_add (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ x^(1-e)))
    (by linarith : 0 ≤ Real.log x)) h₁).trans
  linarith [mul_le_mul_of_nonneg_right hh (by linarith : 0 ≤ Real.log x)]

def fullWeight (flag : Bool) (a : ℤ) (q n : ℕ) : ℝ :=
  if flag then ArithmeticFunction.vonMangoldt n * apWeightR a q n else primeRow a q n

set_option maxHeartbeats 1100000 in
lemma full_debit (hx : 16 ≤ x) {M : ℕ} (_hm : M ≤ ⌊x⌋₊) (flag : Bool) (a : ℤ) (q : ℕ) :
    |∑ n ∈ Ioc 0 ⌊x⌋₊, fullWeight flag a q n| ≤ |cell flag a q M ⌊x⌋₊| +
      ∑ n ∈ Ioc 0 ⌊x⌋₊, debitWeight x M n * |apWeightR a q n| := by
  have he : cell flag a q M ⌊x⌋₊ =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, if n ≤ M then 0 else primeFactor flag n * primeRow a q n := by
    have hh : Ioc M ⌊x⌋₊ = (Ioc 0 ⌊x⌋₊).filter (fun n => ¬n ≤ M) := by
      ext n; simp only [mem_Ioc,mem_filter]; omega
    simp only [cell,hh,sum_filter,ite_not]
  let S := ∑ n ∈ Ioc 0 ⌊x⌋₊, fullWeight flag a q n
  have he' := abs_add_le (cell flag a q M ⌊x⌋₊) (S-cell flag a q M ⌊x⌋₊)
  rw [show cell flag a q M ⌊x⌋₊ + (S-cell flag a q M ⌊x⌋₊) = S by ring] at he'
  apply he'.trans
  apply add_le_add le_rfl
  unfold S
  rw [he,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun n hn => ?_
  have h₀ := log_floor_bound hx
  have h₁ := (Nat.cast_le.mpr (mem_Ioc.mp hn).2).trans (Nat.floor_le (by linarith : 0 ≤ x))
  have h₂ := ArithmeticFunction.vonMangoldt_le_log.trans
    (Real.log_le_log (Nat.cast_pos.mpr (mem_Ioc.mp hn).1) h₁)
  have h₃ := ArithmeticFunction.vonMangoldt_nonneg (n:=n)
  by_cases hp : n.Prime
  · have h' := ArithmeticFunction.vonMangoldt_apply_prime hp
    have ht := (show 1 ≤ Real.log x from h₀)
    by_cases h : n ≤ M
    · cases flag <;> simp only [fullWeight,primeRow,debitWeight,hp,h,
        Bool.false_eq_true,↓reduceIte,sub_zero,add_zero,abs_mul,abs_of_nonneg h₃]
      · exact le_mul_of_one_le_left (abs_nonneg _) ht
      exact mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)
    cases flag <;> simp [fullWeight,primeRow,primeFactor,debitWeight,hp,h,h']
  by_cases h : n ≤ M
  · cases flag <;> simp only [fullWeight,primeRow,debitWeight,hp,h,Bool.false_eq_true,
      ↓reduceIte,sub_zero,abs_zero,abs_mul,abs_of_nonneg h₃]
    · exact mul_nonneg (by linarith) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by linarith)) (abs_nonneg _)
  cases flag <;> simp [fullWeight,primeRow,primeFactor,debitWeight,hp,h,abs_mul,
    abs_of_nonneg h₃,mul_nonneg h₃ (abs_nonneg (apWeightR a q n))]

def target (flag : Bool) (a : ℤ) (x : ℝ) (q : ℕ) : ℝ :=
  if flag then psiError a x q else error a x q

lemma psi_identity (a : ℤ) (x : ℝ) (q : ℕ) :
    psiError a x q = |∑ n ∈ Ioc 0 ⌊x⌋₊, fullWeight true a q n| := by
  have he : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by ext n; rw [mem_Ioc,mem_Icc]; omega
  rw [psiError,he]
  simp only [sum_filter,fullWeight,↓reduceIte,apWeightR,mul_sub,mul_ite,mul_one,mul_zero,
    sum_sub_distrib,mul_sum]
  congr 2
  exact sum_congr rfl (fun n _ => by split_ifs <;> ring)

lemma prime_identity (a : ℤ) (x : ℝ) (q : ℕ) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, fullWeight false a q n = primeDisc a q 1 ⌊x⌋₊ := by
  have he : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by ext n; rw [mem_Ioc,mem_Icc]; omega
  rw [he,primeDisc,sum_filter]
  rfl

set_option maxHeartbeats 1100000 in
lemma target_bill (hx : 16 ≤ x) {M q : ℕ} (hm : M ≤ ⌊x⌋₊) (hq : 0 < q)
    (flag : Bool) (a : ℤ) :
    target flag a x q ≤ |cell flag a q M ⌊x⌋₊| +
      (∑ n ∈ Ioc 0 ⌊x⌋₊, debitWeight x M n * |apWeightR a q n|) + tau q := by
  apply le_trans _ (add_le_add (full_debit hx hm flag a q) le_rfl)
  cases flag with
  | true =>
    rw [target,ite_eq_left (rfl : true = true),psi_identity]
    exact le_add_of_nonneg_right (tau_nn q)
  | false =>
    rw [prime_identity]
    exact lost_primes hq x a

lemma box_sizes {a : ℤ} {p : ℕ × ℕ} (hx : 1 ≤ x) (he : 0 < ε) (hf : Fits ε u v)
    (hp : p ∈ box a x u v) :
    1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1:ℝ) ≤ x ∧ (p.2:ℝ) ≤ x ∧ ((p.1*p.2:ℕ):ℝ) ≤ x := by
  obtain ⟨hu,hv,_,_,h⟩ := hf
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hp).1
  have hx' : 0 < x := by linarith
  have hz {r : ℝ} (hr : r ≤ 1) : x^r ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le hx hr).trans_eq (Real.rpow_one _)
  have hp₁ := (Nat.cast_le.mpr (mem_Icc.mp h₁).2).trans (Nat.floor_le (by positivity : 0 ≤ x^u))
  have hp₂ := (Nat.cast_le.mpr (mem_Icc.mp h₂).2).trans (Nat.floor_le (by positivity : 0 ≤ x^v))
  refine ⟨(mem_Icc.mp h₁).1,(mem_Icc.mp h₂).1,hp₁.trans (hz (by linarith)),
    hp₂.trans (hz (by linarith)),?_⟩
  rw [Nat.cast_mul]
  apply (mul_le_mul hp₁ hp₂ (by positivity) (by positivity)).trans
  rw [←Real.rpow_add hx']
  exact hz (by linarith)

set_option maxHeartbeats 1100000 in
lemma principal_mass {a : ℤ} (hx : 16 ≤ x) (he : 0 < ε) (hf : Fits ε u v) :
    ∑ p ∈ box a x u v, 1/((p.1*p.2).totient:ℝ) ≤ 16*(Real.log x)^4 := by
  let J := Icc 1 ⌊x⌋₊
  have hh := total_cost hx (Nat.floor_le (by linarith : 0 ≤ x))
  have hsub : box a x u v ⊆ J ×ˢ J := by
    intro p hp
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := box_sizes (by linarith) he hf hp
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨h₁,Nat.le_floor h₃⟩,mem_Icc.mpr ⟨h₂,Nat.le_floor h₄⟩⟩
  apply le_trans (b:=∑ p ∈ J ×ˢ J, (1/(p.1.totient:ℝ))*(1/(p.2.totient:ℝ)))
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
    refine sum_le_sum fun p hp => ?_
    obtain ⟨h₁,h₂,_,_,_⟩ := box_sizes (by linarith) he hf hp
    rw [one_div_mul_one_div]
    have h₁' : (0:ℝ) < p.1.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr h₁)
    have h₂' : (0:ℝ) < p.2.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr h₂)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast totient_mul_ge p.1 p.2)
  rw [sum_product]
  simp only [←mul_sum,←sum_mul]
  exact (mul_le_mul hh hh (sum_nonneg fun _ _ => by positivity) (by positivity)).trans_eq (by ring)

lemma incidence {a : ℤ} {n : ℕ} (hn : (n:ℤ) ≠ a) :
    ∑ p ∈ box a x u v, TripleBoxes.residue a (p.1*p.2) n ≤ tau ((n:ℤ)-a).natAbs ^ 2 := by
  let d := ((n:ℤ)-a).natAbs
  have hd : 0 < d := Int.natAbs_pos.mpr (sub_ne_zero.mpr hn)
  let S := (box a x u v).filter (fun p => ((p.1*p.2:ℕ):ℤ) ∣ (n:ℤ)-a)
  have hs : S ⊆ d.divisors ×ˢ d.divisors := by
    intro p hp
    have h := Int.natAbs_dvd_natAbs.mpr (mem_filter.mp hp).2
    rw [Int.natAbs_natCast] at h
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans h,hd.ne'⟩,
      Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans h,hd.ne'⟩⟩
  unfold TripleBoxes.residue
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have h := card_le_card hs
  rw [card_product] at h
  change (S.card:ℝ) ≤ (d.divisors.card:ℝ)^2
  rw [sq]
  exact_mod_cast h

open TripleSpectrum.Rate (Ledger ledger_eventually)

variable {T : ℝ}

set_option maxHeartbeats 1100000 in
lemma nprice {a : ℤ} {n : ℕ} (hx : 16 ≤ x) (he : 0 < ε) (hf : Fits ε u v)
    (env : Ledger x T) (ha : (a.natAbs:ℝ) ≤ x) (hn : n ∈ Ioc 0 ⌊x⌋₊) :
    ∑ p ∈ box a x u v, |apWeightR a (p.1*p.2) n| ≤
      17*T^4 + (if (n:ℤ)=a then x^((3:ℝ)/5) else 0) := by
  have hx' : 0 < x := by linarith
  have ht := env.one_le
  by_cases h : (n:ℤ)=a
  · rw [ite_eq_left h]
    apply le_trans (b:=∑ _p ∈ box a x u v, (1:ℝ))
    · refine sum_le_sum fun p hp => ?_
      obtain ⟨h₁,h₂,_,_,_⟩ := box_sizes (by linarith) he hf hp
      exact abs_ap (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))) a n
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact (box_count (by linarith) he hf).trans (le_add_of_nonneg_left (by positivity))
  have hlog : Real.log x ≤ T := by
    have h₁ := env.logs x env.one_x (le_self_pow₀ env.one_x (by decide))
    linarith
  have hτ : tau ((n:ℤ)-a).natAbs ≤ T := by
    have hn' := (Nat.cast_le.mpr (mem_Ioc.mp hn).2).trans (Nat.floor_le hx'.le)
    have hh : ((n:ℤ)-a).natAbs ≤ n+a.natAbs := by omega
    apply env.divisor8
    apply (Nat.cast_le.mpr hh).trans
    rw [Nat.cast_add]
    have h₁ : x^2 ≤ x^8 := pow_le_pow_right₀ env.one_x (by decide)
    exact le_trans (by nlinarith) h₁
  have hprice (p : ℕ × ℕ) : |apWeightR a (p.1*p.2) n| ≤
      TripleBoxes.residue a (p.1*p.2) n + 1/((p.1*p.2).totient:ℝ) := by
    simpa only [apWeightC,Complex.norm_real,Real.norm_eq_abs] using norm_ap a (p.1*p.2) n
  rw [ite_eq_right h,add_zero]
  apply (sum_le_sum fun p _ => hprice p).trans
  rw [sum_add_distrib]
  apply (add_le_add (incidence h) (principal_mass hx he hf)).trans
  have h₁ := (pow_le_pow_left₀ (tau_nn _) hτ 2).trans (pow_le_pow_right₀ ht (by decide : 2 ≤ 4))
  have h₂ := pow_le_pow_left₀ (Real.log_nonneg env.one_x) hlog 4
  linarith

lemma spike {a : ℤ} {M : ℕ} (hx : 16 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, debitWeight x M n * (if (n:ℤ) = a then x^((3:ℝ)/5) else 0) ≤
      2*Real.log x*x^((3:ℝ)/5) := by
  let S := (Ioc 0 ⌊x⌋₊).filter (fun n : ℕ => (n:ℤ) = a)
  have hs : S ⊆ {a.natAbs} := by
    intro n hn
    have h := (mem_filter.mp hn).2
    exact mem_singleton.mpr (by omega)
  have hlog := log_floor_bound hx
  have hx' : 0 < x := by linarith
  simp only [mul_ite,mul_zero,←sum_filter]
  apply le_trans (b:=∑ _n ∈ S, 2*Real.log x*x^((3:ℝ)/5))
  · exact sum_le_sum fun n hn => mul_le_mul_of_nonneg_right
      (debit_single hx M (mem_filter.mp hn).1) (by positivity : 0 ≤ x^((3:ℝ)/5))
  apply (sum_le_sum_of_subset_of_nonneg (f:=fun _ => 2*Real.log x*x^((3:ℝ)/5)) hs (fun _ _ _ => by
    exact mul_nonneg (by linarith) (by positivity))).trans_eq
  rw [sum_singleton]

lemma tail_sum {a : ℤ} (hx : 16 ≤ x) (he : 0 < ε) (hf : Fits ε u v)
    (env : Ledger x T) (ha : (a.natAbs:ℝ) ≤ x) (hp : 0 < e) (hu : e ≤ 1/10000) :
    (∑ p ∈ box a x u v, ∑ n ∈ Ioc 0 ⌊x⌋₊,
      debitWeight x ⌊x^(1-e)⌋₊ n * |apWeightR a (p.1*p.2) n|) ≤
      53*T^5*x^(1-e) := by
  have hx' : 0 < x := by linarith
  have ht := env.one_le
  have hlog : Real.log x ≤ T := by
    have h₁ := env.logs x env.one_x (le_self_pow₀ env.one_x (by decide))
    linarith
  rw [sum_comm]
  simp only [←mul_sum]
  apply (sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
    (nprice hx he hf env ha hn) (debit_nonneg env.one_x _ n)).trans
  simp only [mul_add,sum_add_distrib,←sum_mul]
  have h₁ := mul_le_mul_of_nonneg_right (debit_sum hx hp hu) (by positivity : 0 ≤ 17*T^4)
  apply (add_le_add h₁ (spike hx)).trans
  have h₂ : x^((3:ℝ)/5) ≤ x^(1-e) :=
    Real.rpow_le_rpow_of_exponent_le env.one_x (by linarith)
  have h₃ := hlog.trans (le_self_pow₀ ht (by decide : (5:ℕ) ≠ 0))
  have h₄ := mul_le_mul h₃ h₂ (by positivity) (pow_nonneg (zero_le_one.trans ht) 5)
  have h₅ := mul_le_mul_of_nonneg_right hlog (by positivity : 0 ≤ x^(1-e)*T^4)
  linarith

lemma gap_bill {a : ℤ} (_hx : 16 ≤ x) (he : 0 < ε) (hf : Fits ε u v)
    (env : Ledger x T) (hu : e ≤ 1/10000) :
    ∑ p ∈ box a x u v, tau (p.1*p.2) ≤ T^5*x^(1-e) := by
  have ht := env.one_le
  have hh (p : ℕ × ℕ) (hp : p ∈ box a x u v) : tau (p.1*p.2) ≤ T^5 := by
    have hb := (box_sizes env.one_x he hf hp).2.2.2.2
    exact (env.divisor8 _ (hb.trans (le_self_pow₀ env.one_x (by decide)))).trans
      (le_self_pow₀ ht (by decide))
  apply (sum_le_sum hh).trans
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left ((box_count env.one_x he hf).trans
    (Real.rpow_le_rpow_of_exponent_le env.one_x (by linarith))) (by positivity)

lemma save {A : ℝ} (hx : 16 ≤ x) (he : 0 < e)
    (h : (Real.log x)^A ≤ x^(e/2)) :
    (x^(e/1000))^5*x^(1-e) ≤ x/(Real.log x)^A := by
  have hx' : 0 < x := by linarith
  have hl := Real.log_pos (by linarith : 1 < x)
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ (x^(e/1000))^5*x^(1-e))).trans
  rw [←Real.rpow_mul_natCast hx'.le,←Real.rpow_add hx',←Real.rpow_add hx']
  apply le_trans _ (Real.rpow_one x).le
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  push_cast
  linarith

def fee (A D : ℝ) := 44*D*2^(A+3)+54

set_option maxHeartbeats 1100000 in
theorem both_large (H : Theorem11PrimeIntervalHyp) {a : ℤ} (ha : a ≠ 0)
    {A : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ u v : ℝ, Fits ε u v → ∀ flag : Bool,
      boxSum a x u v (target flag a x) ≤ C*x/(Real.log x)^A := by
  let e := internalEps ε
  obtain ⟨he,hu,he'⟩ := epsilon_range hε
  obtain ⟨D,hd,hh⟩ := both_faces H ha (by linarith : 0 < A+3) he hu
  refine ⟨fee A D,by unfold fee; positivity,?_⟩
  filter_upwards [hh,eventually_ge_atTop (16:ℝ),eventually_ge_atTop (a.natAbs:ℝ),
    ledger_eventually he,(tendsto_rpow_atTop (by linarith : 0 < 1-e)).eventually_ge_atTop 16,
    OAI.LargePrimeGaps.eventually_log_rpow_le_rpow A (by unfold e; positivity : 0 < e/2)]
    with x h₀ hx hx₁ env hx₂ hx₃
  intro u v hf flag
  have hx' : 0 < x := by linarith
  have hl := Real.log_pos (by linarith : 1 < x)
  let M := ⌊x^(1-e)⌋₊
  have hM : M ≤ ⌊x⌋₊ := Nat.floor_mono
    ((Real.rpow_le_rpow_of_exponent_le env.one_x (by unfold e; linarith : 1-e ≤ 1)).trans_eq
      (Real.rpow_one _))
  have hq (p : ℕ × ℕ) (hp : p ∈ box a x u v) : 0 < p.1*p.2 :=
    Nat.mul_pos (box_sizes env.one_x hε hf hp).1 (box_sizes env.one_x hε hf hp).2.1
  have h₁ := (cell_bound hd hA he' hf h₀ he hu hx hx₂ flag _ (Nat.floor_le hx'.le)).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le hx'.le) (by unfold slope; positivity))
  have h₂ := tail_sum hx hε hf env hx₁ he hu
  have h₃ := gap_bill (a:=a) hx hε hf env hu
  have h₄ := save hx he hx₃
  unfold boxSum
  apply (sum_le_sum fun p hp => target_bill hx hM (hq p hp) flag a).trans
  rw [sum_add_distrib,sum_add_distrib]
  apply (add_le_add (add_le_add h₁ h₂) h₃).trans
  unfold fee slope
  simp only [div_eq_mul_inv] at h₄ ⊢
  linarith only [h₄]

lemma finite_bound {q : ℕ} (hq : 1 ≤ q) (hu : (q:ℝ) ≤ x) (hx : 3 ≤ x)
    (a : ℤ) (flag : Bool) : target flag a x q ≤ (x+1)*x := by
  have hx' : 0 < x := by linarith
  have he (n : ℕ) (hn : n ∈ Ioc 0 ⌊x⌋₊) : |fullWeight flag a q n| ≤ x := by
    have hp := (Nat.cast_pos (α:=ℝ)).mpr (mem_Ioc.mp hn).1
    have hh := (Nat.cast_le.mpr (mem_Ioc.mp hn).2).trans (Nat.floor_le hx'.le)
    have h₁ := ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_sub_one_of_pos hp)
    have h₂ := abs_ap hq a n
    cases flag with
    | false =>
      simp only [fullWeight,primeRow,Bool.false_eq_true,↓reduceIte]
      split_ifs
      · linarith
      rw [abs_zero]
      exact hx'.le
    | true =>
      rw [fullWeight,ite_eq_left (rfl : true = true),abs_mul,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg h₂).trans (by linarith)
  have hh : |∑ n ∈ Ioc 0 ⌊x⌋₊, fullWeight flag a q n| ≤ x*x := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum he).trans
    rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le hx'.le) hx'.le
  rw [add_mul,one_mul]
  cases flag with
  | true =>
    rw [target,ite_eq_left (rfl : true = true),psi_identity]
    exact hh.trans (le_add_of_nonneg_right hx'.le)
  | false =>
    rw [prime_identity] at hh
    exact (lost_primes hq x a).trans (add_le_add hh
      ((Nat.cast_le.mpr (Nat.card_divisors_le_self q)).trans hu))

set_option maxHeartbeats 1100000 in
theorem both_boxes (H : Theorem11PrimeIntervalHyp) {a : ℤ} (ha : a ≠ 0)
    (flag : Bool) : BoxEstimate a (target flag a) := by
  intro ε A hε hA
  obtain ⟨C,hC,h⟩ := both_large H ha hA hε
  obtain ⟨X,hX⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop (16:ℝ)))
  have hx₀ := (hX _ le_rfl).2
  have hx' : 0 < X := by linarith
  have hlog := Real.log_pos (show 1 < X by linarith)
  let B := X*(X+1)*(Real.log X)^A
  have hb : 0 < B := by unfold B; positivity
  refine ⟨C+B,by positivity,?_⟩
  intro x hx u v hf
  have hx₁ : 1 ≤ x := by linarith
  have hx₂ : 0 < x := by linarith
  have hx₃ := Real.log_pos (by linarith : 1 < x)
  by_cases hh : X ≤ x
  · apply ((hX _ hh).1 u v hf flag).trans
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb.le) hx₂.le) (by positivity)
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) hx₂.le) (by positivity))
  have he (p : ℕ × ℕ) (hp : p ∈ box a x u v) : target flag a x (p.1*p.2) ≤ (X+1)*x := by
    obtain ⟨h₁,h₂,_,_,h₃⟩ := box_sizes hx₁ hε hf hp
    exact (finite_bound (Nat.mul_pos h₁ h₂) h₃ hx a flag).trans
      (mul_le_mul_of_nonneg_right (by linarith) hx₂.le)
  have hc := (box_count (a:=a) hx₁ hε hf).trans
    ((Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num : (3:ℝ)/5 ≤ 1)).trans
      ((Real.rpow_one x).le.trans (le_of_not_ge hh)))
  apply (sum_le_sum he).trans
  rw [sum_const,nsmul_eq_mul,le_div_iff₀ (by positivity)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (X+1)*x))
    (Real.rpow_le_rpow hx₃.le (Real.log_le_log hx₂ (le_of_not_ge hh)) hA.le)
    (by positivity) (by positivity)).trans_eq
  unfold B
  ring

theorem private_endpoints (H : Theorem11PrimeIntervalHyp) : firstPart ∧ secondPart :=
  from_boxes small_input few (fun _ ha => both_boxes H ha false) (fun _ ha => both_boxes H ha true)

end
end MaynardReduction.IntervalBoxes
