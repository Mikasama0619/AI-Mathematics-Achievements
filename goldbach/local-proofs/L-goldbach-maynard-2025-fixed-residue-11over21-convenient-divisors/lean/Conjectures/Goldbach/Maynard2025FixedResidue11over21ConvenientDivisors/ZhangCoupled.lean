import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.InverseBump
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.FourierMass

/- Section 17. Complete the congruence-coupled pair over finite cyclic
groups. The second frequency and the detecting frequency give a single
frequency of denominator qn, including the correct isolated zero term.
No primality or squarefree assumption on any modulus is required. -/
namespace MaynardReduction.FactorRow
open Finset Real
noncomputable section

variable {m n q : ℕ} [NeZero m] [NeZero n] [NeZero q]

theorem zhang_swap (u v : ZMod m) : completeSum u v = completeSum v u := by
  classical
  have hi (z : ZMod m) (hz : IsUnit z) : IsUnit z⁻¹ ∧ (z⁻¹)⁻¹ = z := by
    obtain ⟨a,rfl⟩ := hz
    rw [ZMod.inv_coe_unit, ZMod.inv_coe_unit, inv_inv]
    exact ⟨a⁻¹.isUnit,rfl⟩
  unfold completeSum
  rw [← sum_filter, ← sum_filter]
  refine sum_bij (fun z _ => z⁻¹) ?_ ?_ ?_ ?_
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _, (hi z (mem_filter.mp hz).2).1⟩
  · intro a ha b hb he
    exact (hi a (mem_filter.mp ha).2).2.symm.trans
      ((congrArg Inv.inv he).trans (hi b (mem_filter.mp hb).2).2)
  · intro z hz
    have h := hi z (mem_filter.mp hz).2
    exact ⟨_,mem_filter.mpr ⟨mem_univ _,h.1⟩,h.2⟩
  · intro z hz
    rw [(hi z (mem_filter.mp hz).2).2,add_comm]

def zhangK (m : ℕ) (b : ℤ) : ℝ :=
  (m.divisors.card : ℝ) * √((b.natAbs.gcd m : ℝ)*m)

theorem zhang_weil (b : ℤ) (k : ZMod m) : ‖completeSum k (b : ZMod m)‖ ≤ zhangK m b := by
  let z : ZMod m := b
  let g := z.valMinAbs.natAbs.gcd m
  have hd : (g:ℤ) ∣ z.valMinAbs :=
    Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have he : (z.valMinAbs : ZMod m) = (b : ZMod m) := z.coe_valMinAbs
  have hd' : (g:ℤ) ∣ b := (dvd_sub_left hd).mp
    ((Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he))
  have hg : g ≤ b.natAbs.gcd m :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (NeZero.pos m))
      (Nat.dvd_gcd (by simpa using Int.natAbs_dvd_natAbs.mpr hd') (Nat.gcd_dvd_right _ _))
  rw [zhang_swap]
  unfold zhangK
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_assoc]
  apply (complete_weil z k).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hg) (sq_nonneg _)) (by positivity)

theorem zhang_lift {a : ℕ} (ha : q * a = m) (h : ZMod q) (d : ℤ) :
    ZMod.stdAddChar ((a:ZMod m)*(h.val:ZMod m)*(d:ZMod m)) =
      ZMod.stdAddChar (h*(d:ZMod q)) := by
  have h₁ : (((a:ℤ)*h.val*d:ℤ) : ZMod m) = (a:ZMod m)*(h.val:ZMod m)*(d:ZMod m) := by
    rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  have h₂ : (((h.val:ℤ)*d:ℤ) : ZMod q) = h*(d:ZMod q) := by
    rw [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [← h₁, ← h₂, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  have hap : a ≠ 0 := by intro h₀; rw [h₀,mul_zero] at ha; exact NeZero.ne m ha.symm
  have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast hap
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  apply congrArg Complex.exp
  push_cast
  rw [← ha,Nat.cast_mul]
  field_simp

def zhangIndex (z : ZMod q × ZMod n) : ZMod (q*n) :=
  (n:ZMod (q*n))*z.1.val + (q:ZMod (q*n))*z.2.val

theorem zhang_index_injective (hc : Nat.Coprime q n) :
    Function.Injective (zhangIndex (q:=q) (n:=n)) := by
  intro a b he
  have h₁ := congrArg (ZMod.castHom (dvd_mul_right q n) (ZMod q)) he
  have h₂ := congrArg (ZMod.castHom (dvd_mul_left n q) (ZMod n)) he
  simp only [zhangIndex,map_add,map_mul,map_natCast,ZMod.natCast_self,
    ZMod.natCast_zmod_val,zero_mul,add_zero,zero_add] at h₁ h₂
  apply Prod.ext
  · have hu := (ZMod.isUnit_iff_coprime n q).mpr hc.symm
    have h := congrArg (fun t : ZMod q => (n : ZMod q)⁻¹ * t) h₁
    simpa only [← mul_assoc,ZMod.inv_mul_of_unit _ hu,one_mul] using h
  · have hu := (ZMod.isUnit_iff_coprime q n).mpr hc
    have h := congrArg (fun t : ZMod n => (q : ZMod n)⁻¹ * t) h₂
    simpa only [← mul_assoc,ZMod.inv_mul_of_unit _ hu,one_mul] using h

def zhangRow (m : ℕ) [NeZero m] (D : Finset ℤ) (X : ℤ → ℂ) (b : ℤ) (h : ZMod q) : ℂ :=
  ∑ d ∈ D, X d * star (ZMod.stdAddChar (h*(d:ZMod q))) * inverseWave b 1 (d:ZMod m)

def zhangPair (q m n : ℕ) [NeZero q] [NeZero m] [NeZero n]
    (D E : Finset ℤ) (X Y : ℤ → ℂ) (b c : ℤ) : ℂ :=
  ∑ d ∈ D, ∑ e ∈ E, if (e:ZMod q) = (d:ZMod q) then
    X d * inverseWave b 1 (d:ZMod m) * (Y e * inverseWave c 1 (e:ZMod n)) else 0

theorem zhang_separate (D E : Finset ℤ) (X Y : ℤ → ℂ) (b c : ℤ) :
    zhangPair q m n D E X Y b c =
    (q:ℂ)⁻¹ * ∑ h : ZMod q, zhangRow m D X b h *
      ∑ e ∈ E, Y e * ZMod.stdAddChar (h*(e:ZMod q)) * inverseWave c 1 (e:ZMod n) := by
  symm
  simp only [zhangRow,zhangPair,sum_mul]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro d _
  simp only [mul_sum E]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro e _
  have hp : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hval : (∑ h : ZMod q,
      X d * star (ZMod.stdAddChar (h*(d:ZMod q))) * inverseWave b 1 (d:ZMod m) *
        (Y e * ZMod.stdAddChar (h*(e:ZMod q)) * inverseWave c 1 (e:ZMod n))) =
      X d * inverseWave b 1 (d:ZMod m) * (Y e * inverseWave c 1 (e:ZMod n)) *
        (if (e:ZMod q) = (d:ZMod q) then (q:ℂ) else 0) := by
    rw [← char_orthogonal, mul_sum]
    apply sum_congr rfl
    intro h _
    ring
  rw [hval]
  by_cases he : (e:ZMod q) = (d:ZMod q)
  · simp only [he,ite_true]; field_simp
  simp [he]

theorem zhang_merged_weight (E : Finset ℤ) (Y : ℤ → ℂ) (h : ZMod q) (k : ZMod n) :
    fourierWeight E (fun e => Y e * ZMod.stdAddChar (h*(e:ZMod q))) k =
      fourierWeight E Y (zhangIndex (h,k)) := by
  unfold fourierWeight
  apply sum_congr rfl
  intro d _
  simp only [zhangIndex,add_mul,AddChar.map_add_eq_mul]
  rw [zhang_lift (m:=q*n) (a:=n) rfl h d,
      zhang_lift (m:=q*n) (a:=q) (Nat.mul_comm n q) k d,mul_assoc]

theorem zhang_complete (D E : Finset ℤ) (X Y : ℤ → ℂ) (b c : ℤ) :
    zhangPair q m n D E X Y b c =
    (((q*n:ℕ):ℂ))⁻¹ * ∑ z : ZMod q × ZMod n,
      fourierWeight E Y (zhangIndex z) *
        (completeSum (-z.2) (c:ZMod n) * zhangRow m D X b z.1) := by
  classical
  rw [zhang_separate,Fintype.sum_prod_type,Nat.cast_mul,mul_inv_rev]
  simp_rw [complete_wave E _ c 1 (by simp : IsUnit ((1:ℤ):ZMod n)),
    Int.cast_one,ZMod.inv_one,mul_one,zhang_merged_weight]
  rw [mul_comm (n:ℂ)⁻¹, mul_assoc]
  apply congrArg ((q:ℂ)⁻¹ * ·)
  rw [mul_sum]
  apply sum_congr rfl
  intro h _
  rw [mul_left_comm (zhangRow _ _ _ _ _),mul_sum _ _ (zhangRow _ _ _ _ _)]
  apply congrArg ((n:ℂ)⁻¹ * ·)
  apply sum_congr rfl
  intro k _
  ring

def zhangTail (m : ℕ) [NeZero m] (D : Finset ℤ) (X : ℤ → ℂ) : ℝ :=
  ∑ k ∈ (univ : Finset (ZMod m)).erase 0, ‖fourierWeight D X k‖

theorem zhang_row_bound (hd : q ∣ m) (D : Finset ℤ) (X : ℤ → ℂ) (b : ℤ)
    (h : ZMod q) :
    ‖zhangRow m D X b h‖ ≤
      (‖fourierWeight D X (0:ZMod m)‖ + zhangTail m D X) / m * zhangK m b := by
  obtain ⟨a,ha⟩ := hd
  let u := -((a:ZMod m) * (h.val:ZMod m))
  have he (k : ZMod m) :
      fourierWeight D (fun d => X d * star (ZMod.stdAddChar (h*(d:ZMod q)))) k =
        fourierWeight D X (u+k) := by
    unfold fourierWeight
    apply sum_congr rfl
    intro d _
    dsimp only
    rw [← zhang_lift ha.symm h d,char_star,mul_assoc,← AddChar.map_add_eq_mul]
    dsimp only [u]
    rw [add_mul,neg_mul]
  unfold zhangRow
  rw [complete_wave D _ b 1 (by simp : IsUnit ((1:ℤ):ZMod m)), norm_mul,
      norm_inv,Complex.norm_natCast]
  simp only [Int.cast_one,ZMod.inv_one,mul_one,he]
  have hs : (∑ k : ZMod m, ‖fourierWeight D X (u+k)‖) =
      ‖fourierWeight D X (0:ZMod m)‖ + zhangTail m D X := by
    change (∑ k : ZMod m, ‖fourierWeight D X ((Equiv.addLeft u) k)‖) = _
    rw [Equiv.sum_comp (Equiv.addLeft u) (fun k => ‖fourierWeight D X k‖)]
    exact (add_sum_erase _ _ (mem_univ (0 : ZMod m))).symm
  rw [← hs, div_eq_inv_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le _ _).trans
  rw [sum_mul]
  apply sum_le_sum
  intro k _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (zhang_weil _ _) (norm_nonneg _)

set_option maxHeartbeats 700000 in
theorem zhang_pair_bound (hd : q ∣ m) (hc : Nat.Coprime q n)
    (D E : Finset ℤ) (X Y : ℤ → ℂ) (b c : ℤ) :
    ‖zhangPair q m n D E X Y b c‖ ≤
      (‖fourierWeight E Y (0:ZMod (q*n))‖ *
         (((n.divisors.card : ℝ) * (c.natAbs.gcd n:ℝ)) * ‖zhangRow m D X b (0:ZMod q)‖) +
       zhangTail (q*n) E Y * (zhangK n c *
         ((‖fourierWeight D X (0:ZMod m)‖ + zhangTail m D X) / m * zhangK m b))) /
       ((q*n:ℕ):ℝ) := by
  classical
  let S := (univ : Finset (ZMod q × ZMod n)).erase 0
  let T := (univ : Finset (ZMod (q*n))).erase 0
  let F (z : ZMod q × ZMod n) := fourierWeight E Y (zhangIndex z) *
        (completeSum (-z.2) (c:ZMod n) * zhangRow m D X b z.1)
  have hz : zhangIndex (0 : ZMod q × ZMod n) = 0 := by simp [zhangIndex]
  have him : S.image zhangIndex ⊆ T := by
    intro k hk
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hk
    exact mem_erase.mpr ⟨fun he => (mem_erase.mp hz').1
      ((zhang_index_injective hc) (he.trans hz.symm)),mem_univ _⟩
  have hS : (∑ z ∈ S, ‖fourierWeight E Y (zhangIndex z)‖) ≤ zhangTail (q*n) E Y := by
    rw [← sum_image (f := fun k => ‖fourierWeight E Y k‖) (g := zhangIndex)
      (zhang_index_injective hc).injOn]
    exact sum_le_sum_of_subset_of_nonneg him (fun _ _ _ => norm_nonneg _)
  have hr : ‖completeSum (0:ZMod n) (c:ZMod n)‖ ≤
      (n.divisors.card : ℝ) * (c.natAbs.gcd n:ℝ) := by
    simpa only [ZMod.inv_one,mul_one] using ramanujan_integer c (s:=(1:ZMod n)) isUnit_one
  rw [zhang_complete,norm_mul,norm_inv,Complex.norm_natCast,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change ‖∑ z, F z‖ ≤ _
  rw [← add_sum_erase _ F (mem_univ (0 : ZMod q × ZMod n))]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [show F 0 = fourierWeight E Y (0:ZMod (q*n)) *
        (completeSum 0 (c:ZMod n) * zhangRow m D X b (0:ZMod q)) by
          simp only [F,hz,Prod.fst_zero,Prod.snd_zero,neg_zero],norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (norm_nonneg _)) (norm_nonneg _)
  apply (norm_sum_le S F).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hS (by
    unfold zhangK zhangTail; positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro z _
  dsimp only [F]
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (zhang_weil _ _) (zhang_row_bound hd D X b z.1)
      (norm_nonneg _) (by unfold zhangK; positivity)) (norm_nonneg _)

def zhangBump (R : ℝ) (d : ℤ) : ℂ := bump (d/R)

theorem zhang_bump_center {R : ℝ} (hr : 2 ≤ R) :
    (fun d => (smoothG R ⌈R⌉ d:ℂ)) = zhangBump R := by
  have hr' : 0 < R := by linarith
  have hc : bump ((⌈R⌉:ℤ)/R) = 1 :=
    bump_unit ((one_le_div hr').mpr (Int.le_ceil _))
      ((div_le_iff₀ hr').mpr (by linarith [Int.ceil_lt_add_one R]))
  funext d
  simp only [smoothG,smoothPair,hc,one_mul,zhangBump]

theorem zhang_bump_zero {R : ℝ} (hr : 2 ≤ R) :
    ‖fourierWeight (smoothBox R) (zhangBump R) (0 : ZMod m)‖ ≤ 2*R := by
  rw [← zhang_bump_center hr]
  exact weight_any hr _ _

theorem zhang_bump_tail {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 2 ≤ R → ∀ {M : ℕ} [NeZero M],
      zhangTail M (smoothBox R) (zhangBump R) ≤ C * (M:ℝ)^e * M := by
  obtain ⟨j,hj⟩ := inverse_cutoff he
  obtain ⟨B,hB,hdec⟩ := smooth_decay (j+1)
  refine ⟨B+1,by positivity,?_⟩
  intro R hr M inst
  have hr' : 0 < R := by linarith
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast NeZero.pos M
  have hmp : 0 < (M:ℝ) := by linarith
  let H := (M:ℝ)^e
  let S := (univ : Finset (ZMod M)).erase 0
  let T := (lowModes R H M).erase 0
  let W := fun k : ZMod M => ‖fourierWeight (smoothBox R) (zhangBump R) k‖
  have hH : 1 ≤ H := one_le_rpow hm he.le
  have hT : T ⊆ S := erase_subset_erase 0 (subset_univ _)
  have hlow : ∑ k ∈ T, W k ≤ (M:ℝ)*H := by
    apply le_trans (b:=∑ _k ∈ T, 2*R)
    · apply sum_le_sum
      intro k _
      dsimp only [W]
      rw [← zhang_bump_center hr]
      exact weight_any hr _ _
    rw [sum_const,nsmul_eq_mul]
    exact (le_div_iff₀ (by positivity : 0 < 2*R)).mp
      (erased_count hr' (by linarith : 0 ≤ H))
  have hhigh : ∑ k ∈ S \ T, W k ≤ (M:ℝ)*B := by
    apply le_trans (b:=∑ _k ∈ S \ T, B)
    · apply sum_le_sum
      intro k hk
      have hk' := (mem_erase.mp (mem_sdiff.mp hk).1).1
      have hh : H ≤ R*‖chord k‖ :=
        high_chord hr' (fun h => (mem_sdiff.mp hk).2 (mem_erase.mpr ⟨hk',h⟩))
      have hk1 : 1 ≤ |((-k).valMinAbs:ℝ)| := by
        have hne : (-k).valMinAbs ≠ 0 := mt (ZMod.valMinAbs_eq_zero _).mp (neg_ne_zero.mpr hk')
        rw [← Int.cast_abs]
        exact_mod_cast (show (1:ℤ) ≤ |(-k).valMinAbs| from Int.add_one_le_of_lt (abs_pos.mpr hne))
      have hk2 : 1 ≤ (M:ℝ)*‖chord k‖ := by
        unfold chord
        linarith only [char_lower (-k),hk1]
      have h₁ : (M:ℝ) ≤ (R*‖chord k‖)^j :=
        (show (M:ℝ) ≤ (M:ℝ)^2 by nlinarith only [hm]).trans
          ((hj _ (NeZero.pos M)).trans (pow_le_pow_left₀ (by linarith : 0 ≤ H) hh _))
      have h₂ : (M:ℝ)*R ≤ (M:ℝ)*(R*‖chord k‖)^(j+1) := by
        calc
          _ ≤ (R*‖chord k‖)^j * (R*((M:ℝ)*‖chord k‖)) :=
            mul_le_mul h₁ (le_mul_of_one_le_right hr'.le hk2) hr'.le (by positivity)
          _ = _ := by rw [pow_succ]; ring
      have h₃ := hdec R hr ⌈R⌉ k
      rw [zhang_bump_center hr] at h₃
      apply le_of_mul_le_mul_left _ (mul_pos hmp hr')
      apply (mul_le_mul_of_nonneg_right h₂ (show 0 ≤ W k by unfold W; positivity)).trans
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left h₃ hmp.le).trans_eq (by ring)
    have hcard : ((S \ T).card : ℝ) ≤ M := by
      exact_mod_cast (card_le_univ (S \ T)).trans_eq (ZMod.card M)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard hB.le
  change ∑ k ∈ S, W k ≤ (B+1)*H*M
  rw [← sum_sdiff hT]
  linarith only [hhigh,hlow,mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ (M:ℝ)*B)]

set_option maxHeartbeats 800000 in
theorem zhang_double_weil {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m n q : ℕ} [NeZero m] [NeZero n] [NeZero q],
      q ∣ m → Nat.Coprime q n → ∀ (b c : ℤ) {R : ℝ}, 2 ≤ R →
      ‖zhangPair q m n (smoothBox R) (smoothBox R) (zhangBump R) (zhangBump R) b c‖ ≤
        2*R / ((q*n:ℕ):ℝ) * ((n.divisors.card:ℝ) * (c.natAbs.gcd n:ℝ)) *
          (C * (m:ℝ)^e * (√(m:ℝ) + R*(b.natAbs.gcd m:ℝ)/m)) +
        C * ((q*n:ℕ):ℝ)^e * zhangK n c * ((2*R/m + C*(m:ℝ)^e) * zhangK m b) := by
  obtain ⟨A,hA,ht⟩ := zhang_bump_tail he
  obtain ⟨B,hB,hi⟩ := inverse_bump he
  let C := max A B
  have hC : 0 < C := hA.trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro m n q _ _ _ hd hc b c R hr
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hqn : (0:ℝ) < ((q*n:ℕ):ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hrow : ‖zhangRow m (smoothBox R) (zhangBump R) b (0 : ZMod q)‖ ≤
      C*(m:ℝ)^e*(√(m:ℝ) + R*(b.natAbs.gcd m:ℝ)/m) := by
    simp only [zhangRow,zero_mul,AddChar.map_zero_eq_one,star_one,mul_one,zhangBump]
    apply (hi (by linarith : 0 < R) b 1 (by simp : IsUnit ((1:ℤ):ZMod m))).trans
    gcongr
    exact le_max_right _ _
  have htC {M : ℕ} [NeZero M] :
      zhangTail M (smoothBox R) (zhangBump R) ≤ C*(M:ℝ)^e*M := by
    apply (ht hr).trans
    gcongr
    exact le_max_left _ _
  have hk (a : ℕ) (u : ℤ) : 0 ≤ zhangK a u := by unfold zhangK; positivity
  have hR : 0 ≤ R := by linarith
  have htn (a : ℕ) [NeZero a] : 0 ≤ zhangTail a (smoothBox R) (zhangBump R) := by
    unfold zhangTail; positivity
  apply (zhang_pair_bound hd hc _ _ _ _ b c).trans
  apply le_trans (b:=(2*R * (((n.divisors.card : ℝ) * (c.natAbs.gcd n:ℝ)) *
         (C*(m:ℝ)^e*(√(m:ℝ) + R*(b.natAbs.gcd m:ℝ)/m))) +
      (C*((q*n:ℕ):ℝ)^e*((q*n:ℕ):ℝ)) * (zhangK n c *
        ((2*R + C*(m:ℝ)^e*m) / m * zhangK m b))) / ((q*n:ℕ):ℝ))
  · have h₁ := hk m b
    have h₂ := hk n c
    have h₃ := htn m
    gcongr
    · exact zhang_bump_zero hr
    · exact htC
    · exact zhang_bump_zero hr
    · exact htC
  apply le_of_eq
  field_simp

end
end MaynardReduction.FactorRow
