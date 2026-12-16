import Conjectures.Goldbach.FctCube7.KleinDyadic
import Conjectures.Goldbach.FctCube7.KleinPush
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Tactic.FieldSimp
import Conjectures.Goldbach.FctCube7.C5Global
import Conjectures.Goldbach.FctCube7.KleinPaley
import Mathlib.FieldTheory.Galois.GaloisClosure

/-!
No properness is needed for continuity near a finite nonsingular point.
Use the two slope laws together with an upper bound on the slope, without
extracting a convergent subsequence of slopes.
-/
noncomputable section
namespace FctCubeSeven.C5.Formal
open WeierstrassCurve WeierstrassCurve.Affine
open Filter Metric Topology

variable {L : Type} [NormedField L] [IsUltrametricDist L]
variable {r : ℝ} {x y : L}

private theorem limRad (hr : 0 < r) (hr' : r ≤ 1/4) : 1 ≤ 1/r^2 := by
  rw [le_div_iff₀ (by positivity),one_mul]
  nlinarith

private theorem limOutside (hr : 0 < r) (hr' : r ≤ 1/4)
    {p : (E L).Nonsingular x y} (h : ¬Near r (.some x y p)) : ‖x‖ ≤ 1/r^2 := by
  by_contra! hx
  have h₁ := (limRad hr hr').trans_lt hx
  have hx₀ : 0 < ‖x‖ := lt_trans zero_lt_one h₁
  have hu : ‖x‖^3 ≤ ‖y‖^2 := by
    have hx' : ‖x^3‖ ≤ max (‖y‖^2) ‖x‖ := by
      have hh : x^3 = y^2-((-35:L)*x+(-98:L)) := by linear_combination -eqn p.1
      rw [hh]
      exact diff (by rw [norm_pow]; exact le_max_left _ _)
        ((sum (times scalarB le_rfl) (scalarC.trans h₁.le)).trans (le_max_right _ _))
    rw [norm_pow] at hx'
    have hl : ‖x‖ < ‖x‖^3 := by simpa using pow_lt_pow_right₀ h₁ (show 1<3 by decide)
    exact (le_max_iff.mp hx').resolve_right hl.not_ge
  have he : ‖x‖ < r * ‖y‖ := by
    apply (pow_lt_pow_iff_left₀ hx₀.le (mul_nonneg hr.le (norm_nonneg _))
      (by decide : (2:ℕ)≠0)).mp
    rw [mul_pow]
    calc
      _ < ‖x‖^2 * (‖x‖*r^2) :=
        lt_mul_of_one_lt_right (by positivity) ((div_lt_iff₀ (by positivity)).mp hx)
      _ = r^2 * ‖x‖^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (sq_nonneg _)
  have hy : y ≠ 0 := by intro hz;rw [hz,norm_zero,mul_zero] at he; exact hx₀.not_ge he.le
  apply h
  refine ⟨Or.inr (div_ne_zero (neg_ne_zero.mpr one_ne_zero) hy),?_,?_⟩
  · change ‖-x/y‖ ≤ r
    rw [norm_div,norm_neg]
    exact (div_le_iff₀ (norm_pos_iff.mpr hy)).mpr he.le
  · change ‖-1/y‖ ≤ r
    rw [norm_div,norm_neg,norm_one]
    exact (div_le_iff₀ (norm_pos_iff.mpr hy)).mpr (h₁.trans he).le
private theorem limBadSeq {P : ℕ → Prop} (h : ¬∀ᶠ n in atTop, P n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, ¬ P (φ k) := by
  apply Nat.exists_strictMono_subsequence (P:=fun n => ¬P n)
  intro n
  by_contra! hn
  exact h ((eventually_gt_atTop n).mono fun k hk => hn k hk)

variable [DecidableEq L]
private theorem limSlope (hr : 0 < r) (hr' : r ≤ 1/4)
    {u v : L} (p : (E L).Nonsingular x y) (q : (E L).Nonsingular u v)
    {R : ℝ} (hx : ‖x‖ ≤ R) (hu : ‖u‖ ≤ R) (hR : 1/r^2 ≤ R)
    (h : ¬Near r (.some x y p - (.some u v q : (E L).Point))) :
    ∃ m : L, ‖m‖ ≤ R ∧ m*(x-u)=y+v ∧ x^2+x*u+u^2+(-35:L)=m*(y-v) := by
  have q' := (nonsingular_neg ..).mpr q
  rw [sub_eq_add_neg,Point.neg_some] at h
  have hn : ¬(x=u ∧ y=(E L).negY u ((E L).negY u v)) := by
    intro he
    rw [Point.add_of_Y_eq he.1 he.2] at h
    exact h (origin hr.le)
  rw [Point.add_some hn] at h
  let m := (E L).slope x u y ((E L).negY u v)
  have h₁ : ‖m^2-x-u‖ ≤ R := by
    have hb := (limOutside hr hr' h).trans hR
    simpa only [addX,E,W,zero_mul,add_zero,sub_zero,m] using hb
  have h₂ : ‖m^2‖ ≤ R := by
    rw [show m^2=m^2-x-u+u+x by ring]
    exact sum (sum h₁ hu) hx
  rw [norm_pow] at h₂
  have h₃ := (limRad hr hr').trans hR
  refine ⟨m,le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (zero_le_one.trans h₃)
    (h₂.trans (le_self_pow₀ h₃ (by decide))),?_⟩
  have hh := slope_laws p q' hn
  simpa only [m,E,W,negY,zero_mul,neg_zero,add_zero,sub_eq_add_neg,neg_neg] using hh

set_option maxHeartbeats 950000 in
theorem affine_limit {x y : ℕ → L} {u v : L}
    (p : ∀ n, (E L).Nonsingular (x n) (y n)) (q : (E L).Nonsingular u v)
    (ht : Tendsto x atTop (𝓝 u)) (hw : Tendsto y atTop (𝓝 v))
    (hr : 0 < r) (hr' : r ≤ 1/4) :
    ∀ᶠ n in atTop, Near r (.some _ _ (p n) - (.some _ _ q : (E L).Point)) := by
  by_contra hh
  obtain ⟨φ,hφ,hbad⟩ := limBadSeq hh
  obtain ⟨R,hR⟩ := ht.norm.bddAbove_range
  have hx (n : ℕ) : ‖x n‖ ≤ R := hR ⟨n,rfl⟩
  let A := max (max R ‖u‖) (1/r^2)
  choose m hm h₁ h₂ using fun n => limSlope hr hr' (p (φ n)) q
    ((hx _).trans (le_max_of_le_left (le_max_left _ _)))
    (le_max_of_le_left (le_max_right _ _)) (le_max_right _ _) (hbad n)
  have hX := ht.comp hφ.tendsto_atTop
  have hY := hw.comp hφ.tendsto_atTop
  have he : v+v=0 := by
    have hb : ‖v+v‖ ≤ A*‖u-u‖ := by
      apply le_of_tendsto_of_tendsto' (hY.add tendsto_const_nhds).norm
        (tendsto_const_nhds.mul (hX.sub tendsto_const_nhds).norm)
      intro n
      change ‖y (φ n)+v‖ ≤ A*‖x (φ n)-u‖
      rw [← h₁,norm_mul]
      exact mul_le_mul_of_nonneg_right (hm _) (norm_nonneg _)
    rw [sub_self,norm_zero,mul_zero] at hb
    exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
  have hf : u^2+u*u+u^2+(-35:L)=0 := by
    have hb : ‖u^2+u*u+u^2+(-35:L)‖ ≤ A*‖v-v‖ := by
      apply le_of_tendsto_of_tendsto'
        ((((hX.pow 2).add (hX.mul tendsto_const_nhds)).add tendsto_const_nhds).add
          tendsto_const_nhds).norm
        (tendsto_const_nhds.mul (hY.sub tendsto_const_nhds).norm)
      intro n
      change ‖x (φ n)^2+x (φ n)*u+u^2+(-35:L)‖ ≤ A*‖y (φ n)-v‖
      rw [h₂,norm_mul]
      exact mul_le_mul_of_nonneg_right (hm _) (norm_nonneg _)
    rw [sub_self,norm_zero,mul_zero] at hb
    exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
  have hn := ((E L).nonsingular_iff u v).mp q
  rcases hn.2 with h|h
  · apply h
    dsimp only [E,W]
    linear_combination -hf
  · apply h
    dsimp only [E,W]
    linear_combination he

end FctCubeSeven.C5.Formal
end

/-!
Continuity at a flex triangle over an arbitrary ultrametric
extension. Cancel a factor of the transverse coordinate rather
than choose roots of a local equation.
-/
noncomputable section
namespace FctCubeSeven.KleinTangent.ChartLimit
open Cyclic Cyclic.Family Octic Octic.Flex Matrix Filter Topology
open C5.Formal (Near t w)

variable {L : Type} [NormedField L] [CharZero L] [IsUltrametricDist L]
  [DecidableEq L] {X : ℕ → Fin 3 → L} {q : Fin 3 → L} {r : ℝ}

def cot (x y z : L) := -x*z^2/(x^3+y^2*z)
def cu (x y z : L) := x^2*cot x y z+y^2+z*x+x*y
def cv (x y z : L) := x*y*cot x y z+y*z+x^2
def cw (x y z : L) := -3*cu x y z+2*cv x y z+4*x*y
def ct (x y z : L) := (4*cu x y z-7*x*y)/(4*cw x y z)
def cr (x y z : L) := -(x*y)/(4*cw x y z)

omit [DecidableEq L] [IsUltrametricDist L] in
private theorem formula {x y z : L} (hf : klein x y z=0)
    (hn : x*y*z ≠ 0) (hd : x^3+y^2*z≠0) (hw : cw x y z≠0) :
    Cyclic.Y x y z≠0 ∧ -Cyclic.X x y z/Cyclic.Y x y z=ct x y z ∧
      -1/Cyclic.Y x y z=cr x y z := by
  have hc : cot x y z * z=y := by
    unfold cot
    unfold klein at hf
    rw [div_mul_eq_mul_div,div_eq_iff hd]
    linear_combination -hf
  have hu : U x y z=cu x y z * z := by
    unfold U cu
    linear_combination -x^2*hc
  have hv : V x y z=cv x y z * z := by
    unfold V cv
    linear_combination -x*y*hc
  have hw' : W x y z=cw x y z * z := by
    unfold W cw
    rw [hu,hv]
    ring
  have h := hn
  simp only [mul_ne_zero_iff] at h
  obtain ⟨⟨hx,hy⟩,hz⟩ := h
  unfold Cyclic.Y Cyclic.X ct cr
  rw [hu,hw']
  refine ⟨div_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero hw hz)) hn,?_,?_⟩ <;>
    field_simp; ring

omit [DecidableEq L] [IsUltrametricDist L] in
theorem axis_near (hf : ∀ n, Clean (X n)) (hx : Tendsto X atTop (𝓝 q))
    (h₀ : q 0≠0) (h₁ : q 1=0) (h₂ : q 2=0) (hr : 0<r) :
    ∀ᶠ n in atTop, Near r (value (X n)) := by
  have hi := tendsto_pi_nhds.mp hx
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  rw [h₁] at h1
  rw [h₂] at h2
  have hd := (h0.pow 3).add ((h1.pow 2).mul h2)
  have hd₀ : q 0 ^ 3 + (0:L)^2*0 ≠ 0 := by simpa using pow_ne_zero 3 h₀
  have hc : Tendsto (fun n => cot (X n 0) (X n 1) (X n 2)) atTop (𝓝 (0:L)) := by
    simpa only [cot,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_div] using!
      ((h0.neg.mul (h2.pow 2)).div hd hd₀)
  have hu : Tendsto (fun n => cu (X n 0) (X n 1) (X n 2)) atTop (𝓝 (0:L)) := by
    simpa [cu] using ((((h0.pow 2).mul hc).add (h1.pow 2)).add (h2.mul h0)).add (h0.mul h1)
  have hv : Tendsto (fun n => cv (X n 0) (X n 1) (X n 2)) atTop (𝓝 (q 0^2)) := by
    simpa [cv] using ((((h0.mul h1).mul hc).add (h1.mul h2)).add (h0.pow 2))
  have hw : Tendsto (fun n => cw (X n 0) (X n 1) (X n 2)) atTop (𝓝 (2*q 0^2)) := by
    simpa [cw] using ((hu.const_mul (-3)).add (hv.const_mul 2)).add ((h0.const_mul 4).mul h1)
  have hw₀ : 2*q 0^2≠0 := mul_ne_zero two_ne_zero (pow_ne_zero _ h₀)
  have h4 : 4*(2*q 0^2)≠0 := mul_ne_zero (by norm_num) hw₀
  have ht : Tendsto (fun n => ct (X n 0) (X n 1) (X n 2)) atTop (𝓝 (0:L)) := by
    simpa [ct] using! (((hu.const_mul 4).sub ((h0.const_mul 7).mul h1)).div (hw.const_mul 4) h4)
  have hr' : Tendsto (fun n => cr (X n 0) (X n 1) (X n 2)) atTop (𝓝 (0:L)) := by
    simpa [cr] using! ((h0.mul h1).neg.div (hw.const_mul 4) h4)
  have hb : ‖(0:L)‖<r := by rwa [norm_zero]
  filter_upwards [hd.eventually_ne hd₀,hw.eventually_ne hw₀,
    ht.norm.eventually (gt_mem_nhds hb),hr'.norm.eventually (gt_mem_nhds hb)]
    with n hn hw' ht' hr''
  rw [value_eq (hf n)]
  by_cases hz : X n 0*X n 1*X n 2=0
  · rw [image_infty (hf n) hz]
    exact C5.Formal.origin hr.le
  obtain ⟨hy,hu',hv'⟩ := formula (hf n) hz hn hw'
  rw [image_finite (hf n) hz]
  refine ⟨Or.inr (div_ne_zero (neg_ne_zero.mpr one_ne_zero) hy),?_,?_⟩
  · dsimp only [t];rw [hu'];exact ht'.le
  · dsimp only [w];rw [hv'];exact hr''.le

open FctCubeSeven.Cyclic.Norm (rot clean_rot)

omit [DecidableEq L] [IsUltrametricDist L] [CharZero L] in
theorem rotate_limit (hx : Tendsto X atTop (𝓝 q)) :
    Tendsto (fun n => rot (X n)) atTop (𝓝 (rot q)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact tendsto_pi_nhds.mp hx 1
  · exact tendsto_pi_nhds.mp hx 2
  · exact tendsto_pi_nhds.mp hx 0

omit [DecidableEq L] [IsUltrametricDist L] in
theorem rotated {v : Fin 3 → L} (h : Clean v) : value (rot v)=value v := by
  rw [show rot v = cycleM L *ᵥ v by rw [cycle_vec];rfl,rotate h]

omit [DecidableEq L] [IsUltrametricDist L] in
theorem zero_near (hf : ∀ n, Clean (X n)) (hx : Tendsto X atTop (𝓝 q))
    (hq : Clean q) (hne : q≠0) (he : q 0*q 1*q 2=0) (hr : 0<r) :
    ∀ᶠ n in atTop, Near r (value (X n)) := by
  have hc : q 0≠0 ∧ q 1=0 ∧ q 2=0 ∨ q 1≠0 ∧ q 2=0 ∧ q 0=0 ∨
      q 2≠0 ∧ q 0=0 ∧ q 1=0 := by
    have hh : q 0 ≠ 0 ∨ q 1 ≠ 0 ∨ q 2 ≠ 0 := by
      by_contra! h
      apply hne
      funext i;fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    unfold Clean klein at hq
    simp only [mul_eq_zero] at he
    rcases he with (h|h)|h <;> simp [h] at hq <;> tauto
  rcases hc with ⟨h,h₁,h₂⟩|⟨h,h₁,h₂⟩|⟨h,h₁,h₂⟩
  · exact axis_near hf hx h h₁ h₂ hr
  · filter_upwards [axis_near (fun n => clean_rot (hf n)) (rotate_limit hx) h h₁ h₂ hr]
      with n hn
    rwa [rotated (hf n)] at hn
  · filter_upwards [axis_near (fun n => clean_rot (clean_rot (hf n)))
      (rotate_limit (rotate_limit hx)) h h₁ h₂ hr] with n hn
    rwa [rotated (clean_rot (hf n)),rotated (hf n)] at hn

set_option maxHeartbeats 750000 in
theorem value_limit (hf : ∀ n, Clean (X n)) (hx : Tendsto X atTop (𝓝 q))
    (hq : Clean q) (hne : q≠0) (hr : 0<r) (hr' : r≤1/4) :
    ∀ᶠ n in atTop, Near r (value (X n)-value q) := by
  by_cases he : q 0*q 1*q 2=0
  · rw [value_eq hq,image_infty hq he]
    simpa only [sub_zero] using zero_near hf hx hq hne he hr
  have hi := tendsto_pi_nhds.mp hx
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((((hi 0).mul (hi 1)).mul (hi 2)).eventually_ne he)
  let v (n : ℕ) := X (n+N)
  have h (n : ℕ) : v n 0*v n 1*v n 2 ≠ 0 := hN _ (Nat.le_add_left N n)
  have hv : Tendsto v atTop (𝓝 q) := hx.comp (tendsto_add_atTop_nat N)
  have h0 := tendsto_pi_nhds.mp hv 0
  have h1 := tendsto_pi_nhds.mp hv 1
  have h2 := tendsto_pi_nhds.mp hv 2
  have hd := (h0.mul h1).mul h2
  have hu := ((((h0.pow 2).mul h1).add ((h1.pow 2).mul h2)).add ((h2.pow 2).mul h0)).add hd
  have hw := ((h0.mul (h1.pow 2)).add (h1.mul (h2.pow 2))).add (h2.mul (h0.pow 2))
  have hW := ((hu.const_mul (-3)).add (hw.const_mul 2)).add (((h0.const_mul 4).mul h1).mul h2)
  have hX := (tendsto_const_nhds (x:=(7:L))).sub ((hu.const_mul 4).div hd he)
  have hY := (hW.const_mul 4).div hd he
  have hz := C5.Formal.affine_limit (fun n => finite_lift (hf (n+N)) (h n))
    (finite_lift hq he) hX hY hr hr'
  obtain ⟨m,hm⟩ := eventually_atTop.mp hz
  refine eventually_atTop.mpr ⟨m+N,?_⟩
  intro n hn
  obtain ⟨a,ha,rfl⟩ : ∃ a, m≤a ∧ n=a+N := ⟨n-N,by omega,by omega⟩
  rw [value_eq (hf _),image_finite (hf _) (h a),value_eq hq,image_finite hq he]
  exact hm a ha

end FctCubeSeven.KleinTangent.ChartLimit

/-!
Five applications of a three-term relation suffice on the dihedral
orbit of labels. Equality of entries is enough; we do not need a
trivial action on individual values.
-/
namespace FctCubeSeven.KleinTangent.Wheel

def D : Fin 8 → Fin 8 → Fin 8 :=
  ![![0,1,2,3,4,5,6,7],![1,0,5,6,7,2,3,4],![2,4,0,5,1,3,7,6],
    ![3,6,4,0,2,7,1,5],![4,2,3,7,6,0,5,1],![5,7,1,2,0,6,4,3],
    ![6,3,7,1,5,4,0,2],![7,5,6,4,3,1,2,0]]

def H : Fin 8 → Fin 8 := ![0,7,6,1,4,2,5,3]

set_option maxHeartbeats 2000000 in
private theorem spread : ∀ i j : Fin 8, ∃ a b : Fin 8, D a 0=i ∧ D a b=j := by
  decide +kernel

theorem propagate (R : Fin 8 → Fin 8 → Prop)
    (hd : ∀ i, R i i) (hs : ∀ i j, R i j → R j i)
    (hg : ∀ a i j, R i j → R (D a i) (D a j))
    (ht : ∀ i j, R (H i) (H j) → R (H (H i)) (H (H j)) → R i j)
    (h04 : R 0 4) : ∀ i j, R i j := by
  have h13 : R 1 3 := ht 1 3 (hs 1 7 (hg 1 0 4 h04)) (hs 7 3 (hg 7 0 4 h04))
  have h06 : R 0 6 := hg 1 1 3 h13
  have h24 : R 2 4 := ht 2 4 (hs 4 6 (hg 4 0 4 h04)) (hg 5 0 6 h06)
  have h01 : R 0 1 := hg 2 2 4 h24
  have h05 : R 0 5 := hs 5 0 (hg 5 0 4 h04)
  have h02 : R 0 2 := ht 0 2 h06 h05
  have h16 : R 1 6 := ht 1 6 (hg 7 0 1 h01) (hg 3 0 4 h04)
  have h03 : R 0 3 := hg 1 1 6 h16
  have h07 : R 0 7 := ht 0 7 h03 h01
  have h0 (j : Fin 8) : R 0 j := by
    fin_cases j
    · exact hd 0
    · exact h01
    · exact h02
    · exact h03
    · exact h04
    · exact h05
    · exact h06
    · exact h07
  intro i j
  obtain ⟨a,b,rfl,rfl⟩ := spread i j
  exact hg a 0 b (h0 b)

variable {A B : Type*} [AddCommGroup A]

theorem one_coordinate (X : B → Fin 8 → Fin 8 → A)
    (hin : Function.Injective X)
    (hd : ∀ u i, X u i i = 0)
    (hs : ∀ u i j, X u i j = -X u j i)
    (hg : ∀ u v a i j, X u i j=X v i j → X u (D a i) (D a j)=X v (D a i) (D a j))
    (ht : ∀ u v, X u 0 4=X v 0 4 → ∀ i j,
      X u i j + X u (H i) (H j) + X u (H (H i)) (H (H j)) =
      X v i j + X v (H i) (H j) + X v (H (H i)) (H (H j))) :
    Function.Injective (fun u => X u 0 4) := by
  intro u v h
  apply hin
  funext i j
  refine propagate (fun i j => X u i j=X v i j)
    (fun i => (hd _ i).trans (hd _ i).symm) ?_ (hg u v) ?_ h i j
  · intro i j hij
    rw [hs u j,hs v j,hij]
  · intro i j h₁ h₂
    have he := ht u v h i j
    rw [h₁,h₂] at he
    exact add_right_cancel (add_right_cancel he)

end FctCubeSeven.KleinTangent.Wheel

/-!
The octic square class argument over any characteristic zero base.
In particular the ratio criterion at two is the same as over the rationals.
-/
noncomputable section
namespace FctCubeSeven.C5.Octic
section
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K]
  [FiniteDimensional k K] [Algebra k L]
private def baseAction (g : Gal(L/k)) : Equiv.Perm (K →ₐ[k] L) where
  toFun σ := g.toAlgHom.comp σ
  invFun σ := g.symm.toAlgHom.comp σ
  left_inv σ := AlgHom.ext fun x => g.symm_apply_apply (σ x)
  right_inv σ := AlgHom.ext fun x => g.apply_symm_apply (σ x)

private theorem baseTrace (ι : K →ₐ[k] L) (u : (K →ₐ[k] L) → L) (hu : u ι ≠ 0) :
    ∃ z : K, (∑ σ : K →ₐ[k] L, u ι/u σ*σ z) ≠ 0 := by
  by_contra! he
  have hh : (∑ σ : K →ₐ[k] L, (u ι/u σ) • σ.toLinearMap) = 0 := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,AlgHom.toLinearMap_apply,
      smul_eq_mul,LinearMap.zero_apply]
    exact he z
  have h := Fintype.linearIndependent_iff.mp (linearIndependent_algHom_toLinearMap k K L)
    (fun σ => u ι/u σ) hh ι
  exact (div_ne_zero hu hu) h

variable [CharZero k] [IsAlgClosure k L]

private theorem basePull (ι : K →ₐ[k] L) {u : (K →ₐ[k] L) → L}
    (hu : ∀ σ, u σ ≠ 0)
    (hc : ∀ (g : Gal(L/k)) (σ τ : K →ₐ[k] L),
      g (u σ/u τ) = u (g.toAlgHom.comp σ)/u (g.toAlgHom.comp τ)) :
    ∃ y : K, ι y ≠ 0 ∧ ∀ g : Gal(L/k),
      g (ι y)=u (g.toAlgHom.comp ι)/u ι * ι y := by
  obtain ⟨z,hz⟩ := baseTrace ι u (hu ι)
  let t := ∑ σ : K →ₐ[k] L, u ι/u σ*σ z
  have he (g : Gal(L/k)) : g t = u (g.toAlgHom.comp ι)/u ι * t := by
    unfold t
    rw [map_sum,Finset.mul_sum]
    apply Fintype.sum_equiv (baseAction g)
    intro σ
    rw [map_mul,hc]
    change u (g.toAlgHom.comp ι)/u (g.toAlgHom.comp σ)*(g.toAlgHom.comp σ) z =
      u (g.toAlgHom.comp ι)/u ι*(u ι/u (g.toAlgHom.comp σ)*(g.toAlgHom.comp σ) z)
    rw [← mul_assoc,div_mul_div_cancel₀ (hu ι)]
  have ht : t ∈ ι.fieldRange := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ι.fieldRange,
      IntermediateField.mem_fixedField_iff]
    intro g hg
    have hg' : g.toAlgHom.comp ι = ι :=
      AlgHom.ext fun x => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg (ι x)
        (ι.mem_fieldRange.mpr ⟨x,rfl⟩)
    rw [he,hg',div_self (hu ι),one_mul]
  obtain ⟨y,hy⟩ := ι.mem_fieldRange.mp ht
  refine ⟨y,hy.trans_ne hz,?_⟩
  intro g
  rw [hy,he]

end

theorem base_ratio_descent (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L]
    [IsAlgClosure k L] {K : Type} [Field K] [Algebra k K] [FiniteDimensional k K]
    (x : K) (hx : x ≠ 0) :
    (∃ q : k, q ≠ 0 ∧ IsSquare (x*algebraMap k K q)) ↔
      ∃ u : (K →ₐ[k] L) → L,
        (∀ σ τ : K →ₐ[k] L, σ x/τ x=(u σ/u τ)^2) ∧
        ∀ (g : Gal(L/k)) (σ τ : K →ₐ[k] L),
          g (u σ/u τ) = u (g.toAlgHom.comp σ)/u (g.toAlgHom.comp τ) := by
  constructor
  · rintro ⟨q,hq,h⟩
    obtain ⟨y,hy⟩ := (isSquare_iff_exists_sq _).mp h
    refine ⟨fun σ => σ y,?_,?_⟩
    · intro σ τ
      rw [div_pow,← map_pow,← map_pow,← hy,map_mul,map_mul,σ.commutes,τ.commutes,
        mul_div_mul_right _ _ ((map_ne_zero _).mpr hq)]
    · intro g σ τ
      rw [map_div₀];rfl
  · rintro ⟨u,h,hc⟩
    have hn (σ : K →ₐ[k] L) : σ x ≠ 0 := (map_ne_zero σ).mpr hx
    have hu (σ : K →ₐ[k] L) : u σ ≠ 0 := by
      intro he
      have hh := h σ σ
      rw [div_self (hn σ),he,zero_div,zero_pow (by decide : (2:ℕ)≠0)] at hh
      exact one_ne_zero hh
    have hL : IsAlgClosed L := IsAlgClosure.isAlgClosed k
    let ι : K →ₐ[k] L := IsAlgClosed.lift
    obtain ⟨y,hy,he⟩ := basePull ι hu hc
    have ht : (ι y)^2 / ι x ∈ Set.range (algebraMap k L) := by
      apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
      intro g
      rw [map_div₀,map_pow,he,mul_pow,← h (g.toAlgHom.comp ι) ι]
      change ((g.toAlgHom.comp ι) x/ι x*(ι y)^2)/(g.toAlgHom.comp ι) x = _
      have hn₁ := hn ι
      have hn₂ := hn (g.toAlgHom.comp ι)
      field_simp
    obtain ⟨q,hq⟩ := ht
    refine ⟨q,(map_ne_zero (algebraMap k L)).mp (hq.trans_ne
      (div_ne_zero (pow_ne_zero _ hy) (hn ι))),(isSquare_iff_exists_sq _).mpr ⟨y,?_⟩⟩
    apply ι.injective
    change ι (x*algebraMap k K q)=ι (y^2)
    rw [map_mul,map_pow,ι.commutes,hq,mul_div_cancel₀ _ (hn ι)]

end FctCubeSeven.C5.Octic
end

/-!
Combining the global octic square classes with the two independent
dyadic curve points.  Their common powers of the uniformizer must
remain in the parity test.  Only the rational two is discarded.
-/
namespace FctCubeSeven.C5.Octic
open NumberField IsDedekindDomain

private theorem remove_multiplier {F : Type} [Field F] [Algebra ℚ_[2] F]
    (x y z : F) (q : ℚ_[2]) (hq : q≠0) (hy : y≠0)
    (he : x=algebraMap ℚ_[2] F q*y^2*z)
    (h : ScalarSquare x) : ScalarSquare z := by
  obtain ⟨d,hd,hs⟩ := h
  obtain ⟨u,hu⟩ := (isSquare_iff_exists_sq _).mp hs
  refine ⟨q*d,mul_ne_zero hq hd,(isSquare_iff_exists_sq _).mpr ⟨u/y,?_⟩⟩
  rw [map_mul,div_pow,← hu,he]
  field_simp

set_option maxHeartbeats 1000000 in
theorem global_local {K S F : Type} [Field K] [NumberField K] [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] [Algebra ℤ_[2] S] [Field F] [Algebra ℚ_[2] F]
    [Algebra S F] [IsFractionRing S F] [Algebra ℤ_[2] F]
    [IsScalarTower ℤ_[2] S F] [IsScalarTower ℤ_[2] ℚ_[2] F]
    (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8)
    (i : 𝓞 K →+* S) (e : S →+* Dyadic.A) (j : K →+* F)
    (ht : e (i θ)=Dyadic.t) (hπ : Prime (i (piTwo θ hθ)))
    (hj : ∀ y : 𝓞 K, j (y:K)=algebraMap S F (i y)) :
    ∃ w z : ℤ_[2], Two.F 1 1 (3+16*w)=0 ∧ Two.F (-1) 1 (3+16*z)=0 ∧
      ∀ x : K, x≠0 → IsSquare (Algebra.norm ℚ x) →
        (∀ p : HeightOneSpectrum (𝓞 K), (42:𝓞 K) ∉ p.asIdeal →
          IsSquare (p.valuation K x)) →
      ∀ b c : Bool, ScalarSquare (j x*
        (if b then algebraMap S F (cubic θ hθ i 1 1 (3+16*algebraMap ℤ_[2] S w)) else 1)*
        (if c then algebraMap S F (cubic θ hθ i (-1) 1 (3+16*algebraMap ℤ_[2] S z)) else 1)) →
      b=false ∧ c=false ∧ ∃ q : ℚ, q≠0 ∧ IsSquare (x*(q:K)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[2] F).injective
  obtain ⟨w,z,u,v,hw,hz,hu,hv,hind⟩ := local_separation (F:=F) hθ i e ht hπ
  refine ⟨w,z,hw,hz,?_⟩
  intro x hx hn hsup b c hs
  obtain ⟨a,m,q,y,he⟩ := global_classes θ hθ P hp hd x hx hn hsup
  have hq : q ≠ 0 := by
    intro h
    rw [h,Rat.cast_zero,zero_mul,zero_mul,zero_mul] at he
    exact hx he
  have hy : y ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_mul,zero_mul] at he
    exact hx he
  let n := (if b then 1 else 0 : ℕ)+(if c then 1 else 0 : ℕ)
  have hq' : (q:ℚ_[2])*2^n ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hq) (pow_ne_zero _ (by norm_num))
  have hi := hind a b c (m.val+n)
  obtain ⟨hm,ha,hb,hc⟩ := hi (by
    refine remove_multiplier _ (j y) _ _ hq' ((map_ne_zero j).mpr hy) ?_ hs
    rw [hu,hv,he,map_mul,map_mul,map_mul,map_ratCast,map_pow,hj,map_pow,hj]
    unfold n
    cases b <;> cases c <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,map_mul,map_pow,map_ratCast,map_ofNat,
        map_one,pow_add,pow_zero,pow_one] <;> ring)
  refine ⟨hb,hc,q⁻¹,inv_ne_zero hq,(isSquare_iff_exists_sq _).mpr ⟨y,?_⟩⟩
  have hm' : m.val=0 := by
    have h0 : n=0 := by simp [n,hb,hc]
    obtain ⟨k,hk⟩ := hm
    omega
  have h1 : tailUnit hθ a=1 := by
    rw [ha]
    change (1 : (𝓞 K)ˣ)*1*1*1 = 1
    simp
  have hne : (q:K)≠0 := by exact_mod_cast hq
  rw [he,h1,Units.val_one,hm',pow_zero,Rat.cast_inv]
  change (q:K)*y^2*1*1*(q:K)⁻¹=y^2
  field_simp

end FctCubeSeven.C5.Octic

/-!
Inertia in the algebraic closure, for a finite family of elliptic halves.
Adjoin both coordinates and the desired square root before taking the
normal closure, so every inertia comparison takes place over a number field.
-/
namespace FctCubeSeven.C5.Formal
open NumberField IsDedekindDomain WeierstrassCurve WeierstrassCurve.Affine
open Cyclic.Seven
open scoped Classical

private theorem transport {M L : Type} [Field M] [Field L] [CharZero M] [CharZero L]
    (φ : M →ₐ[ℚ] L) :
    (∀ x y : M, (Cyclic.E L).Nonsingular (φ x) (φ y) ↔ (Cyclic.E M).Nonsingular x y) ∧
    ∃ f : (Cyclic.E M).Point →+ (Cyclic.E L).Point, Function.Injective f ∧
      ∀ x y : M, ∀ p : (Cyclic.E M).Nonsingular x y,
        ∃ q : (Cyclic.E L).Nonsingular (φ x) (φ y), f (.some _ _ p)=.some _ _ q := by
  have hf (F : Type) [Field F] [CharZero F] : (Cyclic.E ℚ).baseChange F=Cyclic.E F := by
    simp only [Affine.baseChange,WeierstrassCurve.baseChange,WeierstrassCurve.map,
      Cyclic.E,map_zero,map_neg,map_ofNat]
  rw [← hf M,← hf L]
  exact ⟨(Cyclic.E ℚ).baseChange_nonsingular φ.injective,
    Point.map (W':=Cyclic.E ℚ) φ,Point.map_injective _,
    fun _ _ p => ⟨_,Point.map_some _ p⟩⟩

private def px {L : Type} [Field L] : (Cyclic.E L).Point → L
  | .zero => 0
  | .some x _ _ => x

private def py {L : Type} [Field L] : (Cyclic.E L).Point → L
  | .zero => 0
  | .some _ y _ => y

set_option maxHeartbeats 800000 in
private theorem inertial_point {M L : Type} [Field M] [Field L] [NumberField M]
    [CharZero L] (φ : M →ₐ[ℚ] L) (σ : M →+* M) (g : Gal(L/ℚ))
    (hg : ∀ z, g (φ z)=φ (σ z))
    (v : HeightOneSpectrum (𝓞 M)) (hgood : v.valuation M 42=1)
    (hi : ∀ a : M, v.valuation M a ≤ 1 → v.valuation M (σ a-a)<1)
    (P : (Cyclic.E L).Point) (hx : ∃ a, φ a=px P) (hy : ∃ b, φ b=py P)
    (hd : action g ((2:ℕ) • P)=(2:ℕ) • P) : action g P=P := by
  cases P with
  | zero => exact map_zero _
  | some x y p =>
    obtain ⟨a,rfl⟩ := (show ∃ a, φ a=x from hx)
    obtain ⟨b,rfl⟩ := (show ∃ b, φ b=y from hy)
    obtain ⟨hn,f,hf,hmap⟩ := transport φ
    have pa := (hn a b).mp p
    obtain ⟨q,hq⟩ := on_some g p
    rw [map_nsmul,hq] at hd
    rw [hq]
    have step (r s : L) (hr : r=φ (σ a)) (hs : s=φ (σ b))
        (pr : (Cyclic.E L).Nonsingular r s)
        (h : (2:ℕ) • (.some _ _ pr : (Cyclic.E L).Point)=(2:ℕ) • Point.some _ _ p) :
        (.some _ _ pr : (Cyclic.E L).Point)=.some _ _ p := by
      subst r s
      have pb := (hn _ _).mp pr
      obtain ⟨_,ha⟩ := hmap _ _ pa
      obtain ⟨_,hb⟩ := hmap _ _ pb
      have he : (2:ℕ) • (.some _ _ pa : (Cyclic.E M).Point)=(2:ℕ) • Point.some _ _ pb := by
        apply hf
        rw [map_nsmul,map_nsmul,ha,hb]
        exact h.symm
      have heq := inertia_half (v.valuation M) σ hgood hi pa pb he
      exact hb.symm.trans ((congrArg f heq.symm).trans ha)
    exact step _ _ (hg a) (hg b) q hd

set_option maxHeartbeats 1200000 in
theorem closure_support {K L : Type} [Field K] [NumberField K]
    [Field L] [CharZero L] [IsAlgClosure ℚ L]
    (ι : K →ₐ[ℚ] L) (v : HeightOneSpectrum (𝓞 K)) (hv : (42:𝓞 K) ∉ v.asIdeal)
    {x : K} {y : L} (he : ι x=y^2)
    {I : Type} [Finite I] (P : I → (Cyclic.E L).Point)
    (hfix : ∀ g : Gal(L/ℚ), (∀ k, g (ι k)=ι k) →
      (∀ i, action g ((2:ℕ) • P i)=(2:ℕ) • P i → action g (P i)=P i) → g y=y) :
    IsSquare (v.valuation K x) := by
  let : Algebra K L := ι.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun q => (ι.commutes q).symm
  have : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  let s := insert y (Set.range (px ∘ P) ∪ Set.range (py ∘ P))
  have hs : s.Finite := (Set.finite_range _ |>.union (Set.finite_range _)).insert _
  let : Finite s := hs
  let M := FiniteGaloisIntermediateField.adjoin K s
  have : NumberField M := NumberField.of_module_finite K M
  let φ : M →ₐ[ℚ] L := M.toIntermediateField.val.restrictScalars ℚ
  have hm (z : L) (hz : z ∈ s) : ∃ a, φ a=z :=
    ⟨⟨z,FiniteGaloisIntermediateField.subset_adjoin K s hz⟩,rfl⟩
  obtain ⟨u,hu⟩ := hm y (Set.mem_insert _ _)
  have he' : algebraMap K M x=u^2 := by
    apply φ.injective
    change ι x=φ (u^2)
    rw [map_pow,hu]
    exact he
  apply inertia_support v hv he'
  intro w σ hw hi
  let g := (σ.liftNormal L).restrictScalars ℚ
  have hg (z : M) : g (φ z)=φ (σ z) := σ.liftNormal_commutes L z
  apply φ.injective
  change φ (σ u)=φ u
  rw [← hg,hu]
  apply hfix g (fun k => (σ.liftNormal L).commutes k)
  intro i
  apply inertial_point φ σ.toRingEquiv.toRingHom g hg w hw hi (P i)
  · exact hm _ (Set.mem_insert_of_mem _ (Or.inl ⟨i,rfl⟩))
  · exact hm _ (Set.mem_insert_of_mem _ (Or.inr ⟨i,rfl⟩))

end FctCubeSeven.C5.Formal

/-!
The two independent dyadic point tests in the labelling by the
eight rational embeddings. Restriction of the eight local embeddings
is bijective, and the common scalar ambiguity descends by the ratio
criterion. This does not require a choice of a local embedding of
an algebraic closure of the rationals.
-/
noncomputable section
namespace FctCubeSeven.C5.Octic
open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

def testValue {L : Type} [Field L] [CharZero L] [Algebra ℚ_[2] L]
    (θ : 𝓞 K) (hθ : Rel θ) (s : K →ₐ[ℚ] L) (a : L) (w : ℤ_[2]) : L :=
  cubic θ hθ (s.toRingHom.comp (algebraMap (𝓞 K) K)) a 1
    (3+16*algebraMap ℚ_[2] L (w:ℚ_[2]))

private theorem cubic_map {S L : Type} [CommRing S] [CommRing L]
    (θ : 𝓞 K) (hθ : Rel θ) (i : 𝓞 K →+* S) (φ : S →+* L) (a b c : S) :
    φ (cubic θ hθ i a b c)=cubic θ hθ (φ.comp i) (φ a) (φ b) (φ c) := by
  simp only [cubic,cubicValue,map_add,map_mul,map_pow,map_ofNat,RingHom.comp_apply]

private theorem test_map {S F L : Type} [CommRing S] [Algebra ℤ_[2] S]
    [Field F] [Algebra S F] [Algebra ℚ_[2] F] [Algebra ℤ_[2] F]
    [IsScalarTower ℤ_[2] S F] [IsScalarTower ℤ_[2] ℚ_[2] F]
    [Field L] [CharZero L] [Algebra ℚ_[2] L]
    (θ : 𝓞 K) (hθ : Rel θ) (i : 𝓞 K →+* S) (j : K →+* F)
    (hj : ∀ y : 𝓞 K, j (y:K)=algebraMap S F (i y))
    (σ : F →ₐ[ℚ_[2]] L) (x : S) (w : ℤ_[2]) :
    σ (algebraMap S F (cubic θ hθ i x 1 (3+16*algebraMap ℤ_[2] S w))) =
    testValue θ hθ (σ.toRingHom.comp j).toRatAlgHom (σ (algebraMap S F x)) w := by
  let φ := σ.toRingHom.comp (algebraMap S F)
  have he : φ.comp i =
      (σ.toRingHom.comp j).toRatAlgHom.toRingHom.comp (algebraMap (𝓞 K) K) := by
    ext y
    change σ (algebraMap S F (i y))=σ (j (y:K))
    rw [hj]
  have hw : φ (algebraMap ℤ_[2] S w)=algebraMap ℚ_[2] L (w:ℚ_[2]) := by
    change σ (algebraMap S F (algebraMap ℤ_[2] S w))=_
    rw [← IsScalarTower.algebraMap_apply ℤ_[2] S F,
      IsScalarTower.algebraMap_apply ℤ_[2] ℚ_[2] F,σ.commutes]
    rfl
  change φ (cubic θ hθ i x 1 (3+16*algebraMap ℤ_[2] S w))=_
  rw [cubic_map,he,map_one,map_add,map_mul,map_ofNat,map_ofNat,hw]
  rfl

private theorem scalar_zero (F : Type) [Field F] [Algebra ℚ_[2] F] :
    ScalarSquare (0:F) := ⟨1,one_ne_zero,by rw [zero_mul];exact IsSquare.zero⟩

set_option maxHeartbeats 1500000 in
theorem global_test (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K)
    (hp : P.gen=(θ:K)) (hd : P.dim=8)
    (L : Type) [Field L] [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosure ℚ_[2] L] :
    ∃ w z : ℤ_[2], Two.F 1 1 (3+16*w)=0 ∧ Two.F (-1) 1 (3+16*z)=0 ∧
      (∀ s : K →ₐ[ℚ] L, testValue θ hθ s 1 w≠0 ∧ testValue θ hθ s (-1) z≠0) ∧
      ∀ x : K, x≠0 → IsSquare (Algebra.norm ℚ x) →
        (∀ p : HeightOneSpectrum (𝓞 K), (42:𝓞 K) ∉ p.asIdeal →
          IsSquare (p.valuation K x)) →
      ∀ b c : Bool,
      let a := fun s : K →ₐ[ℚ] L =>
        s x*(if b then testValue θ hθ s 1 w else 1)*(if c then testValue θ hθ s (-1) z else 1)
      (∃ u : (K →ₐ[ℚ] L) → L, (∀ s t, a t/a s=(u t/u s)^2) ∧
        ∀ g : Gal(L/ℚ_[2]), ∀ s t : K →ₐ[ℚ] L,
          g (u t/u s)=u (g.toRingHom.comp t.toRingHom).toRatAlgHom/
            u (g.toRingHom.comp s.toRingHom).toRatAlgHom) →
      b=false ∧ c=false ∧ ∃ q : ℚ, q≠0 ∧ IsSquare (x*(q:K)) := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ_[2]
  apply with_dvr_field θ hθ P hp hd
  intro S F _ _ _ _ _ _ _ _ _ _ _ _ _ _ i f j B _ ht hπ _ hj hb he
  obtain ⟨w,z,hw,hz,hf⟩ := global_local θ hθ P hp hd i f j ht hπ hj
  let U := algebraMap S F (cubic θ hθ i 1 1 (3+16*algebraMap ℤ_[2] S w))
  let V := algebraMap S F (cubic θ hθ i (-1) 1 (3+16*algebraMap ℤ_[2] S z))
  let ρ := fun σ : F →ₐ[ℚ_[2]] L => (σ.toRingHom.comp j).toRatAlgHom
  have hU (σ : F →ₐ[ℚ_[2]] L) : σ U=testValue θ hθ (ρ σ) 1 w := by
    simpa only [map_one] using test_map θ hθ i j hj σ 1 w
  have hV (σ : F →ₐ[ℚ_[2]] L) : σ V=testValue θ hθ (ρ σ) (-1) z := by
    simpa only [map_neg,map_one] using test_map θ hθ i j hj σ (-1) z
  have h0 := hf 1 one_ne_zero (by rw [map_one];exact IsSquare.one)
    (fun p _ => by rw [map_one];exact IsSquare.one)
  have hnU : U≠0 := by
    intro hu
    have h1 : ScalarSquare (j 1*U*1) := by rw [hu,mul_zero,zero_mul];exact scalar_zero F
    exact (by decide : true≠false) (h0 true false h1).1
  have hnV : V≠0 := by
    intro hv
    have h1 : ScalarSquare (j 1*1*V) := by rw [hv,mul_zero];exact scalar_zero F
    exact (by decide : true≠false) (h0 false true h1).2.1
  refine ⟨w,z,hw,hz,?_,?_⟩
  · intro s
    obtain ⟨σ,rfl⟩ := (restrict_bijective (L:=L) θ P hp hd j B hb he).2 s
    exact ⟨(hU σ).symm.trans_ne ((map_ne_zero σ).mpr hnU),
      (hV σ).symm.trans_ne ((map_ne_zero σ).mpr hnV)⟩
  intro x hx hn hsup b c a hu
  obtain ⟨u,h1,h2⟩ := hu
  apply hf x hx hn hsup b c
  let d := j x*(if b then U else 1)*(if c then V else 1)
  have hdn : d≠0 := mul_ne_zero (mul_ne_zero ((map_ne_zero j).mpr hx)
    (by split <;> first | assumption | exact one_ne_zero)) (by split <;> first | assumption | exact one_ne_zero)
  have hdv (σ : F →ₐ[ℚ_[2]] L) : σ d=a (ρ σ) := by
    simp only [d,a,map_mul,apply_ite σ,map_one,hU,hV]
    rfl
  apply (base_ratio_descent ℚ_[2] L d hdn).mpr
  refine ⟨fun σ => u (ρ σ),?_,?_⟩
  · intro σ τ
    rw [hdv,hdv]
    exact h1 (ρ τ) (ρ σ)
  · intro g σ τ
    exact h2 g (ρ τ) (ρ σ)

end FctCubeSeven.C5.Octic
end
