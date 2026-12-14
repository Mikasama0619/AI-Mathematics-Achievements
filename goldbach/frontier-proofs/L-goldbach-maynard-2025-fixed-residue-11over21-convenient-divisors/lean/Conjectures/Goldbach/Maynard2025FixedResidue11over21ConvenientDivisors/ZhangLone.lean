import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ZhangGrid
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ZhangZero
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.InverseBump
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.LargeFactors

namespace MaynardReduction.FactorRow.SmallRow.Zhang
open Finset Real Filter
open scoped Classical
noncomputable section

namespace Single

def weight (M : ℝ) (d : ℤ) (e : ℕ) (γ : ℤ → ℂ) (p : Row) :=
  γ p.1.1 / ((d:ℂ)*(p.1.1:ℂ)) * packetHat ((p.2:ℝ)*M / ((e:ℝ)*d*p.1.1))

def wave (a d : ℤ) (e : ℕ) (p : Row) (n : ℤ) :=
  blade (a*p.2) e (d*p.1.1) n

def corr (a : ℤ) (N : ℝ) (e : ℕ) (d : ℤ) (p t : Row) :=
  ‖∑ n ∈ smoothBox N, (bump (n/N):ℂ)*(wave a d e p n*star (wave a d e t n))‖

theorem packed (M : ℝ) (a d : ℤ) (e : ℕ) (V K : Finset ℤ) (γ : ℤ → ℂ) (n : ℤ) :
    lone M a d e V K γ n =
      ∑ p ∈ pack V {1} K, weight M d e γ p * wave a d e p n := by
  rw [lone,pack,sum_product,sum_filter,sum_product]
  simp only [sum_singleton,isCoprime_one_right,ite_true]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro h _
  simp only [weight,wave,blade,mul_ite,mul_zero]

theorem coeff {d : ℤ} {D R M : ℝ} {V K : Finset ℤ} {γ : ℤ → ℂ}
    (hd : 0 < D) (hr : 0 < R) (hd' : D ≤ (d:ℝ))
    (hv : ∀ y ∈ V, central R y) (hγ : ∀ y ∈ V, ‖γ y‖ ≤ 1)
    (e : ℕ) (p : Row) (hp : p ∈ pack V {1} K) :
    ‖weight M d e γ p‖ ≤ 3/(D*R) := by
  have hy := (pack_mem hp).1
  have hy' := (hv _ hy).1
  rw [weight,norm_mul,norm_div,norm_mul,Complex.norm_intCast,Complex.norm_intCast,
    abs_of_pos (hd.trans_le hd'),abs_of_pos (hr.trans_le hy')]
  exact (mul_le_mul (div_le_div₀ zero_le_one (hγ _ hy) (by positivity)
    (mul_le_mul hd' hy' hr.le (hd.trans_le hd').le))
    (packetHat_norm _) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem mean_charge {M N D R : ℝ} {d : ℤ} {V K X : Finset ℤ} {γ : ℤ → ℂ}
    (hn : 0 < N) (hd : 0 < D) (hr : 0 < R) (hd' : D ≤ (d:ℝ))
    (hv : ∀ y ∈ V, central R y) (hX : ∀ n ∈ X, central N n)
    (hγ : ∀ y ∈ V, ‖γ y‖ ≤ 1) (a : ℤ) (e : ℕ) :
    ∑ n ∈ X, ‖lone M a d e V K γ n‖^2 ≤
      (3/(D*R))^2*∑ p ∈ pack V {1} K, ∑ t ∈ pack V {1} K, corr a N e d p t := by
  let F := fun n => lone M a d e V K γ n
  let w := fun n : ℤ => bump (n/N)
  have hx : X ⊆ smoothBox N := fun _ h => central_mem hn (hX _ h)
  apply le_trans (b := ∑ n ∈ smoothBox N, w n * ‖F n‖^2)
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg hx
      (fun n _ _ => mul_nonneg (bump_bounds _).1 (sq_nonneg _)))
    exact le_of_eq (sum_congr rfl fun n h => by rw [central_one hn (hX n h),one_mul])
  unfold F
  simp_rw [packed]
  exact gram _ _ w (wave a d e) (weight M d e γ) (coeff hd hr hd' hv hγ e)

theorem uniform {N : ℝ} (hn : 1 ≤ N) (a d : ℤ) (e : ℕ) (p t : Row) :
    corr a N e d p t ≤ 4*N := by
  unfold corr
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _n ∈ smoothBox N, (1:ℝ))
  · apply sum_le_sum
    intro n _
    rw [norm_mul,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (bump_bounds _).1]
    exact (mul_le_of_le_one_right (bump_bounds _).1
      ((mul_le_of_le_one_right (norm_nonneg _) (blade_norm _ _ _ _)).trans
        (blade_norm _ _ _ _))).trans (bump_bounds _).2
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact short_box_card hn (Subset.refl _)

theorem missing {e : ℕ} {m : ℤ} (he : ¬ IsCoprime (e:ℤ) m) (l n : ℤ) :
    blade l e m n = 0 := by
  unfold blade
  exact ite_eq_right (fun h => he h.of_mul_left_left)

def pitch (A T D R N : ℝ) (a : ℤ) :=
  A*T*(4*Real.sqrt D*R + 4*(a.natAbs:ℝ)*N/D)

theorem pitch_nonneg {A T D R N : ℝ} (ha : 0 ≤ A) (ht : 0 ≤ T)
    (hd : 0 ≤ D) (hr : 0 ≤ R) (hn : 0 ≤ N) (a : ℤ) :
    0 ≤ pitch A T D R N a := by unfold pitch; positivity

theorem inverse_charge {A T D R N U : ℝ} {a B d y z : ℤ}
    (hA : 0 < A) (hT : 0 < T)
    (hd : 0 < D) (hr : 0 < R) (hn : 0 < N) (hu : 1 ≤ U)
    (hm : D*R^2 ≤ ((d*y*z).natAbs:ℝ)) (hm' : ((d*y*z).natAbs:ℝ) ≤ 16*D*R^2)
    (hg : gg B (d*y*z) ≤ 4*(a.natAbs:ℝ)*R^2*U) :
    A*T*(Real.sqrt (d*y*z).natAbs+N*(B.natAbs.gcd (d*y*z).natAbs:ℝ)/(d*y*z).natAbs) ≤
      pitch A T D R N a * U := by
  have hu₀ := zero_le_one.trans hu
  have hs : Real.sqrt (d*y*z).natAbs ≤ 4*Real.sqrt D*R*U := by
    apply le_trans _ (le_mul_of_one_le_right (by positivity) hu)
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity),mul_pow,mul_pow,Real.sq_sqrt hd.le]
    exact hm'.trans_eq (by ring)
  have hc : N*(B.natAbs.gcd (d*y*z).natAbs:ℝ)/(d*y*z).natAbs ≤
      4*(a.natAbs:ℝ)*N/D*U := by
    apply (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hg hn.le) (by positivity) hm).trans
    exact le_of_eq (by field_simp)
  unfold pitch
  rw [mul_assoc (A*T),add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hs hc) (by positivity)

variable {D R N H T A M : ℝ} {J V K X : Finset ℤ} {a : ℤ}

theorem conductor {d y z : ℤ} (hd : 0 < D) (hr : 0 < R)
    (hd' : D ≤ (d:ℝ)) (hd'' : (d:ℝ) ≤ 4*D)
    (hy : central R y) (hz : central R z) :
    D*R^2 ≤ ((d*y*z).natAbs:ℝ) ∧ ((d*y*z).natAbs:ℝ) ≤ 16*D*R^2 := by
  have h₁ := hd.trans_le hd'
  have h₂ := hr.trans_le hy.1
  have h₃ := hr.trans_le hz.1
  rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_mul,Int.cast_mul,abs_of_pos (by positivity)]
  refine ⟨?_,?_⟩
  · rw [sq,← mul_assoc]
    exact mul_le_mul (mul_le_mul hd' hy.1 hr.le h₁.le) hz.1 hr.le (by positivity)
  exact (mul_le_mul (mul_le_mul hd'' hy.2 h₂.le (by positivity)) hz.2 h₃.le
    (by positivity)).trans_eq (by ring)

def Inverse (A T D R N : ℝ) :=
  ∀ m : ℕ, ∀ [NeZero m], (m:ℝ) ≤ 16*D*R^2 → ∀ l : ℤ,
      ‖∑ n ∈ smoothBox N, (bump (n/N):ℂ)*inverseWave l 1 (n:ZMod m)‖ ≤
        A*T*(Real.sqrt m+N*(l.natAbs.gcd m:ℝ)/m)

set_option maxHeartbeats 650000 in
theorem off (g : Grid D R 1 H T J V {1} K) (ha : a ≠ 0)
    (hn : 0 < N) (hA : 0 < A) (hiv : Inverse A T D R N)
    (e : ℕ) {d : ℤ} (h : d ∈ J)
    {p t : Row} (hp : p ∈ pack V {1} K) (ht : t ∈ pack V {1} K) :
    corr a N e d p t ≤ pitch A T D R N a * charge d p t := by
  have hd := (g.modulus d h).1
  have hy := (g.row hp).1
  have hz := (g.row ht).1
  have hT := lt_of_lt_of_le zero_lt_one g.ht
  have hD := lt_of_lt_of_le zero_lt_one g.hd
  have hR := lt_of_lt_of_le zero_lt_one g.hr
  have hy' := g.hy _ (pack_mem hp).1
  have hz' := g.hy _ (pack_mem ht).1
  have hpos := mul_nonneg (pitch_nonneg hA.le hT.le hD.le hR.le hn.le a)
    (charge_nonneg d p t)
  by_cases hu : IsCoprime (e:ℤ) (d*p.1.1)
  · by_cases hv : IsCoprime (e:ℤ) (d*t.1.1)
    · obtain ⟨B,hB,hg⟩ := single_blades hd hy hz hy'.2 hz'.2 ha hu hv p.2 t.2
      have hsolo {r : Row} (hr : r ∈ pack V {1} K) : solo r.1.1 r.2 = r := by
        exact Prod.ext (Prod.ext rfl (mem_singleton.mp (pack_mem hr).2.1).symm) rfl
      rw [hsolo hp,hsolo ht] at hg
      obtain ⟨hm,hm'⟩ := conductor hD hR (g.hlo _ h) (g.modulus d h).2 hy' hz'
      have hu' := (charge_one hd hy (g.row hp).2.1 hz (g.row ht).2.1).1
      let _ : NeZero (d*p.1.1*t.1.1).natAbs :=
        ⟨Int.natAbs_ne_zero.mpr (mul_pos (mul_pos hd hy) hz).ne'⟩
      unfold corr wave
      simp_rw [hB,blade_unit]
      exact (hiv _ hm' B).trans (inverse_charge hA hT hD hR hn hu' hm hm' hg)
    simp only [corr,wave,missing hv,star_zero,mul_zero,sum_const_zero,norm_zero]
    exact hpos
  simp only [corr,wave,missing hu,zero_mul,mul_zero,sum_const_zero,norm_zero]
  exact hpos

def budget (A T D R N H : ℝ) (a : ℤ) :=
  4*D*(2*N)*((3/(D*R))^2*
    (32*D*R*1*H*T^2*(4*N)+256*D*R^2*1^2*H^2*T^5*pitch A T D R N a))

set_option maxHeartbeats 700000 in
theorem energy (g : Grid D R 1 H T J V {1} K) (ha : a ≠ 0)
    (hn : 1 ≤ N) (hA : 0 < A) (hiv : Inverse A T D R N)
    (hX : ∀ n ∈ X, central N n) (M : ℝ) (e : ℕ) (γ : ℤ → ℤ → ℂ)
    (hγ : ∀ d ∈ J, ∀ y ∈ V, ‖γ d y‖ ≤ 1) :
    (∑ d ∈ J, ∑ n ∈ X, ‖lone M a d e V K (γ d) n‖)^2 ≤ budget A T D R N H a := by
  have hD := lt_of_lt_of_le zero_lt_one g.hd
  have hR := lt_of_lt_of_le zero_lt_one g.hr
  have hN := lt_of_lt_of_le zero_lt_one hn
  have hT := lt_of_lt_of_le zero_lt_one g.ht
  have hJ : (J.card:ℝ) ≤ 4*D := by
    apply (Nat.cast_le.mpr (card_le_card g.hj)).trans
    rw [pos_card]
    exact Nat.floor_le (by positivity)
  have hcount := g.count (F := corr a N e) (by positivity : 0 ≤ 4*N)
    (pitch_nonneg hA.le hT.le hD.le hR.le hN.le a)
    (fun d _ p _ t _ _ => uniform hn a d e p t)
    (fun _ hd _ hp _ ht _ => off g ha hN hA hiv e hd hp ht)
  let f := fun s : ℤ × ℤ => ‖lone M a s.1 e V K (γ s.1) s.2‖
  have hc := sq_sum_le_card_mul_sum_sq (s := J ×ˢ X) (f := f)
  rw [sum_product,card_product,Nat.cast_mul,sum_product] at hc
  apply hc.trans
  unfold budget
  apply mul_le_mul (mul_le_mul hJ (central_card hN hX) (by positivity) (by positivity)) _
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left hcount (sq_nonneg _))
  rw [mul_sum]
  exact sum_le_sum fun d h => mean_charge hN hD hR (g.hlo d h) g.hy hX (hγ d h) a e

structure Prices (D R M N T Y : ℝ) : Prop where
  hd : 1 ≤ D
  hr : 1 ≤ R
  hm : 1 ≤ M
  hn : 1 ≤ N
  ht : 1 ≤ T
  hy : 1 ≤ Y
  tiny : D*T^8*Y^2 ≤ M
  small : R^2 ≤ D
  slope : D*R^3*Real.sqrt D ≤ M*N

set_option maxHeartbeats 550000 in
theorem prices {x ε : ℝ} (hx : 1 ≤ x) (he : 0 < ε) (hmn : M*N = x)
    (hm : 1 ≤ M) (hn : 1 ≤ N) (hd : 1 ≤ D) (hr : 1 ≤ R)
    (hh : N*D ≤ x^(1-5*ε)) (hl : x^(1/2-3*ε/4) ≤ D*R)
    (hp : R^12*D^7 ≤ x^(4-18*ε)) :
    Prices D R M N (x^(ε/100)) (x^(ε/5)) := by
  have hx₀ := zero_lt_one.trans_le hx
  have hd₀ := zero_lt_one.trans_le hd
  have hr₀ := zero_lt_one.trans_le hr
  have hn₀ := zero_lt_one.trans_le hn
  refine ⟨hd,hr,hm,hn,Real.one_le_rpow hx (by positivity),Real.one_le_rpow hx (by positivity),
    ?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hn₀
    rw [hmn,show D*(x^(ε/100))^8*(x^(ε/5))^2*N = N*D*(x^(ε/100))^8*(x^(ε/5))^2 by ring]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh
      (by positivity : 0 ≤ (x^(ε/100))^8)) (by positivity : 0 ≤ (x^(ε/5))^2)).trans
    rw [← Real.rpow_mul_natCast hx₀.le,← Real.rpow_mul_natCast hx₀.le,
      ← Real.rpow_add hx₀,← Real.rpow_add hx₀]
    apply le_trans _ (Real.rpow_one x).le
    apply Real.rpow_le_rpow_of_exponent_le hx
    push_cast
    linarith
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < D^7*R^8)
    calc
      _ = R^10*D^7 := by ring
      _ ≤ R^12*D^7 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (by decide)) (by positivity)
      _ ≤ x^(4-18*ε) := hp
      _ ≤ (x^(1/2-3*ε/4))^8 := by
        rw [← Real.rpow_mul_natCast hx₀.le]
        apply Real.rpow_le_rpow_of_exponent_le hx
        push_cast
        linarith
      _ ≤ (D*R)^8 := pow_le_pow_left₀ (by positivity) hl _
      _ = _ := by ring
  rw [hmn]
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) hx₀.le
  calc
    _ = R^12*D^6 := by
      rw [mul_pow,mul_pow,show (Real.sqrt D)^4 = D^2 by
        rw [show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt hd₀.le]]
      ring
    _ ≤ R^12*D^7 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd (by decide)) (by positivity)
    _ ≤ x^(4-18*ε) := hp
    _ ≤ x^4 := by
      rw [← Real.rpow_natCast x 4]
      apply Real.rpow_le_rpow_of_exponent_le hx
      push_cast
      linarith

theorem frequencies {Y E : ℝ} (p : Prices D R M N T Y)
    (he : 1 ≤ E) (hH : H*M = 16*E*D*R*T) :
    H*T^2*Y^2 ≤ 16*E^2*R ∧
    H^2*T^6*Y^2*Real.sqrt D*R ≤ 256*E^2*N ∧
    H^2*T^6*Y^2 ≤ 256*E^2*D := by
  have hd := zero_lt_one.trans_le p.hd
  have hr := zero_lt_one.trans_le p.hr
  have hn := zero_lt_one.trans_le p.hn
  have ht := zero_lt_one.trans_le p.ht
  have he₀ := zero_lt_one.trans_le he
  have hm := zero_lt_one.trans_le p.hm
  have hdm : D ≤ M := by
    apply le_trans _ p.tiny
    exact (le_mul_of_one_le_right hd.le (one_le_pow₀ p.ht)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ p.hy))
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hm
    have hu : D*T^3*Y^2 ≤ M := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p.ht (by decide : 3 ≤ (8:ℕ))) hd.le)
      (sq_nonneg Y)).trans p.tiny
    calc
      _ = H*M*T^2*Y^2 := by ring
      _ = 16*R*(E*(D*T^3*Y^2)) := by rw [hH]; ring
      _ ≤ 16*R*(E^2*M) := mul_le_mul_of_nonneg_left
        (mul_le_mul (le_self_pow₀ he (by decide)) hu (by positivity) (by positivity)) (by positivity)
      _ = _ := by ring
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < M^2)
    calc
      _ = (H*M)^2*T^6*Y^2*Real.sqrt D*R := by ring
      _ = 256*E^2*((D*T^8*Y^2)*(D*R^3*Real.sqrt D)) := by rw [hH]; ring
      _ ≤ 256*E^2*(M*(M*N)) := mul_le_mul_of_nonneg_left
        (mul_le_mul p.tiny p.slope (by positivity) hm.le) (by positivity)
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ (by positivity : 0 < M^2)
  calc
    _ = (H*M)^2*T^6*Y^2 := by ring
    _ = 256*E^2*((D*T^8*Y^2)*(D*R^2)) := by rw [hH]; ring
    _ ≤ 256*E^2*(M*(D*M)) := mul_le_mul_of_nonneg_left (mul_le_mul p.tiny
      (mul_le_mul_of_nonneg_left (p.small.trans hdm) hd.le) (by positivity) hm.le) (by positivity)
    _ = _ := by ring

def mainCost (A : ℝ) (a : ℤ) := 147456 + 18874368*A*(1+(a.natAbs:ℝ))

theorem mainCost_pos (hA : 0 < A) (a : ℤ) : 0 < mainCost A a := by
  unfold mainCost
  positivity

set_option maxHeartbeats 900000 in
theorem budget_price {Y E : ℝ} (p : Prices D R M N T Y) (hA : 0 < A)
    (he : 1 ≤ E) (hH : H*M = 16*E*D*R*T) (a : ℤ) :
    budget A T D R N H a ≤ (Real.sqrt (mainCost A a)*E*N/Y)^2 := by
  obtain ⟨h₁,h₂,h₃⟩ := frequencies p he hH
  have hd := zero_lt_one.trans_le p.hd
  have hr := zero_lt_one.trans_le p.hr
  have hn := zero_lt_one.trans_le p.hn
  have hy := zero_lt_one.trans_le p.hy
  rw [div_pow,le_div_iff₀ (by positivity),mul_pow,mul_pow,Real.sq_sqrt (mainCost_pos hA a).le]
  calc
    _ = 9216*N^2/R*(H*T^2*Y^2) +
        73728*A*N*(H^2*T^6*Y^2*Real.sqrt D*R) +
        73728*A*a.natAbs*N^2/D*(H^2*T^6*Y^2) := by
      unfold budget pitch
      field_simp
      ring
    _ ≤ 9216*N^2/R*(16*E^2*R) +
        73728*A*N*(256*E^2*N) +
        73728*A*a.natAbs*N^2/D*(256*E^2*D) := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
        (mul_le_mul_of_nonneg_left h₂ (by positivity))) (mul_le_mul_of_nonneg_left h₃ (by positivity))
    _ = _ := by unfold mainCost; field_simp; ring

theorem cutoffs {x ε : ℝ} (hx : 64 ≤ x) (he' : ε ≤ 1/1000) (hm : 1 ≤ M)
    (hd : 1 ≤ D) (hr : 1 ≤ R) (hdr : D*R ≤ x^(11/21+ε/10))
    {e : ℕ} (he : (e:ℝ) ≤ 2*R) :
    let F := 16*(e:ℝ)*D*R*x^(ε/100)/M
    16*D*R^2 ≤ x^8 ∧ 8*(F+1)*R*1 ≤ x^8 := by
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hd₀ := zero_lt_one.trans_le hd
  have hr₀ := zero_lt_one.trans_le hr
  have hm₀ := zero_lt_one.trans_le hm
  have hdr' := hdr.trans ((Real.rpow_le_rpow_of_exponent_le hx₁
    (by linarith : 11/21+ε/10 ≤ 1)).trans (Real.rpow_one x).le)
  have hd' := (le_mul_of_one_le_right hd₀.le hr).trans hdr'
  have hr' := (le_mul_of_one_le_left hr₀.le hd).trans hdr'
  have ht' : x^(ε/100) ≤ x := (Real.rpow_le_rpow_of_exponent_le hx₁
    (by linarith : ε/100 ≤ 1)).trans (Real.rpow_one x).le
  have hh : 16*(e:ℝ)*D*R*x^(ε/100)/M ≤ x^5 := by
    apply (div_le_self (by positivity) hm).trans
    apply le_trans (b := 16*(2*x)*x*x*x)
    · have he' := he.trans (show 2*R ≤ 2*x by gcongr)
      gcongr
    linarith only [mul_le_mul_of_nonneg_right (by linarith : 32 ≤ x) (by positivity : 0 ≤ x^4)]
  constructor
  · apply le_trans (b := x*x*x^2)
    · have := show 16 ≤ x by linarith
      gcongr
    exact le_trans (le_of_eq (show x*x*x^2 = x^4 by ring)) (pow_le_pow_right₀ hx₁ (by decide))
  apply le_trans (b := 8*(2*x^5)*x*1)
  · have hh' : 16*(e:ℝ)*D*R*x^(ε/100)/M+1 ≤ 2*x^5 := by linarith [one_le_pow₀ hx₁ (n := 5)]
    gcongr
  have h₂ : 16 ≤ x^2 := (show 16 ≤ x by linarith).trans (le_self_pow₀ hx₁ (by decide))
  linarith only [mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ x^6)]

theorem solo_grid {x ε : ℝ} {e : ℕ} (hx : 64 ≤ x)
    (he : 0 < ε) (he' : ε ≤ 1/1000) (hm : 1 ≤ M)
    (hd : 1 ≤ D) (hr : 1 ≤ R) (hdr : D*R ≤ x^(11/21+ε/10)) (he₁ : (e:ℝ) ≤ 2*R)
    (hj : J ⊆ positives (4*D)) (hj' : ∀ d ∈ J, D ≤ (d:ℝ)) (hv : ∀ y ∈ V, central R y)
    (ht : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ x^8 → (n.divisors.card:ℝ) ≤ x^(ε/100)) :
    Grid D R 1 (16*(e:ℝ)*D*R*x^(ε/100)/M) (x^(ε/100)) J V {1} (band x ε M D R e) := by
  have h := (cutoffs hx he' hm hd hr hdr he₁).2
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hm₀ : 0 < M := by linarith
  have hd₀ : 0 < D := by linarith
  have hr₀ : 0 < R := by linarith
  refine ⟨hd,hr,le_rfl,by positivity,Real.one_le_rpow hx₁ (by positivity),
    hj,hj',hv,?_,?_,?_⟩
  · intro b hb
    rw [mem_singleton.mp hb]
    norm_num [central]
  · intro k hk
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hk
    have hu : |k| ≤ (depth x ε M D R e:ℤ) := abs_le.mpr (mem_Icc.mp h₂)
    refine ⟨h₁,?_⟩
    apply le_trans _ (Nat.floor_le (by positivity : 0 ≤ 16*(e:ℝ)*D*R*x^(ε/100)/M))
    rw [Nat.cast_natAbs]
    exact (show ((|k|:ℤ):ℝ) ≤ (depth x ε M D R e:ℝ) by exact_mod_cast hu)
  intro n hn
  rcases n.eq_zero_or_pos with hn'|hn'
  · subst n
    rw [Nat.divisors_zero,card_empty,Nat.cast_zero]
    positivity
  exact ht n hn' (hn.trans h)

theorem solo_inverse {x ε : ℝ} (hx : 64 ≤ x)
    (hn : 1 ≤ N) (hA : 0 < A) (hm : 16*D*R^2 ≤ x^8)
    (h : ∀ {m : ℕ} [NeZero m] {R : ℝ}, 0 < R → ∀ l s : ℤ, IsUnit (s:ZMod m) →
      ‖∑ d ∈ smoothBox R, (bump (d/R):ℂ)*inverseWave l s (d:ZMod m)‖ ≤
        A*(m:ℝ)^(ε/800)*(Real.sqrt m+R*(l.natAbs.gcd m:ℝ)/m))
    (he : 0 < ε) : Inverse A (x^(ε/100)) D R N := by
  intro m inst h₁ l
  have hx₀ : 0 < x := by linarith
  have hn₀ : 0 < N := by linarith
  have h₂ : (m:ℝ)^(ε/800) ≤ x^(ε/100) := by
    apply (Real.rpow_le_rpow (Nat.cast_nonneg m) (h₁.trans hm) (by positivity : 0 ≤ ε/800)).trans
    rw [← Real.rpow_natCast_mul hx₀.le]
    push_cast
    exact le_of_eq (by ring_nf)
  apply (h (m := m) hn₀ l 1 (by simp)).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hA.le) (by positivity)

end Single

set_option maxHeartbeats 1100000 in
theorem lone_saving {a : ℤ} (ha : a ≠ 0) {ε : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1/1000) : LoneSaving a ε := by
  obtain ⟨A,hA,h⟩ := inverse_bump (by positivity : 0 < ε/800)
  refine ⟨Real.sqrt (Single.mainCost A a),Real.sqrt_pos.2 (Single.mainCost_pos hA a),?_⟩
  filter_upwards [eventually_ge_atTop (64:ℝ),
    mixed_divisors (by positivity : 0 < 32*(ε/100))] with x hx ht
  rw [show 32*(ε/100)/32 = ε/100 by ring] at ht
  intro M N R D J V X hmn hm hn hd hr _ hhi hlo huw hp hj hj' hv hX γ hγ e he₀ he₁
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hm₀ : 0 < M := by linarith
  have hn₀ : 0 < N := by linarith
  have hi := Single.solo_inverse hx hn hA (Single.cutoffs hx he' hm hd hr huw he₁).1 h he
  have hg := Single.solo_grid hx he he' hm hd hr huw he₁ hj hj' hv ht
  have hc := Single.energy hg ha hn hA hi hX M e γ hγ
  have hprice := Single.prices hx₁ he hmn hm hn hd hr hhi hlo hp
  have he₂ : 1 ≤ (e:ℝ) := by exact_mod_cast (show 1 ≤ e from he₀)
  have h₃ : 0 < Real.sqrt (Single.mainCost A a) := Real.sqrt_pos.2 (Single.mainCost_pos hA a)
  apply le_of_sq_le_sq _ (by positivity)
  exact hc.trans (Single.budget_price hprice hA he₂ (div_mul_cancel₀ _ hm₀.ne') a)

theorem zhang_mixed_centered {a : ℤ} (ha : a ≠ 0) {ε : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1/1000) : Kernel a ε := by
  obtain ⟨C,hC,h⟩ := centered_saving ha he he'
  obtain ⟨B,hB,hb⟩ := mixed_of_lone he (by linarith) (lone_saving ha he he')
  refine ⟨C+B,by positivity,?_⟩
  filter_upwards [h,hb,eventually_gt_atTop (0:ℝ)] with x h hb hx
  intro M N R D J V X c α hmn hm hn hd hr h₁ h₂ h₃ h₄ h₅ hj hj' hv hX hc hα
  have hm₀ : 0 < M := by linarith
  constructor
  · apply (h hmn hm hn hd hr h₁ h₂ h₃ h₄ h₅ hj hj' hv hX hc hα).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hB.le) (by positivity)) (by positivity)
  intro i
  apply (hb hmn hm hn hd hr h₁ h₂ h₃ h₄ h₅ hj hj' hv hX hc hα i).trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left hC.le) (by positivity)) (by positivity)

end
end MaynardReduction.FactorRow.SmallRow.Zhang

namespace MaynardReduction.TripleDispersion

theorem propZhang : PropZhangHyp := by
  apply propZhang_of_kernel
  intro a ha ε he he'
  exact FactorRow.SmallRow.Zhang.zhang_mixed_centered ha he he'

end MaynardReduction.TripleDispersion
