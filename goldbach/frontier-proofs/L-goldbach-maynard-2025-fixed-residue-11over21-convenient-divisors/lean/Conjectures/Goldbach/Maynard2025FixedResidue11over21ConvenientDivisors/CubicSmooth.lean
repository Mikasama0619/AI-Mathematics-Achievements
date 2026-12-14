import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.CubicMixed

/- Section 20. The common factor only needs to be squarefree.
At a prime with nonzero frequency the input is the Birch estimate.
Keep the exact cubic determinant at every zero-frequency prime. -/
namespace MaynardReduction.FactorRow
open Finset Real Dwork.Tau Dwork.Tau.CRT
open scoped ComplexConjugate
noncomputable section

variable {m u v : ℕ} [NeZero m] [NeZero u] [NeZero v]

def cubicPrimeTwist : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∀ k x y : (ZMod p)ˣ,
    ‖S k.val x.val y.val‖ ≤ (10:ℝ)^8 * (p:ℝ)^(5/2:ℝ)

theorem cubic_zero_sqrt (x y : ZMod m) (hx : IsUnit x) (hy : IsUnit y) :
    ‖S 0 x y‖ ≤ (m.divisors.card:ℝ)^27*(m:ℝ)^2*√((m:ℝ)*((x-y).val.gcd m:ℝ)) := by
  have hτ : (1:ℝ) ≤ m.divisors.card := by
    exact_mod_cast (card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,NeZero.ne m⟩⟩ :
      0 < m.divisors.card)
  have hg : ((x-y).val.gcd m:ℝ) ≤ √((m:ℝ)*((x-y).val.gcd m:ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (Nat.gcd_le_right _ (NeZero.pos m))) (Nat.cast_nonneg _)
  apply (cubic_common_zero m x y hx hy).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (le_self_pow₀ hτ (by decide : (27:ℕ) ≠ 0)) (sq_nonneg _)) hg
      (Nat.cast_nonneg _) (by positivity)

theorem cubic_prime_sqrt (hB : cubicPrimeTwist) {p : ℕ} [hp : Fact p.Prime]
    (k x y : ZMod p) (hx : IsUnit x) (hy : IsUnit y) :
    ‖S k x y‖ ≤ (p.divisors.card:ℝ)^27*(p:ℝ)^2*√((p:ℝ)*((x-y).val.gcd p:ℝ)) := by
  by_cases hk : k = 0
  · rw [hk]
    exact cubic_zero_sqrt x y hx hy
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  have ht : 2 ≤ p.divisors.card :=
    one_lt_card.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hp.out.ne_zero⟩,p,
      Nat.mem_divisors.mpr ⟨dvd_rfl,hp.out.ne_zero⟩,hp.out.one_lt.ne⟩
  have hτ : (10:ℝ)^8 ≤ (p.divisors.card:ℝ)^27 :=
    le_trans (by norm_num : (10:ℝ)^8 ≤ 2^27)
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast ht) _)
  have hpow : (p:ℝ)^(5/2:ℝ) = (p:ℝ)^2*√(p:ℝ) := by
    rw [show (5/2:ℝ) = 2 + 1/2 by norm_num,Real.rpow_add
      (Nat.cast_pos.mpr hp.out.pos : (0:ℝ) < p),Real.rpow_two,Real.sqrt_eq_rpow]
  apply (hB p (Units.mk0 k hk) a b).trans
  rw [hpow,← mul_assoc]
  have hg : (1:ℝ) ≤ (a.val-b.val).val.gcd p := by
    exact_mod_cast Nat.gcd_pos_of_pos_right (a.val-b.val).val hp.out.pos
  apply mul_le_mul (mul_le_mul_of_nonneg_right hτ (sq_nonneg _)) _
      (sqrt_nonneg _) (by positivity)
  exact sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) hg)

theorem cubic_common_sqrt (hB : cubicPrimeTwist) :
    ∀ (m : ℕ) [NeZero m], Squarefree m → ∀ k x y : ZMod m, IsUnit x → IsUnit y →
      ‖S k x y‖ ≤ (m.divisors.card:ℝ)^27*(m:ℝ)^2*√((m:ℝ)*((x-y).val.gcd m:ℝ)) := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero =>
    intro hn
    exact (hn.out rfl).elim
  | one =>
    intro _ _ k x y hx hy
    rw [Subsingleton.elim k 0]
    exact cubic_zero_sqrt x y hx hy
  | prime_pow p f hp hf =>
    intro _ hs k x y hx hy
    have : Fact (p^f).Prime :=
      ⟨Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs,
        (isPrimePow_nat_iff _).mpr ⟨p,f,hp,hf,rfl⟩⟩⟩
    exact cubic_prime_sqrt hB k x y hx hy
  | coprime m n hm hn h ih jh =>
    intro _ hs k x y hx hy
    have : NeZero m := ⟨by omega⟩
    have : NeZero n := ⟨by omega⟩
    obtain ⟨a,b,ha,hb,hr⟩ := rotation h
    rw [S_crt hr ha hb,norm_mul]
    have hleft := ih (hs.squarefree_of_dvd (dvd_mul_right m n)) (a*L h k)
      (a^3*L h x) (a^3*L h y) ((ha.pow 3).mul (hx.map _)) ((ha.pow 3).mul (hy.map _))
    have hright := jh (hs.squarefree_of_dvd (dvd_mul_left n m)) (b*R h k)
      (b^3*R h x) (b^3*R h y) ((hb.pow 3).mul (hx.map _)) ((hb.pow 3).mul (hy.map _))
    refine (mul_le_mul hleft hright (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [← mul_sub,← mul_sub,gcd_unit (ha.pow 3),gcd_unit (hb.pow 3),← map_sub,← map_sub,
      gcd_split h (x-y),h.card_divisors_mul]
    push_cast
    rw [mul_mul_mul_comm _ (√_) _ (√_),← sqrt_mul (by positivity)]
    congr 1
    · ring
    congr 1
    ring

theorem cubic_mixed_sqrt (hB : cubicPrimeTwist)
    (hu : m.Coprime u) (hv : m.Coprime v) (huv : u.Coprime v) (hs : Squarefree m)
    (k : ZMod (m*(u*v))) (z : ZMod (m*u)) (w : ZMod (m*v))
    (hz : IsUnit z) (hw : IsUnit w) :
    ‖cubicMixed k z w‖ ≤ ((m*(u*v)).divisors.card:ℝ)^27 *
      √((m*(u*v):ℕ):ℝ) * √((L hu z*(v:ZMod m)^3-L hv w*(u:ZMod m)^3).val.gcd m:ℝ) := by
  obtain ⟨t,x,y,hx,hy,hg,_,he⟩ := cubic_mixed_reduce hu hv huv k z w hz hw
  have hτ : (1:ℝ) ≤ (u*v).divisors.card := by
    exact_mod_cast (card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,NeZero.ne (u*v)⟩⟩ :
      0 < (u*v).divisors.card)
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  apply he.trans
  rw [norm_mul,norm_pow,norm_inv,Complex.norm_natCast,← hg]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (cubic_common_sqrt hB m hs t x y hx hy) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hτ (by decide : 2 ≤ (27:ℕ)))
      (sqrt_nonneg _)) (by positivity) (by positivity)).trans_eq ?_
  rw [(hu.mul_right hv).card_divisors_mul]
  push_cast
  rw [sqrt_mul hm.le,sqrt_mul hm.le,mul_pow]
  field_simp

def cubicSignal (z : ZMod (m*u)) (w : ZMod (m*v)) (r : ZMod (m*(u*v))) : ℂ := by
  classical
  exact if IsUnit r then ((m*u:ℕ):ℂ)⁻¹ * ((m*v:ℕ):ℂ)⁻¹ *
    K3 (z*(r.val:ZMod (m*u))) * conj (K3 (w*(r.val:ZMod (m*v)))) else 0

theorem cubic_signal_dft (z : ZMod (m*u)) (w : ZMod (m*v)) (k : ZMod (m*(u*v))) :
    ZMod.dft (cubicSignal z w) k = cubicMixed (-k) z w := by
  classical
  rw [ZMod.dft_apply,cubicMixed,mul_sum]
  simp only [cubicSignal,smul_eq_mul,mul_ite,mul_zero]
  rw [← sum_filter]
  symm
  apply sum_bij (fun j _ => j.val)
  · exact fun j _ => mem_filter.mpr ⟨mem_univ _,j.isUnit⟩
  · exact fun _ _ _ _ h => Units.ext h
  · intro j hj
    exact ⟨(mem_filter.mp hj).2.unit,mem_univ _,rfl⟩
  intro j _
  unfold Dwork.Tau.phase
  ring

theorem cubic_smoothing {e : ℝ} (he : 0 < e) :
    ∃ A : ℝ, 0 < A ∧ ∀ {M : ℕ} [NeZero M] {H B : ℝ}, 2 ≤ H →
      ∀ F : ZMod M → ℂ, (∀ k : ZMod M, ‖ZMod.dft F k‖ ≤ B) →
        ‖∑ j ∈ smoothBox H, zhangBump H j * F (j:ZMod M)‖ ≤
          A*(M:ℝ)^e*(H/M+1)*B := by
  obtain ⟨C,hC,ht⟩ := zhang_bump_tail he
  refine ⟨C+2,by positivity,?_⟩
  intro M _ H B hH F hF
  have hB : 0 ≤ B := (norm_nonneg _).trans (hF 0)
  have hm : (1:ℝ) ≤ M := by exact_mod_cast NeZero.pos M
  have hm' : (0:ℝ) < M := by linarith
  have hH' : 0 < H := by linarith
  have hi (j : ℤ) : F (j:ZMod M) =
      (M:ℂ)⁻¹*∑ k : ZMod M, ZMod.stdAddChar (k*(j:ZMod M))*ZMod.dft F k := by
    simpa only [LinearEquiv.symm_apply_apply,smul_eq_mul] using
      ZMod.invDFT_apply (ZMod.dft F) (j:ZMod M)
  have hf : (∑ j ∈ smoothBox H, zhangBump H j * F (j:ZMod M)) =
      (M:ℂ)⁻¹*∑ k : ZMod M, fourierWeight (smoothBox H) (zhangBump H) k * ZMod.dft F k := by
    simp_rw [hi]
    unfold fourierWeight
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [hf,norm_mul,norm_inv,Complex.norm_natCast]
  apply le_trans (b:=(M:ℝ)⁻¹*((‖fourierWeight (smoothBox H) (zhangBump H) (0:ZMod M)‖ +
      zhangTail M (smoothBox H) (zhangBump H))*B))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (norm_sum_le _ _).trans
    unfold zhangTail
    rw [add_sum_erase _ (fun k : ZMod M => ‖fourierWeight (smoothBox H) (zhangBump H) k‖)
      (mem_univ (0:ZMod M)),sum_mul]
    apply sum_le_sum
    intro k _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hF k) (norm_nonneg _)
  have ht' := ht hH (M:=M)
  have hz := zhang_bump_zero (m:=M) hH
  calc
    _ ≤ (M:ℝ)⁻¹*((2*H + C*(M:ℝ)^e*M)*B) := by gcongr
    _ = (2*(H/M) + C*(M:ℝ)^e)*B := by field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hB
      have h₁ := Real.one_le_rpow hm he.le
      nlinarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ H/M by positivity),
        show 0 ≤ C*(M:ℝ)^e*(H/M) by positivity,show 0 ≤ (M:ℝ)^e by positivity]

set_option maxHeartbeats 650000 in
theorem cubic_smooth_of_prime (hB : cubicPrimeTwist) {e : ℝ} (he : 0 < e) :
    ∃ A : ℝ, 0 < A ∧ ∀ {m u v : ℕ} [NeZero m] [NeZero u] [NeZero v],
      ∀ (hu : m.Coprime u) (hv : m.Coprime v), u.Coprime v → Squarefree m →
      ∀ (z : ZMod (m*u)) (w : ZMod (m*v)), IsUnit z → IsUnit w → ∀ {H : ℝ}, 2 ≤ H →
        ‖∑ j ∈ smoothBox H, zhangBump H j * cubicSignal z w (j:ZMod (m*(u*v)))‖ ≤
          A*((m*(u*v):ℕ):ℝ)^e*(H/((m*(u*v):ℕ):ℝ)+1) *
          √((m*(u*v):ℕ):ℝ) * √((L hu z*(v:ZMod m)^3-L hv w*(u:ZMod m)^3).val.gcd m:ℝ) := by
  obtain ⟨A,hA,hs⟩ := cubic_smoothing (by positivity : 0 < e/2)
  obtain ⟨C,hC,hd⟩ := divisor_bound (e/54) (by positivity)
  refine ⟨A*C^27,by positivity,?_⟩
  intro m u v _ _ _ hu hv huv hsq z w hz hw H hH
  let P := m*(u*v)
  let G := (L hu z*(v:ZMod m)^3-L hv w*(u:ZMod m)^3).val.gcd m
  have hp : (0:ℝ) < P := Nat.cast_pos.mpr (NeZero.pos _)
  have hτ : (P.divisors.card:ℝ)^27 ≤ C^27 * (P:ℝ)^(e/2) := by
    apply (pow_le_pow_left₀ (by positivity) (hd P (NeZero.pos P)) 27).trans_eq
    rw [mul_pow,← Real.rpow_mul_natCast hp.le]
    push_cast
    ring_nf
  have hb (k : ZMod P) : ‖ZMod.dft (cubicSignal z w) k‖ ≤
      C^27*(P:ℝ)^(e/2)*√(P:ℝ)*√(G:ℝ) := by
    rw [cubic_signal_dft]
    apply (cubic_mixed_sqrt hB hu hv huv hsq (-k) z w hz hw).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ
      (sqrt_nonneg _)) (sqrt_nonneg _)
  apply (hs hH (cubicSignal z w) hb).trans_eq
  have hpow : (P:ℝ)^(e/2) * (P:ℝ)^(e/2) = (P:ℝ)^e := by
    rw [← Real.rpow_add hp,add_halves]
  change _ = A*C^27*(P:ℝ)^e*(H/P+1)*√(P:ℝ)*√(G:ℝ)
  rw [← hpow]
  ring

end
end MaynardReduction.FactorRow
