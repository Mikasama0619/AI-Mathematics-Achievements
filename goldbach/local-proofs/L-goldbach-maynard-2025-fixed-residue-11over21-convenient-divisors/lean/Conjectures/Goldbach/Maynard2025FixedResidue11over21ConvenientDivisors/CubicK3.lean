import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.CubicSmooth
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PhaseDivisors

/- Section 20. Clear the two true rational coefficients at the whole
common conductor. The resulting integer is independent of q, including
at primes in the common divisor g of the two varying factors. -/
namespace MaynardReduction.FactorRow
open Finset Real Dwork.Tau.CRT
noncomputable section

variable {m u v : ℕ} [NeZero m]

def cubicArg (M : ℕ) (a : ℤ) (f b k : ℕ) : ZMod M :=
  (a:ZMod M)*(k:ZMod M)*((b:ZMod M)*(f:ZMod M))⁻¹

def cubicDet (u v b c k l : ℕ) : ℤ :=
  (k:ℤ)*c*(v:ℤ)^3-(l:ℤ)*b*(u:ℤ)^3

theorem cubic_arg_data {M : ℕ} {a : ℤ} {f b k : ℕ}
    (h : (a.natAbs*f*(b*k)).Coprime M) :
    IsUnit (cubicArg M a f b k) ∧ IsUnit (a:ZMod M) ∧
    IsUnit (b:ZMod M) ∧ IsUnit (f:ZMod M) ∧
    (b:ZMod M)*(f:ZMod M)*cubicArg M a f b k = (a:ZMod M)*(k:ZMod M) := by
  simp only [Nat.coprime_mul_iff_left] at h
  have ha : IsUnit (a:ZMod M) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime,isCoprime_comm,
      Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact h.1.1
  have hf := (ZMod.isUnit_iff_coprime f M).mpr h.1.2
  have hb := (ZMod.isUnit_iff_coprime b M).mpr h.2.1
  have hk := (ZMod.isUnit_iff_coprime k M).mpr h.2.2
  have hi := ZMod.mul_inv_of_unit _ (hb.mul hf)
  have hi' := IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans hi)
  refine ⟨(ha.mul hk).mul hi',ha,hb,hf,?_⟩
  rw [cubicArg,mul_left_comm,hi,mul_one]

theorem cubic_arg_det (hu : m.Coprime u) (hv : m.Coprime v)
    {a : ℤ} {f b c k l : ℕ}
    (h₁ : (a.natAbs*f*(b*k)).Coprime (m*u))
    (h₂ : (a.natAbs*f*(c*l)).Coprime (m*v)) :
    (L hu (cubicArg (m*u) a f b k)*(v:ZMod m)^3-
      L hv (cubicArg (m*v) a f c l)*(u:ZMod m)^3).val.gcd m =
      (cubicDet u v b c k l).natAbs.gcd m := by
  obtain ⟨_,ha,hb,hf,he⟩ := cubic_arg_data h₁
  obtain ⟨_,_,hc,_,he'⟩ := cubic_arg_data h₂
  have ha' : IsUnit (a:ZMod m) := by simpa only [map_intCast] using ha.map (L hu)
  have hb' : IsUnit (b:ZMod m) := by simpa only [map_natCast] using hb.map (L hu)
  have hc' : IsUnit (c:ZMod m) := by simpa only [map_natCast] using hc.map (L hv)
  have hf' : IsUnit (f:ZMod m) := by simpa only [map_natCast] using hf.map (L hu)
  have h₃ := congrArg (L hu) he
  have h₄ := congrArg (L hv) he'
  simp only [map_mul,map_natCast,map_intCast] at h₃ h₄
  let Δ := cubicDet u v b c k l
  have hdet : (b:ZMod m)*(c:ZMod m)*(f:ZMod m)*(L hu (cubicArg (m*u) a f b k)*(v:ZMod m)^3-
      L hv (cubicArg (m*v) a f c l)*(u:ZMod m)^3) = (a:ZMod m)*(Δ:ZMod m) := by
    dsimp only [Δ,cubicDet]
    push_cast
    linear_combination (c:ZMod m)*(v:ZMod m)^3*h₃ - (b:ZMod m)*(u:ZMod m)^3*h₄
  rw [← gcd_unit ((hb'.mul hc').mul hf'),hdet,gcd_unit ha',
    ← Int.gcd_natCast_natCast,ZMod.val_intCast,Int.gcd_emod]
  simp only [Int.gcd,Int.natAbs_natCast,Δ]

theorem cubic_qcharge {D : ℤ} (hD : D ≠ 0) {Q₀ Q : ℕ} (hQ : 0 < Q₀)
    {T : Finset ℕ} (hT : T ⊆ Icc Q₀ Q) :
    (∑ q ∈ T, (D.natAbs.gcd q:ℝ)) ≤ (D.natAbs.divisors.card:ℝ)*Q := by
  have hi : Function.Injective (fun q : ℕ => (q:ℤ)) := Int.ofNat_injective
  have hs : T.image (fun q : ℕ => (q:ℤ)) ⊆ positives (Q:ℝ) := by
    intro j hj
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    obtain ⟨hu,hv⟩ := mem_Icc.mp (hT hq)
    apply mem_Icc.mpr
    rw [Nat.floor_natCast]
    omega
  have hp : (0:ℤ) < D.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hD
  have h := (sum_le_sum_of_subset_of_nonneg (f:=fun j => (Int.gcd j (D.natAbs:ℤ):ℝ)) hs
    (fun _ _ _ => Nat.cast_nonneg _)).trans (positive_gcd_sum hp)
  rw [sum_image hi.injOn,Nat.floor_natCast,Int.natAbs_natCast] at h
  simpa only [Int.gcd,Int.natAbs_natCast,Nat.gcd_comm _ D.natAbs] using h

theorem cubic_loss_step {g w Q₀ Q q H d G : ℝ}
    (hg : 0 < g) (hw : 0 < w) (hQ : 0 < Q₀) (hq : Q₀ ≤ q) (hq' : q ≤ Q)
    (hH : 0 ≤ H) (hd : 1 ≤ d) (hG : G ≤ g*d) :
    (H/(q*g*w)+1)*√(q*g*w)*√G ≤ (H/√(Q₀*w)+g*√(Q*w))*d := by
  have hp : 0 < q := hQ.trans_le hq
  have hg' : √G ≤ √g*d := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hg.le]
    exact hG.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hd (by decide)) hg.le)
  have hroot : H/(q*w)*√(q*w) = H/√(q*w) := by
    rw [div_mul_eq_mul_div,div_eq_div_iff (by positivity) (by positivity),mul_assoc,
      ← sq,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (H/(q*g*w)+1)*√(q*g*w)*(√g*d) :=
      mul_le_mul_of_nonneg_left hg' (by positivity)
    _ = ((H/(g*(q*w))+1)*(√g)^2*√(q*w))*d := by
      rw [show q*g*w=g*(q*w) by ring,sqrt_mul hg.le]
      ring
    _ = (H/(q*w)*√(q*w) + g*√(q*w))*d := by
      rw [Real.sq_sqrt hg.le]
      field_simp
    _ ≤ _ := by
      rw [hroot]
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      exact add_le_add (div_le_div_of_nonneg_left hH (by positivity)
        (sqrt_le_sqrt (mul_le_mul_of_nonneg_right hq hw.le)))
        (mul_le_mul_of_nonneg_left (sqrt_le_sqrt
          (mul_le_mul_of_nonneg_right hq' hw.le)) hg.le)

theorem cubic_qmean {D : ℤ} (hD : D ≠ 0) {Q₀ Q g w : ℕ} (hQ : 0 < Q₀)
    (hg : 0 < g) (hw : 0 < w) {H : ℝ} (hH : 0 ≤ H)
    {T : Finset ℕ} (hT : T ⊆ Icc Q₀ Q) :
    (∑ q ∈ T, (H/((q*g*w:ℕ):ℝ)+1)*√((q*g*w:ℕ):ℝ)*√(D.natAbs.gcd (q*g):ℝ)) ≤
      (H/√((Q₀:ℝ)*w) + (g:ℝ)*√((Q:ℝ)*w))*((D.natAbs.divisors.card:ℝ)*Q) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (cubic_qcharge hD hQ hT) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hl,hu⟩ := mem_Icc.mp (hT hq)
  have hp := hQ.trans_le hl
  have hd : (1:ℝ) ≤ D.natAbs.gcd q := by exact_mod_cast Nat.gcd_pos_of_pos_right _ hp
  have he : (D.natAbs.gcd (q*g):ℝ) ≤ (g:ℝ)*D.natAbs.gcd q := by
    rw [Nat.mul_comm q g]
    exact_mod_cast gcd_scale D.natAbs g q hg (Int.natAbs_pos.mpr hD)
  rw [Nat.cast_mul,Nat.cast_mul]
  exact cubic_loss_step (Nat.cast_pos.mpr hg) (Nat.cast_pos.mpr hw) (Nat.cast_pos.mpr hQ)
    (Nat.cast_le.mpr hl) (Nat.cast_le.mpr hu) hH hd he

end
end MaynardReduction.FactorRow


/- Section 20. The actual completed coefficients are evaluated at
integer arguments with their unit masks. The two reciprocal arguments
are cleared before averaging the off-diagonal common conductor. Translating
by the integer part of H covers the entire initial interval without
splitting into dyadic intervals. -/
namespace MaynardReduction.FactorRow
open Finset Real Dwork.Tau
open scoped ComplexConjugate
noncomputable section

variable {m u v : ℕ} [NeZero m] [NeZero u] [NeZero v]

def cubicSample (z : ZMod m) (j : ℤ) : ℂ := by
  classical
  exact if IsUnit (j:ZMod m) then (m:ℂ)⁻¹ * K3 (z*(j:ZMod m)) else 0

theorem cubic_lift_cast {n : ℕ} (hd : n ∣ m) (j : ℤ) :
    (((j:ZMod m).val:ℕ):ZMod n) = (j:ZMod n) := by
  rw [← map_natCast (ZMod.castHom hd (ZMod n)),ZMod.natCast_zmod_val,map_intCast]

theorem cubic_signal_int (z : ZMod (m*u)) (w : ZMod (m*v)) (j : ℤ) :
    cubicSignal z w (j:ZMod (m*(u*v))) = cubicSample z j * conj (cubicSample w j) := by
  classical
  have hc : IsUnit (j:ZMod (m*(u*v))) ↔
      IsUnit (j:ZMod (m*u)) ∧ IsUnit (j:ZMod (m*v)) := by
    simp only [ZMod.isUnit_intCast_iff_isCoprime,Int.isCoprime_iff_nat_coprime,
      Int.natAbs_natCast,Nat.coprime_mul_iff_left]
    tauto
  have hu : m*u ∣ m*(u*v) := mul_dvd_mul_left _ (dvd_mul_right _ _)
  have hv : m*v ∣ m*(u*v) := mul_dvd_mul_left _ (dvd_mul_left _ _)
  unfold cubicSignal cubicSample
  simp only [hc,cubic_lift_cast hu,cubic_lift_cast hv]
  by_cases hj : IsUnit (j:ZMod (m*u))
  · by_cases hj' : IsUnit (j:ZMod (m*v))
    · simp only [hj,hj',and_self,ite_true,map_mul,map_inv₀,map_natCast]
      ring
    simp [hj']
  simp [hj]

theorem cubic_dft_shift (F : ZMod m → ℂ) (c k : ZMod m) :
    ‖ZMod.dft (fun r => F (r-c)) k‖ = ‖ZMod.dft F k‖ := by
  have he : ZMod.dft (fun r => F (r-c)) k =
      ZMod.stdAddChar (-(c*k)) * ZMod.dft F k := by
    rw [ZMod.dft_apply,ZMod.dft_apply,mul_sum]
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight c)]
    refine sum_congr rfl fun j _ => ?_
    simp only [Equiv.coe_addRight,add_sub_cancel_right,add_mul,neg_add_rev,
      AddChar.map_add_eq_mul,smul_eq_mul,mul_assoc]
  rw [he,norm_mul]
  simp [ZMod.stdAddChar_apply]

set_option maxHeartbeats 650000 in
theorem cubic_smooth_shift (hB : cubicPrimeTwist) {e : ℝ} (he : 0 < e) :
    ∃ A : ℝ, 0 < A ∧ ∀ {m u v : ℕ} [NeZero m] [NeZero u] [NeZero v],
      ∀ (hu : m.Coprime u) (hv : m.Coprime v), u.Coprime v → Squarefree m →
      ∀ (z : ZMod (m*u)) (w : ZMod (m*v)), IsUnit z → IsUnit w → ∀ {H : ℝ}, 2 ≤ H →
        ‖∑ j ∈ smoothBox H, zhangBump H j * cubicSignal z w ((j-⌊H⌋:ℤ):ZMod (m*(u*v)))‖ ≤
          A*((m*(u*v):ℕ):ℝ)^e*(H/((m*(u*v):ℕ):ℝ)+1) *
          √((m*(u*v):ℕ):ℝ) * √((Dwork.Tau.CRT.L hu z*(v:ZMod m)^3-Dwork.Tau.CRT.L hv w*(u:ZMod m)^3).val.gcd m:ℝ) := by
  obtain ⟨A,hA,hs⟩ := cubic_smoothing (by positivity : 0 < e/2)
  obtain ⟨C,hC,hd⟩ := divisor_bound (e/54) (by positivity)
  refine ⟨A*C^27,by positivity,?_⟩
  intro m u v _ _ _ hu hv huv hsq z w hz hw H hH
  let P := m*(u*v)
  let G := (Dwork.Tau.CRT.L hu z*(v:ZMod m)^3-Dwork.Tau.CRT.L hv w*(u:ZMod m)^3).val.gcd m
  have hp : (0:ℝ) < P := Nat.cast_pos.mpr (NeZero.pos _)
  have hτ : (P.divisors.card:ℝ)^27 ≤ C^27 * (P:ℝ)^(e/2) := by
    apply (pow_le_pow_left₀ (by positivity) (hd P (NeZero.pos P)) 27).trans_eq
    rw [mul_pow,← Real.rpow_mul_natCast hp.le]
    push_cast
    ring_nf
  let F : ZMod P → ℂ := fun r => cubicSignal z w (r-(⌊H⌋:ZMod P))
  have hb (k : ZMod P) : ‖ZMod.dft F k‖ ≤
      C^27*(P:ℝ)^(e/2)*√(P:ℝ)*√(G:ℝ) := by
    unfold F
    rw [cubic_dft_shift,cubic_signal_dft]
    apply (cubic_mixed_sqrt hB hu hv huv hsq (-k) z w hz hw).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ
      (sqrt_nonneg _)) (sqrt_nonneg _)
  simp only [Int.cast_sub]
  apply (hs hH F hb).trans_eq
  have hpow : (P:ℝ)^(e/2) * (P:ℝ)^(e/2) = (P:ℝ)^e := by
    rw [← Real.rpow_add hp,add_halves]
  change _ = A*C^27*(P:ℝ)^e*(H/P+1)*√(P:ℝ)*√(G:ℝ)
  rw [← hpow]
  ring

def cubicTerm (a : ℤ) (f q r b k : ℕ) (j : ℤ) : ℂ :=
  if hn : q*r ≠ 0 then
    let _ : NeZero (q*r) := ⟨hn⟩
    cubicSample (cubicArg (q*r) a f b k) j
  else 0

def cubicBlock (a : ℤ) (f q r s b c k l : ℕ) (H : ℝ) : ℂ :=
  ∑ j ∈ smoothBox H, zhangBump H j *
    (cubicTerm a f q r b k (j-⌊H⌋) * conj (cubicTerm a f q s c l (j-⌊H⌋)))

theorem cubic_term_eq {q r M : ℕ} [NeZero M] (h : q*r = M)
    (a : ℤ) (f b k : ℕ) (j : ℤ) :
    cubicTerm a f q r b k j = cubicSample (cubicArg M a f b k) j := by
  subst M
  rw [cubicTerm,dite_eq_left (NeZero.ne _)]

theorem cubic_block_signal {q g : ℕ} [NeZero q] [NeZero g]
    (a : ℤ) (f b c k l : ℕ) (H : ℝ) :
    cubicBlock a f q (g*u) (g*v) b c k l H =
      ∑ j ∈ smoothBox H, zhangBump H j *
        cubicSignal (cubicArg (q*g*u) a f b k) (cubicArg (q*g*v) a f c l)
          ((j-⌊H⌋:ℤ):ZMod (q*g*(u*v))) := by
  apply sum_congr rfl
  intro j _
  rw [cubic_signal_int,cubic_term_eq (Nat.mul_assoc q g u).symm,
    cubic_term_eq (Nat.mul_assoc q g v).symm]

set_option maxHeartbeats 700000 in
theorem cubic_qblock (hB : cubicPrimeTwist) {e : ℝ} (he : 0 < e) :
    ∃ A : ℝ, 0 < A ∧ ∀ {g u v : ℕ} [NeZero g] [NeZero u] [NeZero v], u.Coprime v →
      ∀ {a : ℤ} {f b c k l Q₀ Q : ℕ} {T : Finset ℕ} {H : ℝ}, 2 ≤ H →
        0 < Q₀ → T ⊆ Icc Q₀ Q → cubicDet u v b c k l ≠ 0 →
        (∀ q ∈ T, Squarefree (q*(g*u)) ∧ Squarefree (q*(g*v)) ∧
          (a.natAbs*f*(b*k)).Coprime (q*(g*u)) ∧
          (a.natAbs*f*(c*l)).Coprime (q*(g*v))) →
        (∑ q ∈ T, ‖cubicBlock a f q (g*u) (g*v) b c k l H‖) ≤
          A*((Q*g*(u*v):ℕ):ℝ)^e *
            ((H/√((Q₀:ℝ)*((u*v:ℕ):ℝ)) + (g:ℝ)*√((Q:ℝ)*((u*v:ℕ):ℝ))) *
              (((cubicDet u v b c k l).natAbs.divisors.card:ℝ)*Q)) := by
  obtain ⟨A,hA,hw⟩ := cubic_smooth_shift hB he
  refine ⟨A,hA,?_⟩
  intro g u v _ _ _ huv a f b c k l Q₀ Q T H hH hQ hT hD h
  have hs := cubic_qmean hD hQ (NeZero.pos g) (NeZero.pos (u*v))
    (by linarith : 0 ≤ H) hT
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp (hT hq)
  have : NeZero q := ⟨(hQ.trans_le hlo).ne'⟩
  obtain ⟨hu,hv,h₁,h₂⟩ := h q hq
  rw [← Nat.mul_assoc q g u] at hu h₁
  rw [← Nat.mul_assoc q g v] at hv h₂
  have hu' := Nat.coprime_of_squarefree_mul hu
  have hv' := Nat.coprime_of_squarefree_mul hv
  have hsq := hu.squarefree_of_dvd (dvd_mul_right _ _)
  have ht := hw hu' hv' huv hsq _ _ (cubic_arg_data h₁).1 (cubic_arg_data h₂).1 hH
  rw [cubic_arg_det hu' hv' h₁ h₂] at ht
  rw [cubic_block_signal]
  apply ht.trans
  have hH' : 0 ≤ H := by linarith
  have hp : q*g*(u*v) ≤ Q*g*(u*v) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hhi)
  have hpow := Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hp) he.le
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow hA.le) (by positivity))
  exact le_of_eq (by ring)

theorem cubic_det_zero {g u v r s : ℕ} (hg : 0 < g) (hr : g*u = r) (hs : g*v = s)
    (b c k l : ℕ) : cubicDet u v b c k l = 0 ↔ s^3*c*k = r^3*b*l := by
  subst r s
  rw [← Int.natCast_inj]
  have he : (((g*v)^3*c*k:ℕ):ℤ) - (((g*u)^3*b*l:ℕ):ℤ) =
      (g:ℤ)^3 * cubicDet u v b c k l := by
    unfold cubicDet
    push_cast
    ring
  constructor
  · intro h
    exact sub_eq_zero.mp (he.trans (by rw [h,mul_zero]))
  intro h
  exact (mul_eq_zero.mp (he.symm.trans (sub_eq_zero.mpr h))).resolve_left
    (pow_ne_zero 3 (by exact_mod_cast hg.ne' : (g:ℤ) ≠ 0))

set_option maxHeartbeats 700000 in
theorem cubic_offdiag (hB : cubicPrimeTwist) {e : ℝ} (he : 0 < e) :
    ∃ A : ℝ, 0 < A ∧ ∀ {r s : ℕ}, 0 < r → 0 < s →
      ∀ {a : ℤ} {f b c k l Q₀ Q : ℕ} {T : Finset ℕ} {H : ℝ}, 2 ≤ H →
        0 < Q₀ → T ⊆ Icc Q₀ Q → s^3*c*k ≠ r^3*b*l →
        (∀ q ∈ T, Squarefree (q*r) ∧ Squarefree (q*s) ∧
          (a.natAbs*f*(b*k)).Coprime (q*r) ∧
          (a.natAbs*f*(c*l)).Coprime (q*s)) →
        let g := r.gcd s
        let D := cubicDet (r/g) (s/g) b c k l
        (∑ q ∈ T, ‖cubicBlock a f q r s b c k l H‖) ≤
          A*((Q*r*s:ℕ):ℝ)^e *
            ((H*g/√((Q₀*r*s:ℕ):ℝ) + √((Q*r*s:ℕ):ℝ)) *
              ((D.natAbs.divisors.card:ℝ)*Q)) := by
  obtain ⟨A,hA,hw⟩ := cubic_qblock hB he
  refine ⟨A,hA,?_⟩
  intro r s hr hs a f b c k l Q₀ Q T H hH hQ hT hD h g D
  let u := r/g
  let v := s/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left s hr
  have hu : g*u = r := Nat.mul_div_cancel' (Nat.gcd_dvd_left r s)
  have hv : g*v = s := Nat.mul_div_cancel' (Nat.gcd_dvd_right r s)
  have : NeZero g := ⟨hg.ne'⟩
  have : NeZero u := ⟨right_ne_zero_of_mul (hu.trans_ne hr.ne')⟩
  have : NeZero v := ⟨right_ne_zero_of_mul (hv.trans_ne hs.ne')⟩
  have huv : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  have hne : cubicDet u v b c k l ≠ 0 := mt (cubic_det_zero hg hu hv b c k l).mp hD
  have ha := hw (g:=g) (a:=a) (f:=f) huv hH hQ hT hne (by rw [hu,hv]; exact h)
  rw [hu,hv] at ha
  have hvol (X : ℕ) : X*r*s = g^2*(X*(u*v)) := by rw [← hu,← hv]; ring
  have hroot (X : ℕ) :
      √((X*r*s:ℕ):ℝ) = (g:ℝ)*√((X:ℝ)*((u*v:ℕ):ℝ)) := by
    rw [hvol,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul X,
      sqrt_mul (sq_nonneg _),sqrt_sq (Nat.cast_nonneg _)]
  have hub : Q*g*(u*v) ≤ Q*r*s := by
    rw [hvol]
    calc
      _ = g*(Q*(u*v)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
  have hc : 0 < (g:ℝ) := Nat.cast_pos.mpr hg
  have hH' : 0 ≤ H := by linarith
  apply ha.trans
  rw [hroot,hroot,mul_comm H,mul_div_mul_left _ _ hc.ne']
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) (Nat.cast_le.mpr hub) he.le) hA.le) (by positivity)

def cubicHeight (x : ℕ × ℕ × ℕ) := x.1^3*x.2.1*x.2.2

theorem cubic_height_count (X : Finset (ℕ × ℕ × ℕ)) {V : ℕ} (hV : 0 < V) :
    (X.filter (fun x => cubicHeight x = V)).card ≤ V.divisors.card^2 := by
  rw [sq,← card_product]
  apply card_le_card_of_injOn (fun x => (x.1,x.2.1))
  · intro x hx
    have he := (mem_filter.mp hx).2
    apply mem_product.mpr
    rw [← he]
    have hn := he.trans_ne hV.ne'
    exact ⟨Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_pow_self _ (by decide : (3:ℕ) ≠ 0)) _) _,hn⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) _,hn⟩⟩
  · rintro ⟨r,b,k⟩ ha ⟨s,c,l⟩ hb he
    obtain ⟨rfl,rfl⟩ : r = s ∧ b = c := Prod.mk.inj he
    have hk : r^3*b*k = V := (mem_filter.mp ha).2
    have hl : r^3*b*l = V := (mem_filter.mp hb).2
    have hp : 0 < r^3*b := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hk.trans_ne hV.ne'))
    rw [Nat.eq_of_mul_eq_mul_left hp (hk.trans hl.symm)]

theorem cubic_collision_charge {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Finset (ℕ × ℕ × ℕ)} {Z : ℕ},
      (∀ x ∈ X, 0 < cubicHeight x ∧ cubicHeight x ≤ Z) →
        (∑ x ∈ X, ((X.filter (fun y => cubicHeight y = cubicHeight x)).card:ℝ)) ≤
          C*(Z:ℝ)^e*X.card := by
  obtain ⟨C,hC,hd⟩ := divisor_bound (e/2) (by positivity)
  refine ⟨C^2,by positivity,?_⟩
  intro X Z hX
  rw [mul_comm _ (X.card:ℝ),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨hp,hl⟩ := hX x hx
  apply (Nat.cast_le.mpr (cubic_height_count X hp)).trans
  rw [Nat.cast_pow]
  apply (pow_le_pow_left₀ (by positivity) (hd _ hp) 2).trans
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  push_cast
  rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow
    (by positivity) (Nat.cast_le.mpr hl) he.le) (sq_nonneg _)

end
end MaynardReduction.FactorRow


/- Section 20. Pass from the smooth second moment over q and h to
the exact mixed trace correlations. In the diagonal count exchange
the two third frequencies before grouping the equal heights. -/
namespace MaynardReduction.FactorRow
open Finset Real Dwork.Tau
open scoped ComplexConjugate Classical
noncomputable section

abbrev CubicIndex := ℕ × ℕ × ℕ

def cubicEnergy (a : ℤ) (f : ℕ) (H : ℝ) (A : Finset ℕ) (X : Finset CubicIndex)
    (W : ℕ → CubicIndex → ℂ) : ℝ :=
  ∑ q ∈ A, ∑ j ∈ smoothBox H, bump (j/H) *
    ‖∑ x ∈ X, W q x * cubicTerm a f q x.1 x.2.1 x.2.2 (j-⌊H⌋)‖^2

def cubicActive (A : Finset ℕ) (W : ℕ → CubicIndex → ℂ)
    (p : CubicIndex × CubicIndex) : Finset ℕ :=
  A.filter fun q => W q p.1 ≠ 0 ∧ W q p.2 ≠ 0

def cubicPairCost (a : ℤ) (f : ℕ) (H : ℝ) (A : Finset ℕ) (W : ℕ → CubicIndex → ℂ)
    (p : CubicIndex × CubicIndex) : ℝ :=
  ∑ q ∈ cubicActive A W p,
    ‖cubicBlock a f q p.1.1 p.2.1 p.1.2.1 p.2.2.1 p.1.2.2 p.2.2.2 H‖

theorem cubic_energy_eq (a : ℤ) (f : ℕ) (H : ℝ) (A : Finset ℕ)
    (X : Finset CubicIndex) (W : ℕ → CubicIndex → ℂ) :
    (cubicEnergy a f H A X W:ℂ) = ∑ p ∈ X ×ˢ X, ∑ q ∈ A,
      W q p.1 * conj (W q p.2) *
        cubicBlock a f q p.1.1 p.2.1 p.1.2.1 p.2.2.1 p.1.2.2 p.2.2.2 H := by
  unfold cubicEnergy
  rw [Complex.ofReal_sum,sum_comm (s:=X ×ˢ X)]
  refine sum_congr rfl fun q _ => ?_
  rw [Complex.ofReal_sum]
  unfold cubicBlock
  simp only [mul_sum]
  rw [sum_comm (s:=X ×ˢ X)]
  refine sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_mul,Complex.ofReal_pow,← Complex.mul_conj',map_sum,sum_mul_sum,sum_product]
  simp only [mul_sum,map_mul,zhangBump]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

theorem cubic_energy_le (a : ℤ) (f : ℕ) (H : ℝ) (A : Finset ℕ)
    (X : Finset CubicIndex) (W : ℕ → CubicIndex → ℂ)
    (hW : ∀ q ∈ A, ∀ x ∈ X, ‖W q x‖ ≤ 1) :
    cubicEnergy a f H A X W ≤ ∑ p ∈ X ×ˢ X, cubicPairCost a f H A W p := by
  have hl (t : ℝ) : t ≤ ‖(t:ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact le_abs_self _
  apply (hl _).trans
  rw [cubic_energy_eq]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun p hp => ?_
  apply (norm_sum_le _ _).trans
  rw [cubicPairCost,cubicActive,sum_filter]
  refine sum_le_sum fun q hq => ?_
  by_cases hx : W q p.1 = 0
  · simp [hx]
  by_cases hy : W q p.2 = 0
  · simp [hy]
  rw [ite_eq_left ⟨hx,hy⟩,norm_mul,norm_mul,Complex.norm_conj]
  obtain ⟨hi,hj⟩ := mem_product.mp hp
  exact mul_le_of_le_one_left (norm_nonneg _)
    (by simpa only [one_mul] using
      mul_le_mul (hW q hq p.1 hi) (hW q hq p.2 hj) (norm_nonneg _) zero_le_one)

def cubicFlip (p : CubicIndex × CubicIndex) : CubicIndex × CubicIndex :=
  ((p.1.1,p.1.2.1,p.2.2.2),(p.2.1,p.2.2.1,p.1.2.2))

def cubicDiag (p : CubicIndex × CubicIndex) : ℝ :=
  if cubicHeight (cubicFlip p).2 = cubicHeight (cubicFlip p).1 then 1 else 0

theorem cubic_diag_count (I B K : Finset ℕ) :
    let X := I ×ˢ (B ×ˢ K)
    (∑ p ∈ X ×ˢ X, cubicDiag p) =
      ∑ x ∈ X, ((X.filter (fun y => cubicHeight y = cubicHeight x)).card:ℝ) := by
  intro X
  have hf : ∀ p ∈ X ×ˢ X, cubicFlip p ∈ X ×ˢ X := by
    intro p hp
    simp only [X,mem_product,cubicFlip] at *
    tauto
  have hi (p : CubicIndex × CubicIndex) : cubicFlip (cubicFlip p) = p := rfl
  apply Eq.trans (b:=∑ p ∈ X ×ˢ X,
    if cubicHeight p.2 = cubicHeight p.1 then (1:ℝ) else 0)
  · refine sum_bij (fun p _ => cubicFlip p) hf ?_ ?_ (fun _ _ => rfl)
    · exact fun p _ q _ h => (hi p).symm.trans ((congrArg cubicFlip h).trans (hi q))
    exact fun p hp => ⟨cubicFlip p,hf p hp,hi p⟩
  rw [sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem cubic_gcd_volume {I : Finset ℕ} {R : ℕ} (hI : I ⊆ Icc 1 R)
    (B K : Finset ℕ) {T : ℝ}
    (hT : ∀ r ∈ I, (r.divisors.card:ℝ) ≤ T) :
    let X := I ×ˢ (B ×ˢ K)
    (∑ p ∈ X ×ˢ X, (p.1.1.gcd p.2.1:ℝ)) ≤
      (X.card:ℝ)*((B ×ˢ K).card:ℝ)*(T*R) := by
  intro X
  rw [sum_product,mul_assoc,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx => ?_
  have hx' := (mem_product.mp hx).1
  have hr := (mem_Icc.mp (hI hx')).1
  have hh := cubic_qcharge (D:=(x.1:ℤ)) (by exact_mod_cast Nat.ne_of_gt hr) (by decide) hI
  rw [Int.natAbs_natCast] at hh
  unfold X
  rw [sum_product]
  simp only [sum_const,nsmul_eq_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_right (hT x.1 hx') (Nat.cast_nonneg _))) (Nat.cast_nonneg _)

def cubicPrimePoint : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∀ z : ZMod p, IsUnit z → ‖K3 z‖ ≤ 3*(p:ℝ)

theorem cubic_point_sqfree (hp : cubicPrimePoint) :
    ∀ (m : ℕ) [NeZero m], Squarefree m → ∀ z : ZMod m, IsUnit z →
      ‖K3 z‖ ≤ (m.divisors.card:ℝ)^2*m := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero =>
    intro hn
    exact (hn.out rfl).elim
  | one =>
    intro _ _ z _
    have hs (t : ZMod 1) : Dwork.Tau.phase t = 1 :=
      (congrArg Dwork.Tau.phase (Subsingleton.elim t 0)).trans Dwork.Tau.phase_zero
    simp [K3,K,hs]
  | prime_pow p f ht hf =>
    intro _ hs z hz
    have : Fact (p^f).Prime :=
      ⟨Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs,
        (isPrimePow_nat_iff _).mpr ⟨p,f,ht,hf,rfl⟩⟩⟩
    have hpf : 1 < p^f := one_lt_pow₀ ht.one_lt hf.ne'
    have htwo : 2 ≤ (p^f).divisors.card :=
      one_lt_card.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩,p^f,
        Nat.mem_divisors.mpr ⟨dvd_rfl,by omega⟩,hpf.ne⟩
    apply (hp _ z hz).trans
    exact mul_le_mul_of_nonneg_right ((by norm_num : (3:ℝ) ≤ 2^2).trans
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast htwo) 2)) (by positivity)
  | coprime m n hm hn h ih jh =>
    intro _ hs z hz
    have : NeZero m := ⟨by omega⟩
    have : NeZero n := ⟨by omega⟩
    obtain ⟨a,b,ha,hb,hr⟩ := CRT.rotation h
    rw [CRT.K3_crt hr ha hb,norm_mul]
    have hl := ih (hs.squarefree_of_dvd (dvd_mul_right m n)) _
      ((ha.pow 3).mul (hz.map (CRT.L h)))
    have hu := jh (hs.squarefree_of_dvd (dvd_mul_left n m)) _
      ((hb.pow 3).mul (hz.map (CRT.R h)))
    apply (mul_le_mul hl hu (norm_nonneg _) (by positivity)).trans_eq
    rw [h.card_divisors_mul,Nat.cast_mul,Nat.cast_mul,mul_pow,mul_mul_mul_comm]

theorem cubic_term_point (hp : cubicPrimePoint) {a : ℤ} {f q r b k : ℕ}
    (hs : Squarefree (q*r)) (hc : (a.natAbs*f*(b*k)).Coprime (q*r)) (j : ℤ) :
    ‖cubicTerm a f q r b k j‖ ≤ ((q*r).divisors.card:ℝ)^2 := by
  have : NeZero (q*r) := ⟨hs.ne_zero⟩
  rw [cubic_term_eq (M:=q*r) rfl,cubicSample]
  split
  · next hj =>
    have hm : (0:ℝ) < ((q*r:ℕ):ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    rw [norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ hm,mul_comm ((q*r:ℕ):ℝ)]
    exact cubic_point_sqfree hp _ hs _ ((cubic_arg_data hc).1.mul hj)
  rw [norm_zero]
  positivity

theorem cubic_block_point (hp : cubicPrimePoint) {a : ℤ} {f q r s b c k l : ℕ}
    {H D : ℝ} (hH : 2 ≤ H)
    (hr : Squarefree (q*r)) (hs : Squarefree (q*s))
    (hc : (a.natAbs*f*(b*k)).Coprime (q*r)) (hd : (a.natAbs*f*(c*l)).Coprime (q*s))
    (hu : ((q*r).divisors.card:ℝ) ≤ D) (hv : ((q*s).divisors.card:ℝ) ≤ D) :
    ‖cubicBlock a f q r s b c k l H‖ ≤ 2*H*D^4 := by
  unfold cubicBlock
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (box_card hH) (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun j _ => ?_
  have hb : ‖zhangBump H j‖ ≤ 1 := by
    unfold zhangBump
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (bump_bounds _).1]
    exact (bump_bounds _).2
  rw [norm_mul,norm_mul,Complex.norm_conj]
  apply (mul_le_of_le_one_left (by positivity) hb).trans
  rw [show D^4=D^2*D^2 by ring]
  exact mul_le_mul ((cubic_term_point hp hr hc (j-⌊H⌋)).trans (pow_le_pow_left₀
    (by positivity) hu _)) ((cubic_term_point hp hs hd (j-⌊H⌋)).trans (pow_le_pow_left₀
      (by positivity) hv _)) (norm_nonneg _) (sq_nonneg _)

theorem cubic_det_height {r s b c k l Z : ℕ}
    (hr : r^3*b*l ≤ Z) (hs : s^3*c*k ≤ Z) :
    (cubicDet (r/r.gcd s) (s/r.gcd s) b c k l).natAbs ≤ Z := by
  let u := r/r.gcd s
  let v := s/r.gcd s
  have h₁ : u^3*b*l ≤ Z :=
    (Nat.mul_le_mul_right l (Nat.mul_le_mul_right b
      (Nat.pow_le_pow_left (Nat.div_le_self _ _) _))).trans hr
  have h₂ : v^3*c*k ≤ Z :=
    (Nat.mul_le_mul_right k (Nat.mul_le_mul_right c
      (Nat.pow_le_pow_left (Nat.div_le_self _ _) _))).trans hs
  have he : cubicDet u v b c k l = ((v^3*c*k:ℕ):ℤ)-((u^3*b*l:ℕ):ℤ) := by
    unfold cubicDet
    push_cast
    ring
  change (cubicDet u v b c k l).natAbs ≤ Z
  rw [he]
  omega

set_option maxHeartbeats 750000 in
theorem cubic_block_charge (hp : cubicPrimePoint) (hB : cubicPrimeTwist)
    {e : ℝ} (he : 0 < e) :
    ∃ A : ℝ, 0 < A ∧ ∀ {Q₀ Q R₀ R Z : ℕ} {H D : ℝ}, 0 < Q₀ → 0 < R₀ →
      2 ≤ H → 0 < D → Q*R*R ≤ Z → (∀ n : ℕ, 0 < n → n ≤ Z → (n.divisors.card:ℝ) ≤ D) →
      ∀ {a : ℤ} {f r s b c k l : ℕ} {T : Finset ℕ}, T ⊆ Icc Q₀ Q →
        r ∈ Icc R₀ R → s ∈ Icc R₀ R → r^3*b*l ≤ Z → s^3*c*k ≤ Z →
        (∀ q ∈ T, Squarefree (q*r) ∧ Squarefree (q*s) ∧
          (a.natAbs*f*(b*k)).Coprime (q*r) ∧
          (a.natAbs*f*(c*l)).Coprime (q*s)) →
        (∑ q ∈ T, ‖cubicBlock a f q r s b c k l H‖) ≤
          (2*H*D^4*Q)*(if s^3*c*k = r^3*b*l then (1:ℝ) else 0) +
          (A*(Z:ℝ)^e*(D*Q))*(H/√((Q₀*R₀*R₀:ℕ):ℝ)*(r.gcd s:ℝ) + √((Q*R*R:ℕ):ℝ)) := by
  obtain ⟨A,hA,hoff⟩ := cubic_offdiag hB he
  refine ⟨A,hA,?_⟩
  intro Q₀ Q R₀ R Z H D hQ hR hH hD hZ hd a f r s b c k l T hT hr hs hl hk h
  obtain ⟨hrr,hrR⟩ := mem_Icc.mp hr
  obtain ⟨hss,hsR⟩ := mem_Icc.mp hs
  have hr' := hR.trans_le hrr
  have hs' := hR.trans_le hss
  have hH' : 0 ≤ H := by linarith
  have hu : Q*r*s ≤ Q*R*R := by gcongr
  by_cases hdiag : s^3*c*k = r^3*b*l
  · rw [ite_eq_left hdiag,mul_one]
    apply le_add_of_le_of_nonneg _ (by positivity)
    have hc : T.card ≤ Q := by
      apply (card_le_card (show T ⊆ Icc 1 Q from fun q hq =>
        mem_Icc.mpr ⟨hQ.trans_le (mem_Icc.mp (hT hq)).1,(mem_Icc.mp (hT hq)).2⟩)).trans
      rw [Nat.card_Icc,Nat.add_sub_cancel]
    apply le_trans (b:=∑ _q ∈ T, 2*H*D^4)
    · refine sum_le_sum fun q hq => ?_
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp (hT hq)
      have hq' := hQ.trans_le hlo
      obtain ⟨h₁,h₂,h₃,h₄⟩ := h q hq
      have ht : q*r*s ≤ Z := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hhi)).trans
        (hu.trans hZ)
      have hx : q*r ≤ Z := (Nat.le_mul_of_pos_right _ hs').trans ht
      have hy : q*s ≤ Z := (Nat.le_mul_of_pos_right _ hr').trans
        ((Nat.mul_right_comm q s r).le.trans ht)
      exact cubic_block_point hp hH h₁ h₂ h₃ h₄ (hd _ (Nat.mul_pos hq' hr') hx)
        (hd _ (Nat.mul_pos hq' hs') hy)
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by positivity)
  rw [ite_eq_right hdiag,mul_zero,zero_add]
  have hne := mt (cubic_det_zero (Nat.gcd_pos_of_pos_left s hr')
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left r s))
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right r s)) b c k l).mp hdiag
  have ht := hd _ (Int.natAbs_pos.mpr hne) (cubic_det_height hl hk)
  apply (hoff hr' hs' hH hQ hT hdiag h).trans
  have hv : Q₀*R₀*R₀ ≤ Q₀*r*s := by gcongr
  have hden := sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos hQ hR) hR))
  have hw := div_le_div_of_nonneg_left hH' hden (sqrt_le_sqrt (Nat.cast_le.mpr hv))
  rw [mul_div_right_comm,mul_right_comm (A*(Z:ℝ)^e),mul_assoc (A*(Z:ℝ)^e)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
    (Nat.cast_le.mpr (hu.trans hZ)) he.le) hA.le)
    (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right hw (by positivity))
       (sqrt_le_sqrt (Nat.cast_le.mpr hu))) (mul_le_mul_of_nonneg_right ht (by positivity))
       (by positivity) (by positivity)) (by positivity) (by positivity)

def CubicWeights (a : ℤ) (f : ℕ) (A : Finset ℕ) (X : Finset CubicIndex)
    (W : ℕ → CubicIndex → ℂ) : Prop :=
  ∀ q ∈ A, ∀ x ∈ X, ‖W q x‖ ≤ 1 ∧ (W q x ≠ 0 →
    Squarefree (q*x.1) ∧ (a.natAbs*f*(x.2.1*x.2.2)).Coprime (q*x.1))

set_option maxHeartbeats 1000000 in
theorem cubic_energy_window (hp : cubicPrimePoint) (hB : cubicPrimeTwist)
    {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q₀ Q R₀ R Z : ℕ} {H D : ℝ}, 0 < Q₀ → 0 < R₀ →
      2 ≤ H → 0 < D → R ≤ Z → Q*R*R ≤ Z →
      (∀ n : ℕ, 0 < n → n ≤ Z → (n.divisors.card:ℝ) ≤ D) →
      ∀ {a : ℤ} {f : ℕ} {A I B K : Finset ℕ} {W : ℕ → CubicIndex → ℂ},
        A ⊆ Icc Q₀ Q → I ⊆ Icc R₀ R →
        let X := I ×ˢ (B ×ˢ K)
        (∀ x ∈ X, 0 < cubicHeight x ∧ cubicHeight x ≤ Z) →
        CubicWeights a f A X W →
        cubicEnergy a f H A X W ≤
          (2*H*D^4*Q)*(D^2*X.card) +
          (C*(Z:ℝ)^e*(D*Q))*
            (H/√((Q₀*R₀*R₀:ℕ):ℝ)*((X.card:ℝ)*((B ×ˢ K).card:ℝ)*(D*R)) +
              √((Q*R*R:ℕ):ℝ)*(X.card:ℝ)^2) := by
  obtain ⟨C,hC,h⟩ := cubic_block_charge hp hB he
  refine ⟨C,hC,?_⟩
  intro Q₀ Q R₀ R Z H D hQ hR hH hD hrz hZ hd a f A I B K W hA hI X hX hW
  have hH' : 0 ≤ H := by linarith
  have hI' : I ⊆ Icc 1 R := hI.trans (Icc_subset_Icc hR le_rfl)
  have hg := cubic_gcd_volume hI' B K (T:=D) (by
    intro r hr
    obtain ⟨hu,hv⟩ := mem_Icc.mp (hI' hr)
    exact hd _ hu (hv.trans hrz))
  have hdiag : ∑ p ∈ X ×ˢ X, cubicDiag p ≤ D^2*X.card := by
    rw [cubic_diag_count I B K,mul_comm _ (X.card:ℝ),← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx => ?_
    obtain ⟨hl,hu⟩ := hX x hx
    apply (Nat.cast_le.mpr (cubic_height_count X hl)).trans
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (hd _ hl hu) _
  apply (cubic_energy_le a f H A X W fun q hq x hx => (hW q hq x hx).1).trans
  apply le_trans (b:=∑ p ∈ X ×ˢ X,
    ((2*H*D^4*Q)*cubicDiag p +
      (C*(Z:ℝ)^e*(D*Q))*(H/√((Q₀*R₀*R₀:ℕ):ℝ)*(p.1.1.gcd p.2.1:ℝ) + √((Q*R*R:ℕ):ℝ))))
  · refine sum_le_sum fun p hp => ?_
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    have hf : cubicFlip p ∈ X ×ˢ X := by
      simp only [X,cubicFlip,mem_product] at hp ⊢
      tauto
    have hb := (hX _ (mem_product.mp hf).1).2
    have hc := (hX _ (mem_product.mp hf).2).2
    have ht : cubicActive A W p ⊆ Icc Q₀ Q := (filter_subset _ _).trans hA
    apply h hQ hR hH hD hZ hd ht (hI (mem_product.mp hx).1)
      (hI (mem_product.mp hy).1) hb hc
    intro q hq
    obtain ⟨ha,hx',hy'⟩ := mem_filter.mp hq
    obtain ⟨h₁,h₂⟩ := (hW q ha p.1 hx).2 hx'
    obtain ⟨h₃,h₄⟩ := (hW q ha p.2 hy).2 hy'
    exact ⟨h₁,h₃,h₂,h₄⟩
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,
    sum_const,nsmul_eq_mul,card_product,Nat.cast_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hdiag (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hg
      (by positivity)) (le_of_eq (by simp only [Nat.cast_mul,pow_two,mul_comm]))) (by positivity))

set_option maxHeartbeats 900000 in
theorem cubic_energy_scale {B C t X Y Q R H L J : ℝ}
    (hB : 1 ≤ B) (hC : 0 < C) (ht : 1 ≤ t)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hq : 0 ≤ Q) (hr : 0 ≤ R) (hh : 0 ≤ H)
    (hl : 0 ≤ L) (hj : 0 ≤ J) (hX : X ≤ Y*R) :
    (2*H*(B*t)^4*Q)*((B*t)^2*X) +
      (C*t^4*((B*t)*Q))*(L*(X*Y*(B*t*R)) + J*X^2) ≤
        (2*B^6+C*B^2)*t^6*Q*X*(H+Y*R*(L+J)) := by
  have h₁ : 1 ≤ B*t := one_le_mul_of_one_le_of_one_le hB ht
  have h₂ : X^2 ≤ X*Y*(B*t*R) := by
    rw [sq,mul_assoc X Y]
    exact mul_le_mul_of_nonneg_left (hX.trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hr h₁) hy)) hx
  have hb : 0 < B := by linarith
  have ht' : 0 < t := by linarith
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ hj))
    (by positivity : 0 ≤ C*t^4*((B*t)*Q)))).trans
  exact (le_add_of_nonneg_right (show 0 ≤
      2*B^6*t^6*Q*X*Y*R*(L+J) + C*B^2*t^6*Q*X*H by positivity)).trans_eq (by ring)

set_option maxHeartbeats 950000 in
theorem cubic_energy_power (hp : cubicPrimePoint) (hB : cubicPrimeTwist)
    {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q₀ Q R₀ R Z : ℕ} {H : ℝ}, 0 < Q₀ → 0 < R₀ →
      2 ≤ H → 0 < Z → R ≤ Z → Q*R*R ≤ Z →
      ∀ {a : ℤ} {f : ℕ} {A I B K : Finset ℕ} {W : ℕ → CubicIndex → ℂ},
        A ⊆ Icc Q₀ Q → I ⊆ Icc R₀ R →
        let X := I ×ˢ (B ×ˢ K)
        (∀ x ∈ X, 0 < cubicHeight x ∧ cubicHeight x ≤ Z) →
        CubicWeights a f A X W →
        cubicEnergy a f H A X W ≤ C*(Z:ℝ)^e*Q*X.card *
          (H+((B ×ˢ K).card:ℝ)*R*(H/√((Q₀*R₀*R₀:ℕ):ℝ)+√((Q*R*R:ℕ):ℝ))) := by
  obtain ⟨U,hU,hd⟩ := divisor_bound (e/6) (by positivity)
  obtain ⟨C,hC,hw⟩ := cubic_energy_window hp hB (by positivity : 0 < 2*e/3)
  refine ⟨2*(U+1)^6+C*(U+1)^2,by positivity,?_⟩
  intro Q₀ Q R₀ R Z H hQ hR hH hz hrz hZ a f A I B K W hA hI X hX hW
  let t := (Z:ℝ)^(e/6)
  have ht : 1 ≤ t := one_le_rpow (by exact_mod_cast hz) (by positivity)
  have ht' : 0 < t := by linarith
  have h₄ : (Z:ℝ)^(2*e/3) = t^4 := by
    unfold t
    rw [← rpow_mul_natCast (Nat.cast_nonneg _)]
    push_cast
    ring_nf
  have h₆ : (Z:ℝ)^e = t^6 := by
    unfold t
    rw [← rpow_mul_natCast (Nat.cast_nonneg _)]
    push_cast
    ring_nf
  have hD (n : ℕ) (hn : 0 < n) (hu : n ≤ Z) :
      (n.divisors.card:ℝ) ≤ (U+1)*t := by
    apply (hd n hn).trans
    exact mul_le_mul (by linarith) (rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr hu) (by positivity)) (by positivity) (by positivity)
  have hI' : I.card ≤ R := by
    apply (card_le_card (hI.trans (Icc_subset_Icc hR le_rfl))).trans
    rw [Nat.card_Icc,Nat.add_sub_cancel]
  have hvol : (X.card:ℝ) ≤ ((B ×ˢ K).card:ℝ)*R := by
    change ((I ×ˢ (B ×ˢ K)).card:ℝ) ≤ _
    rw [card_product,Nat.cast_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hI') (by positivity)
  apply (hw hQ hR hH (by positivity : 0 < (U+1)*t) hrz hZ hD hA hI hX hW).trans
  rw [h₄,h₆]
  have hH' : 0 ≤ H := by linarith
  exact cubic_energy_scale (by linarith) hC ht (by positivity) (by positivity)
    (by positivity) (by positivity) hH' (by positivity) (by positivity) hvol

theorem cubic_energy_prefix (a : ℤ) (f U : ℕ) (A : Finset ℕ)
    (X : Finset CubicIndex) (W : ℕ → CubicIndex → ℂ) :
    (∑ q ∈ A, ∑ h ∈ Icc 1 U,
      ‖∑ x ∈ X, W q x * cubicTerm a f q x.1 x.2.1 x.2.2 (h:ℤ)‖^2) ≤
        cubicEnergy a f ((U+1:ℕ):ℝ) A X W := by
  let H := ((U+1:ℕ):ℝ)
  let φ := fun h : ℕ => (h:ℤ) + ((U+1:ℕ):ℤ)
  have hH : 0 < H := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hc (h : ℕ) (hh : h ∈ Icc 1 U) : central H (φ h) := by
    have h₁ : (1:ℝ) ≤ h := by exact_mod_cast (mem_Icc.mp hh).1
    have h₂ : (h:ℝ) ≤ U := by exact_mod_cast (mem_Icc.mp hh).2
    unfold central H φ
    push_cast
    constructor <;> linarith
  have hi : Function.Injective φ := by
    intro h k he
    exact Int.natCast_inj.mp (add_right_cancel he)
  have hs : (Icc 1 U).image φ ⊆ smoothBox H := by
    intro j hj
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hj
    exact central_mem hH (hc h hh)
  unfold cubicEnergy
  refine sum_le_sum fun q _ => ?_
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (f:=fun j : ℤ => bump (j/H) *
      ‖∑ x ∈ X, W q x * cubicTerm a f q x.1 x.2.1 x.2.2 (j-⌊H⌋)‖^2)
    hs (fun _ _ _ => mul_nonneg (bump_bounds _).1 (sq_nonneg _)))
  rw [sum_image hi.injOn]
  refine le_of_eq (sum_congr rfl fun h hh => ?_)
  rw [central_one hH (hc h hh),one_mul]
  simp only [φ,H,Int.floor_natCast,add_sub_cancel_right]

end
end MaynardReduction.FactorRow


/- Section 20. Arbitrary outer weights and arbitrary subsets of the first
two frequencies are allowed, with h the product of the two frequencies.
The translated energy absorbs a whole initial segment at once. -/
namespace MaynardReduction.FactorRow
open Finset Real Dwork.Tau
open scoped ComplexConjugate Classical
noncomputable section

theorem cubic_fiber_le (P : Finset (ℕ × ℕ)) {h : ℕ} (hh : 0 < h) :
    (P.filter (fun p => p.1*p.2 = h)).card ≤ h.divisors.card := by
  apply card_le_card_of_injOn fun p => p.1
  · intro p hp
    have he := (mem_filter.mp hp).2
    exact Nat.mem_divisors.mpr ⟨by rw [← he]; exact dvd_mul_right _ _,hh.ne'⟩
  rintro ⟨x,y⟩ hp ⟨w,z⟩ hq he
  change x = w at he
  subst w
  have h₁ : x*y = h := (mem_filter.mp hp).2
  have h₂ : x*z = h := (mem_filter.mp hq).2
  have hx := Nat.pos_of_ne_zero (left_ne_zero_of_mul (h₁.trans_ne hh.ne'))
  rw [Nat.eq_of_mul_eq_mul_left hx (h₁.trans h₂.symm)]

theorem cubic_fiber_charge {P : Finset (ℕ × ℕ)} {U : ℕ} {D : ℝ}
    (hP : ∀ p ∈ P, p.1*p.2 ∈ Icc 1 U)
    (hd : ∀ h ∈ Icc 1 U, (h.divisors.card:ℝ) ≤ D) (F : ℕ → ℂ) :
    ∑ p ∈ P, ‖F (p.1*p.2)‖^2 ≤ D*∑ h ∈ Icc 1 U, ‖F h‖^2 := by
  rw [← sum_fiberwise_of_maps_to (g:=fun p => p.1*p.2) hP,mul_sum]
  refine sum_le_sum fun h hh => ?_
  have hc := (Nat.cast_le.mpr (cubic_fiber_le P (mem_Icc.mp hh).1)).trans (hd h hh)
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  rw [← nsmul_eq_mul,← sum_const]
  exact le_of_eq (sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2])

def cubicBilinear (a : ℤ) (f : ℕ) (A : Finset ℕ) (X : Finset CubicIndex)
    (P : Finset (ℕ × ℕ)) (W : ℕ → CubicIndex → ℂ) (V : ℕ → ℕ × ℕ → ℂ) : ℂ :=
  ∑ q ∈ A, ∑ p ∈ P, V q p *
    ∑ x ∈ X, W q x * cubicTerm a f q x.1 x.2.1 x.2.2 ((p.1*p.2:ℕ):ℤ)

theorem cubic_bilinear_cs {a : ℤ} {f U Q : ℕ} {A : Finset ℕ} {X : Finset CubicIndex}
    {P : Finset (ℕ × ℕ)} {W : ℕ → CubicIndex → ℂ} {V : ℕ → ℕ × ℕ → ℂ} {D : ℝ}
    (hA : A.card ≤ Q) (hU : P.card ≤ U) (hP : ∀ p ∈ P, p.1*p.2 ∈ Icc 1 U)
    (hV : ∀ q ∈ A, ∀ p ∈ P, ‖V q p‖ ≤ 1) (hD : 0 < D)
    (hd : ∀ h ∈ Icc 1 U, (h.divisors.card:ℝ) ≤ D) :
    ‖cubicBilinear a f A X P W V‖^2 ≤
      (Q:ℝ)*U*(D*cubicEnergy a f ((U+1:ℕ):ℝ) A X W) := by
  let T := A ×ˢ P
  let F (q h : ℕ) := ∑ x ∈ X, W q x * cubicTerm a f q x.1 x.2.1 x.2.2 (h:ℤ)
  let u := fun p : ℕ × ℕ × ℕ => V p.1 p.2
  let v := fun p : ℕ × ℕ × ℕ => F p.1 (p.2.1*p.2.2)
  have h : cubicBilinear a f A X P W V = ∑ p ∈ T, u p * v p := by
    rw [show T = A ×ˢ P from rfl,sum_product]
    rfl
  have hu : ∑ p ∈ T, ‖u p‖^2 ≤ (Q:ℝ)*U := by
    apply le_trans (b:=∑ _p ∈ T, (1:ℝ)^2)
    · refine sum_le_sum fun p hp => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      exact hV _ (mem_product.mp hp).1 _ (mem_product.mp hp).2
    simp only [one_pow,sum_const,nsmul_eq_mul,mul_one,T,card_product,Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.mpr hA) (Nat.cast_le.mpr hU) (by positivity) (by positivity)
  have hv : ∑ p ∈ T, ‖v p‖^2 ≤ D*cubicEnergy a f ((U+1:ℕ):ℝ) A X W := by
    rw [show T = A ×ˢ P from rfl,sum_product]
    apply le_trans _ (mul_le_mul_of_nonneg_left (cubic_energy_prefix a f U A X W) hD.le)
    rw [mul_sum]
    exact sum_le_sum fun q _ => cubic_fiber_charge hP hd (F q)
  rw [h]
  have hc := norm_sum_le T fun p => u p * v p
  simp only [norm_mul] at hc
  apply (pow_le_pow_left₀ (norm_nonneg _) hc 2).trans
  apply (sum_mul_sq_le_sq_mul_sq T (fun p => ‖u p‖) (fun p => ‖v p‖)).trans
  exact mul_le_mul hu hv (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

set_option maxHeartbeats 800000 in
theorem cubic_bilinear_bound (hp : cubicPrimePoint) (hB : cubicPrimeTwist)
    {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q₀ Q R₀ R U Z : ℕ}, 0 < Q₀ → 0 < R₀ →
      0 < U → U ≤ Z → R ≤ Z → Q*R*R ≤ Z →
      ∀ {a : ℤ} {f : ℕ} {A I B K : Finset ℕ} {P : Finset (ℕ × ℕ)}
        {W : ℕ → CubicIndex → ℂ} {V : ℕ → ℕ × ℕ → ℂ},
        A ⊆ Icc Q₀ Q → I ⊆ Icc R₀ R → P.card ≤ U → (∀ p ∈ P, p.1*p.2 ∈ Icc 1 U) →
        (∀ q ∈ A, ∀ p ∈ P, ‖V q p‖ ≤ 1) →
        let X := I ×ˢ (B ×ˢ K)
        (∀ x ∈ X, 0 < cubicHeight x ∧ cubicHeight x ≤ Z) →
        CubicWeights a f A X W →
        ‖cubicBilinear a f A X P W V‖^2 ≤ C*(Z:ℝ)^e*(Q:ℝ)^2*U*X.card *
          ((U+1:ℝ)+((B ×ˢ K).card:ℝ)*R*((U+1:ℝ)/√((Q₀*R₀*R₀:ℕ):ℝ)+√((Q*R*R:ℕ):ℝ))) := by
  obtain ⟨D,hD,hd⟩ := divisor_bound (e/2) (by positivity)
  obtain ⟨C,hC,h⟩ := cubic_energy_power hp hB (by positivity : 0 < e/2)
  refine ⟨C*D,by positivity,?_⟩
  intro Q₀ Q R₀ R U Z hQ hR hU huz hrz hZ a f A I B K P W V hA hI hP hV h₁ X hX hW
  have hz := hU.trans_le huz
  have hH : (2:ℝ) ≤ ((U+1:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ U+1 by omega)
  have hc : A.card ≤ Q := by
    apply (card_le_card (hA.trans (Icc_subset_Icc hQ le_rfl))).trans
    rw [Nat.card_Icc,Nat.add_sub_cancel]
  have hτ (n : ℕ) (hn : n ∈ Icc 1 U) : (n.divisors.card:ℝ) ≤ D*(Z:ℝ)^(e/2) := by
    obtain ⟨hn',hu⟩ := mem_Icc.mp hn
    exact (hd n hn').trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) (Nat.cast_le.mpr (hu.trans huz)) (by positivity)) hD.le)
  have hD' : 0 < D*(Z:ℝ)^(e/2) := by positivity
  apply (cubic_bilinear_cs hc hP hV h₁ hD' hτ).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (h hQ hR hH hz hrz hZ hA hI hX hW) hD'.le) (by positivity : 0 ≤ (Q:ℝ)*U)).trans_eq
  have hpw : (Z:ℝ)^(e/2)*(Z:ℝ)^(e/2) = (Z:ℝ)^e := by
    rw [← rpow_add (Nat.cast_pos.mpr hz),add_halves]
  rw [← hpw,Nat.cast_add,Nat.cast_one]
  ring

def cubicKl (n : ℕ) (z : ZMod n) : ℂ :=
  if hn : n ≠ 0 then
    let _ : NeZero n := ⟨hn⟩
    (n:ℂ)⁻¹*K3 z
  else 0

theorem cubic_term_product (a : ℤ) (f q r b k : ℕ) (p : ℕ × ℕ)
    (hn : q*r ≠ 0) :
    cubicTerm a f q r b k ((p.1*p.2:ℕ):ℤ) =
      if p.1.Coprime (q*r) ∧ p.2.Coprime (q*r) then
        cubicKl (q*r) ((a:ZMod (q*r))*((p.1*p.2*k:ℕ):ZMod (q*r))*
          ((b:ZMod (q*r))*(f:ZMod (q*r)))⁻¹) else 0 := by
  have : NeZero (q*r) := ⟨hn⟩
  rw [cubic_term_eq (M:=q*r) rfl,cubicSample,Int.cast_natCast]
  simp only [ZMod.isUnit_iff_coprime,Nat.coprime_mul_iff_left,cubicKl,dite_eq_left hn]
  by_cases h : p.1.Coprime (q*r) ∧ p.2.Coprime (q*r)
  · rw [ite_eq_left h,ite_eq_left h,cubicArg,Nat.cast_mul (p.1*p.2)]
    refine congrArg (fun z : ZMod (q*r) => ((q*r:ℕ):ℂ)⁻¹*K3 z) ?_
    ring
  rw [ite_eq_right h,ite_eq_right h]

def cubicSupport (a : ℤ) (f q : ℕ) (x : CubicIndex) : Prop :=
  Squarefree (q*x.1) ∧ (a.natAbs*f*(x.2.1*x.2.2)).Coprime (q*x.1)

def cubicWeight (a : ℤ) (f : ℕ) (c : ℕ → ℕ → ℂ) (α : ℕ → ℂ)
    (q : ℕ) (x : CubicIndex) : ℂ :=
  if cubicSupport a f q x then c q x.1 * α x.2.1 else 0

def cubicK3 (a : ℤ) (f : ℕ) (A I B K : Finset ℕ) (P : Finset (ℕ × ℕ))
    (c : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (V : ℕ → ℕ × ℕ → ℂ) : ℂ :=
  ∑ q ∈ A, ∑ x ∈ (I ×ˢ (B ×ˢ K)).filter (cubicSupport a f q), c q x.1 * α x.2.1 *
    ∑ p ∈ P.filter (fun p => p.1.Coprime (q*x.1) ∧ p.2.Coprime (q*x.1)),
      V q p * cubicKl (q*x.1) ((a:ZMod (q*x.1))*((p.1*p.2*x.2.2:ℕ):ZMod (q*x.1))*
        ((x.2.1:ZMod (q*x.1))*(f:ZMod (q*x.1)))⁻¹)

theorem cubic_K3_expand (a : ℤ) (f : ℕ) (A I B K : Finset ℕ) (P : Finset (ℕ × ℕ))
    (c : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (V : ℕ → ℕ × ℕ → ℂ) :
    cubicK3 a f A I B K P c α V =
      cubicBilinear a f A (I ×ˢ (B ×ˢ K)) P (cubicWeight a f c α) V := by
  unfold cubicK3 cubicBilinear
  refine sum_congr rfl fun q _ => ?_
  rw [sum_filter]
  conv_rhs =>
    simp only [mul_sum]
    rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : cubicSupport a f q x
  · rw [ite_eq_left h,sum_filter,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [cubicWeight,ite_eq_left h,cubic_term_product _ _ _ _ _ _ _ h.1.ne_zero]
    split
    · ring
    simp
  simp [cubicWeight,h]

theorem cubic_K3_weights {a : ℤ} {f : ℕ} {A I B K : Finset ℕ}
    {c : ℕ → ℕ → ℂ} {α : ℕ → ℂ} (hc : ∀ q ∈ A, ∀ r ∈ I, ‖c q r‖ ≤ 1)
    (hα : ∀ b ∈ B, ‖α b‖ ≤ 1) :
    CubicWeights a f A (I ×ˢ (B ×ˢ K)) (cubicWeight a f c α) := by
  intro q hq x hx
  obtain ⟨hr,h'⟩ := mem_product.mp hx
  by_cases h : cubicSupport a f q x
  · rw [cubicWeight,ite_eq_left h,norm_mul]
    refine ⟨?_,fun _ => h⟩
    simpa only [one_mul] using mul_le_mul (hc _ hq _ hr) (hα _ (mem_product.mp h').1)
      (norm_nonneg _) zero_le_one
  simp [cubicWeight,h]

theorem cubic_scale_volume {Q R M U H : ℕ}
    (hQ : 0 < Q) (hR : 0 < R) (hM : 0 < M) (hU : 0 < U) (hH : 0 < H) :
    let Y := Q*R*M*U*H
    U ≤ Y^3 ∧ R ≤ Y^3 ∧ Q*R*R ≤ Y^3 ∧ R^3*M*H ≤ Y^3 := by
  intro Y
  have hy : 0 < Y := by unfold Y; positivity
  have hq : Q ≤ Y := Nat.le_of_dvd hy ⟨R*M*U*H,by unfold Y; ring⟩
  have hr : R ≤ Y := Nat.le_of_dvd hy ⟨Q*M*U*H,by unfold Y; ring⟩
  have hu : U ≤ Y := Nat.le_of_dvd hy ⟨Q*R*M*H,by unfold Y; ring⟩
  have hm : R*M*H ≤ Y := Nat.le_of_dvd hy ⟨Q*U,by unfold Y; ring⟩
  have ht : Y ≤ Y^3 := Nat.le_self_pow (by decide) _
  refine ⟨hu.trans ht,hr.trans ht,?_,?_⟩
  · rw [show Y^3 = Y*Y*Y by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul hq hr) hr
  rw [show R^3*M*H = R*R*(R*M*H) by ring,show Y^3 = Y*Y*Y by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul hr hr) hm

theorem cubic_K3_budget {C X T Y U L J : ℝ}
    (hC : 0 ≤ C) (hx : 0 ≤ X) (ht : 0 ≤ T) (hu : 1 ≤ U)
    (hl : 0 ≤ L) (hj : 0 ≤ J) (hX : X ≤ Y) (hT : T ≤ Y) :
    C*U*X*((U+1)+T*((U+1)/L+J)) ≤ 2*C*U*Y*(U+Y*(U/L+J)) := by
  have h₁ : U+1 ≤ 2*U := by linarith
  have h₂ : (U+1)/L+J ≤ 2*(U/L+J) := by
    apply (add_le_add (div_le_div_of_nonneg_right h₁ hl) le_rfl).trans
    rw [mul_div_assoc]
    linarith
  have hU : 0 ≤ U := by linarith
  have hY := hx.trans hX
  have h₃ := add_le_add h₁ (mul_le_mul hT h₂ (by positivity) hY)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ C*U))
    h₃ (by positivity) (by positivity)).trans_eq (by ring)

theorem cubic_Icc_card {A : Finset ℕ} {V N : ℕ} (hV : 0 < V) (hA : A ⊆ Icc V N) :
    A.card ≤ N := by
  apply (card_le_card (hA.trans (Icc_subset_Icc hV le_rfl))).trans
  rw [Nat.card_Icc,Nat.add_sub_cancel]

set_option maxHeartbeats 1000000 in
theorem cubic_K3_bound_of_prime (hp : cubicPrimePoint) (hB : cubicPrimeTwist)
    {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q₀ Q R₀ R M H₁ H₂ H : ℕ}, 0 < Q₀ → Q₀ ≤ Q →
      0 < R₀ → R₀ ≤ R → 0 < M → 0 < H₁ → 0 < H₂ → 0 < H →
      ∀ {a : ℤ} {f : ℕ} {A I B K : Finset ℕ} {P : Finset (ℕ × ℕ)}
        {c : ℕ → ℕ → ℂ} {α : ℕ → ℂ} {V : ℕ → ℕ × ℕ → ℂ},
        A ⊆ Icc Q₀ Q → I ⊆ Icc R₀ R → B ⊆ Icc 1 M → K ⊆ Icc 1 H →
        P ⊆ Icc 1 H₁ ×ˢ Icc 1 H₂ → (∀ q ∈ A, ∀ p ∈ P, ‖V q p‖ ≤ 1) →
        (∀ q ∈ A, ∀ r ∈ I, ‖c q r‖ ≤ 1) → (∀ b ∈ B, ‖α b‖ ≤ 1) →
        let U := H₁*H₂
        let Y := Q*R*M*U*H
        let T := ((R*M*H:ℕ):ℝ)
        ‖cubicK3 a f A I B K P c α V‖^2 ≤ C*(Y:ℝ)^e*(Q:ℝ)^2*U*T *
          ((U:ℝ)+T*((U:ℝ)/√((Q₀*R₀*R₀:ℕ):ℝ)+√((Q*R*R:ℕ):ℝ))) := by
  obtain ⟨C,hC,h⟩ := cubic_bilinear_bound hp hB (by positivity : 0 < e/3)
  refine ⟨2*C,by positivity,?_⟩
  intro Q₀ Q R₀ R M H₁ H₂ H hQ hq hR hr hM h₁ h₂ hH a f A I B K P c α V
    hA hI hB' hK hP hV hc hα U Y T
  have hU : 0 < U := Nat.mul_pos h₁ h₂
  have hZ : U ≤ Y^3 ∧ R ≤ Y^3 ∧ Q*R*R ≤ Y^3 ∧ R^3*M*H ≤ Y^3 :=
    cubic_scale_volume (hQ.trans_le hq) (hR.trans_le hr) hM hU hH
  have hP' : P.card ≤ U := by
    apply (card_le_card hP).trans
    simp only [card_product,Nat.card_Icc,Nat.add_sub_cancel,U,le_refl]
  have hf (p : ℕ × ℕ) (hp : p ∈ P) : p.1*p.2 ∈ Icc 1 U := by
    obtain ⟨hl,ht⟩ := mem_product.mp (hP hp)
    obtain ⟨hi,hj⟩ := mem_Icc.mp hl
    obtain ⟨hk,hm⟩ := mem_Icc.mp ht
    exact mem_Icc.mpr ⟨Nat.mul_pos hi hk,Nat.mul_le_mul hj hm⟩
  let X := I ×ˢ (B ×ˢ K)
  have hX (x : CubicIndex) (hx : x ∈ X) :
      0 < cubicHeight x ∧ cubicHeight x ≤ Y^3 := by
    obtain ⟨hx₁,hx₂⟩ := mem_product.mp hx
    obtain ⟨hb,hk⟩ := mem_product.mp hx₂
    obtain ⟨hu,hv⟩ := mem_Icc.mp (hI hx₁)
    obtain ⟨hi,hj⟩ := mem_Icc.mp (hB' hb)
    obtain ⟨hl,hm⟩ := mem_Icc.mp (hK hk)
    exact ⟨Nat.mul_pos (Nat.mul_pos (pow_pos (hR.trans_le hu) _) hi) hl,
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hv _) hj) hm).trans hZ.2.2.2⟩
  have hbk : (B ×ˢ K).card ≤ M*H := by
    rw [card_product]
    exact Nat.mul_le_mul (cubic_Icc_card (by decide) hB') (cubic_Icc_card (by decide) hK)
  have hvol : (X.card:ℝ) ≤ T := by
    apply Nat.cast_le.mpr
    unfold X
    rw [card_product,Nat.mul_assoc R M H]
    exact Nat.mul_le_mul (cubic_Icc_card hR hI) hbk
  have hside : ((B ×ˢ K).card:ℝ)*R ≤ T := by
    rw [mul_comm,← Nat.cast_mul]
    apply Nat.cast_le.mpr
    rw [Nat.mul_assoc R M H]
    exact Nat.mul_le_mul_left _ hbk
  have hpw : ((Y^3:ℕ):ℝ)^(e/3) = (Y:ℝ)^e := by
    rw [Nat.cast_pow,← rpow_natCast_mul (Nat.cast_nonneg _)]
    push_cast
    ring_nf
  rw [cubic_K3_expand]
  apply (h hQ hR hU hZ.1 hZ.2.1 hZ.2.2.1 hA hI hP' hf hV hX
    (cubic_K3_weights hc hα)).trans
  rw [hpw,mul_assoc 2 C,mul_assoc 2]
  exact cubic_K3_budget (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hU) (sqrt_nonneg _) (sqrt_nonneg _) hvol hside

end
end MaynardReduction.FactorRow


/- Sections 19 and 20. At the squarefree part d where the product
of the three frequencies vanishes, the exact coefficient depends only
on the three gcds. A prime common to all three frequencies needs no
separate treatment. Keep the rotation at the other factor explicit. -/
namespace MaynardReduction.FactorRow
open Finset Real Dwork.Tau Dwork.Tau.CRT Dwork.Tau.ZeroFreq
noncomputable section

variable {m n : ℕ} [NeZero m] [NeZero n]

theorem cubic_ram_crt {h : m.Coprime n} {a : ZMod m} {b : ZMod n}
    (hr : Rotation h a b) (x : ZMod (m*n)) :
    ram x = ram (a*L h x) * ram (b*R h x) := by
  unfold ram
  rw [← Dwork.Tau.CRT.sum_units h]
  refine sum_congr rfl fun z _ => ?_
  rw [hr,map_mul,map_mul,L_unit,R_unit,mul_assoc,mul_assoc]

omit [NeZero n] in
theorem cubic_subgcd (ψ : ZMod m →+* ZMod n) (hn : n ∣ m) (z : ZMod m) :
    (ψ z).val.gcd n = (z.val.gcd m).gcd n := by
  have he : ψ z = (z.val:ZMod n) := by
    rw [← map_natCast ψ,ZMod.natCast_zmod_val]
  rw [he,ZMod.val_natCast,← Nat.gcd_rec,Nat.gcd_assoc,Nat.gcd_eq_right hn,Nat.gcd_comm]

theorem cubic_ram_class : ∀ (m : ℕ) [NeZero m], Squarefree m → ∀ x y : ZMod m,
    x.val.gcd m = y.val.gcd m → ram x = ram y := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero =>
    intro hn
    exact (hn.out rfl).elim
  | one =>
    intro _ _ x y _
    exact congrArg ram (Subsingleton.elim x y)
  | prime_pow p f hp hf =>
    intro _ hs x y h
    have : Fact (p^f).Prime :=
      ⟨Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs,
        (isPrimePow_nat_iff _).mpr ⟨p,f,hp,hf,rfl⟩⟩⟩
    have hu (z : ZMod (p^f)) : IsUnit z ↔ z.val.gcd (p^f) = 1 := by
      simpa only [ZMod.natCast_zmod_val,Nat.coprime_iff_gcd_eq_one] using
        ZMod.isUnit_iff_coprime z.val (p^f)
    have hv : IsUnit x ↔ IsUnit y := by rw [hu,hu,h]
    by_cases hx : IsUnit x
    · exact (ram_unit hx).trans (ram_unit (hv.mp hx)).symm
    have hy := mt hv.mpr hx
    rw [isUnit_iff_ne_zero,not_ne_iff] at hx hy
    rw [hx,hy]
  | coprime m n hm hn h ih jh =>
    intro _ hs x y hxy
    have : NeZero m := ⟨by omega⟩
    have : NeZero n := ⟨by omega⟩
    obtain ⟨a,b,ha,hb,hr⟩ := rotation h
    rw [cubic_ram_crt hr x,cubic_ram_crt hr y]
    refine congrArg₂ (fun s t : ℂ => s*t) ?_ ?_
    · apply ih (hs.squarefree_of_dvd (dvd_mul_right m n))
      rw [gcd_unit ha (L h x),gcd_unit ha (L h y),cubic_subgcd (L h) (dvd_mul_right m n) x,
        cubic_subgcd (L h) (dvd_mul_right m n) y,hxy]
    apply jh (hs.squarefree_of_dvd (dvd_mul_left n m))
    rw [gcd_unit hb (R h x),gcd_unit hb (R h y),cubic_subgcd (R h) (dvd_mul_left n m) x,
      cubic_subgcd (R h) (dvd_mul_left n m) y,hxy]

theorem cubic_ram_canonical (hs : Squarefree m) (x : ZMod m) :
    ram x = ram (x.val.gcd m:ZMod m) := by
  apply cubic_ram_class _ hs
  rw [ZMod.val_natCast,← Nat.gcd_rec,Nat.gcd_comm m,
    Nat.gcd_eq_left (Nat.gcd_dvd_right _ _)]

def CubicDegenerate (x y z : ZMod m) : Prop :=
  (m.totient:ℂ)*K x y z = ram x*ram y*ram z ∧
    ‖K x y z‖*(m:ℝ) ≤ (x.val.gcd m:ℝ)*(y.val.gcd m:ℝ)*(z.val.gcd m:ℝ)

theorem cubic_degenerate_swap {x y z : ZMod m} (h : CubicDegenerate y x z) :
    CubicDegenerate x y z := by
  rw [CubicDegenerate,K_swap x y z,mul_comm (ram x) (ram y),
    mul_comm (x.val.gcd m:ℝ) (y.val.gcd m:ℝ)]
  exact h

theorem cubic_degenerate_last {x y z : ZMod m} (h : CubicDegenerate x z y) :
    CubicDegenerate x y z := by
  rw [CubicDegenerate,K_swap_last x y z,mul_right_comm (ram x),
    mul_right_comm (x.val.gcd m:ℝ)]
  exact h

theorem cubic_ram_prime {p : ℕ} [hp : Fact p.Prime] (x : ZMod p) :
    ‖ram x‖ ≤ (x.val.gcd p:ℝ) := by
  by_cases hx : x = 0
  · rw [hx,ZMod.val_zero,Nat.gcd_zero_left]
    exact ram_trivial _
  have hu := (ZMod.isUnit_iff_coprime x.val p).mp (by
    rw [ZMod.natCast_zmod_val]
    exact isUnit_iff_ne_zero.mpr hx)
  apply (ram_nonzero_bound hx).trans
  rw [hu.gcd_eq_one,Nat.totient_prime hp.out]
  exact Nat.cast_le.mpr (by omega)

theorem cubic_degenerate_prime_zero {p : ℕ} [Fact p.Prime] (x y : ZMod p) :
    CubicDegenerate x y 0 := by
  have he : K x y 0 = ram x*ram y := K_zero_last x y
  rw [CubicDegenerate,he,ram_zero,ZMod.val_zero,Nat.gcd_zero_left,norm_mul]
  exact ⟨mul_comm _ _,mul_le_mul_of_nonneg_right
    (mul_le_mul (cubic_ram_prime x) (cubic_ram_prime y) (norm_nonneg _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)⟩

theorem cubic_degenerate : ∀ (m : ℕ) [NeZero m], Squarefree m → ∀ x y z : ZMod m,
    x*y*z = 0 → CubicDegenerate x y z := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero =>
    intro hn
    exact (hn.out rfl).elim
  | one =>
    intro _ _ x y z _
    have hs (t : ZMod 1) : Dwork.Tau.phase t = 1 :=
      (congrArg Dwork.Tau.phase (Subsingleton.elim t 0)).trans Dwork.Tau.phase_zero
    simp [CubicDegenerate,K,ram,hs]
  | prime_pow p f hp hf =>
    intro _ hs x y z ht
    have : Fact (p^f).Prime :=
      ⟨Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs,
        (isPrimePow_nat_iff _).mpr ⟨p,f,hp,hf,rfl⟩⟩⟩
    rcases mul_eq_zero.mp ht with h | rfl
    · rcases mul_eq_zero.mp h with rfl | rfl
      · exact cubic_degenerate_swap (cubic_degenerate_last (cubic_degenerate_prime_zero y z))
      exact cubic_degenerate_last (cubic_degenerate_prime_zero x z)
    exact cubic_degenerate_prime_zero x y
  | coprime m n hm hn h ih jh =>
    intro _ hs x y z ht
    have : NeZero m := ⟨by omega⟩
    have : NeZero n := ⟨by omega⟩
    obtain ⟨a,b,ha,hb,hr⟩ := rotation h
    have he {q : ℕ} (ψ : ZMod (m*n) →+* ZMod q) (u : ZMod q) :
        u*ψ x*(u*ψ y)*(u*ψ z) = 0 := by
      rw [show u*ψ x*(u*ψ y)*(u*ψ z) = u^3*ψ (x*y*z) by simp only [map_mul]; ring,
        ht,map_zero,mul_zero]
    have hl := ih (hs.squarefree_of_dvd (dvd_mul_right m n)) _ _ _ (he (L h) a)
    have hu := jh (hs.squarefree_of_dvd (dvd_mul_left n m)) _ _ _ (he (R h) b)
    rw [CubicDegenerate,K_crt hr]
    constructor
    · rw [Nat.totient_mul h,Nat.cast_mul,mul_mul_mul_comm,hl.1,hu.1,
        cubic_ram_crt hr x,cubic_ram_crt hr y,cubic_ram_crt hr z]
      ring
    rw [norm_mul,Nat.cast_mul,mul_mul_mul_comm]
    apply (mul_le_mul hl.2 hu.2 (by positivity) (by positivity)).trans_eq
    simp only [gcd_unit ha,gcd_unit hb]
    rw [Dwork.Tau.CRT.gcd_split h x,Dwork.Tau.CRT.gcd_split h y,Dwork.Tau.CRT.gcd_split h z]
    push_cast
    ring

def cubicBad (m : ℕ) [NeZero m] (e₁ e₂ e₃ : ℕ) : ℂ :=
  (m.totient:ℂ)⁻¹ * (ram (e₁:ZMod m)*ram (e₂:ZMod m)*ram (e₃:ZMod m))

theorem cubic_bad_exact (hs : Squarefree m) {x y z : ZMod m} (ht : x*y*z = 0) :
    K x y z = cubicBad m (x.val.gcd m) (y.val.gcd m) (z.val.gcd m) := by
  have hp : (m.totient:ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos _)).ne'
  rw [cubicBad,← cubic_ram_canonical hs x,← cubic_ram_canonical hs y,
    ← cubic_ram_canonical hs z,← (cubic_degenerate _ hs _ _ _ ht).1,inv_mul_cancel_left₀ hp]

theorem cubic_bad_bound (hs : Squarefree m) {i j k : ℕ} (hi : i ∣ m) (hj : j ∣ m)
    (hk : k ∣ m) (h : m ∣ i*j*k) :
    ‖cubicBad m i j k‖*(m:ℝ) ≤ (i:ℝ)*j*k := by
  have hz : (i:ZMod m)*(j:ZMod m)*(k:ZMod m) = 0 := by
    rw [← Nat.cast_mul,← Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr h
  have hval {t : ℕ} (ht : t ∣ m) : (t:ZMod m).val.gcd m = t := by
    rw [ZMod.val_natCast,← Nat.gcd_rec,Nat.gcd_eq_right ht]
  have hb := (cubic_degenerate _ hs _ _ _ hz).2
  rw [cubic_bad_exact hs hz,hval hi,hval hj,hval hk] at hb
  exact hb

theorem cubic_rot_right {h : m.Coprime n} {a : ZMod m} {b : ZMod n}
    (hr : Rotation h a b) : b = (m:ZMod n)⁻¹ := by
  have he := hr (m:ZMod (m*n))
  rw [map_natCast,map_natCast,ZMod.natCast_self,mul_zero,Dwork.Tau.phase_zero,one_mul] at he
  have hf := phase_reduce_left (1:ZMod (m*n))
  rw [mul_one,map_one] at hf
  have h₁ : b*(m:ZMod n) = 1 := ZMod.injective_stdAddChar (he.symm.trans hf)
  have h₂ := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime m n).mpr h)
  calc
    b = b*((m:ZMod n)*(m:ZMod n)⁻¹) := by rw [h₂,mul_one]
    _ = _ := by rw [← mul_assoc,h₁,one_mul]

theorem cubic_kernel_split (h : m.Coprime n) (hs : Squarefree m)
    (x y z : ZMod (m*n)) (ht : L h (x*y*z) = 0)
    (hx : IsUnit (R h x)) (hy : IsUnit (R h y)) :
    K x y z =
      cubicBad m ((L h x).val.gcd m) ((L h y).val.gcd m) ((L h z).val.gcd m) *
      K3 (((m:ZMod n)⁻¹)^3 * R h (x*y*z)) := by
  obtain ⟨a,b,ha,hb,hr⟩ := rotation h
  have he : (a*L h x)*(a*L h y)*(a*L h z) = 0 := by
    rw [show (a*L h x)*(a*L h y)*(a*L h z) = a^3*L h (x*y*z) by
      simp only [map_mul]; ring,ht,mul_zero]
  rw [K_crt hr,cubic_bad_exact hs he,gcd_unit ha,gcd_unit ha,gcd_unit ha,
    K_eq_K3 (hb.mul hx) (hb.mul hy),cubic_rot_right hr,map_mul,map_mul]
  exact congrArg (fun w : ZMod n =>
    cubicBad m ((L h x).val.gcd m) ((L h y).val.gcd m) ((L h z).val.gcd m) * K3 w)
      (by ring)

theorem cubic_key_cover (q i j k : ℕ) :
    (i*j*k).gcd q ∣ i.gcd q * j.gcd q * k.gcd q := by
  rw [Nat.gcd_comm (i*j*k),Nat.gcd_comm i,Nat.gcd_comm j,Nat.gcd_comm k]
  exact (gcd_mul_dvd_mul_gcd q (i*j) k).trans
    (mul_dvd_mul (gcd_mul_dvd_mul_gcd q i j) dvd_rfl)

theorem cubic_exact_mask {d m e t : ℕ} (he : 0 < e) (hd : e ∣ d) :
    (e*t).gcd (d*m) = e ↔ t.Coprime (d/e) ∧ t.Coprime m := by
  obtain ⟨s,rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ he,Nat.mul_assoc e s m,Nat.gcd_mul_left,
    ← Nat.coprime_mul_iff_right,Nat.coprime_iff_gcd_eq_one]
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_left he (h.trans (mul_one e).symm),
    fun h => by rw [h,mul_one]⟩

omit [NeZero m] [NeZero n] in
theorem cubic_factor_unit (h : m.Coprime n) {u : ℕ} (hu : u.gcd (m*n) = m) :
    u.Coprime n := by
  have he := congrArg (fun t => t.gcd n) hu
  change (u.gcd (m*n)).gcd n = m.gcd n at he
  rw [Nat.gcd_assoc,Nat.gcd_eq_right (dvd_mul_left n m),h.gcd_eq_one] at he
  exact he

omit [NeZero m] [NeZero n] in
theorem cubic_projection_cast (h : m.Coprime n) (i : ℕ) (hi : i.Coprime n) :
    (L h (i:ZMod (m*n))).val.gcd m = i.gcd (m*n) := by
  rw [map_natCast,ZMod.val_natCast,← Nat.gcd_rec,Nat.gcd_comm m,h.gcd_mul,
    hi.gcd_eq_one,mul_one]

omit [NeZero m] [NeZero n] in
theorem cubic_rotated_fraction (h : m.Coprime n) (a : ℤ) (b f : ℕ)
    (hc : (b*f).Coprime (m*n)) :
    ((m:ZMod n)⁻¹)^3 * R h ((a:ZMod (m*n))*((b*f:ℕ):ZMod (m*n))⁻¹) =
      (a:ZMod n)*((b*(f*m^3):ℕ):ZMod n)⁻¹ := by
  have hd := (ZMod.isUnit_iff_coprime m n).mpr h
  have hv := congrArg (R h) (ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hc))
  rw [map_mul,map_natCast,map_one] at hv
  have he : ((b*(f*m^3):ℕ):ZMod n)⁻¹ =
      ((m:ZMod n)⁻¹)^3*R h (((b*f:ℕ):ZMod (m*n))⁻¹) := by
    apply ZMod.inv_eq_of_mul_eq_one
    rw [← Nat.mul_assoc b f,Nat.cast_mul (b*f),Nat.cast_pow,mul_comm (((m:ZMod n)⁻¹)^3),
      mul_mul_mul_comm,hv,← mul_pow,ZMod.mul_inv_of_unit _ hd,one_pow,one_mul]
  rw [map_mul,map_intCast,he,mul_left_comm]

set_option maxHeartbeats 600000 in
theorem cubic_actual_split (h : m.Coprime n) (hs : Squarefree m)
    (a : ℤ) (b f i j k : ℕ) (hc : (a.natAbs*(b*f)).Coprime (m*n))
    (hg : (i*j*k).gcd (m*n) = m) :
    K (i:ZMod (m*n)) (j:ZMod (m*n))
      (((a:ZMod (m*n))*((b*f:ℕ):ZMod (m*n))⁻¹)*(k:ZMod (m*n))) =
      cubicBad m (i.gcd (m*n)) (j.gcd (m*n)) (k.gcd (m*n)) *
        K3 ((a:ZMod n)*((i*j*k:ℕ):ZMod n)*((b*(f*m^3):ℕ):ZMod n)⁻¹) := by
  let u := (a:ZMod (m*n))*((b*f:ℕ):ZMod (m*n))⁻¹
  obtain ⟨ha,hbf⟩ := Nat.coprime_mul_iff_left.mp hc
  have hu : IsUnit u := by
    have hx : IsUnit (a:ZMod (m*n)) := by
      rw [ZMod.isUnit_intCast_iff_isCoprime,isCoprime_comm,
        Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
      exact ha
    exact hx.mul (IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _
      ((ZMod.isUnit_iff_coprime _ _).mpr hbf)))
  have hz : m ∣ i*j*k := hg ▸ Nat.gcd_dvd_left (i*j*k) (m*n)
  obtain ⟨hij,hk⟩ := Nat.coprime_mul_iff_left.mp (cubic_factor_unit h hg)
  obtain ⟨hi,hj⟩ := Nat.coprime_mul_iff_left.mp hij
  have ht : L h ((i:ZMod (m*n))*(j:ZMod (m*n))*(u*(k:ZMod (m*n)))) = 0 := by
    have he : ((i*j*k:ℕ):ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hz
    rw [mul_left_comm _ u,← Nat.cast_mul,← Nat.cast_mul,map_mul (L h) u,
      map_natCast,he,mul_zero]
  have hx : IsUnit (R h (i:ZMod (m*n))) := by
    rw [map_natCast]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hi
  have hy : IsUnit (R h (j:ZMod (m*n))) := by
    rw [map_natCast]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hj
  rw [cubic_kernel_split h hs _ _ _ ht hx hy,map_mul (L h) u,
    gcd_unit (hu.map (L h)),cubic_projection_cast h _ hi,
    cubic_projection_cast h _ hj,cubic_projection_cast h _ hk]
  have hv : ((m:ZMod n)⁻¹)^3 * R h u = (a:ZMod n)*((b*(f*m^3):ℕ):ZMod n)⁻¹ :=
    cubic_rotated_fraction h a b f hbf
  have he : ((m:ZMod n)⁻¹)^3 *
      R h ((i:ZMod (m*n))*(j:ZMod (m*n))*(u*(k:ZMod (m*n)))) =
        (a:ZMod n)*((i*j*k:ℕ):ZMod n)*((b*(f*m^3):ℕ):ZMod n)⁻¹ := by
    rw [mul_left_comm _ u,map_mul (R h) u,← mul_assoc,hv,
      ← Nat.cast_mul,← Nat.cast_mul,map_natCast,mul_right_comm]
  rw [he]

def cubicEnvelope (Q U T L J : ℝ) : ℝ :=
  Q^2*U*T*(U+T*(U/L+J))

set_option maxHeartbeats 750000 in
theorem cubic_contract {d E F q u t l j Q U T L J : ℝ}
    (hd : 1 ≤ d) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hq : 0 ≤ q) (hu : 0 ≤ u) (ht : 0 ≤ t) (hl : 0 < l) (hj : 0 ≤ j) (hL : 0 < L)
    (h₁ : F ≤ d) (h₂ : E ≤ d^2) (h₃ : q ≤ Q) (h₄ : E*u ≤ U)
    (h₅ : d*(q*(F*t)) ≤ Q*T) (h₆ : L ≤ d^2*l) (h₇ : j ≤ J) :
    (E*F)^2*cubicEnvelope q u t l j ≤ cubicEnvelope Q U T L J := by
  let B := q*(F*t)
  have hd' : 0 ≤ d := by linarith
  have hB : 0 ≤ B := by unfold B; positivity
  have hQ := hq.trans h₃
  have hU := (mul_nonneg hE hu).trans h₄
  have hA : 0 ≤ Q*T := (mul_nonneg hd' hB).trans h₅
  have hb : d^2*B^2 ≤ (Q*T)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h₅ _
  have ha : (E*u)^2 ≤ U^2 := pow_le_pow_left₀ (by positivity) h₄ _
  have hc : B^2/l ≤ (Q*T)^2/L := by
    apply (div_le_div_iff₀ hl hL).mpr
    apply (mul_le_mul_of_nonneg_left h₆ (sq_nonneg B)).trans
    rw [← mul_assoc,mul_comm (B^2)]
    exact mul_le_mul_of_nonneg_right hb hl.le
  have hx : F*B ≤ Q*T := (mul_le_mul_of_nonneg_right h₁ hB).trans h₅
  have hy : E*B^2 ≤ (Q*T)^2 := (mul_le_mul_of_nonneg_right h₂ (sq_nonneg B)).trans hb
  calc
    _ = q*(F*B)*(E*u)^2 + ((B^2/l)*(E*u)^2 + (E*B^2)*(E*u)*j) := by
      unfold cubicEnvelope B
      ring
    _ ≤ Q*(Q*T)*U^2 + (((Q*T)^2/L)*U^2 + (Q*T)^2*U*J) := by
      exact add_le_add (mul_le_mul (mul_le_mul h₃ hx (by positivity) hQ) ha
        (by positivity) (mul_nonneg hQ hA)) (add_le_add
          (mul_le_mul hc ha (by positivity) (by positivity))
          (mul_le_mul (mul_le_mul hy h₄ (by positivity) (by positivity))
            h₇ hj (by positivity)))
    _ = _ := by unfold cubicEnvelope; ring

theorem cubic_contract_axes {a b E F q u t q₀ r₀ r Q U T Q₀ R₀ R : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hq : 0 ≤ q) (hu : 0 ≤ u) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hql : 0 < q₀) (hrl : 0 < r₀) (hQl : 0 < Q₀) (hRl : 0 < R₀)
    (h₁ : F ≤ a*b) (h₂ : E ≤ (a*b)^2) (h₃ : a*q ≤ Q) (h₄ : E*u ≤ U)
    (h₅ : b*(F*t) ≤ T) (h₆ : Q₀ ≤ a*q₀) (h₇ : R₀ ≤ b*r₀) (h₈ : b*r ≤ R) :
    (E*F)^2*cubicEnvelope q u t √(q₀*r₀*r₀) √(q*r*r) ≤
      cubicEnvelope Q U T √(Q₀*R₀*R₀) √(Q*R*R) := by
  have hd := one_le_mul_of_one_le_of_one_le ha hb
  have hq' := (le_mul_of_one_le_left hq ha).trans h₃
  have hr' := (le_mul_of_one_le_left hr hb).trans h₈
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  apply cubic_contract hd hE hF hq hu ht (by positivity) (sqrt_nonneg _) (by positivity)
    h₁ h₂ hq' h₄
  · rw [mul_mul_mul_comm]
    exact mul_le_mul h₃ h₅ (by positivity) (hq.trans hq')
  · have hsq : Q₀*R₀*R₀ ≤ (a*b)^2*(q₀*r₀*r₀) := by
      calc
        _ ≤ (a*q₀)*(b*r₀)*(b*r₀) := by gcongr
        _ ≤ a*((a*q₀)*(b*r₀)*(b*r₀)) := le_mul_of_one_le_left (by positivity) ha
        _ = _ := by ring
    have h := sqrt_le_sqrt hsq
    rw [sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hd (by decide))
      (sqrt_nonneg _))
  exact sqrt_le_sqrt (mul_le_mul
    (mul_le_mul hq' hr' hr (hq.trans hq')) hr' hr (mul_nonneg (hq.trans hq') (hr.trans hr')))

theorem cubic_bad_payment {d E F B J C : ℝ} {w z : ℂ}
    (hd : 0 < d) (hc : 0 ≤ C) (hw : ‖w‖*d ≤ E*F) (hz : ‖z‖^2 ≤ C*B)
    (h : (E*F)^2 * B ≤ J) :
    ‖w*(d:ℂ)⁻¹*z‖ ≤ √(C*J)/d^2 := by
  apply (le_div_iff₀ (by positivity)).mpr
  apply Real.le_sqrt_of_sq_le
  rw [norm_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,
    show ‖w‖*d⁻¹*‖z‖*d^2 = (‖w‖*d)*‖z‖ by field_simp,mul_pow]
  have he := mul_le_mul (pow_le_pow_left₀ (by positivity) hw 2)
    hz (sq_nonneg _) (sq_nonneg _)
  rw [mul_left_comm] at he
  exact he.trans (mul_le_mul_of_nonneg_left h hc)

abbrev CubicKey := ℕ × ℕ × ℕ × ℕ

def cubicKeys (d : ℕ) : Finset CubicKey :=
  d.divisors ×ˢ (d.divisors ×ˢ (d.divisors ×ˢ d.divisors))

theorem cubic_key_budget :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : Finset ℕ} {S : ℕ → Finset CubicKey}
      {W : ℕ → CubicKey → ℂ} {B : ℝ}, 0 ≤ B →
      (∀ d ∈ A, 0 < d) → (∀ d ∈ A, S d ⊆ cubicKeys d) →
      (∀ d ∈ A, ∀ x ∈ S d, ‖W d x‖ ≤ B/(d:ℝ)^2) →
        ‖∑ d ∈ A, ∑ x ∈ S d, W d x‖ ≤ C*B := by
  obtain ⟨D,hD,hd⟩ := divisor_bound (1/8) (by norm_num)
  let g := fun d : ℕ => (d:ℝ)^(-3/2:ℝ)
  have hg : Summable g := Real.summable_nat_rpow.mpr (by norm_num : (-3/2:ℝ) < -1)
  have hn (d : ℕ) : 0 ≤ g d := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hg' : 0 ≤ ∑' d, g d := tsum_nonneg hn
  refine ⟨D^4*((∑' d, g d)+1),by positivity,?_⟩
  intro A S W B hB hA hS hW
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=D^4*(∑ d ∈ A, g d)*B)
  · rw [mul_sum,sum_mul]
    refine sum_le_sum fun d h => ?_
    have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr (hA d h)
    have hc : (S d).card ≤ d.divisors.card^4 := by
      apply (card_le_card (hS d h)).trans_eq
      simp only [cubicKeys,card_product]
      ring
    have hu : ((S d).card:ℝ) ≤ (D*(d:ℝ)^(1/8:ℝ))^4 := by
      apply (Nat.cast_le.mpr hc).trans
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) (hd _ (hA d h)) _
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum fun x hx => hW d h x hx).trans
    rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ B/(d:ℝ)^2)).trans_eq
    rw [mul_pow,← Real.rpow_mul_natCast hp.le]
    have he : (d:ℝ)^((1/8:ℝ)*(↑(4:ℕ):ℝ)) = g d * (d:ℝ)^2 := by
      unfold g
      rw [← Real.rpow_natCast (d:ℝ) 2,← Real.rpow_add hp]
      norm_num
    rw [he]
    field_simp
  have hsum : (∑ d ∈ A, g d) ≤ (∑' d, g d)+1 :=
    (hg.sum_le_tsum A (fun d _ => hn d)).trans (le_add_of_nonneg_right zero_le_one)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity)) hB

end
end MaynardReduction.FactorRow
