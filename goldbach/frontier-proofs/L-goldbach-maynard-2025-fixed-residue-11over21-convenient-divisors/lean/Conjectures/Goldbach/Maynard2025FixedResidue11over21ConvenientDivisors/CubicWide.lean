import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.CubicLane
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Powers

/- Sections 19 and 20. A fixed factor d can contain repeated primes.
After CRT freeze only the residues of b and the third frequency.
The first two additive phases enter the free pair weight and the
third enters the free coefficient depending on both moduli. -/
namespace MaynardReduction.FactorRow
open Finset Real Dwork.Tau Dwork.Tau.CRT
open scoped Classical BigOperators
noncomputable section

variable {n d : ℕ} [NeZero n] [NeZero d]

theorem cubic_rot_left {h : d.Coprime n} {x : ZMod d} {y : ZMod n}
    (hr : Rotation h x y) : x = (n:ZMod d)⁻¹ := by
  exact (ZMod.inv_eq_of_mul_eq_one _ _ _ ((mul_comm _ x).trans (cubic_rot hr))).symm

theorem cubic_kernel_component {m q : ℕ}
    (ρ : ZMod q →+* ZMod n) (h : m.Coprime n) (a : ℤ) (f b i j k : ℕ)
    (hc : (b*f).Coprime q) :
    K ((m:ZMod n)⁻¹*ρ (i:ZMod q)) ((m:ZMod n)⁻¹*ρ (j:ZMod q))
        ((m:ZMod n)⁻¹*ρ (((a:ZMod q)*((b*f:ℕ):ZMod q)⁻¹)*(k:ZMod q))) =
      cubicRawKernel a (f*m^3) n b i j k := by
  have hm := (ZMod.isUnit_iff_coprime _ _).mpr h
  have hu := IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ hm)
  have hv := congrArg ρ (ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hc))
  rw [map_mul,map_natCast,map_one] at hv
  have he : ((b*(f*m^3):ℕ):ZMod n)⁻¹ =
      ((m:ZMod n)⁻¹)^3*ρ (((b*f:ℕ):ZMod q)⁻¹) := by
    apply ZMod.inv_eq_of_mul_eq_one
    rw [← Nat.mul_assoc b f,Nat.cast_mul (b*f),Nat.cast_pow,mul_comm (((m:ZMod n)⁻¹)^3),
      mul_mul_mul_comm,hv,← mul_pow,ZMod.mul_inv_of_unit _ hm,one_pow,one_mul]
  rw [cubic_signed_shift hu hu,cubicRawKernel,dite_eq_left (NeZero.ne n),he]
  simp only [map_natCast,map_mul,map_intCast]
  exact congrArg (K (i:ZMod n) (j:ZMod n)) (by ring)

theorem cubic_kernel_crt (h : d.Coprime n) (a : ℤ) (f b i j k : ℕ)
    (hc : (b*f).Coprime (d*n)) :
    cubicRawKernel a f (d*n) b i j k =
      cubicRawKernel a (f*n^3) d b i j k * cubicRawKernel a (f*d^3) n b i j k := by
  obtain ⟨x,y,_,_,hr⟩ := rotation h
  rw [cubicRawKernel,dite_eq_left (NeZero.ne (d*n)),K_crt hr,
    cubic_rot_left hr,cubic_rot_right hr,cubic_kernel_component (L h) h.symm _ _ _ _ _ _ hc,
    cubic_kernel_component (R h) h _ _ _ _ _ _ hc]

abbrev CubicFrozen (d : ℕ) := ZMod d × ZMod d × (ZMod d)ˣ × (ZMod d)ˣ

def cubicFrozenQ (a : ℤ) (z : CubicFrozen d) (q r : ℕ) :=
  Dwork.Tau.phase (((a:ZMod d)*(z.1*((q*r:ℕ):ZMod d)^3)⁻¹)*z.2.1 *
    ((z.2.2.1*z.2.2.2)⁻¹).val)

def cubicFrozenP (z : CubicFrozen d) (p : ℕ × ℕ) :=
  Dwork.Tau.phase ((p.1:ZMod d)*z.2.2.1.val + (p.2:ZMod d)*z.2.2.2.val)

theorem cubic_frozen_sum (a : ℤ) (q r b i j k : ℕ) :
    cubicRawKernel a ((q*r)^3) d b i j k =
      ∑ z : CubicFrozen d, if (b:ZMod d) = z.1 ∧ (k:ZMod d) = z.2.1 then
        cubicFrozenQ a z q r*cubicFrozenP z (i,j) else 0 := by
  have he : (∑ p : (ZMod d)ˣ × (ZMod d)ˣ,
      cubicFrozenQ a ((b:ZMod d),(k:ZMod d),p) q r*cubicFrozenP
        ((b:ZMod d),(k:ZMod d),p) (i,j)) =
      ∑ z : CubicFrozen d, if (b:ZMod d) = z.1 ∧ (k:ZMod d) = z.2.1 then
        cubicFrozenQ a z q r*cubicFrozenP z (i,j) else 0 := by
    rw [← sum_filter]
    refine sum_bij (fun p _ => ((b:ZMod d),(k:ZMod d),p)) ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun p _ => mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩
    · exact fun p _ q _ h => congrArg (fun z : CubicFrozen d => z.2.2) h
    rintro ⟨β,κ,p⟩ hp
    obtain ⟨rfl,rfl⟩ : (b:ZMod d) = β ∧ (k:ZMod d) = κ := (mem_filter.mp hp).2
    exact ⟨p,mem_univ _,rfl⟩
  rw [cubicRawKernel,dite_eq_left (NeZero.ne d),K,← he,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [phase_add,cubicFrozenQ,cubicFrozenP,Nat.cast_mul,Nat.cast_pow,mul_comm]

def cubicWide (d : ℕ) (a : ℤ) (Q R : ℕ) (A I B K : Finset ℕ) (P : Finset (ℕ × ℕ))
    (c : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (V : ℕ → ℕ × ℕ → ℂ) (F G W : CubicWeight) :=
  ∑ z ∈ cubicRawSet a (d^3) A I B K P,
    ((Q*R:ℕ):ℂ)⁻¹*c z.1 z.2.1.1 * α z.2.1.2.1 * V z.1 z.2.2 *
      cubicRawKernel a 1 (d*(z.1*z.2.1.1)) z.2.1.2.1 z.2.2.1 z.2.2.2 z.2.1.2.2 *
        (F z.1 z.2.1.1 z.2.2.1*G z.1 z.2.1.1 z.2.2.2*W z.1 z.2.1.1 z.2.1.2.2)

def cubicFrozenSet (d : ℕ) (A : Finset ℕ) (b : ZMod d) : Finset ℕ :=
  A.filter fun x : ℕ => (x:ZMod d) = b

def cubicFrozenCoeff (a : ℤ) (z : CubicFrozen d) (c : ℕ → ℕ → ℂ) (q r : ℕ) :=
  c q r * cubicFrozenQ a z q r

def cubicFrozenPair (z : CubicFrozen d) (V : ℕ → ℕ × ℕ → ℂ) (q : ℕ) (p : ℕ × ℕ) :=
  V q p * cubicFrozenP z p

set_option maxHeartbeats 800000 in
theorem cubic_wide_eq (a : ℤ) (Q R : ℕ) (A I B K : Finset ℕ) (P : Finset (ℕ × ℕ))
    (c : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (V : ℕ → ℕ × ℕ → ℂ) (F G W : CubicWeight)
    (hB : ∀ b ∈ B, b.Coprime d) :
    cubicWide d a Q R A I B K P c α V F G W =
      ∑ x : CubicFrozen d,
        cubicWeighted a (d^3) Q R A I (cubicFrozenSet d B x.1) (cubicFrozenSet d K x.2.1)
          P (cubicFrozenCoeff a x c) α (cubicFrozenPair x V) F G W := by
  have he (x : CubicFrozen d) :
      cubicRawSet a (d^3) A I (cubicFrozenSet d B x.1) (cubicFrozenSet d K x.2.1) P =
      (cubicRawSet a (d^3) A I B K P).filter
        (fun z => (z.2.1.2.1:ZMod d) = x.1 ∧ (z.2.1.2.2:ZMod d) = x.2.1) := by
    ext z
    refine Iff.trans ?_ (Finset.mem_filter).symm
    simp only [cubicRawSet,cubicFrozenSet,mem_filter,mem_product]
    tauto
  unfold cubicWeighted cubicWide
  simp_rw [he,sum_filter (s:=cubicRawSet a (d^3) A I B K P)]
  rw [sum_comm (s:=univ (α:=CubicFrozen d))]
  refine sum_congr rfl ?_
  rintro ⟨q,⟨r,b,k⟩,i,j⟩ hz
  simp only [cubicRawSet,mem_filter,mem_product] at hz
  obtain ⟨⟨_,⟨_,hb,_⟩,_⟩,hs,hc⟩ := hz
  have : NeZero (q*r) := ⟨hs.ne_zero⟩
  obtain ⟨hx,hy⟩ := Nat.coprime_mul_iff_left.mp hc
  have hd : d.Coprime (q*r) :=
    (Nat.coprime_pow_left_iff (by decide : 0 < 3) _ _).mp (Nat.coprime_mul_iff_left.mp hx).2
  have hu : (b*1).Coprime (d*(q*r)) := by rw [mul_one]; exact (hB b hb).mul_right hy
  dsimp only
  rw [cubic_kernel_crt hd a 1 b i j k hu,one_mul,one_mul,cubic_frozen_sum,sum_mul,mul_sum,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  split
  · unfold cubicRawValue cubicFrozenCoeff cubicFrozenPair
    ring
  simp

theorem cubic_frozen_card (d : ℕ) [NeZero d] :
    (Fintype.card (CubicFrozen d):ℝ) ≤ (d:ℝ)^4 := by
  simp only [CubicFrozen,Fintype.card_prod,ZMod.card,ZMod.card_units_eq_totient,Nat.cast_mul]
  have ht : (d.totient:ℝ) ≤ d := Nat.cast_le.mpr (Nat.totient_le d)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul ht ht
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg d)) (Nat.cast_nonneg d)).trans_eq
  ring

set_option maxHeartbeats 1600000 in
theorem cubic_wide_bound_of_prime (hp : cubicPrimePoint) (hB : cubicPrimeTwist)
    {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q₀ Q R₀ R M H₁ H₂ H : ℕ},
      0 < Q₀ → Q₀ ≤ Q → 0 < R₀ → R₀ ≤ R → 0 < M →
      ∀ {d : ℕ} [NeZero d] {a : ℤ} {A I B K : Finset ℕ} {P : Finset (ℕ × ℕ)}
        {c : ℕ → ℕ → ℂ} {α : ℕ → ℂ} {V : ℕ → ℕ × ℕ → ℂ},
        A ⊆ Icc Q₀ Q → I ⊆ Icc R₀ R → B ⊆ Icc 1 M → K ⊆ Icc 1 H →
        P ⊆ Icc 1 H₁ ×ˢ Icc 1 H₂ → (∀ b ∈ B, b.Coprime d) →
        (∀ q ∈ A, ∀ p ∈ P, ‖V q p‖ ≤ 1) →
        (∀ q ∈ A, ∀ r ∈ I, ‖c q r‖ ≤ 1) → (∀ b ∈ B, ‖α b‖ ≤ 1) →
        ∀ {F G W : CubicWeight} {D E L : ℕ → ℝ},
        CubicVariation A I H₁ F D → CubicVariation A I H₂ G E →
        CubicVariation A I H W L →
        ‖cubicWide d a Q R A I B K P c α V F G W‖ ≤ (d:ℝ)^4 *
          ((∑ i ∈ Icc 1 H₁, D i)*(∑ j ∈ Icc 1 H₂, E j)*(∑ k ∈ Icc 1 H, L k) *
            √(C*(cubicSize Q R M H₁ H₂ H:ℝ)^e*cubicBudget Q₀ Q R₀ R M H₁ H₂ H)) := by
  obtain ⟨C,hC,h⟩ := cubic_weighted_bound_of_prime hp hB he
  refine ⟨C,hC,?_⟩
  intro Q₀ Q R₀ R M H₁ H₂ H hQ hq hR hr hM d _ a A I B K P c α V hA hI hB' hK hP hb
    hV hc hα F G W D E L hF hG hW
  have hD := sum_nonneg (s:=Icc 1 H₁) (fun i hi => (hF i hi).1.le)
  have hE := sum_nonneg (s:=Icc 1 H₂) (fun i hi => (hG i hi).1.le)
  have hL := sum_nonneg (s:=Icc 1 H) (fun i hi => (hW i hi).1.le)
  have hpay : 0 ≤
      ((∑ i ∈ Icc 1 H₁, D i)*(∑ j ∈ Icc 1 H₂, E j)*(∑ k ∈ Icc 1 H, L k) *
        √(C*(cubicSize Q R M H₁ H₂ H:ℝ)^e*cubicBudget Q₀ Q R₀ R M H₁ H₂ H)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hD hE) hL) (sqrt_nonneg _)
  rw [cubic_wide_eq a Q R A I B K P c α V F G W hb]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (cubic_frozen_card d) hpay)
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun x _ => ?_
  apply h hQ hq hR hr hM hA hI ((filter_subset _ _).trans hB')
    ((filter_subset _ _).trans hK) hP _ _ _ hF hG hW
  · intro q uq p up
    rw [cubicFrozenPair,norm_mul,cubicFrozenP,Dwork.Tau.norm_phase,mul_one]
    exact hV q uq p up
  · intro q uq r ur
    rw [cubicFrozenCoeff,norm_mul,cubicFrozenQ,Dwork.Tau.norm_phase,mul_one]
    exact hc q uq r ur
  exact fun b hb => hα b (mem_filter.mp hb).1

def cubicSigns : Finset ℤ := {-1,1}

def cubicModes (n H : ℕ) [NeZero n] :=
  univ.filter fun k : ZMod n => k ≠ 0 ∧ cubicLow H k

def cubicFreq (n : ℕ) (s : ℤ) (i : ℕ) := (s:ZMod n)*(i:ZMod n)

omit [NeZero n] in
theorem cubic_sign_unit {s : ℤ} (hs : s ∈ cubicSigns) : IsUnit (s:ZMod n) := by
  simp only [cubicSigns,mem_insert,mem_singleton] at hs
  rcases hs with rfl | rfl <;> simp

theorem cubic_sign_abs {s : ℤ} (hs : s ∈ cubicSigns) : |(s:ℝ)| = 1 := by
  simp only [cubicSigns,mem_insert,mem_singleton] at hs
  rcases hs with rfl | rfl <;> norm_num

omit [NeZero n] in
theorem cubic_low_iff (H : ℕ) (k : ZMod n) :
    cubicLow H k ↔ k.valMinAbs.natAbs ≤ H := by
  rw [cubicLow,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast,
    ZMod.natAbs_valMinAbs_neg,Nat.cast_le]

theorem cubic_freq_lift {H : ℕ} (hH : 2*H < n) {s : ℤ} {i : ℕ}
    (hs : s ∈ cubicSigns) (hi : i ∈ Icc 1 H) :
    (cubicFreq n s i).valMinAbs = s*(i:ℤ) := by
  apply (ZMod.valMinAbs_spec _ _).mpr
  refine ⟨by rw [cubicFreq,Int.cast_mul,Int.cast_natCast],?_⟩
  have hu := (mem_Icc.mp hi).2
  simp only [cubicSigns,mem_insert,mem_singleton] at hs
  rcases hs with rfl | rfl <;> constructor <;> omega

theorem cubic_sum_modes {H : ℕ} (hH : 2*H < n) (F : ZMod n → ℂ) :
    (∑ k ∈ cubicModes n H, F k) =
      ∑ s ∈ cubicSigns, ∑ i ∈ Icc 1 H, F (cubicFreq n s i) := by
  let T := cubicSigns ×ˢ Icc 1 H
  let f := fun p : ℤ × ℕ => cubicFreq n p.1 p.2
  have hi (p : ℤ × ℕ) (hp : p ∈ T) : (f p).valMinAbs = p.1*(p.2:ℤ) :=
    cubic_freq_lift hH (mem_product.mp hp).1 (mem_product.mp hp).2
  have hu (p : ℤ × ℕ) (hp : p ∈ T) : (f p).valMinAbs.natAbs = p.2 := by
    rw [hi p hp,Int.natAbs_mul,Int.natAbs_natCast]
    have hs := (mem_product.mp hp).1
    simp only [cubicSigns,mem_insert,mem_singleton] at hs
    rcases hs with h | h <;> simp [h]
  symm
  apply Eq.trans (b:=∑ p ∈ T, F (f p))
  · rw [show T = cubicSigns ×ˢ Icc 1 H from rfl,sum_product]
  refine sum_bij (fun p _ => f p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    obtain ⟨hl,hp'⟩ := mem_Icc.mp (mem_product.mp hp).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_,(cubic_low_iff _ _).mpr ((hu p hp).le.trans hp')⟩
    intro h
    have hv := hu p hp
    rw [h,ZMod.valMinAbs_zero,Int.natAbs_zero] at hv
    omega
  · intro p hp q hq h
    have h₂ := (hu p hp).symm.trans ((congrArg
      (fun k : ZMod n => k.valMinAbs.natAbs) h).trans (hu q hq))
    have h₁ := (hi p hp).symm.trans ((congrArg ZMod.valMinAbs h).trans (hi q hq))
    have hpos := (mem_Icc.mp (mem_product.mp hp).2).1
    rw [← h₂] at h₁
    exact Prod.ext (mul_right_cancel₀ (by omega : (p.2:ℤ) ≠ 0) h₁) h₂
  intro k hk
  obtain ⟨_,hne,hb⟩ := mem_filter.mp hk
  have hn := mt (ZMod.valMinAbs_eq_zero k).mp hne
  have ha : k.valMinAbs.natAbs ∈ Icc 1 H :=
    mem_Icc.mpr ⟨Int.natAbs_pos.mpr hn,(cubic_low_iff H k).mp hb⟩
  rcases lt_or_ge k.valMinAbs 0 with h | h
  · have hs : (-1:ℤ) ∈ cubicSigns := by simp [cubicSigns]
    refine ⟨(-1,k.valMinAbs.natAbs),mem_product.mpr ⟨hs,ha⟩,ZMod.valMinAbs_inj.mp ?_⟩
    exact (cubic_freq_lift hH hs ha).trans (by omega)
  have hs : (1:ℤ) ∈ cubicSigns := by simp [cubicSigns]
  refine ⟨(1,k.valMinAbs.natAbs),mem_product.mpr ⟨hs,ha⟩,ZMod.valMinAbs_inj.mp ?_⟩
  exact (cubic_freq_lift hH hs ha).trans (by omega)

theorem cubic_truncation_signed (a : ZMod n) {H₁ H₂ H₃ : ℕ}
    (h₁ : 2*H₁ < n) (h₂ : 2*H₂ < n) (h₃ : 2*H₃ < n) (F G W : ZMod n → ℂ) :
    cubicTruncation a H₁ H₂ H₃ F G W =
      ∑ s ∈ cubicSigns, ∑ t ∈ cubicSigns, ∑ u ∈ cubicSigns,
        ∑ i ∈ Icc 1 H₁, ∑ j ∈ Icc 1 H₂, ∑ k ∈ Icc 1 H₃,
          cubicDual a F G W (cubicFreq n s i,cubicFreq n t j,cubicFreq n u k) := by
  have hs : ((univ.filter (fun p : ZMod n × ZMod n × ZMod n =>
      p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0)).filter (fun p =>
      cubicLow H₁ p.1 ∧ cubicLow H₂ p.2.1 ∧ cubicLow H₃ p.2.2)) =
      cubicModes n H₁ ×ˢ (cubicModes n H₂ ×ˢ cubicModes n H₃) := by
    ext p
    simp only [cubicModes,mem_filter,mem_univ,true_and,mem_product]
    tauto
  rw [cubicTruncation,← sum_filter,hs]
  simp only [sum_product]
  rw [cubic_sum_modes h₁]
  refine sum_congr rfl fun _ _ => ?_
  simp_rw [cubic_sum_modes h₂]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  simp_rw [cubic_sum_modes h₃,sum_comm (s:=Icc 1 H₂) (t:=cubicSigns)]
  rw [sum_comm]

theorem cubic_sign_kernel (a : ℤ) (b i j k : ℕ) {s t u : ℤ}
    (hs : s ∈ cubicSigns) (ht : t ∈ cubicSigns) :
    K (cubicFreq n s i) (cubicFreq n t j)
      (cubicFreq n u k*((a:ZMod n)*(b:ZMod n)⁻¹)) =
      cubicRawKernel (s*t*u*a) 1 n b i j k := by
  rw [cubicFreq,cubicFreq,cubicFreq,cubic_signed_shift (cubic_sign_unit hs)
    (cubic_sign_unit ht),cubicRawKernel,dite_eq_left (NeZero.ne n),Nat.mul_one]
  apply congrArg (K (i:ZMod n) (j:ZMod n))
  push_cast
  ring


theorem cubic_multiplier_step {D : ℕ} (hD : 0 < D) {σ : ℤ}
    (hσ : σ ∈ cubicSigns) (i : ℕ) :
    ‖cubicMultiplier D (cubicFreq n σ i) -
      cubicMultiplier D (cubicFreq n σ (i+1))‖ ≤ 2*Real.pi*D/n := by
  rw [cubicMultiplier,cubicMultiplier,← mul_sub,norm_mul,norm_inv,Complex.norm_natCast,
    inv_mul_le_iff₀ (Nat.cast_pos.mpr hD),← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _j ∈ range D, 2*Real.pi*D/n)
  · refine sum_le_sum fun j hj => ?_
    rw [mul_comm (j:ZMod n),mul_comm (j:ZMod n)]
    exact (cubic_phase_step σ (cubic_sign_abs hσ) i j).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (mem_range.mp hj).le) (by positivity)) (by positivity))
  rw [sum_const,card_range,nsmul_eq_mul]

theorem cubic_blurred_step {A : Finset ℕ} {N D : ℕ} (hA : A ⊆ Icc 1 N)
    {F : ℕ → ℂ} (hF : ∀ i ∈ A, ‖F i‖ ≤ 1) (hD : 0 < D)
    {σ : ℤ} (hσ : σ ∈ cubicSigns) (i J : ℕ) :
    ‖cubicHat ((cubicBlur D)^[J] (cubicResidue A F)) (cubicFreq n σ i) -
      cubicHat ((cubicBlur D)^[J] (cubicResidue A F)) (cubicFreq n σ (i+1))‖ ≤
      2*Real.pi*((N:ℝ)/n)*(((N+J*D:ℕ):ℝ)/n) := by
  induction J with
  | zero =>
    rw [Function.iterate_zero_apply,zero_mul,add_zero,mul_assoc _ ((N:ℝ)/n),← sq]
    exact cubic_hat_step hA hF σ (cubic_sign_abs hσ) i
  | succ J ih =>
    let x := cubicFreq n σ i
    let y := cubicFreq n σ (i+1)
    let G := (cubicBlur D)^[J] (cubicResidue A F : ZMod n → ℂ)
    have he : cubicMultiplier D x*cubicHat G x-cubicMultiplier D y*cubicHat G y =
        cubicMultiplier D x*(cubicHat G x-cubicHat G y) +
          (cubicMultiplier D x-cubicMultiplier D y)*cubicHat G y := by ring
    rw [Function.iterate_succ_apply',cubic_blur_hat,cubic_blur_hat,he]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    apply (add_le_add ((mul_le_of_le_one_left (norm_nonneg _)
      (cubic_multiplier_le hD x)).trans ih) (mul_le_mul (cubic_multiplier_step hD hσ i)
        (cubic_blur_majorant hD J _ (cubic_hat_bound hA hF) y)
        (norm_nonneg _) (by positivity))).trans_eq
    push_cast
    simp only [div_eq_mul_inv]
    ring

def cubicWideTransform (d J D : ℕ) (S : Finset ℕ) (F : ℕ → ℂ) (σ : ℤ) : CubicWeight :=
  fun q r i => if hn : d*(q*r) ≠ 0 then
    let _ : NeZero (d*(q*r)) := ⟨hn⟩
    cubicHat ((cubicBlur D)^[J] (cubicResidue S F)) (cubicFreq (d*(q*r)) σ i)
  else 0

theorem cubic_wide_variation {d J D L N : ℕ} {S A I : Finset ℕ}
    (hN : 0 < N) (hS : S ⊆ Icc 1 N) {F : ℕ → ℂ} (hF : ∀ i ∈ S, ‖F i‖ ≤ 1)
    {σ : ℤ} (hσ : σ ∈ cubicSigns) (hD : 0 < D)
    (hL : 0 < L) (h : ∀ q ∈ A, ∀ r ∈ I, L ≤ d*(q*r)) (H : ℕ) :
    CubicVariation A I H (cubicWideTransform d J D S F σ)
      (cubicJumpCost (N+J*D) L H) := by
  intro i _
  constructor
  · unfold cubicJumpCost
    split <;> positivity
  intro q hq r hr
  have hn := h _ hq _ hr
  have : NeZero (d*(q*r)) := ⟨(hL.trans_le hn).ne'⟩
  have h₁ := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) (N+J*D))
    (Nat.cast_pos.mpr hL) (Nat.cast_le.mpr hn)
  have h₂ := (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right N (J*D)))
    (Nat.cast_nonneg (α:=ℝ) (d*(q*r)))).trans h₁
  simp only [cubicJump,cubicJumpCost,cubicWideTransform,dite_eq_left (NeZero.ne (d*(q*r)))]
  split
  · apply (cubic_blurred_step hS hF hD hσ i J).trans
    rw [sq,← mul_assoc (2*Real.pi)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by positivity)) h₁
      (by positivity) (by positivity)
  exact (cubic_blur_majorant hD J _ (cubic_hat_bound hS hF) _).trans h₂

structure CubicColumn where
  S : Finset ℕ
  F : ℕ → ℂ
  N : ℕ
  D : ℕ
  H : ℕ

structure CubicColumn.Fits (X : CubicColumn) (L U : ℕ) (η : ℝ) : Prop where
  pos : 0 < X.N
  width : 0 < X.D
  freq : 0 < X.H
  short : 2*X.H < L
  cut : (U:ℝ)/(2*X.D*X.H) ≤ η
  band : X.S ⊆ Icc 1 X.N
  wt : ∀ i ∈ X.S, ‖X.F i‖ ≤ 1

def CubicColumn.res (X : CubicColumn) (J : ℕ) : ZMod n → ℂ :=
  (cubicBlur X.D)^[J] (cubicResidue X.S X.F)

def CubicColumn.coef (X : CubicColumn) (d J : ℕ) (s : ℤ) : CubicWeight :=
  cubicWideTransform d J X.D X.S X.F s

def CubicColumn.cost (X : CubicColumn) (J L : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 X.H, cubicJumpCost (X.N+J*X.D) L X.H i

def cubicGrid (a : ℤ) (b d q r J : ℕ) (X Y Z : CubicColumn) (s t u : ℤ) :=
  ∑ i ∈ Icc 1 X.H, ∑ j ∈ Icc 1 Y.H, ∑ k ∈ Icc 1 Z.H,
    X.coef d J s q r i*Y.coef d J t q r j*Z.coef d J u q r k*
      cubicRawKernel (s*t*u*a) 1 (d*(q*r)) b i j k

def cubicGridSum (a : ℤ) (b d q r J : ℕ) (X Y Z : CubicColumn) :=
  ∑ s ∈ cubicSigns, ∑ t ∈ cubicSigns, ∑ u ∈ cubicSigns,
    cubicGrid a b d q r J X Y Z s t u

def cubicRowDefect (a : ℤ) (b n J : ℕ) (X Y Z : CubicColumn) :=
  if hn : n ≠ 0 then
    let _ : NeZero n := ⟨hn⟩
    cubicDefect ((a:ZMod n)*(b:ZMod n)⁻¹) (X.res J) (Y.res J) (Z.res J)
  else 0

def cubicLoss (n J : ℕ) (X Y Z : CubicColumn) (η : ℝ) : ℝ :=
  let v := ((X.N:ℝ)/n)*((Y.N:ℝ)/n)*((Z.N:ℝ)/n)
  2*(n:ℝ)^5*η^J*v +
    8*(v*X.H*Y.H*Z.H*(n.divisors.card:ℝ)^3/(n.totient:ℝ))

theorem cubic_sign_budget (V : ℤ → ℤ → ℤ → ℂ) {C : ℝ}
    (h : ∀ s ∈ cubicSigns, ∀ t ∈ cubicSigns, ∀ u ∈ cubicSigns, ‖V s t u‖ ≤ C) :
    ‖∑ s ∈ cubicSigns, ∑ t ∈ cubicSigns, ∑ u ∈ cubicSigns, V s t u‖ ≤ 8*C := by
  apply le_trans (b:=∑ _s ∈ cubicSigns, ∑ _t ∈ cubicSigns, ∑ _u ∈ cubicSigns, C)
  · exact (norm_sum_le _ _).trans (sum_le_sum fun s hs => (norm_sum_le _ _).trans
      (sum_le_sum fun t ht => (norm_sum_le _ _).trans (sum_le_sum (h s hs t ht))))
  simp only [sum_const,nsmul_eq_mul,show cubicSigns.card = 2 by decide]
  push_cast
  exact le_of_eq (by ring)

theorem CubicColumn.Fits.major {X : CubicColumn} {L U : ℕ} {η : ℝ}
    (h : X.Fits L U η) (J : ℕ) (k : ZMod n) :
    ‖cubicHat (X.res J) k‖ ≤ (X.N:ℝ)/n :=
  cubic_blur_majorant h.width J _ (cubic_hat_bound h.band h.wt) k

omit [NeZero n] in
theorem CubicColumn.Fits.tail {X : CubicColumn} {L U : ℕ} {η : ℝ}
    (h : X.Fits L U η) (hn : n ≤ U) :
    (n:ℝ)/(2*X.D*X.H) ≤ η :=
  (div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)).trans h.cut

set_option maxHeartbeats 1200000 in
theorem cubic_row_estimate {a : ℤ} {b d q r J L U : ℕ} {X Y Z : CubicColumn} {η : ℝ}
    (hη : 0 ≤ η) (hX : X.Fits L U η) (hY : Y.Fits L U η) (hZ : Z.Fits L U η)
    (hl : L ≤ d*(q*r)) (hu : d*(q*r) ≤ U)
    (ha : a.natAbs.Coprime (d*(q*r))) (hb : b.Coprime (d*(q*r))) :
    ‖cubicRowDefect a b (d*(q*r)) J X Y Z - cubicGridSum a b d q r J X Y Z‖ ≤
      cubicLoss (d*(q*r)) J X Y Z η := by
  let m := d*(q*r)
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (hX.short.trans_le hl)
  have : NeZero (d*(q*r)) := ⟨hm.ne'⟩
  have ha' : IsUnit (a:ZMod m) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime,isCoprime_comm,
      Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact ha
  have ht := ha'.mul (IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _
    ((ZMod.isUnit_iff_coprime b m).mpr hb)))
  rw [cubicRowDefect,dite_eq_left hm.ne']
  unfold cubicLoss
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (cubicTruncation ((a:ZMod m)*(b:ZMod m)⁻¹) X.H Y.H Z.H
      (X.res J) (Y.res J) (Z.res J)) _).trans
  apply add_le_add
  · exact cubic_truncation_bound ht hX.width hY.width hZ.width
      hX.freq hY.freq hZ.freq hη (hX.tail hu) (hY.tail hu) (hZ.tail hu) J _ _ _
      (cubic_hat_bound hX.band hX.wt) (cubic_hat_bound hY.band hY.wt)
      (cubic_hat_bound hZ.band hZ.wt)
  rw [cubic_truncation_signed _ (hX.short.trans_le hl) (hY.short.trans_le hl)
    (hZ.short.trans_le hl),cubicGridSum]
  simp only [← sum_sub_distrib]
  apply cubic_sign_budget
  intro s hs t ht' u huv
  let F := fun i => cubicHat (X.res J) (cubicFreq m s i)
  let G := fun i => cubicHat (Y.res J) (cubicFreq m t i)
  let W := fun i => cubicHat (Z.res J) (cubicFreq m u i)
  have h := cubic_principal_box (n:=m)
    (cubic_sign_unit hs) (cubic_sign_unit ht') (cubic_sign_unit huv)
    (F:=F) (G:=G) (H:=W) (Subset.rfl : Icc 1 X.H ⊆ Icc 1 X.H)
    (Subset.rfl : Icc 1 Y.H ⊆ Icc 1 Y.H) (Subset.rfl : Icc 1 Z.H ⊆ Icc 1 Z.H)
    (div_nonneg (Nat.cast_nonneg X.N) (Nat.cast_nonneg m))
    (div_nonneg (Nat.cast_nonneg Y.N) (Nat.cast_nonneg m))
    (div_nonneg (Nat.cast_nonneg Z.N) (Nat.cast_nonneg m))
    (fun i _ => hX.major J _) (fun j _ => hY.major J _) (fun k _ => hZ.major J _)
  apply le_trans _ h
  conv_rhs => rw [← norm_neg]
  apply le_of_eq
  apply congrArg norm
  unfold cubicGrid
  simp only [← sum_sub_distrib,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp only [cubicDual,cubicCentered,cubic_sign_kernel a b i j k hs ht',CubicColumn.coef,
    cubicWideTransform,F,G,W]
  simp only [cubicFreq,m,CubicColumn.res,
    dite_eq_left (show d*(q*r) ≠ 0 from hm.ne')]
  ring

def cubicRows (a : ℤ) (d : ℕ) (A I B : Finset ℕ) :=
  (A ×ˢ (I ×ˢ B)).filter fun z =>
    Squarefree (z.1*z.2.1) ∧ (a.natAbs*d^3*z.2.2).Coprime (z.1*z.2.1)

def cubicAP (a : ℤ) (d J : ℕ) (A I B : Finset ℕ)
    (c : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (X Y Z : CubicColumn) :=
  ∑ z ∈ cubicRows a d A I B, c z.1 z.2.1*α z.2.2*
    cubicRowDefect a z.2.2 (d*(z.1*z.2.1)) J X Y Z

def cubicAPShort (a : ℤ) (d J : ℕ) (A I B : Finset ℕ)
    (c : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (X Y Z : CubicColumn) :=
  ∑ z ∈ cubicRows a d A I B, c z.1 z.2.1*α z.2.2*
    cubicGridSum a z.2.2 d z.1 z.2.1 J X Y Z

def cubicAPError (a : ℤ) (d J : ℕ) (A I B : Finset ℕ) (X Y Z : CubicColumn) (η : ℝ) :=
  ∑ z ∈ cubicRows a d A I B, cubicLoss (d*(z.1*z.2.1)) J X Y Z η

theorem cubic_ap_error {a : ℤ} {d J L U : ℕ} {X Y Z : CubicColumn} {η : ℝ}
    {A I B : Finset ℕ} {c : ℕ → ℕ → ℂ} {α : ℕ → ℂ}
    (hη : 0 ≤ η) (hX : X.Fits L U η) (hY : Y.Fits L U η) (hZ : Z.Fits L U η)
    (hl : ∀ q ∈ A, ∀ r ∈ I, L ≤ d*(q*r)) (hu : ∀ q ∈ A, ∀ r ∈ I, d*(q*r) ≤ U)
    (ha : a.natAbs.Coprime d) (hb : ∀ b ∈ B, b.Coprime d)
    (hc : ∀ q ∈ A, ∀ r ∈ I, ‖c q r‖ ≤ 1) (hα : ∀ b ∈ B, ‖α b‖ ≤ 1) :
    ‖cubicAP a d J A I B c α X Y Z-cubicAPShort a d J A I B c α X Y Z‖ ≤
      cubicAPError a d J A I B X Y Z η := by
  rw [cubicAP,cubicAPShort,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum ?_
  rintro ⟨q,r,b⟩ hz
  simp only [cubicRows,mem_filter,mem_product,Nat.coprime_mul_iff_left] at hz
  obtain ⟨⟨hq,hr,hb'⟩,_,⟨ha',_⟩,hb''⟩ := hz
  rw [← mul_sub,norm_mul,norm_mul]
  have hp : ‖c q r‖*‖α b‖ ≤ 1 := by
    simpa only [one_mul] using mul_le_mul (hc _ hq _ hr) (hα _ hb') (norm_nonneg _) zero_le_one
  exact (mul_le_of_le_one_left (norm_nonneg _) hp).trans
    (cubic_row_estimate hη hX hY hZ (hl _ hq _ hr) (hu _ hq _ hr)
      (ha.mul_right ha') ((hb _ hb').mul_right hb''))

theorem cubic_grid_exchange (a : ℤ) (d J : ℕ) {Q R : ℕ} (hQ : 0 < Q) (hR : 0 < R)
    (A I B : Finset ℕ) (c : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (X Y Z : CubicColumn)
    {s t u : ℤ} (hs : s ∈ cubicSigns) (ht : t ∈ cubicSigns) (hu : u ∈ cubicSigns) :
    (∑ z ∈ cubicRows a d A I B, c z.1 z.2.1*α z.2.2*
      cubicGrid a z.2.2 d z.1 z.2.1 J X Y Z s t u) =
      ((Q*R:ℕ):ℂ)*cubicWide d (s*t*u*a) Q R A I B (Icc 1 Z.H)
        (Icc 1 X.H ×ˢ Icc 1 Y.H) c α (fun _ _ => 1)
        (X.coef d J s) (Y.coef d J t) (Z.coef d J u) := by
  have hn (s : ℤ) (hs : s ∈ cubicSigns) : s.natAbs = 1 := by
    simp only [cubicSigns,mem_insert,mem_singleton] at hs
    rcases hs with rfl | rfl <;> simp
  have he : (s*t*u*a).natAbs = a.natAbs := by
    simp only [Int.natAbs_mul,hn s hs,hn t ht,hn u hu,one_mul]
  have hp : ((Q*R:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hQ hR).ne'
  let T := cubicRows a d A I B ×ˢ cubicCuts X.H Y.H Z.H
  let f := fun p : CubicIndex × CubicIndex =>
    (p.1.1,(p.1.2.1,p.1.2.2,p.2.2.2),p.2.1,p.2.2.1)
  have hf (q r b i j k : ℕ) :
      f ((q,r,b),i,j,k) ∈ cubicRawSet (s*t*u*a) (d^3) A I B (Icc 1 Z.H)
        (Icc 1 X.H ×ˢ Icc 1 Y.H) ↔ ((q,r,b),i,j,k) ∈ T := by
    simp only [T,cubicRows,cubicCuts,cubicRawSet,f,mem_product,mem_filter,he]
    tauto
  let V := fun p : CubicIndex × CubicIndex =>
    c p.1.1 p.1.2.1*α p.1.2.2*
      (X.coef d J s p.1.1 p.1.2.1 p.2.1*
        Y.coef d J t p.1.1 p.1.2.1 p.2.2.1*Z.coef d J u p.1.1 p.1.2.1 p.2.2.2*
          cubicRawKernel (s*t*u*a) 1 (d*(p.1.1*p.1.2.1))
            p.1.2.2 p.2.1 p.2.2.1 p.2.2.2)
  apply Eq.trans (b:=∑ p ∈ T, V p)
  · simp only [T,cubicGrid,cubicCuts,V,sum_product,mul_sum]
  rw [cubicWide,mul_sum]
  refine sum_bij (fun p _ => f p) ?_ ?_ ?_ ?_
  · exact fun p hp => (hf _ _ _ _ _ _).mpr hp
  · intro p _ q _ h
    exact congrArg (fun z : CubicRow =>
      ((z.1,z.2.1.1,z.2.1.2.1),z.2.2.1,z.2.2.2,z.2.1.2.2)) h
  · rintro ⟨q,⟨r,b,k⟩,i,j⟩ hz
    exact ⟨((q,r,b),i,j,k),(hf q r b i j k).mp hz,rfl⟩
  intro p _
  dsimp only [V,f]
  have he' (z v x w : ℂ) :
      z*v*(w*x) = ((Q*R:ℕ):ℂ)*((((Q*R:ℕ):ℂ)⁻¹*z*v*1*x)*w) := by
    calc
      _ = (((Q*R:ℕ):ℂ)*((Q*R:ℕ):ℂ)⁻¹)*(z*v*(w*x)) := by
        rw [mul_inv_cancel₀ hp,one_mul]
      _ = _ := by ring
  exact he' _ _ _ _

def cubicAPMain (Q₀ Q R₀ R M d J L : ℕ) (X Y Z : CubicColumn) (e C : ℝ) :=
  8*(((Q*R:ℕ):ℝ)*((d:ℝ)^4*
    (X.cost J L*Y.cost J L*Z.cost J L*
      √(C*(cubicSize Q R M X.H Y.H Z.H:ℝ)^e*
        cubicBudget Q₀ Q R₀ R M X.H Y.H Z.H))))

set_option maxHeartbeats 1300000 in
theorem cubic_ap_bound_of_prime (hp : cubicPrimePoint) (hB : cubicPrimeTwist)
    {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q₀ Q R₀ R M : ℕ},
      0 < Q₀ → Q₀ ≤ Q → 0 < R₀ → R₀ ≤ R → 0 < M →
      ∀ {d J L U : ℕ} [NeZero d] {a : ℤ} {A I B : Finset ℕ}
        {c : ℕ → ℕ → ℂ} {α : ℕ → ℂ} {X Y Z : CubicColumn} {η : ℝ},
        A ⊆ Icc Q₀ Q → I ⊆ Icc R₀ R → B ⊆ Icc 1 M →
        a.natAbs.Coprime d → (∀ b ∈ B, b.Coprime d) →
        (∀ q ∈ A, ∀ r ∈ I, ‖c q r‖ ≤ 1) → (∀ b ∈ B, ‖α b‖ ≤ 1) →
        (∀ q ∈ A, ∀ r ∈ I, L ≤ d*(q*r)) → (∀ q ∈ A, ∀ r ∈ I, d*(q*r) ≤ U) →
        0 ≤ η → X.Fits L U η → Y.Fits L U η → Z.Fits L U η →
        ‖cubicAP a d J A I B c α X Y Z‖ ≤
          cubicAPMain Q₀ Q R₀ R M d J L X Y Z e C + cubicAPError a d J A I B X Y Z η := by
  obtain ⟨C,hC,h⟩ := cubic_wide_bound_of_prime hp hB he
  refine ⟨C,hC,?_⟩
  intro Q₀ Q R₀ R M hQ hq hR hr hM d J L U _ a A I B c α X Y Z η hA hI hB' ha hb hc hα
    hl hu hη hX hY hZ
  have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) hX.short
  have he' := cubic_ap_error (J:=J) hη hX hY hZ hl hu ha hb hc hα
  rw [add_comm]
  apply (norm_le_norm_sub_add _ (cubicAPShort a d J A I B c α X Y Z)).trans
  apply add_le_add he'
  simp only [cubicAPShort,cubicGridSum,mul_sum,
    sum_comm (s:=cubicRows a d A I B) (t:=cubicSigns)]
  unfold cubicAPMain
  apply cubic_sign_budget
  intro s hs t ht u hz
  rw [cubic_grid_exchange a d J (hQ.trans_le hq) (hR.trans_le hr) A I B c α X Y Z
    hs ht hz,norm_mul,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact h hQ hq hR hr hM hA hI hB' Subset.rfl Subset.rfl hb (fun _ _ _ _ => by simp) hc hα
    (cubic_wide_variation hX.pos hX.band hX.wt hs hX.width hL hl X.H)
    (cubic_wide_variation hY.pos hY.band hY.wt ht hY.width hL hl Y.H)
    (cubic_wide_variation hZ.pos hZ.band hZ.wt hz hZ.width hL hl Z.H)

/- Discrete smoothing at an integer endpoint is the exact average
of translates by words of length J. The signed discrepancy is linear
in each interval before taking the absolute value. -/

structure CubicStrip where
  lo : ℕ
  hi : ℕ
  D : ℕ
  H : ℕ

def CubicStrip.window (X : CubicStrip) (t : ℕ) := Icc (X.lo+t) (X.hi+t)

def CubicStrip.col (X : CubicStrip) (t : ℕ) : CubicColumn :=
  ⟨X.window t,fun _ => 1,X.hi+t,X.D,X.H⟩

abbrev CubicWord (J D : ℕ) := Fin J → Fin D

def cubicOffset {J D : ℕ} (w : CubicWord J D) : ℕ := ∑ j, (w j).val

theorem cubic_offset_le {J D : ℕ} (w : CubicWord J D) : cubicOffset w ≤ J*D := by
  apply le_trans (b:=∑ _j : Fin J, D) (sum_le_sum fun j _ => (w j).isLt.le)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

omit [NeZero n] in
theorem cubic_word_blur (J D : ℕ) (F : ZMod n → ℂ) (x : ZMod n) :
    (cubicBlur D)^[J] F x = 𝔼 w : CubicWord J D, F (x-(cubicOffset w:ZMod n)) := by
  induction J generalizing x with
  | zero =>
    simp [cubicOffset,CubicWord]
  | succ J ih =>
    let e : (Fin D × CubicWord J D) ≃ CubicWord (J+1) D := Fin.consEquiv (fun _ => Fin D)
    have ht (t : Fin D) (w : CubicWord J D) : cubicOffset (e (t,w)) = t.val+cubicOffset w := by
      simp [cubicOffset,e,Fin.sum_univ_succ,Fin.consEquiv]
    rw [Function.iterate_succ_apply',cubicBlur,Pi.smul_apply,smul_eq_mul,
      Finset.sum_apply (M := fun _ : ZMod n => ℂ) x (range D)
        (fun j : ℕ => fun x : ZMod n => (cubicBlur D)^[J] F (x-(j:ZMod n)))]
    simp_rw [ih]
    have he := Fintype.expect_equiv e
      (fun p => F (x-(cubicOffset (e p):ZMod n)))
      (fun w => F (x-(cubicOffset w:ZMod n))) (fun _ => rfl)
    rw [← he,← univ_product_univ,expect_product]
    simp_rw [ht,Nat.cast_add,← sub_sub]
    rw [expect_eq_sum_div_card (univ : Finset (Fin D)),card_univ,Fintype.card_fin,div_eq_inv_mul]
    rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => 𝔼 w : CubicWord J D,
      F (x-(t:ZMod n)-(cubicOffset w:ZMod n)))]

omit [NeZero n] in
theorem cubic_strip_translate (X : CubicStrip) (h : ℕ) (x : ZMod n) :
    cubicResidue (X.window 0) (fun _ => 1) (x-(h:ZMod n)) =
      cubicResidue (X.window h) (fun _ => 1) x := by
  unfold cubicResidue CubicStrip.window
  refine sum_bij (fun j _ => j+h) ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_Icc] at hj ⊢
    omega
  · exact fun _ _ _ _ h' => Nat.add_right_cancel h'
  · intro j hj
    rw [mem_Icc] at hj
    exact ⟨j-h,mem_Icc.mpr (by omega),by omega⟩
  intro j _
  simp only [Nat.cast_add,eq_sub_iff_add_eq]

omit [NeZero n] in
theorem cubic_strip_blur (X : CubicStrip) (J : ℕ) (x : ZMod n) :
    (X.col 0).res J x = 𝔼 w : CubicWord J X.D, (X.col (cubicOffset w)).res 0 x := by
  simp only [CubicStrip.col,CubicColumn.res,Function.iterate_zero_apply]
  rw [cubic_word_blur]
  exact expect_congr rfl fun w _ => cubic_strip_translate X _ _

theorem cubic_defect_mix {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    (a : ZMod n) (F : ι → ZMod n → ℂ) (G : κ → ZMod n → ℂ) (W : ν → ZMod n → ℂ) :
    cubicDefect a (fun x => 𝔼 i, F i x) (fun x => 𝔼 j, G j x) (fun x => 𝔼 k, W k x) =
      𝔼 i, 𝔼 j, 𝔼 k, cubicDefect a (F i) (G j) (W k) := by
  have h3 (f : ι → ℂ) (g : κ → ℂ) (v : ν → ℂ) :
      (𝔼 i, f i)*(𝔼 j, g j)*(𝔼 k, v k) = 𝔼 i, 𝔼 j, 𝔼 k, f i*g j*v k := by
    rw [expect_mul,expect_mul]
    refine expect_congr rfl fun i _ => ?_
    rw [mul_expect _ g (f i),expect_mul]
    exact expect_congr rfl fun _ _ => mul_expect _ _ _
  unfold cubicDefect cubicTrace cubicMass
  simp_rw [← expect_sum_comm,h3,mul_expect,← expect_sum_comm,← expect_sub_distrib]

theorem cubic_row_mix (a : ℤ) (b m J : ℕ) (X Y Z : CubicStrip) :
    cubicRowDefect a b m J (X.col 0) (Y.col 0) (Z.col 0) =
      𝔼 i : CubicWord J X.D, 𝔼 j : CubicWord J Y.D, 𝔼 k : CubicWord J Z.D,
        cubicRowDefect a b m 0 (X.col (cubicOffset i))
          (Y.col (cubicOffset j)) (Z.col (cubicOffset k)) := by
  by_cases hm : m = 0
  · simp [hm,cubicRowDefect]
  have : NeZero m := ⟨hm⟩
  have hf (T : CubicStrip) : ((T.col 0).res J : ZMod m → ℂ) =
      fun x => 𝔼 i : CubicWord J T.D, (T.col (cubicOffset i)).res 0 x :=
    funext (cubic_strip_blur T J)
  simp only [cubicRowDefect,dite_eq_left hm]
  rw [hf X,hf Y,hf Z]
  exact cubic_defect_mix _ (fun i : CubicWord J X.D => (X.col (cubicOffset i)).res 0)
    (fun j : CubicWord J Y.D => (Y.col (cubicOffset j)).res 0)
    (fun k : CubicWord J Z.D => (Z.col (cubicOffset k)).res 0)

theorem cubic_ap_mix (a : ℤ) (d J : ℕ) (A I B : Finset ℕ)
    (c : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (X Y Z : CubicStrip) :
    cubicAP a d J A I B c α (X.col 0) (Y.col 0) (Z.col 0) =
      𝔼 i : CubicWord J X.D, 𝔼 j : CubicWord J Y.D, 𝔼 k : CubicWord J Z.D,
        cubicAP a d 0 A I B c α (X.col (cubicOffset i))
          (Y.col (cubicOffset j)) (Z.col (cubicOffset k)) := by
  unfold cubicAP
  simp_rw [cubic_row_mix a _ _ J X Y Z,mul_expect,← expect_sum_comm]

def cubicProduct (p : CubicIndex) := p.1*p.2.1*p.2.2

def cubicAtom (a : ℤ) (m x : ℕ) : ℂ :=
  (if (m:ℤ) ∣ (x:ℤ)-a then 1 else 0) -
    if x.Coprime m then (m.totient:ℂ)⁻¹ else 0

omit [NeZero n] in
theorem cubic_sharp_hit (a : ℤ) {b : ℕ} (hb : b.Coprime n) (x : ℕ) :
    (x:ZMod n) = (a:ZMod n)*(b:ZMod n)⁻¹ ↔ (n:ℤ) ∣ ((b*x:ℕ):ℤ)-a := by
  have hu := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime b n).mpr hb)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,
    Nat.cast_mul,sub_eq_zero]
  constructor
  · intro h
    rw [h,mul_left_comm,hu,mul_one]
  intro h
  rw [← h,mul_comm (b:ZMod n),mul_assoc,hu,mul_one]

omit [NeZero n] in
theorem cubic_sharp_mass {b : ℕ} (hb : b.Coprime n) (S T V : Finset ℕ) :
    (∑ i ∈ S.filter (fun i => i.Coprime n), (1:ℂ))*
      (∑ j ∈ T.filter (fun j => j.Coprime n), (1:ℂ))*
      (∑ k ∈ V.filter (fun k => k.Coprime n), (1:ℂ)) =
      ∑ p ∈ S ×ˢ (T ×ˢ V), if (b*cubicProduct p).Coprime n then (1:ℂ) else 0 := by
  simp only [sum_filter,sum_product]
  rw [cubic_sum_three]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  have hp : (b*cubicProduct (i,j,k)).Coprime n ↔ i.Coprime n ∧ j.Coprime n ∧ k.Coprime n := by
    simp only [cubicProduct,Nat.coprime_mul_iff_left]
    tauto
  by_cases hz : (b*cubicProduct (i,j,k)).Coprime n
  · obtain ⟨hi,hj,hk⟩ := hp.mp hz
    simp only [ite_eq_left hi,ite_eq_left hj,ite_eq_left hk,ite_eq_left hz,one_mul]
  have hn : ¬i.Coprime n ∨ ¬j.Coprime n ∨ ¬k.Coprime n := by tauto
  rcases hn with hi | hj | hk
  · simp [hi,hz]
  · simp [hj,hz]
  simp [hk,hz]

theorem cubic_row_sharp {a : ℤ} {b : ℕ}
    (ha : a.natAbs.Coprime n) (hb : b.Coprime n)
    (X Y Z : CubicStrip) (t u v : ℕ) :
    cubicRowDefect a b n 0 (X.col t) (Y.col u) (Z.col v) =
      ∑ p ∈ X.window t ×ˢ (Y.window u ×ˢ Z.window v), cubicAtom a n (b*cubicProduct p) := by
  have ha' : IsUnit (a:ZMod n) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime,isCoprime_comm,
      Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact ha
  have ht := ha'.mul (IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _
    ((ZMod.isUnit_iff_coprime b n).mpr hb)))
  rw [cubicRowDefect,dite_eq_left (NeZero.ne n)]
  simp only [CubicStrip.col,CubicColumn.res,Function.iterate_zero_apply]
  rw [cubicDefect,cubic_trace_residue ht,cubic_mass_residue,cubic_mass_residue,
    cubic_mass_residue,cubic_sharp_mass hb,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  have hh : ((p.1*p.2.1*p.2.2:ℕ):ZMod n) = (a:ZMod n)*(b:ZMod n)⁻¹ ↔
      (n:ℤ) ∣ ((b*cubicProduct p:ℕ):ℤ)-a :=
    cubic_sharp_hit a hb (cubicProduct p)
  simp only [hh,cubicAtom,mul_ite,mul_zero,mul_one]

def cubicPoint (a : ℤ) (d : ℕ) (A I B : Finset ℕ)
    (c : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (p : CubicIndex) : ℂ :=
  ∑ z ∈ cubicRows a d A I B, c z.1 z.2.1*α z.2.2*
    cubicAtom a (d*(z.1*z.2.1)) (z.2.2*cubicProduct p)

theorem cubic_sharp_eq {a : ℤ} {d : ℕ} (hd : 0 < d) (A I B : Finset ℕ)
    (ha : a.natAbs.Coprime d) (hb : ∀ b ∈ B, b.Coprime d)
    (c : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (X Y Z : CubicStrip) (t u v : ℕ) :
    cubicAP a d 0 A I B c α (X.col t) (Y.col u) (Z.col v) =
      ∑ p ∈ X.window t ×ˢ (Y.window u ×ˢ Z.window v), cubicPoint a d A I B c α p := by
  unfold cubicAP cubicPoint
  rw [sum_comm (s:=X.window t ×ˢ (Y.window u ×ˢ Z.window v))]
  refine sum_congr rfl ?_
  rintro ⟨q,r,b⟩ hz
  simp only [cubicRows,mem_filter,mem_product,Nat.coprime_mul_iff_left] at hz
  obtain ⟨⟨_,_,hb'⟩,hs,⟨ha',_⟩,hb''⟩ := hz
  have : NeZero (d*(q*r)) := ⟨mul_ne_zero hd.ne' hs.ne_zero⟩
  rw [cubic_row_sharp (ha.mul_right ha') ((hb _ hb').mul_right hb''),mul_sum]

def cubicPointCost (A I B : Finset ℕ) (L : ℕ) (T : ℝ) : ℝ :=
  (B.card:ℝ)*T^2+((A.card:ℝ)*(I.card*B.card))*(T/L)

theorem cubic_hit_pairs (d : ℕ) (D : ℤ) (hn : D ≠ 0) (V : Finset CubicIndex)
    (b : ℕ) (hb : ∀ z ∈ V, z.2.2 = b)
    (h : ∀ z ∈ V, ((d*(z.1*z.2.1):ℕ):ℤ) ∣ D) :
    V.card ≤ D.natAbs.divisors.card^2 := by
  rw [sq,← card_product]
  apply card_le_card_of_injOn fun z => (z.1,z.2.1)
  · intro z hz
    have ht : z.1*z.2.1 ∣ D.natAbs := by
      apply (dvd_mul_left (z.1*z.2.1) d).trans
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (h z hz)
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans ht,
      Int.natAbs_ne_zero.mpr hn⟩,Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans ht,
        Int.natAbs_ne_zero.mpr hn⟩⟩
  intro z hz w hw he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  exact Prod.ext h₁ (Prod.ext h₂ ((hb _ hz).trans (hb _ hw).symm))

theorem cubic_point_hits (a : ℤ) (d : ℕ) (A I B : Finset ℕ) (x : ℕ) {T : ℝ}
    (h : ∀ b ∈ B, ((b*x:ℕ):ℤ)-a ≠ 0 ∧
      ((((b*x:ℕ):ℤ)-a).natAbs.divisors.card:ℝ) ≤ T) :
    (∑ z ∈ cubicRows a d A I B, if ((d*(z.1*z.2.1):ℕ):ℤ) ∣ ((z.2.2*x:ℕ):ℤ)-a then
      (1:ℝ) else 0) ≤ (B.card:ℝ)*T^2 := by
  let S := (cubicRows a d A I B).filter fun z =>
    ((d*(z.1*z.2.1):ℕ):ℤ) ∣ ((z.2.2*x:ℕ):ℤ)-a
  have hb : ∀ z ∈ S, z.2.2 ∈ B := by
    intro z hz
    exact (mem_product.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1).2).2
  rw [← sum_filter,← sum_fiberwise_of_maps_to (g:=fun z => z.2.2) hb,
    ← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun b hB => ?_
  obtain ⟨hne,hT⟩ := h b hB
  rw [sum_const,nsmul_eq_mul,mul_one]
  apply le_trans _ (pow_le_pow_left₀ (Nat.cast_nonneg _) hT 2)
  rw [← Nat.cast_pow,Nat.cast_le]
  apply cubic_hit_pairs d _ hne _ b (fun z hz => (mem_filter.mp hz).2)
  intro z hz
  rw [← (mem_filter.mp hz).2]
  exact (mem_filter.mp (mem_filter.mp hz).1).2

theorem cubic_atom_le {m L : ℕ} (hL : 0 < L) (hl : L ≤ m) {T : ℝ}
    (ht : (m.divisors.card:ℝ) ≤ T) (a : ℤ) (x : ℕ) :
    ‖cubicAtom a m x‖ ≤ (if (m:ℤ) ∣ (x:ℤ)-a then (1:ℝ) else 0) + T/L := by
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · split <;> simp
  have hp := hL.trans_le hl
  have ht' := (Nat.cast_nonneg _).trans ht
  split
  · rw [norm_inv,Complex.norm_natCast,← one_div]
    apply (div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hp))
      (Nat.cast_pos.mpr hL)).mpr
    rw [one_mul]
    exact (Nat.cast_le.mpr hl).trans ((MaynardReduction.phi_bound hp).trans
      (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)))
  rw [norm_zero]
  positivity

theorem cubic_point_cost {a : ℤ} {d L : ℕ} {A I B : Finset ℕ}
    {c : ℕ → ℕ → ℂ} {α : ℕ → ℂ} {p : CubicIndex} {T : ℝ}
    (hL : 0 < L) (hT : 0 ≤ T)
    (hl : ∀ q ∈ A, ∀ r ∈ I, L ≤ d*(q*r))
    (ht : ∀ q ∈ A, ∀ r ∈ I, ((d*(q*r)).divisors.card:ℝ) ≤ T)
    (hc : ∀ q ∈ A, ∀ r ∈ I, ‖c q r‖ ≤ 1) (hα : ∀ b ∈ B, ‖α b‖ ≤ 1)
    (h : ∀ b ∈ B, ((b*cubicProduct p:ℕ):ℤ)-a ≠ 0 ∧
      ((((b*cubicProduct p:ℕ):ℤ)-a).natAbs.divisors.card:ℝ) ≤ T) :
    ‖cubicPoint a d A I B c α p‖ ≤ cubicPointCost A I B L T := by
  have hb := cubic_point_hits a d A I B (cubicProduct p) h
  have hs : (cubicRows a d A I B).card ≤ A.card*(I.card*B.card) := by
    rw [← card_product,← card_product]
    exact card_le_card (filter_subset _ _)
  have hm := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs)
    (div_nonneg hT (Nat.cast_nonneg L))
  rw [Nat.cast_mul,Nat.cast_mul,← nsmul_eq_mul,← sum_const] at hm
  apply (norm_sum_le _ _).trans
  apply le_trans _ (add_le_add hb hm)
  rw [← sum_add_distrib]
  refine sum_le_sum ?_
  rintro ⟨q,r,b⟩ hz
  simp only [cubicRows,mem_filter,mem_product] at hz
  obtain ⟨⟨hq,hr,hb'⟩,_⟩ := hz
  rw [norm_mul,norm_mul]
  have hprod : ‖c q r‖*‖α b‖ ≤ 1 := by
    simpa only [one_mul] using mul_le_mul (hc _ hq _ hr) (hα _ hb') (norm_nonneg _) zero_le_one
  exact (mul_le_of_le_one_left (norm_nonneg _) hprod).trans
    (cubic_atom_le hL (hl _ hq _ hr) (ht _ hq _ hr) _ _)

def cubicStripBox (X Y Z : CubicStrip) (t u v : ℕ) :=
  X.window t ×ˢ (Y.window u ×ˢ Z.window v)

def cubicEdgeCount (X Y Z : CubicStrip) (J : ℕ) :=
  let x := (X.window 0).card
  let y := (Y.window 0).card
  let z := (Z.window 0).card
  J*X.D*(y*z)+x*(J*Y.D*z)+x*(y*(J*Z.D))

theorem cubic_edge_card (X Y Z : CubicStrip) {t u v J : ℕ}
    (ht : t ≤ J*X.D) (hu : u ≤ J*Y.D) (hv : v ≤ J*Z.D) :
    (cubicStripBox X Y Z 0 0 0 \ cubicStripBox X Y Z t u v).card ≤
      cubicEdgeCount X Y Z J := by
  have hs (V : CubicStrip) (w : ℕ) : (V.window 0 \ V.window w).card ≤ w := by
    apply le_trans (b:=(Ico V.lo (V.lo+w)).card)
    · apply card_le_card
      intro i hi
      simp only [CubicStrip.window,mem_sdiff,mem_Icc,mem_Ico] at hi ⊢
      omega
    rw [Nat.card_Ico,Nat.add_sub_cancel_left]
  let E := ((X.window 0 \ X.window t) ×ˢ (Y.window 0 ×ˢ Z.window 0)) ∪
    (X.window 0 ×ˢ ((Y.window 0 \ Y.window u) ×ˢ Z.window 0)) ∪
    (X.window 0 ×ˢ (Y.window 0 ×ˢ (Z.window 0 \ Z.window v)))
  have he : cubicStripBox X Y Z 0 0 0 \ cubicStripBox X Y Z t u v ⊆ E := by
    intro p hp
    simp only [cubicStripBox,E,mem_union,mem_product,mem_sdiff] at hp ⊢
    tauto
  apply (card_le_card he).trans
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add_right (card_union_le _ _) _).trans
  simp only [card_product,cubicEdgeCount]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ ((hs X t).trans ht))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ((hs Y u).trans hu))))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ((hs Z v).trans hv)))

theorem cubic_box_card (X Y Z : CubicStrip) (t u v : ℕ) :
    (cubicStripBox X Y Z t u v).card = (cubicStripBox X Y Z 0 0 0).card := by
  have he (V : CubicStrip) (w : ℕ) : (V.window w).card = (V.window 0).card := by
    simp only [CubicStrip.window,Nat.card_Icc]
    omega
  simp only [cubicStripBox,card_product,he X t,he Y u,he Z v]

theorem cubic_difference {S T : Finset CubicIndex} (ht : S.card = T.card)
    {m : ℕ} (hc : (S \ T).card ≤ m) {D : ℝ} (hd : 0 ≤ D)
    {F : CubicIndex → ℂ} (hS : ∀ p ∈ S, ‖F p‖ ≤ D) (hT : ∀ p ∈ T, ‖F p‖ ≤ D) :
    ‖∑ p ∈ S, F p - ∑ p ∈ T, F p‖ ≤ 2*(m:ℝ)*D := by
  have hb (A B : Finset CubicIndex) (hA : ∀ p ∈ A, ‖F p‖ ≤ D) (h : (A \ B).card ≤ m) :
      ‖∑ p ∈ A \ B, F p‖ ≤ (m:ℝ)*D := by
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hd)
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun p hp => hA p (mem_sdiff.mp hp).1
  rw [← sum_sdiff_sub_sum_sdiff,mul_assoc,two_mul]
  apply (norm_sub_le _ _).trans
  exact add_le_add (hb S T hS hc) (hb T S hT (by rw [card_sdiff_comm ht.symm]; exact hc))

def cubicStripMax (X Y Z : CubicStrip) (J M U : ℕ) (a : ℤ) :=
  U + (M*((X.hi+J*X.D)*(Y.hi+J*Y.D)*(Z.hi+J*Z.D))+a.natAbs)

theorem cubic_strip_height {a : ℤ} {X Y Z : CubicStrip} {t u v J M U b : ℕ}
    (ha : a.natAbs < X.lo*Y.lo*Z.lo) (ht : t ≤ J*X.D) (hu : u ≤ J*Y.D)
    (hv : v ≤ J*Z.D) (hb : b ∈ Icc 1 M) {p : CubicIndex} (hp : p ∈ cubicStripBox X Y Z t u v) :
    ((b*cubicProduct p:ℕ):ℤ)-a ≠ 0 ∧
      (((b*cubicProduct p:ℕ):ℤ)-a).natAbs ≤ cubicStripMax X Y Z J M U a := by
  simp only [cubicStripBox,CubicStrip.window,mem_product,mem_Icc] at hp
  obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,hz,hz'⟩ := hp
  have hn := ha.trans_le ((Nat.mul_le_mul (Nat.mul_le_mul
    ((Nat.le_add_right _ _).trans hx) ((Nat.le_add_right _ _).trans hy))
      ((Nat.le_add_right _ _).trans hz)).trans
        (Nat.le_mul_of_pos_left _ (mem_Icc.mp hb).1))
  have hm : b*cubicProduct p ≤ M*((X.hi+J*X.D)*(Y.hi+J*Y.D)*(Z.hi+J*Z.D)) :=
    Nat.mul_le_mul (mem_Icc.mp hb).2 (Nat.mul_le_mul (Nat.mul_le_mul
      (hx'.trans (Nat.add_le_add_left ht _)) (hy'.trans (Nat.add_le_add_left hu _)))
      (hz'.trans (Nat.add_le_add_left hv _)))
  change a.natAbs < b*cubicProduct p at hn
  unfold cubicStripMax
  omega

theorem cubic_expect_dist {ι : Type} [Fintype ι] [Nonempty ι] (a : ℂ)
    {F : ι → ℂ} {D : ℝ} (h : ∀ i, ‖a-F i‖ ≤ D) : ‖a-𝔼 i, F i‖ ≤ D := by
  have he : (𝔼 i, (a-F i)) = a-(𝔼 i, F i) := by
    rw [expect_sub_distrib,Fintype.expect_const]
  rw [← he]
  apply (RCLike.norm_expect_le (K:=ℂ)).trans
  exact expect_le univ_nonempty (fun i _ => h i)

set_option maxHeartbeats 850000 in
theorem cubic_unsmooth {a : ℤ} {d J L U M : ℕ} {A I B : Finset ℕ}
    {c : ℕ → ℕ → ℂ} {α : ℕ → ℂ} {X Y Z : CubicStrip} {T : ℝ}
    (hX : 0 < X.D) (hY : 0 < Y.D) (hZ : 0 < Z.D)
    (hL : 0 < L) (hd : 0 < d) (hT : 0 ≤ T)
    (hh : ∀ m : ℕ, 0 < m → m ≤ cubicStripMax X Y Z J M U a → (m.divisors.card:ℝ) ≤ T)
    (hg : a.natAbs < X.lo*Y.lo*Z.lo)
    (hl : ∀ q ∈ A, ∀ r ∈ I, L ≤ d*(q*r)) (hu : ∀ q ∈ A, ∀ r ∈ I, d*(q*r) ≤ U)
    (ha : a.natAbs.Coprime d) (hb : ∀ b ∈ B, b.Coprime d) (hB : B ⊆ Icc 1 M)
    (hc : ∀ q ∈ A, ∀ r ∈ I, ‖c q r‖ ≤ 1) (hα : ∀ b ∈ B, ‖α b‖ ≤ 1) :
    ‖cubicAP a d 0 A I B c α (X.col 0) (Y.col 0) (Z.col 0) -
      cubicAP a d J A I B c α (X.col 0) (Y.col 0) (Z.col 0)‖ ≤
      2*(cubicEdgeCount X Y Z J:ℝ)*cubicPointCost A I B L T := by
  have hx : NeZero X.D := ⟨hX.ne'⟩
  have hy : NeZero Y.D := ⟨hY.ne'⟩
  have hz : NeZero Z.D := ⟨hZ.ne'⟩
  have hm : ∀ q ∈ A, ∀ r ∈ I, ((d*(q*r)).divisors.card:ℝ) ≤ T := fun q hq r hr =>
    hh _ (hL.trans_le (hl q hq r hr)) ((hu q hq r hr).trans (Nat.le_add_right _ _))
  have hp {t u v : ℕ} (ht : t ≤ J*X.D) (hu' : u ≤ J*Y.D) (hv : v ≤ J*Z.D)
      (p : CubicIndex) (h : p ∈ cubicStripBox X Y Z t u v) :
      ‖cubicPoint a d A I B c α p‖ ≤ cubicPointCost A I B L T := by
    apply cubic_point_cost hL hT hl hm hc hα
    intro b h'
    obtain ⟨hne,hle⟩ := cubic_strip_height (U:=U) hg ht hu' hv (hB h') h
    exact ⟨hne,hh _ (Int.natAbs_pos.mpr hne) hle⟩
  rw [cubic_ap_mix a d J]
  apply cubic_expect_dist
  intro i
  apply cubic_expect_dist
  intro j
  apply cubic_expect_dist
  intro k
  rw [cubic_sharp_eq hd A I B ha hb,cubic_sharp_eq hd A I B ha hb]
  exact cubic_difference (cubic_box_card X Y Z _ _ _).symm
    (cubic_edge_card X Y Z (cubic_offset_le i) (cubic_offset_le j) (cubic_offset_le k))
    (by unfold cubicPointCost; positivity)
    (hp (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    (hp (cubic_offset_le i) (cubic_offset_le j) (cubic_offset_le k))

set_option maxHeartbeats 950000 in
theorem cubic_sharp_bound_of_prime (hp : cubicPrimePoint) (hB : cubicPrimeTwist)
    {e : ℝ} (he : 0 < e) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ {Q₀ Q R₀ R M : ℕ},
      0 < Q₀ → Q₀ ≤ Q → 0 < R₀ → R₀ ≤ R → 0 < M →
      ∀ {d J L U : ℕ} [NeZero d] {a : ℤ} {A I B : Finset ℕ}
        {c : ℕ → ℕ → ℂ} {α : ℕ → ℂ} {X Y Z : CubicStrip} {η : ℝ},
        A ⊆ Icc Q₀ Q → I ⊆ Icc R₀ R → B ⊆ Icc 1 M →
        a.natAbs.Coprime d → (∀ b ∈ B, b.Coprime d) → a.natAbs < X.lo*Y.lo*Z.lo →
        (∀ q ∈ A, ∀ r ∈ I, ‖c q r‖ ≤ 1) → (∀ b ∈ B, ‖α b‖ ≤ 1) →
        (∀ q ∈ A, ∀ r ∈ I, L ≤ d*(q*r)) → (∀ q ∈ A, ∀ r ∈ I, d*(q*r) ≤ U) →
        0 ≤ η → (X.col 0).Fits L U η → (Y.col 0).Fits L U η → (Z.col 0).Fits L U η →
        let T := D*(cubicStripMax X Y Z J M U a:ℝ)^e
        ‖cubicAP a d 0 A I B c α (X.col 0) (Y.col 0) (Z.col 0)‖ ≤
          2*(cubicEdgeCount X Y Z J:ℝ)*cubicPointCost A I B L T +
          (cubicAPMain Q₀ Q R₀ R M d J L (X.col 0) (Y.col 0) (Z.col 0) e C +
            cubicAPError a d J A I B (X.col 0) (Y.col 0) (Z.col 0) η) := by
  obtain ⟨C,hC,h⟩ := cubic_ap_bound_of_prime hp hB he
  obtain ⟨D,hD,hτ⟩ := divisor_bound e he
  refine ⟨C,D,hC,hD,?_⟩
  intro Q₀ Q R₀ R M hQ hq hR hr hM d J L U _ a A I B c α X Y Z η hA hI hB' ha hb hg hc hα
    hl hu hη hX hY hZ T
  have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) hX.short
  have hh : ∀ m : ℕ, 0 < m → m ≤ cubicStripMax X Y Z J M U a → (m.divisors.card:ℝ) ≤ T :=
    fun m hm hl => (hτ m hm).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hl) he.le) hD.le)
  apply (norm_le_norm_sub_add _ (cubicAP a d J A I B c α (X.col 0) (Y.col 0) (Z.col 0))).trans
  exact add_le_add (cubic_unsmooth hX.width hY.width hZ.width hL (NeZero.pos d)
    (by unfold T; positivity) hh hg hl hu ha hb hB' hc hα)
    (h hQ hq hR hr hM hA hI hB' ha hb hc hα hl hu hη hX hY hZ)

end
end MaynardReduction.FactorRow
