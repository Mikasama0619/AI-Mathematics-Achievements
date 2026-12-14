import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmallPhysical
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ColorCost
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DivisorBound

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

namespace SmallRow

-- The frequency h does not enter the prime partition.  Partition the
-- projection onto the two arithmetic coordinates rather than the full row set.
def rowKey (p : SmallRow) : ℕ × ℕ := ((u p).natAbs,(base p).natAbs)

theorem d2_partition {X k : ℕ} (hx : 64 ≤ X)
    (hk : ∀ a b : ℕ, 0 < a → 0 < b → a ≤ X^4 → b ≤ X^4 →
      a.primeFactors.card + b.primeFactors.card ≤ k)
    {P : Finset SmallRow} {N R H : ℝ}
    (hn : N ≤ 2*(X:ℝ)) (hr : R ≤ 2*(X:ℝ))
    (hp : ∀ p ∈ P, Valid p N R H)
    (hc : ∀ p ∈ P, IsCoprime (u p) (base p)) :
    ∃ f : SmallRow → ℕ, (∀ p ∈ P, f p < colorCount k (X^4)) ∧
      ∀ p ∈ P, ∀ z ∈ P, f p = f z → IsCoprime (u p) (base z) := by
  let T := P.image rowKey
  have hsub : T ⊆ Icc 1 (4*X) ×ˢ Icc 1 (16*X^2) := by
    intro z hz
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hz
    have hv := hp p hp'
    have hb : 0 < base p := mul_pos hv.np hv.rp
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨Int.natAbs_pos.mpr hv.up.ne',?_⟩,
      mem_Icc.mpr ⟨Int.natAbs_pos.mpr hb.ne',?_⟩⟩
    · exact_mod_cast (show ((u p).natAbs:ℝ) ≤ 4*(X:ℝ) by linarith [hv.bu])
    · have he : ((base p).natAbs:ℝ) ≤ 16*(X:ℝ)^2 := by
        rw [base,Int.natAbs_mul,Nat.cast_mul]
        nlinarith only [mul_le_mul (by linarith [hv.bn] : ((n p).natAbs:ℝ) ≤ 4*(X:ℝ))
          (by linarith [hv.br] : ((r p).natAbs:ℝ) ≤ 4*(X:ℝ)) (by positivity) (by positivity)]
      exact_mod_cast he
  have hsize : 4*X*(16*X^2) ≤ X^4 := by
    apply (le_of_eq (show 4*X*(16*X^2) = 64*X^3 by ring)).trans
    exact (Nat.mul_le_mul_right _ hx).trans (le_of_eq (by ring))
  have hcard : T.card ≤ X^4 := by
    apply (card_le_card hsub).trans
    simpa [card_product] using hsize
  have he (z : ℕ × ℕ) (hz : z ∈ T) :
      (0 < z.1 ∧ z.1 ≤ 4*X) ∧ (0 < z.2 ∧ z.2 ≤ 16*X^2) :=
    ⟨mem_Icc.mp (mem_product.mp (hsub hz)).1,mem_Icc.mp (mem_product.mp (hsub hz)).2⟩
  have hd (z : ℕ × ℕ) (hz : z ∈ T) : z.1.Coprime z.2 := by
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hz
    exact Int.isCoprime_iff_nat_coprime.mp (hc p hp')
  have hf (z : ℕ × ℕ) (hz : z ∈ T) :
      z.1.primeFactors.card+z.2.primeFactors.card ≤ k := by
    obtain ⟨⟨ha,ha'⟩,hb,hb'⟩ := he z hz
    exact hk _ _ ha hb
      (ha'.trans ((Nat.le_mul_of_pos_right _ (hb.trans_le hb')).trans hsize))
      (hb'.trans ((Nat.le_mul_of_pos_left _ (ha.trans_le ha')).trans hsize))
  obtain ⟨f,ff,fc⟩ := prime_split (S := T) (a := Prod.fst) (b := Prod.snd)
    (fun z hz => (he z hz).1.1.ne') (fun z hz => (he z hz).2.1.ne') hd hf
  refine ⟨fun p => f (rowKey p),fun p h =>
    lt_of_lt_of_le (ff _ (mem_image_of_mem _ h)) (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.log_mono_right hcard) 1)),?_⟩
  intro p h z hz e
  exact Int.isCoprime_iff_nat_coprime.mpr
    (fc _ (mem_image_of_mem _ h) _ (mem_image_of_mem _ hz) e)

-- Removing non-units changes nothing, even with arbitrary external weights.
theorem d2_trim (a d : ℤ) (P : Finset SmallRow) (I : Finset ℤ)
    (L : Factors) (w : ℤ → SmallRow → ℂ) (v : ℤ → ℤ × ℤ → ℂ) :
    factoredForm a d P I L w v =
      factoredForm a d (P.filter fun p => IsCoprime (u p) (base p)) I L w v := by
  classical
  unfold factoredForm
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro z _
  congr 1
  symm
  apply sum_subset (filter_subset _ _)
  intro p hp hn
  have hu : ¬ IsCoprime (u p) (base p) := fun h => hn (mem_filter.mpr ⟨hp,h⟩)
  simp only [rowTerm,unitTerm,IsCoprime.mul_left_iff,IsCoprime.mul_right_iff,hu,
    false_and,ite_false,mul_zero]

theorem d2_unseparated {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) {a : ℤ} (ha : a ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {d : ℤ} {S Q N R H D : ℝ} {P : Finset SmallRow}
      {I : Finset ℤ} {L : Factors} {v : ℤ → ℤ × ℤ → ℂ} {w : ℤ → SmallRow → ℂ},
      1 ≤ Q → 1 ≤ N → 1 ≤ R → 0 ≤ H → 1 ≤ S → S ≤ 4*Q*R → Q ≤ x → N ≤ x → R ≤ x →
      0 ≤ D → D ≤ x^(t/8) → H*x ≤ D*Q^2*R^2*N*(Real.log x)^5 →
      (∀ p ∈ P, Valid p N R H) → (∀ p ∈ P, N^2*R ≤ (den p:ℝ)) →
      I ⊆ smoothBox Q → (∀ q ∈ I, ∀ z ∈ L q, 0 < z.1 ∧ 0 < z.2 ∧ central S (z.1*z.2)) →
      (∀ q ∈ I, ∀ z ∈ L q, ‖v q z‖ ≤ 1) →
      (∀ q ∈ I, ∀ p ∈ P, ‖w q p‖ ≤ 1) →
      Q^2*R ≤ x^(1-6*t)*N → N^6*Q^7*R^8 ≤ x^(4-12*t) →
      ‖factoredForm a d P I L w v / (((Q*R)^2:ℝ):ℂ)‖ ≤ A*N^2/x^t := by
  classical
  obtain ⟨A,hA,hd⟩ := d2_physical ht ht' ha
  obtain ⟨B,hB,hc⟩ := colors_subpower divisor_bound ht
  refine ⟨B*A,by positivity,?_⟩
  filter_upwards [hd,hc,eventually_ge_atTop (64:ℝ)] with x he hf hx
  intro d S Q N R H D P I L v w hq hn hr hh hs hu hq' hn' hr' hD hD' hH hp hl hi hL hv hw
    h₁ h₂
  have hx' : 0 < x := by linarith
  have hX : 64 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hbound : x ≤ 2*(⌊x⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one x]
  obtain ⟨k,hk,hfact⟩ := hf _ (by omega : 2 ≤ ⌊x⌋₊) (Nat.floor_le hx'.le)
  let T := P.filter fun p => IsCoprime (u p) (base p)
  let J := colorCount k (⌊x⌋₊^4)
  have hsub : T ⊆ P := filter_subset _ _
  obtain ⟨f,hf',hc'⟩ := d2_partition (P := T) hX hfact (hn'.trans hbound)
    (hr'.trans hbound) (fun p h => hp p (hsub h)) (fun _ h => (mem_filter.mp h).2)
  let U := fun i => T.filter fun p => f p = i
  have hsum : factoredForm a d P I L w v =
      ∑ i ∈ range J, factoredForm a d (U i) I L w v := by
    rw [d2_trim]
    unfold factoredForm U
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [← mul_sum]
    congr 1
    exact (sum_fiberwise_of_maps_to (g := f)
      (fun p h => mem_range.mpr (hf' _ h)) (fun p => w q p * rowTerm a d q (z.1*z.2) p)).symm
  rw [hsum,sum_div]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _i ∈ range J, A*N^2/x^(2*t))
  · apply sum_le_sum
    intro i _
    have hu' : U i ⊆ P := (filter_subset _ _).trans hsub
    exact he hq hn hr hh hs hu hq' hn' hr' hD hD' hH
      (fun p h => hp p (hu' h)) (fun p h => hl p (hu' h)) hi hL hv
      (fun q hq'' p h => hw q hq'' p (hu' h))
      (fun _ _ p h z hz _ _ => hc' p (mem_filter.mp h).1 z (mem_filter.mp hz).1
        ((mem_filter.mp h).2.trans (mem_filter.mp hz).2.symm)) h₁ h₂
  rw [sum_const,card_range,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ A*N^2/x^(2*t))).trans
  rw [show x^(2*t) = (x^t)^2 by rw [← Real.rpow_mul_natCast hx'.le]; push_cast; ring_nf]
  exact le_of_eq (by field_simp)

-- Small divisor sum after one coefficient-separation step of Lemma 14.5.
-- q = q₂, p = (n₁,n₂,r₂,h), z = (q₁,r₁).  L and the two coefficients
-- may impose the endpoint and residue restrictions; the mixed coprimality
-- with z and the inverse modulus are kept explicit.
def rawGate (d q y : ℤ) (p : SmallRow) :=
  d ∣ n p - u p ∧ IsCoprime (u p) d ∧
    IsCoprime y (r p*q) ∧ IsCoprime d (r p*q) ∧
    IsCoprime (d*y) (n p) ∧ IsCoprime (u p) (n p*r p*q)

theorem rawGate_iff (d q y : ℤ) (p : SmallRow) :
    rawGate d q y p ↔ (d ∣ n p - u p ∧ IsCoprime (u p) d) ∧
      IsCoprime (u p*(d*y)) (base p*q) := by
  simp only [rawGate,base,IsCoprime.mul_left_iff,IsCoprime.mul_right_iff]
  grind

noncomputable def rawD2 (a d : ℤ) (P : Finset SmallRow) (I : Finset ℤ)
    (L : Factors) (w : ℤ → SmallRow → ℂ) (v : ℤ → ℤ × ℤ → ℂ) : ℂ := by
  classical
  exact ∑ q ∈ I, ∑ z ∈ L q, ∑ p ∈ P,
    if rawGate d q (z.1*z.2) p then
      v q z * w q p / ((((z.1*z.2:ℤ):ℝ):ℂ) * (((r p*q:ℤ):ℝ):ℂ)) *
        exponential (a*h p*(n p-u p)) (d*u p*(z.1*z.2)) (n p*r p*q).natAbs
    else 0

noncomputable def scaleD2 (B : ℝ) (j : ℤ) (c : ℂ) :=
  c * ((B:ℂ) / ((j:ℝ):ℂ))

noncomputable def scaleInner (B : ℝ) (d : ℤ) (w : ℤ → SmallRow → ℂ) (q : ℤ) (p : SmallRow) :=
  if d ∣ n p - u p ∧ IsCoprime (u p) d then scaleD2 B (r p*q) (w q p) else 0

theorem scaleD2_norm {B : ℝ} (hb : 0 < B) {j : ℤ} (hj : B ≤ (j:ℝ))
    {c : ℂ} (hc : ‖c‖ ≤ 1) : ‖scaleD2 B j c‖ ≤ 1 := by
  rw [scaleD2,norm_mul,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos hb,abs_of_pos (hb.trans_le hj)]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (hb.trans_le hj)).mpr hj)).trans hc

theorem rawD2_eq {B : ℝ} (hb : 0 < B) (a d : ℤ) (P : Finset SmallRow) (I : Finset ℤ)
    (L : Factors) (w : ℤ → SmallRow → ℂ) (v : ℤ → ℤ × ℤ → ℂ) :
    rawD2 a d P I L w v =
      factoredForm a d P I L (scaleInner B d w) (fun q z => scaleD2 B (z.1*z.2) (v q z)) /
        ((B^2:ℝ):ℂ) := by
  classical
  simp only [rawD2,factoredForm,mul_sum,sum_div]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro p _
  have he : (B:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  rw [show a*h p*(n p-u p) = a*num p by unfold num; ring,
    show d*u p*(z.1*z.2) = u p*(d*(z.1*z.2)) by ring]
  by_cases hd : d ∣ n p - u p ∧ IsCoprime (u p) d
  · by_cases hu : IsCoprime (u p*(d*(z.1*z.2))) (base p*q)
    · simp only [scaleInner,rowTerm,unitTerm,scaleD2,rawGate_iff,hd,hu,true_and,ite_true,
        Complex.ofReal_pow,eq_div_iff (pow_ne_zero 2 he)]
      simp only [base,div_eq_mul_inv,mul_inv_rev]
      ring
    simp only [scaleInner,rowTerm,unitTerm,rawGate_iff,hu,and_false,ite_false,
      mul_zero,zero_div]
  simp only [scaleInner,rawGate_iff,hd,false_and,ite_false,zero_mul,mul_zero,zero_div]

theorem rawD2_bound {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) {a : ℤ} (ha : a ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {d : ℤ} {Q N R H D : ℝ} {P : Finset SmallRow}
      {I : Finset ℤ} {L : Factors} {v : ℤ → ℤ × ℤ → ℂ} {w : ℤ → SmallRow → ℂ},
      1 ≤ Q → 1 ≤ N → 1 ≤ R → 0 ≤ H → Q ≤ x → N ≤ x → R ≤ x →
      0 ≤ D → D ≤ x^(t/8) → H*x ≤ D*Q^2*R^2*N*(Real.log x)^5 →
      (∀ p ∈ P, Valid p N R H) →
      (∀ p ∈ P, N ≤ (n p:ℝ) ∧ N ≤ (u p:ℝ) ∧ R ≤ (r p:ℝ)) →
      (∀ q ∈ I, central Q q) →
      (∀ q ∈ I, ∀ z ∈ L q, central Q z.1 ∧ central R z.2) →
      (∀ q ∈ I, ∀ z ∈ L q, ‖v q z‖ ≤ 1) →
      (∀ q ∈ I, ∀ p ∈ P, ‖w q p‖ ≤ 1) →
      Q^2*R ≤ x^(1-6*t)*N → N^6*Q^7*R^8 ≤ x^(4-12*t) →
      ‖rawD2 a d P I L w v‖ ≤ A*N^2/x^t := by
  classical
  obtain ⟨A,hA,hd⟩ := d2_unseparated ht ht' ha
  refine ⟨2*A,by positivity,?_⟩
  filter_upwards [hd] with x he
  intro d Q N R H D P I L v w hq hn hr hh hq' hn' hr' hD hD' hH hp hl hi hL hv hw h₁ h₂
  have hq₀ : 0 < Q := by linarith
  have hn₀ : 0 < N := by linarith
  have hr₀ : 0 < R := by linarith
  have hqr := one_le_mul_of_one_le_of_one_le hq hr
  have hqr₀ := mul_pos hq₀ hr₀
  have hden : ∀ p ∈ P, N^2*R ≤ (den p:ℝ) := by
    intro p h
    obtain ⟨hn₁,hn₂,hr₂⟩ := hl p h
    rw [den,base,Int.cast_mul,Int.cast_mul,show N^2*R = N*R*N by ring]
    exact mul_le_mul (mul_le_mul hn₁ hr₂ hr₀.le (hn₀.trans_le hn₁).le) hn₂
      hn₀.le (mul_nonneg (hn₀.trans_le hn₁).le (hr₀.trans_le hr₂).le)
  have hz (q : ℤ) (hq₁ : q ∈ I) (z : ℤ × ℤ) (hz₁ : z ∈ L q) :
      0 < z.1 ∧ 0 < z.2 ∧ Q*R ≤ ((z.1*z.2:ℤ):ℝ) ∧ ((z.1*z.2:ℤ):ℝ) ≤ 4*Q*R := by
    obtain ⟨⟨ha₁,ha₂⟩,hb₁,hb₂⟩ := hL q hq₁ z hz₁
    have ha₀ := hq₀.trans_le ha₁
    have hb₀ := hr₀.trans_le hb₁
    rw [Int.cast_mul]
    refine ⟨by exact_mod_cast ha₀,by exact_mod_cast hb₀,
      mul_le_mul ha₁ hb₁ hr₀.le ha₀.le,?_⟩
    exact (mul_le_mul ha₂ hb₂ hb₀.le (by positivity)).trans (le_of_eq (by ring))
  have hpiece (T : Factors) {S : ℝ} (hs : 1 ≤ S) (hs' : S ≤ 4*Q*R)
      (hsub : ∀ q, T q ⊆ L q) (hc : ∀ q ∈ I, ∀ z ∈ T q, central S (z.1*z.2)) :
      ‖rawD2 a d P I T w v‖ ≤ A*N^2/x^t := by
    rw [rawD2_eq hqr₀]
    apply he hq hn hr hh hs hs' hq' hn' hr' hD hD' hH hp hden
      (fun {q} h => central_mem hq₀ (hi q h)) _ _ _ h₁ h₂
    · intro q h z h'
      obtain ⟨h₃,h₄,_⟩ := hz q h z (hsub q h')
      exact ⟨h₃,h₄,hc q h z h'⟩
    · intro q h z h'
      exact scaleD2_norm hqr₀ (hz q h z (hsub q h')).2.2.1 (hv q h z (hsub q h'))
    · intro q h p h'
      rw [scaleInner]
      split
      · apply scaleD2_norm hqr₀ _ (hw q h p h')
        rw [Int.cast_mul,mul_comm Q]
        exact mul_le_mul (hl p h').2.2 (hi q h).1 hq₀.le (hr₀.trans_le (hl p h').2.2).le
      simp
  let small := fun z : ℤ × ℤ => ((z.1*z.2:ℤ):ℝ) ≤ 2*(Q*R)
  let T := fun q => (L q).filter small
  let U := fun q => (L q).filter fun z => ¬ small z
  have hsum : rawD2 a d P I L w v = rawD2 a d P I T w v + rawD2 a d P I U w v := by
    classical
    unfold rawD2 T U
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro q _
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hsmall := hpiece T hqr (by linarith) (fun _ => filter_subset _ _) (by
    intro q h z hz'
    obtain ⟨hz₁,hz₂⟩ := mem_filter.mp hz'
    exact ⟨(hz q h z hz₁).2.2.1,hz₂⟩)
  have hlarge := hpiece U (by linarith : 1 ≤ 2*(Q*R)) (by linarith) (fun _ => filter_subset _ _) (by
    intro q h z hz'
    obtain ⟨hz₁,hz₂⟩ := mem_filter.mp hz'
    exact ⟨(not_le.mp hz₂).le,(hz q h z hz₁).2.2.2.trans (le_of_eq (by ring))⟩)
  rw [hsum]
  apply (norm_add_le _ _).trans
  exact (add_le_add hsmall hlarge).trans (le_of_eq (by ring))

end SmallRow

end FactorRow
end MaynardReduction
