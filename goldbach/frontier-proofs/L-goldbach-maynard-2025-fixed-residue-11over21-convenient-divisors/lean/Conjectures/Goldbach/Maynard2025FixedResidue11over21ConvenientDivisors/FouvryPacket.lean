import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DISigned
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.D2Dispersion

namespace MaynardReduction.FactorRow
namespace FouvryPacket
open Finset Real Filter SmallRow
open scoped Classical

-- The modulus of the common progression is q. The other two factors
-- enter the DI expression in the order b,y rather than y,b.
def stem (q : ℤ) (z : ℤ × ℤ) : ℤ × ℤ := (z.1,(z.2-z.1)/q)

def fit (q : ℤ) (z : ℤ × ℤ) : Prop :=
  q ∣ z.1-z.2 ∧ IsCoprime z.1 q ∧ IsCoprime z.2 q

noncomputable def family (A : Finset (ℤ × ℤ)) : Family :=
  fun q => (A.filter (fit q)).image (stem q)

noncomputable def carrier (J Y : Finset ℤ) :=
  (Y ×ˢ Y ×ˢ J).filter fun p => IsCoprime p.1 p.2.2

theorem stem_shift {q : ℤ} {z : ℤ × ℤ} (h : fit q z) :
    shifted q (stem q z) = z.2 := by
  have hd : q ∣ z.2-z.1 := by rw [← neg_sub]; exact dvd_neg.mpr h.1
  simp only [shifted,stem,Int.ediv_mul_cancel hd]
  ring

theorem stem_inj (A : Finset (ℤ × ℤ)) (q : ℤ) :
    Set.InjOn (stem q) (A.filter (fit q)) := by
  intro z hz p hp he
  have h₁ := congrArg Prod.fst he
  exact Prod.ext h₁
    ((stem_shift (mem_filter.mp hz).2).symm.trans
      ((congrArg (shifted q) he).trans (stem_shift (mem_filter.mp hp).2)))

theorem stem_live {q y b : ℤ} {z : ℤ × ℤ} (hf : fit q z)
    (hb : IsCoprime b q) :
    dispersionGate q y b z.1 z.2 ↔ live b y q (stem q z) := by
  rw [live,stem_shift hf]
  simp only [stem,dispersionGate,IsCoprime.mul_left_iff,IsCoprime.mul_right_iff]
  obtain ⟨h,h₁,h₂⟩ := hf
  constructor
  · rintro ⟨hy,_,⟨_,hny⟩,⟨_,hub⟩,hnu,_⟩
    exact ⟨⟨hnu.symm,hny.symm⟩,hub,hy⟩
  rintro ⟨⟨hun,hyn⟩,hub,hy⟩
  exact ⟨hy,hb,⟨h₁,hyn.symm⟩,⟨h₂,hub⟩,hun.symm,h⟩

theorem gate_fit {q y b n u : ℤ} (h : dispersionGate q y b n u) : fit q (n,u) :=
  ⟨h.2.2.2.2.2,(IsCoprime.mul_right_iff.mp h.2.2.1).1,
    (IsCoprime.mul_right_iff.mp h.2.2.2.1).1⟩

def room (N : ℝ) (z : ℤ × ℤ) :=
  central N z.1 ∧ central N z.2 ∧ z.1 ≠ z.2 ∧ IsCoprime z.1 z.2

theorem rows_reduced {N : ℝ} {J : Finset ℤ} {A : Finset (ℤ × ℤ)}
    (hn : 0 < N) (hj : ∀ q ∈ J, 0 < q) (ha : ∀ z ∈ A, room N z) :
    Reduced (family A) J := by
  refine ⟨hj,?_,?_⟩
  · intro q _ p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    obtain ⟨h₁,h₂,h₃,_⟩ := ha _ (mem_filter.mp hz).1
    rw [stem_shift (mem_filter.mp hz).2]
    refine ⟨(central_natAbs hn h₁).1,?_,(central_natAbs hn h₂).1⟩
    intro h
    have he := stem_shift (mem_filter.mp hz).2
    rw [shifted,h,zero_mul,add_zero] at he
    exact h₃ he
  intro q _ p hp
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
  rw [stem_shift (mem_filter.mp hz).2]
  exact (ha _ (mem_filter.mp hz).1).2.2.2.symm

theorem rows_local {N Q : ℝ} {J : Finset ℤ} {A : Finset (ℤ × ℤ)}
    (hn : 0 < N) (hq : 0 < Q) (hj : ∀ q ∈ J, Q ≤ (q:ℝ))
    (ha : ∀ z ∈ A, room N z) :
    LocalRanges (family A) J N Q ∧ LowerRows (family A) J N := by
  have hh (z : ℤ) (h : central N z) : N ≤ (z.natAbs:ℝ) := by
    rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos (hn.trans_le h.1)]
    exact h.1
  refine ⟨⟨?_⟩,?_⟩
  · intro q hq' p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    obtain ⟨h₁,h₂,_⟩ := ha _ (mem_filter.mp hz).1
    have hs := stem_shift (mem_filter.mp hz).2
    rw [hs]
    refine ⟨(central_natAbs hn h₁).2,(central_natAbs hn h₂).2,?_⟩
    rw [le_div_iff₀ hq]
    apply le_trans (mul_le_mul_of_nonneg_left (hj q hq') (Nat.cast_nonneg _))
    have he : (stem q z).2*q = z.2-z.1 := by rw [shifted] at hs; change z.1+_ = _ at hs; omega
    rw [Nat.cast_natAbs,Int.cast_abs,← abs_of_pos (hq.trans_le (hj q hq')),
      ← abs_mul,← Int.cast_mul,he,Int.cast_sub]
    exact abs_le.mpr ⟨by linarith [h₁.2,h₂.1],by linarith [h₂.2,h₁.1]⟩
  intro q _ p hp
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
  obtain ⟨h₁,h₂,_⟩ := ha _ (mem_filter.mp hz).1
  rw [stem_shift (mem_filter.mp hz).2]
  exact ⟨hh _ h₁,hh _ h₂⟩

noncomputable def arch (θ η : ℝ) (j : ℕ) :=
  packetHat (θ/j)*circle (η/j)

noncomputable def rowWeight (a : ℤ) (M : ℝ) (α : ℤ → ℂ) (j : ℕ) : InputWeight :=
  fun q n k h => α n*star (α (n+k*q))*
    arch ((h:ℝ)*M/q) (((a:ℝ)*h)/((q:ℝ)*n)) j

noncomputable def coefficient (ℓ : ℤ → ℤ → ℂ) (p : Triple) :=
  ℓ p.2.2 p.2.1*star (ℓ p.2.2 p.1)/
    (((p.2.2:ℝ):ℂ)*((p.2.1:ℝ):ℂ)*((p.1:ℝ):ℂ))

def radius (p : Triple) := (p.2.1*p.1).natAbs

noncomputable def varying (P : Finset Triple) (u : Coef) (T : Family) (H : Finset ℤ)
    (a : ℤ) (W : ℕ → InputWeight) :=
  ∑ p ∈ P, u p * innerSum T H a (W (radius p)) p

noncomputable def packet (a : ℤ) (M : ℝ) (J Y : Finset ℤ) (A : Finset (ℤ × ℤ))
    (H : Finset ℤ) (α : ℤ → ℂ) (ℓ : ℤ → ℤ → ℂ) :=
  ∑ q ∈ J, ∑ b ∈ Y, ∑ y ∈ Y, ℓ q y*star (ℓ q b)*e2Column a q M A H α y b

theorem wave_identity {q y b : ℤ} {z : ℤ × ℤ} (hq : 0 < q) (hy : 0 < y)
    (hb : 0 < b) (hn : 0 < z.1) (hbc : IsCoprime b q) (hf : fit q z)
    (a : ℤ) (M : ℝ) (α : ℤ → ℂ) (ℓ : ℤ → ℤ → ℂ) (h : ℤ) :
    let p : Triple := (b,y,q)
    ℓ q y*star (ℓ q b)*
      (if dispersionGate q y b z.1 z.2 then
        α z.1*star (α z.2)/(((q:ℝ):ℂ)*((y:ℝ):ℂ)*((b:ℝ):ℂ))*
          packetHat ((h:ℝ)*M/((q:ℝ)*y*b))*
            (exponential (a*h) (z.1*b) (q*y).natAbs*
              exponential (a*h) (z.2*(q*y)) b.natAbs)
      else 0) =
    coefficient ℓ p *
      (if live b y q (stem q z) then
        term (rowWeight a M α (radius p)) (-a) b y q z.1 (stem q z).2 h else 0) := by
  classical
  dsimp only
  by_cases hg : dispersionGate q y b z.1 z.2
  · have hc : IsCoprime (z.2*(q*y)) (z.1*b) := by
      obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := hg
      rw [IsCoprime.mul_left_iff,IsCoprime.mul_right_iff,IsCoprime.mul_right_iff]
      exact ⟨⟨h₅.symm,(IsCoprime.mul_right_iff.mp h₄).2⟩,
        h₃.symm,IsCoprime.mul_left_iff.mpr ⟨h₂.symm,h₁⟩⟩
    have he : z.2 = z.1+(stem q z).2*q := (stem_shift hf).symm
    rw [ite_eq_left hg,ite_eq_left ((stem_live hf hbc).mp hg),
      fouvry_reciprocity (mul_pos hq hy) hb hn hc he,term,rowWeight,← he]
    have hj : ((y*b).natAbs:ℝ) = (y:ℝ)*b := by
      rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_mul,abs_of_pos]
      exact_mod_cast mul_pos hy hb
    simp only [arch,radius,coefficient,hj,Int.cast_mul,neg_mul]
    rw [show ((h:ℝ)*M/q)/((y:ℝ)*b) = (h:ℝ)*M/((q:ℝ)*y*b) by rw [div_div,mul_assoc],
      show ((a:ℝ)*h)/((q:ℝ)*z.1)/((y:ℝ)*b) =
        ((a:ℝ)*h)/((q:ℝ)*y*((z.1:ℝ)*b)) by rw [div_div]; congr 1; ring]
    ring
  rw [ite_eq_right hg,ite_eq_right (fun h' => hg ((stem_live hf hbc).mpr h'))]
  simp

theorem column_identity {q y b : ℤ} {A : Finset (ℤ × ℤ)} (hq : 0 < q)
    (hy : 0 < y) (hb : 0 < b) (hn : ∀ z ∈ A, 0 < z.1)
    (a : ℤ) (M : ℝ) (α : ℤ → ℂ) (ℓ : ℤ → ℤ → ℂ) (H : Finset ℤ) :
    let p : Triple := (b,y,q)
    ℓ q y*star (ℓ q b)*e2Column a q M A H α y b =
      if IsCoprime b q then coefficient ℓ p *
        innerSum (family A) H (-a) (rowWeight a M α (radius p)) p else 0 := by
  dsimp only
  by_cases hbc : IsCoprime b q
  · rw [ite_eq_left hbc]
    simp only [e2Column,innerSum,family,sum_image (stem_inj A q),sum_filter,mul_sum]
    apply sum_congr rfl
    intro z hz
    by_cases hf : fit q z
    · rw [ite_eq_left hf]
      let w := rowWeight a M α (radius (b,y,q))
      have hw : wave H w (-a) b y q (stem q z) =
          ∑ h ∈ H, if live b y q (stem q z) then
            term w (-a) b y q z.1 (stem q z).2 h else 0 := by
        by_cases h : live b y q (stem q z) <;> simp only [wave,h,ite_true,ite_false,sum_const_zero]
        rfl
      rw [hw,mul_sum]
      exact sum_congr rfl (fun h _ => wave_identity hq hy hb (hn _ hz) hbc hf _ _ _ _ h)
    have hg : ¬ dispersionGate q y b z.1 z.2 := fun h => hf (gate_fit h)
    simp only [hf,hg,ite_false,mul_zero,sum_const_zero]
  have hg : ∀ n u, ¬ dispersionGate q y b n u := fun _ _ h => hbc h.2.1
  simp [hbc,e2Column,hg]

theorem packet_identity {J Y : Finset ℤ} {A : Finset (ℤ × ℤ)}
    (hq : ∀ q ∈ J, 0 < q) (hy : ∀ y ∈ Y, 0 < y) (hn : ∀ z ∈ A, 0 < z.1)
    (a : ℤ) (M : ℝ) (α : ℤ → ℂ) (ℓ : ℤ → ℤ → ℂ) (H : Finset ℤ) :
    packet a M J Y A H α ℓ =
      varying (carrier J Y) (coefficient ℓ) (family A) H (-a) (rowWeight a M α) := by
  simp only [packet,varying,carrier,sum_filter,sum_product]
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy'
  exact sum_congr rfl fun q hq' => column_identity (hq q hq') (hy y hy') (hy b hb) hn a M α ℓ H

def rowBound (T : Family) (J H : Finset ℤ) (w : InputWeight) (L : ℝ) :=
  ∀ q ∈ J, ∀ z ∈ T q, ∀ h ∈ H, ‖w q z.1 z.2 h‖ ≤ L

noncomputable def restrictWeight (w : InputWeight) (L : ℝ) : InputWeight :=
  fun q n k h => if ‖w q n k h‖ ≤ L then w q n k h/(L:ℂ) else 0

theorem restrict_norm {L : ℝ} (hl : 0 < L) (w : InputWeight) (q n k h : ℤ) :
    ‖restrictWeight w L q n k h‖ ≤ 1 := by
  unfold restrictWeight
  split
  · rwa [norm_div,Complex.norm_real,Real.norm_of_nonneg hl.le,div_le_iff₀ hl,one_mul]
  simp

theorem restrict_bound {P : Finset Triple} {J H : Finset ℤ} {T : Family}
    {a : ℤ} {u : Coef} {L B : ℝ} {w : InputWeight}
    (hp : ∀ p ∈ P, p.2.2 ∈ J) (hl : 0 < L) (hw : rowBound T J H w L)
    (hb : ∀ w' : InputWeight, (∀ q n k : ℤ, ∀ h ∈ H, ‖w' q n k h‖ ≤ 1) →
      ‖weighted P u (innerSum T H a w')‖ ≤ B) :
    ‖weighted P u (innerSum T H a w)‖ ≤ L*B := by
  have he : weighted P u (innerSum T H a w) =
      (L:ℂ)*weighted P u (innerSum T H a (restrictWeight w L)) := by
    rw [weighted,weighted,mul_sum]
    apply sum_congr rfl
    intro p h
    rw [mul_left_comm (L:ℂ)]
    congr 1
    rw [innerSum,innerSum,mul_sum]
    apply sum_congr rfl
    intro z hz
    by_cases hv : live p.1 p.2.1 p.2.2 z
    · simp only [wave,hv,ite_true,mul_sum]
      apply sum_congr rfl
      intro i hi
      simp only [term,restrictWeight,hw _ (hp _ h) z hz i hi,ite_true]
      rw [← mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast hl.ne' : (L:ℂ) ≠ 0)]
    simp [wave,hv]
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg hl.le]
  exact mul_le_mul_of_nonneg_left (hb _ (fun _ _ _ _ _ => restrict_norm hl _ _ _ _ _)) hl.le

noncomputable def diff (R : ℝ) (W : ℕ → InputWeight) (j : ℕ) : InputWeight :=
  fun q n k h => if R ≤ (j:ℝ) then W (j+1) q n k h-W j q n k h else 0

noncomputable def cutoff (u : Coef) (j : ℕ) : Coef :=
  fun p => if radius p ≤ j then u p else 0

theorem inner_diff {R : ℝ} {j : ℕ} (hj : R ≤ (j:ℝ)) (T : Family)
    (H : Finset ℤ) (a : ℤ) (W : ℕ → InputWeight) (p : Triple) :
    innerSum T H a (diff R W j) p =
      innerSum T H a (W (j+1)) p-innerSum T H a (W j) p := by
  simp only [innerSum,← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  by_cases h : live p.1 p.2.1 p.2.2 z
  · simp only [wave,h,ite_true,term,diff,hj,sub_mul,sum_sub_distrib]
  simp [wave,h]

theorem varying_split {P : Finset Triple} {R : ℝ} {K : ℕ}
    (hp : ∀ p ∈ P, R ≤ (radius p:ℝ) ∧ radius p ≤ K)
    (u : Coef) (T : Family) (H : Finset ℤ) (a : ℤ) (W : ℕ → InputWeight) :
    varying P u T H a W =
      weighted P u (innerSum T H a (W K)) -
        ∑ j ∈ range K, weighted P (cutoff u j) (innerSum T H a (diff R W j)) := by
  unfold varying weighted
  rw [sum_comm (s := range K),← sum_sub_distrib]
  apply sum_congr rfl
  intro p h
  obtain ⟨hl,hu⟩ := hp _ h
  have he : (range K).filter (fun j => radius p ≤ j) = Ico (radius p) K := by
    ext j
    simp only [mem_filter,mem_range,mem_Ico,and_comm]
  simp only [cutoff,ite_mul,zero_mul,← sum_filter,he]
  rw [← mul_sum]
  have hh : (∑ j ∈ Ico (radius p) K, innerSum T H a (diff R W j) p) =
      innerSum T H a (W K) p-innerSum T H a (W (radius p)) p := by
    rw [← sum_Ico_sub (fun j => innerSum T H a (W j) p) hu]
    exact sum_congr rfl fun _ hj =>
      inner_diff (hl.trans (Nat.cast_le.mpr (mem_Ico.mp hj).1)) _ _ _ _ _
  rw [hh]
  ring

theorem varying_bound {P : Finset Triple} {T : Family} {u : Coef} {a : ℤ}
    {J H : Finset ℤ} {W : ℕ → InputWeight} {R U B L F : ℝ} {K : ℕ}
    (hr : 0 < R) (hl : 0 < L) (hf : 0 < F) (hb : 0 ≤ B)
    (hp : ∀ p ∈ P, p.2.2 ∈ J) (hK : (K:ℝ) ≤ 4*R)
    (hs : ∀ p ∈ P, R ≤ (radius p:ℝ) ∧ radius p ≤ K)
    (hu : ∀ p ∈ P, ‖u p‖ ≤ U)
    (hw : rowBound T J H (W K) L)
    (hd : ∀ j : ℕ, R ≤ (j:ℝ) → ∀ q ∈ J, ∀ z ∈ T q, ∀ h ∈ H,
      ‖W (j+1) q z.1 z.2 h-W j q z.1 z.2 h‖ ≤ F/R)
    (hc : ∀ {u' : Coef}, (∀ p ∈ P, ‖u' p‖ ≤ U) → ∀ w' : InputWeight,
      (∀ q n k : ℤ, ∀ h ∈ H, ‖w' q n k h‖ ≤ 1) → ‖weighted P u' (innerSum T H a w')‖ ≤ B) :
    ‖varying P u T H a W‖ ≤ (L+4*F)*B := by
  rw [varying_split hs]
  apply (norm_sub_le _ _).trans
  rw [add_mul]
  apply add_le_add (restrict_bound hp hl hw (hc hu))
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _j ∈ range K, F/R*B)
  · apply sum_le_sum
    intro j _
    have hu' : ∀ p ∈ P, ‖cutoff u j p‖ ≤ U := by
      intro p h
      unfold cutoff
      split
      · exact hu _ h
      rw [norm_zero]
      exact (norm_nonneg _).trans (hu _ h)
    apply restrict_bound hp (by positivity) _ (hc hu')
    intro q hq z hz h hh
    unfold diff
    split
    · exact hd _ (by assumption) q hq z hz h hh
    rw [norm_zero]
    positivity
  rw [sum_const,card_range,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ F/R*B)).trans_eq
    (by field_simp)

theorem arch_bound (θ η : ℝ) (j : ℕ) : ‖arch θ η j‖ ≤ 3 := by
  rw [arch,norm_mul,circle_norm,mul_one]
  exact packetHat_norm _

theorem arch_step {R X θ η : ℝ} {j : ℕ} (hr : 0 < R) (hx : 0 < X)
    (hj : R ≤ (j:ℝ)) (hθ : |θ| ≤ R*X) (hη : |η| ≤ R*X) :
    ‖arch θ η (j+1)-arch θ η j‖ ≤ 48*Real.pi*X/R := by
  let a := packetHat (θ/((j+1:ℕ):ℝ))
  let b := packetHat (θ/j)
  let u := circle (η/((j+1:ℕ):ℝ))
  let v := circle (η/j)
  have h₁ : ‖a-b‖ ≤ 36*Real.pi*(X/R) :=
    (packetHat_variation _ _).trans (mul_le_mul_of_nonneg_left
      (reciprocal_step hr hx hj hθ) (by positivity))
  have h₂ : ‖u-v‖ ≤ 4*Real.pi*(X/R) :=
    (circle_diff_bound _ _).trans (mul_le_mul_of_nonneg_left
      (reciprocal_step hr hx hj hη) (by positivity))
  change ‖a*u-b*v‖ ≤ _
  rw [show a*u-b*v = (a-b)*u+b*(u-v) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,show ‖u‖ = 1 from circle_norm _,mul_one]
  exact (add_le_add h₁ (mul_le_mul (packetHat_norm _) h₂ (norm_nonneg _)
    (by norm_num))).trans_eq (by ring)

theorem arch_window {q n h a : ℤ} {Q N M X R : ℝ} (hq : 0 < Q)
    (hn : 0 < N) (hm : 0 < M) (hx : 0 < X) (hr : 0 < R)
    (hq' : Q ≤ (q:ℝ)) (hn' : N ≤ (n:ℝ)) (ha : |(a:ℝ)| ≤ M*N)
    (hh : |(h:ℝ)| *M ≤ Q*R*X) :
    |(h:ℝ)*M/q| ≤ R*X ∧ |(a:ℝ)*h/((q:ℝ)*n)| ≤ R*X := by
  have hq₀ := hq.trans_le hq'
  have hn₀ := hn.trans_le hn'
  have he : |(h:ℝ)| *M ≤ R*X*q := hh.trans
    ((le_of_eq (show Q*R*X = R*X*Q by ring)).trans
      (mul_le_mul_of_nonneg_left hq' (by positivity)))
  rw [abs_div,abs_div,abs_mul,abs_mul,abs_of_pos hm,abs_of_pos hq₀,
    abs_of_pos (mul_pos hq₀ hn₀),div_le_iff₀ hq₀,div_le_iff₀ (mul_pos hq₀ hn₀)]
  refine ⟨he,?_⟩
  apply (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans
  apply le_trans (b := |(h:ℝ)| *M*N)
  · exact le_of_eq (by ring)
  exact (mul_le_mul he hn' hn.le (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 880000 in
theorem packet_bound {J Y H : Finset ℤ} {A : Finset (ℤ × ℤ)}
    {a : ℤ} {M N Q R X B G : ℝ} {α : ℤ → ℂ} {ℓ : ℤ → ℤ → ℂ}
    (hm : 0 < M) (hn : 0 < N) (hq : 0 < Q) (hr : 0 < R) (hx : 0 < X)
    (hb : 0 ≤ B) (hg : 0 < G) (ha : |(a:ℝ)| ≤ M*N)
    (hj : ∀ q ∈ J, Q ≤ (q:ℝ)) (hy : ∀ y ∈ Y, central R y)
    (hz : ∀ z ∈ A, room N z)
    (hα : ∀ z ∈ A, ‖α z.1‖ ≤ G ∧ ‖α z.2‖ ≤ G)
    (hℓ : ∀ q ∈ J, ∀ y ∈ Y, ‖ℓ q y‖ ≤ 1)
    (hh : ∀ h ∈ H, |(h:ℝ)| *M ≤ Q*R^2*X)
    (hc : ∀ {u : Coef}, (∀ p ∈ carrier J Y, ‖u p‖ ≤ 1/(Q*R^2)) → ∀ w : InputWeight,
      (∀ q n k : ℤ, ∀ h ∈ H, ‖w q n k h‖ ≤ 1) →
        ‖weighted (carrier J Y) u (innerSum (family A) H (-a) w)‖ ≤ B) :
    ‖packet a M J Y A H α ℓ‖ ≤ (G^2*3+4*(G^2*(48*Real.pi*X)))*B := by
  have hj₀ : ∀ q ∈ J, 0 < q := fun _ h => by exact_mod_cast hq.trans_le (hj _ h)
  have hy₀ : ∀ y ∈ Y, 0 < y := fun _ h => (central_natAbs hr (hy _ h)).1
  have hz₀ : ∀ z ∈ A, 0 < z.1 := fun _ h => (central_natAbs hn (hz _ h).1).1
  have hp : ∀ p ∈ carrier J Y, p.2.2 ∈ J := fun _ h =>
    (mem_product.mp (mem_product.mp (mem_filter.mp h).1).2).2
  have hs : ∀ p ∈ carrier J Y, R^2 ≤ (radius p:ℝ) ∧ radius p ≤ ⌊4*R^2⌋₊ := by
    intro p h
    obtain ⟨hb',h'⟩ := mem_product.mp (mem_filter.mp h).1
    obtain ⟨hy',_⟩ := mem_product.mp h'
    obtain ⟨hl,hu⟩ := hy _ hy'
    obtain ⟨hl',hu'⟩ := hy _ hb'
    have he : (radius p:ℝ) = (p.2.1:ℝ)*p.1 := by
      rw [radius,Nat.cast_natAbs,Int.cast_abs,Int.cast_mul,abs_of_pos
        (mul_pos (hr.trans_le hl) (hr.trans_le hl'))]
    refine ⟨by rw [he,sq]; exact mul_le_mul hl hl' hr.le (hr.trans_le hl).le,Nat.le_floor ?_⟩
    rw [he]
    exact (mul_le_mul hu hu' (hr.trans_le hl').le (by positivity)).trans_eq (by ring)
  have hu : ∀ p ∈ carrier J Y, ‖coefficient ℓ p‖ ≤ 1/(Q*R^2) := by
    intro p h
    obtain ⟨hb',h'⟩ := mem_product.mp (mem_filter.mp h).1
    obtain ⟨hy',hq'⟩ := mem_product.mp h'
    have hl := (hy _ hy').1
    have hl' := (hy _ hb').1
    have hlq := hj _ hq'
    rw [coefficient,norm_div,norm_mul,norm_star,norm_mul,norm_mul]
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hq.trans_le hlq),
      abs_of_pos (hr.trans_le hl),abs_of_pos (hr.trans_le hl')]
    refine div_le_div₀ zero_le_one ?_ (by positivity) ?_
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hℓ _ hq' _ hy')).trans (hℓ _ hq' _ hb')
    rw [sq,← mul_assoc]
    exact mul_le_mul (mul_le_mul hlq hl hr.le (hq.trans_le hlq).le) hl' hr.le
      (mul_nonneg (hq.trans_le hlq).le (hr.trans_le hl).le)
  have hw : ∀ q ∈ J, ∀ z ∈ family A q, ‖α z.1 * star (α (z.1+z.2*q))‖ ≤ G^2 ∧ N ≤ (z.1:ℝ) := by
    intro q _ z h
    obtain ⟨z',hz',rfl⟩ := mem_image.mp h
    obtain ⟨h₁,h₂⟩ := hα _ (mem_filter.mp hz').1
    have he := stem_shift (mem_filter.mp hz').2
    rw [shifted] at he
    rw [he,norm_mul,norm_star,sq]
    exact ⟨mul_le_mul h₁ h₂ (norm_nonneg _) hg.le,(hz _ (mem_filter.mp hz').1).1.1⟩
  rw [packet_identity hj₀ hy₀ hz₀]
  apply varying_bound (sq_pos_of_pos hr) (by positivity) (by positivity) hb hp
    (Nat.floor_le (by positivity)) hs hu _ _ hc
  · intro q h z h' k _
    rw [rowWeight,norm_mul]
    exact mul_le_mul (hw _ h _ h').1 (arch_bound _ _ _) (norm_nonneg _) (by positivity)
  intro j h q h' z hz' k hk
  obtain ⟨hw₀,hN⟩ := hw _ h' _ hz'
  obtain ⟨hθ,hη⟩ := arch_window hq hn hm hx (sq_pos_of_pos hr) (hj _ h') hN ha (hh _ hk)
  unfold rowWeight
  rw [← mul_sub,norm_mul,mul_div_assoc (G^2)]
  exact mul_le_mul hw₀ (arch_step (sq_pos_of_pos hr) hx h hθ hη)
    (norm_nonneg _) (by positivity)

set_option maxHeartbeats 880000 in
theorem di_packet {t : ℝ} (ht : 0 < t) {a : ℤ} (ha : a ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {n q r M G : ℝ}
      {J Y H : Finset ℤ} {A : Finset (ℤ × ℤ)} {α : ℤ → ℂ} {ℓ : ℤ → ℤ → ℂ},
      0 ≤ q → 1/2-t ≤ q+r → FouvryRange n q r t →
      0 < M → 1 ≤ G → |(a:ℝ)| ≤ M*x^n →
      (J.card:ℝ) ≤ 4*x^q → (∀ d ∈ J, x^q ≤ (d:ℝ)) → (∀ y ∈ Y, central (x^r) y) →
      (∀ z ∈ A, room (x^n) z) → (∀ z ∈ A, ‖α z.1‖ ≤ G ∧ ‖α z.2‖ ≤ G) →
      (∀ d ∈ J, ∀ y ∈ Y, ‖ℓ d y‖ ≤ 1) → (0:ℤ) ∉ H →
      (∀ h ∈ H, (h.natAbs:ℝ) ≤ x^q*(x^r)^2*x^n*(Real.log x)^5/x) →
      (∀ h ∈ H, |(h:ℝ)| *M ≤ x^q*(x^r)^2*G) →
      ‖packet a M J Y A H α ℓ‖ ≤ C*(x^n)^2*G^3/(x^q*x^t) := by
  obtain ⟨C,hC,h⟩ := di_weighted ht (neg_ne_zero.mpr ha)
  refine ⟨(3+192*Real.pi)*C,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with x h hx
  intro n q r M G J Y H A α ℓ hq hqr hf hm hg ha' hj hd hy hz hα hℓ h₀ hh hh'
  have hn : 0 < x^n := by positivity
  have hq' : 0 < x^q := by positivity
  have hg' : 0 < G := by linarith
  have hred := rows_reduced (J := J) hn (fun _ h => by exact_mod_cast hq'.trans_le (hd _ h)) hz
  obtain ⟨hlocal,hlo⟩ := rows_local hn hq' hd hz
  have hp : ∀ p ∈ carrier J Y, central (x^r) p.1 ∧ central (x^r) p.2.1 ∧ p.2.2 ∈ J := by
    intro p h
    obtain ⟨h₁,h'⟩ := mem_product.mp (mem_filter.mp h).1
    obtain ⟨h₂,h₃⟩ := mem_product.mp h'
    exact ⟨hy _ h₁,hy _ h₂,h₃⟩
  have hdi : ∀ {u : Coef}, (∀ p ∈ carrier J Y, ‖u p‖ ≤ 1/(x^q*(x^r)^2)) → ∀ w : InputWeight,
      (∀ d n k : ℤ, ∀ h ∈ H, ‖w d n k h‖ ≤ 1) →
      ‖weighted (carrier J Y) u (innerSum (family A) H (-a) w)‖ ≤ C*(x^n)^2/(x^q*x^t) :=
    by
      intro u hu w hw
      exact h hq hqr hf hred hlocal hlo hj h₀ hh hw hp hu
  apply (packet_bound (B := C*(x^n)^2/(x^q*x^t)) hm hn hq' (by positivity) hg' (by positivity) hg' ha'
    hd hy hz hα hℓ hh' hdi).trans
  have hs : G^2*3+4*(G^2*(48*Real.pi*G)) ≤ (3+192*Real.pi)*G^3 := by
    linarith only [pow_le_pow_right₀ hg (by decide : (2:ℕ) ≤ 3)]
  exact (mul_le_mul_of_nonneg_right hs (by positivity :
    0 ≤ C*(x^n)^2/(x^q*x^t))).trans_eq (by ring)

-- Use a smaller analysis variable to enter the critical DI window:
-- the physical sizes N,Q,R and the signed sum itself are unchanged.
structure Band (x N Q R ε : ℝ) : Prop where
  q : 1 ≤ Q
  r : 1 ≤ R
  n : Q*x^(ε/2) ≤ N
  lower : x^(1/2-5*ε/4) ≤ Q*R
  first : N^6*Q^3*R^2 ≤ x^(2-14*ε)
  second : N^3*Q^3*R^3 ≤ x^(2-14*ε)
  third : N^3*Q^3*R^4 ≤ x^(5/2-14*ε)
  level : (Q*R)^2 ≤ x^(1-7*ε/2)*N

theorem logged_band {n q r ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/1000)
    (hq : 0 ≤ q) (hn : q+ε/2 ≤ n) (hlo : 1/2-5*ε/4 ≤ q+r)
    (h₁ : 6*n+3*q+2*r ≤ 2-14*ε) (h₂ : 3*n+3*q+3*r ≤ 2-14*ε)
    (h₃ : 3*n+3*q+4*r ≤ 5/2-14*ε) (hl : 2*(q+r) ≤ 1-7*ε/2+n) :
    let s := 1-3*ε
    0 ≤ q/s ∧ 1/2-ε/100 ≤ q/s+r/s ∧ FouvryRange (n/s) (q/s) (r/s) (ε/100) := by
  let s := 1-3*ε
  have hs : 0 < s := by unfold s; linarith
  change 0 ≤ q/s ∧ 1/2-ε/100 ≤ q/s+r/s ∧ FouvryRange (n/s) (q/s) (r/s) (ε/100)
  have hn' : 6*n ≤ 1-23*ε/2 := by linarith
  refine ⟨div_nonneg hq hs.le,?_,?_⟩
  · rw [← add_div,le_div_iff₀ hs]
    unfold s
    nlinarith
  constructor
  · positivity
  all_goals
    field_simp
    unfold s
    nlinarith

set_option maxHeartbeats 750000 in
theorem band_lift {x N Q R ε : ℝ} (hx : 1 < x) (he : 0 < ε) (he' : ε ≤ 1/1000)
    (h : Band x N Q R ε) :
    let y := x^(1-3*ε)
    ∃ n q r : ℝ, y^n = N ∧ y^q = Q ∧ y^r = R ∧
      0 ≤ q ∧ 1/2-ε/100 ≤ q+r ∧ FouvryRange n q r (ε/100) := by
  have hx₀ : 0 < x := by linarith
  have hl := Real.log_pos hx
  have hq : 0 < Q := lt_of_lt_of_le zero_lt_one h.q
  have hr : 0 < R := lt_of_lt_of_le zero_lt_one h.r
  have hn : 0 < N := lt_of_lt_of_le (by positivity) h.n
  have h₁ := Real.log_le_log (by positivity) h.first
  have h₂ := Real.log_le_log (by positivity) h.second
  have h₃ := Real.log_le_log (by positivity) h.third
  have h₀ := Real.log_le_log (by positivity) h.lower
  have h₄ := Real.log_le_log (by positivity) h.level
  have h₅ := Real.log_le_log (by positivity) h.n
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,
    Real.log_rpow hx₀] at h₁ h₂ h₃
  rw [Real.log_rpow hx₀,Real.log_mul hq.ne' hr.ne'] at h₀
  rw [Real.log_pow,Real.log_mul hq.ne' hr.ne',Real.log_mul (by positivity) hn.ne',
    Real.log_rpow hx₀] at h₄
  rw [Real.log_mul hq.ne' (by positivity),Real.log_rpow hx₀] at h₅
  push_cast at h₁ h₂ h₃ h₄
  let u := fun z => Real.log z/Real.log x
  let s := 1-3*ε
  have hs : 0 < s := by unfold s; linarith
  have hq' : 0 ≤ u Q := div_nonneg (Real.log_nonneg h.q) hl.le
  have hn' : u Q+ε/2 ≤ u N := by unfold u; field_simp; linarith
  have hlo : 1/2-5*ε/4 ≤ u Q+u R := by unfold u; field_simp; linarith
  have ha : 6*u N+3*u Q+2*u R ≤ 2-14*ε := by unfold u; field_simp; linarith
  have hb : 3*u N+3*u Q+3*u R ≤ 2-14*ε := by unfold u; field_simp; linarith
  have hc : 3*u N+3*u Q+4*u R ≤ 5/2-14*ε := by unfold u; field_simp; linarith
  have hd : 2*(u Q+u R) ≤ 1-7*ε/2+u N := by unfold u; field_simp; linarith
  have hex {z : ℝ} (h : 0 < z) : (x^s)^(u z/s) = z := by
    unfold u
    rw [← Real.rpow_mul hx₀.le,mul_div_cancel₀ _ hs.ne',
      Real.rpow_def_of_pos hx₀,mul_div_cancel₀ _ hl.ne',Real.exp_log h]
  exact ⟨u N/s,u Q/s,u R/s,hex hn,hex hq,hex hr,logged_band he he' hq' hn' hlo ha hb hc hd⟩

theorem packet_saving {x ε : ℝ} (hx : 1 ≤ x) (he : 0 < ε) (he' : ε ≤ 1/1000) :
    (x^(ε/800))^3*x^(ε/200) ≤ (x^(1-3*ε))^(ε/100) := by
  have hx₀ : 0 < x := by linarith
  rw [← Real.rpow_mul_natCast hx₀.le,← Real.rpow_add hx₀,← Real.rpow_mul hx₀.le]
  apply Real.rpow_le_rpow_of_exponent_le hx
  push_cast
  nlinarith

theorem window_room {x ε M N : ℝ} (hx : 1 ≤ x) (he : 0 < ε)
    (hbig : 8 ≤ x^(2*ε)) (hmn : x ≤ 8*(M*N)) :
    x^(ε/800)*x^(1-3*ε) ≤ M*N := by
  have hx₀ : 0 < x := by linarith
  have hs : x^(ε/800)*x^(1-3*ε)*x^(2*ε) ≤ x := by
    rw [← Real.rpow_add hx₀,← Real.rpow_add hx₀]
    exact (Real.rpow_le_rpow_of_exponent_le hx (by linarith)).trans (Real.rpow_one _).le
  have h := (mul_le_mul_of_nonneg_left hbig
    (by positivity : 0 ≤ x^(ε/800)*x^(1-3*ε))).trans hs
  linarith

set_option maxHeartbeats 850000 in
theorem di_physical_packet {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/1000) {a : ℤ} (ha : a ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {M N Q R : ℝ}
      {J Y H : Finset ℤ} {A : Finset (ℤ × ℤ)} {α : ℤ → ℂ} {ℓ : ℤ → ℤ → ℂ},
      Band x N Q R ε → 0 < M → x ≤ 8*(M*N) →
      (J.card:ℝ) ≤ 4*Q → (∀ d ∈ J, Q ≤ (d:ℝ)) → (∀ y ∈ Y, central R y) →
      (∀ z ∈ A, room N z) → (∀ z ∈ A, ‖α z.1‖ ≤ x^(ε/800) ∧ ‖α z.2‖ ≤ x^(ε/800)) →
      (∀ d ∈ J, ∀ y ∈ Y, ‖ℓ d y‖ ≤ 1) → (0:ℤ) ∉ H →
      (∀ h ∈ H, |(h:ℝ)| *M ≤ Q*R^2*x^(ε/800)) →
      ‖packet a M J Y A H α ℓ‖ ≤ C*N^2/(Q*x^(ε/200)) := by
  obtain ⟨C,hC,h⟩ := di_packet (by positivity : 0 < ε/100) ha
  have hy := tendsto_rpow_atTop (show 0 < 1-3*ε by linarith)
  refine ⟨C,hC,?_⟩
  filter_upwards [hy.eventually h,(Real.tendsto_log_atTop.comp hy).eventually
      (eventually_ge_atTop (1:ℝ)),eventually_gt_atTop (1:ℝ),
      (tendsto_rpow_atTop (by positivity : 0 < 2*ε)).eventually (eventually_ge_atTop 8),
      eventually_ge_atTop (8*|(a:ℝ)|)] with x hdi hl hx hbig hxa
  intro M N Q R J Y H A α ℓ hband hm hmn hj hd hy' hz hα hℓ h₀ hh
  let y := x^(1-3*ε)
  have hx₀ : 0 < x := by linarith
  have hy₀ : 0 < y := by unfold y; positivity
  have hq₀ : 0 < Q := lt_of_lt_of_le zero_lt_one hband.q
  have hn₀ : 0 < N := lt_of_lt_of_le (by positivity) hband.n
  obtain ⟨n,q,r,hN,hQ,hR,hq,hqr,hf⟩ := band_lift hx he he' hband
  have hg := window_room hx.le he hbig hmn
  have hp := @hdi n q r M (x^(ε/800)) J Y H A α ℓ hq hqr hf hm (one_le_rpow hx.le (by positivity))
  rw [hN,hQ,hR] at hp
  have hcut : ∀ z ∈ H, (z.natAbs:ℝ) ≤ Q*R^2*N*(Real.log y)^5/y := by
    intro z h
    rw [Nat.cast_natAbs,Int.cast_abs,le_div_iff₀ hy₀]
    apply le_of_mul_le_mul_right _ hm
    have h₁ : |(z:ℝ)| *M*y ≤ Q*R^2*(M*N) := by
      apply le_trans (mul_le_mul_of_nonneg_right (hh _ h) hy₀.le)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hg (by positivity)
    have h₂ := le_mul_of_one_le_right (by positivity :
      0 ≤ Q*R^2*N*M) (one_le_pow₀ (show 1 ≤ Real.log y from hl) (n := 5))
    linarith only [h₁,h₂]
  apply (hp (by linarith) hj hd hy' hz hα hℓ h₀ hcut hh).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hs := packet_saving hx.le he he'
  linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ C*N^2*Q)]

end FouvryPacket
end MaynardReduction.FactorRow
