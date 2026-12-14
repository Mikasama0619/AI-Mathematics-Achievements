import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.D2Fourier

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

namespace SmallRow

-- Y is the set of products of factors. The same convolution occurs on
-- the two sides, and no injectivity of the product is imposed.
def productSet (I V : Finset ℤ) := (I ×ˢ V).image fun z => z.1*z.2

noncomputable def convolution (I V : Finset ℤ) (c : ℤ × ℤ → ℂ) (y : ℤ) :=
  ∑ z ∈ (I ×ˢ V).filter (fun z => z.1*z.2 = y), c z

theorem convolution_pair (I V : Finset ℤ) (c : ℤ × ℤ → ℂ) (F : ℤ → ℤ → ℂ) :
    (∑ b ∈ productSet I V, ∑ y ∈ productSet I V,
        convolution I V c y * star (convolution I V c b) * F y b) =
      ∑ w ∈ I ×ˢ V, ∑ z ∈ I ×ˢ V, c z * star (c w) * F (z.1*z.2) (w.1*w.2) := by
  have hm : ∀ z ∈ I ×ˢ V, z.1*z.2 ∈ productSet I V := fun _ hz => mem_image_of_mem _ hz
  rw [← sum_fiberwise_of_maps_to (s := I ×ˢ V) (t := productSet I V)
    (g := fun z : ℤ × ℤ => z.1*z.2) hm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm (t := I ×ˢ V),← sum_fiberwise_of_maps_to (s := I ×ˢ V) (t := productSet I V)
    (g := fun z : ℤ × ℤ => z.1*z.2) hm]
  apply sum_congr rfl
  intro y _
  simp only [convolution,star_sum,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  apply sum_congr rfl
  intro w hw
  rw [(mem_filter.mp hz).2,(mem_filter.mp hw).2]

def dispersionGate (d y b n₁ n₂ : ℤ) :=
  IsCoprime y b ∧ IsCoprime b d ∧ IsCoprime n₁ (d*y) ∧ IsCoprime n₂ (d*b) ∧
    IsCoprime n₁ n₂ ∧ d ∣ n₁-n₂

theorem dispersionGate_iff (d y q : ℤ) (p : SmallRow) :
    dispersionGate d y (r p*q) (n p) (u p) ↔ rawGate d q y p := by
  constructor
  · rintro ⟨hy,hb,hn,hu,hnu,hd⟩
    obtain ⟨hud,hub⟩ := IsCoprime.mul_right_iff.mp hu
    refine ⟨hd,hud,hy,hb.symm,hn.symm,?_⟩
    rw [mul_assoc]
    exact IsCoprime.mul_right_iff.mpr ⟨hnu.symm,hub⟩
  rintro ⟨hd,hud,hy,hb,hn,hu⟩
  rw [mul_assoc] at hu
  obtain ⟨hun,hub⟩ := IsCoprime.mul_right_iff.mp hu
  exact ⟨hy,hb.symm,hn.symm,IsCoprime.mul_right_iff.mpr ⟨hud,hub⟩,hun.symm,hd⟩

noncomputable def e2Column (a d : ℤ) (M : ℝ) (A : Finset (ℤ × ℤ)) (K : Finset ℤ)
    (α : ℤ → ℂ) (y b : ℤ) : ℂ := by
  classical
  exact ∑ t ∈ A, ∑ k ∈ K,
    if dispersionGate d y b t.1 t.2 then
      α t.1 * star (α t.2) / (((d:ℝ):ℂ)*((y:ℝ):ℂ)*((b:ℝ):ℂ)) *
        packetHat ((k:ℝ)*M / ((d:ℝ)*y*b)) *
        (exponential (a*k) (t.1*b) (d*y).natAbs * exponential (a*k) (t.2*(d*y)) b.natAbs)
    else 0

noncomputable def e2Slice (a d : ℤ) (M : ℝ) (I V : Finset ℤ) (A : Finset (ℤ × ℤ))
    (K : Finset ℤ) (c : ℤ × ℤ → ℂ) (α : ℤ → ℂ) :=
  ∑ b ∈ productSet I V, ∑ y ∈ productSet I V,
    convolution I V c y * star (convolution I V c b) * e2Column a d M A K α y b

def packRow : (ℤ × ℤ) × ℤ × ℤ ↪ SmallRow where
  toFun x := (x.1.1,x.1.2,x.2.1,x.2.2)
  inj' := by
    rintro ⟨⟨n,u⟩,r,h⟩ ⟨⟨m,v⟩,s,k⟩
    simp [and_assoc]

def e2Rows (A : Finset (ℤ × ℤ)) (V K : Finset ℤ) :=
  (A ×ˢ V ×ˢ K).map packRow

noncomputable def e2Inner (B : ℝ) (c : ℤ × ℤ → ℂ) (α : ℤ → ℂ) (q : ℤ) (p : SmallRow) :=
  star (c (q,r p)) * α (n p) * star (α (u p)) / (B:ℂ)^3

noncomputable def e2Outer (B : ℝ) (c : ℤ × ℤ → ℂ) (_q : ℤ) (z : ℤ × ℤ) :=
  c z / (B:ℂ)

theorem e2Slice_eq {B M : ℝ} {I V : Finset ℤ} (hb : 0 < B)
    (hi : ∀ q ∈ I, 0 < q) (hv : ∀ s ∈ V, 0 < s)
    (a d : ℤ) (A : Finset (ℤ × ℤ)) (K : Finset ℤ) (c : ℤ × ℤ → ℂ) (α : ℤ → ℂ) :
    e2Slice a d M I V A K c α =
      (B:ℂ)^4/((d:ℝ):ℂ) * coupledD2 a d (e2Rows A V K) I (fun _ => I ×ˢ V)
        (packetWeight M d (e2Inner B c α)) (e2Outer B c) := by
  classical
  rw [e2Slice,convolution_pair,sum_product]
  simp only [coupledD2,mul_sum]
  apply sum_congr rfl
  intro q _
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  have hy : (0:ℝ) < ((z.1*z.2:ℤ):ℝ) := by
    obtain ⟨hz₁,hz₂⟩ := mem_product.mp hz
    exact_mod_cast mul_pos (hi z.1 hz₁) (hv z.2 hz₂)
  simp only [e2Rows,sum_map,sum_product,e2Column,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro k _
  have he : rawGate d q (z.1*z.2) (t.1,t.2,s,k) ↔
      dispersionGate d (z.1*z.2) (s*q) t.1 t.2 :=
    (dispersionGate_iff d (z.1*z.2) q (t.1,t.2,s,k)).symm
  have hf : (k:ℝ)*M/((d:ℝ)*((z.1*z.2:ℤ):ℝ)*((s*q:ℤ):ℝ)) =
      ((k:ℝ)*M/((d:ℝ)*((s*q:ℤ):ℝ))) / (z.1*z.2).natAbs := by
    rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos hy]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hB : (B:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  simp only [show packRow (t,s,k) = (t.1,t.2,s,k) from rfl,mul_comm q s,he,packetWeight,
    e2Outer,e2Inner,crtAtom,n,u,r,h,hf]
  split
  · simp only [div_eq_mul_inv,mul_inv_rev]
    field_simp
  simp

theorem central_natAbs {Q : ℝ} {q : ℤ} (hq : 0 < Q) (h : central Q q) :
    0 < q ∧ (q.natAbs:ℝ) ≤ 2*Q := by
  have hy := hq.trans_le h.1
  exact ⟨by exact_mod_cast hy,by rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos hy]; exact h.2⟩

theorem e2Rows_valid {N R H : ℝ} {A : Finset (ℤ × ℤ)} {V K : Finset ℤ}
    (hn : 0 < N) (hr : 0 < R)
    (ha : ∀ t ∈ A, central N t.1 ∧ central N t.2 ∧ t.1 ≠ t.2 ∧ IsCoprime t.1 t.2)
    (hv : ∀ s ∈ V, central R s)
    (hk : ∀ k ∈ K, k ≠ 0 ∧ (k.natAbs:ℝ) ≤ H) :
    ∀ p ∈ e2Rows A V K, Valid p N R H ∧
      N ≤ (n p:ℝ) ∧ N ≤ (u p:ℝ) ∧ R ≤ (r p:ℝ) := by
  intro p hp
  obtain ⟨⟨t,s,k⟩,h₀,rfl⟩ := mem_map.mp hp
  obtain ⟨ht,hs,hk'⟩ := show t ∈ A ∧ s ∈ V ∧ k ∈ K by simpa only [mem_product] using h₀
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ha t ht
  obtain ⟨hp₁,hu₁⟩ := central_natAbs hn h₁
  obtain ⟨hp₂,hu₂⟩ := central_natAbs hn h₂
  obtain ⟨hp₃,hu₃⟩ := central_natAbs hr (hv s hs)
  obtain ⟨hp₄,hu₄⟩ := hk k hk'
  exact ⟨⟨hp₁,hp₂,hp₃,hp₄,hu₁,hu₂,hu₃,hu₄,h₃,h₄⟩,h₁.1,h₂.1,(hv s hs).1⟩

theorem e2Inner_bound {B : ℝ} {I V K : Finset ℤ} {A : Finset (ℤ × ℤ)}
    {c : ℤ × ℤ → ℂ} {α : ℤ → ℂ} (hb : 0 < B)
    (hc : ∀ z ∈ I ×ˢ V, ‖c z‖ ≤ B)
    (hα : ∀ t ∈ A, ‖α t.1‖ ≤ B ∧ ‖α t.2‖ ≤ B) :
    ∀ q ∈ I, ∀ p ∈ e2Rows A V K, ‖e2Inner B c α q p‖ ≤ 1 := by
  intro q hq p hp
  obtain ⟨⟨t,s,k⟩,h₀,rfl⟩ := mem_map.mp hp
  obtain ⟨ht,hs,_⟩ := show t ∈ A ∧ s ∈ V ∧ k ∈ K by simpa only [mem_product] using h₀
  obtain ⟨h₁,h₂⟩ := hα t ht
  rw [e2Inner,norm_div,norm_mul,norm_mul,norm_star,norm_star,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hb,div_le_one (by positivity),pow_succ,sq]
  exact mul_le_mul (mul_le_mul (hc (q,s) (mem_product.mpr ⟨hq,hs⟩)) h₁ (norm_nonneg _) hb.le)
    h₂ (norm_nonneg _) (by positivity)

-- A genuine small-divisor block of E₂.  The support of c may enforce
-- the product window and coprimality with a.  The sets A and K may
-- impose arbitrary separation of the pair and signed frequency cutoffs.
noncomputable def smallE2 (a : ℤ) (M : ℝ) (J I V : Finset ℤ) (A : Finset (ℤ × ℤ))
    (K : Finset ℤ) (b : ℤ → ℂ) (c : ℤ → ℤ × ℤ → ℂ) (α : ℤ → ℂ) :=
  ∑ d ∈ J, b d * e2Slice a d M I V A K (c d) α

theorem smallE2_bound {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) {a : ℤ} (ha : a ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {M Q N R H D E B : ℝ} {J I V K : Finset ℤ} {A : Finset (ℤ × ℤ)}
        {b : ℤ → ℂ} {c : ℤ → ℤ × ℤ → ℂ} {α : ℤ → ℂ},
      1 ≤ Q → 1 ≤ N → 1 ≤ R → 0 ≤ H → Q ≤ x → N ≤ x → R ≤ x →
      0 ≤ M → M*N ≤ 8*x → 0 < D → D ≤ x^(t/8) →
      0 ≤ E → E ≤ x^(t/8) → H*x ≤ E*Q^2*R^2*N*(Real.log x)^5 →
      0 < B → B^4 ≤ x^(t/8) →
      J ⊆ positives (4*D) → (∀ d ∈ J, D ≤ 2*(d:ℝ)) →
      (∀ q ∈ I, central Q q) → (∀ s ∈ V, central R s) →
      (∀ z ∈ A, central N z.1 ∧ central N z.2 ∧ z.1 ≠ z.2 ∧ IsCoprime z.1 z.2) →
      (∀ k ∈ K, k ≠ 0 ∧ (k.natAbs:ℝ) ≤ H) →
      (∀ d ∈ J, ‖b d‖ ≤ 1) → (∀ d ∈ J, ∀ z ∈ I ×ˢ V, ‖c d z‖ ≤ B) →
      (∀ z ∈ A, ‖α z.1‖ ≤ B ∧ ‖α z.2‖ ≤ B) →
      Q^2*R ≤ x^(1-6*t)*N → N^6*Q^7*R^8 ≤ x^(4-12*t) →
      D*‖smallE2 a M J I V A K b c α‖ ≤ C*N^2/x^(t/4) := by
  obtain ⟨C,hC,h⟩ := packetD2_bound ht ht' ha
  refine ⟨8*C,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with x he hx
  intro M Q N R H D E B J I V K A b c α hq hn hr hh hq' hn' hr' hm hm' hd hd' hE hE' hH hB hB' hJ
    hJ' hi hv hA hk hb hc hα h₁ h₂
  have hq₀ : 0 < Q := by linarith
  have hn₀ : 0 < N := by linarith
  have hr₀ : 0 < R := by linarith
  have hp := e2Rows_valid hn₀ hr₀ hA hv hk
  have hcard : (J.card:ℝ) ≤ 4*D := by
    apply (Nat.cast_le.mpr (card_le_card hJ)).trans
    rw [pos_card]
    exact Nat.floor_le (by positivity)
  let Z := C*N^2/x^(t/2)
  have hz : 0 ≤ Z := by unfold Z; positivity
  have hs : ∀ d ∈ J, ‖b d * e2Slice a d M I V A K (c d) α‖ ≤ 2*B^4/D*Z := by
    intro d h
    have hd₁ := (mem_Icc.mp (hJ h)).1
    have hd₂ : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hp' : ‖coupledD2 a d (e2Rows A V K) I (fun _ => I ×ˢ V)
        (packetWeight M d (e2Inner B (c d) α)) (e2Outer B (c d))‖ ≤ Z := by
      apply he hd₁ hq hn hr hh hq' hn' hr' hm hm' hE hE' hH
        (fun p h' => (hp p h').1) (fun p h' => (hp p h').2) hi _ _
        (e2Inner_bound hB (hc d h) hα) h₁ h₂
      · intro q _ z hz'
        exact ⟨hi _ (mem_product.mp hz').1,hv _ (mem_product.mp hz').2⟩
      intro q _ z hz'
      rw [e2Outer,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hB,div_le_one hB]
      exact hc d h z hz'
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (hb d h)).trans
    rw [e2Slice_eq hB (fun q h' => (central_natAbs hq₀ (hi q h')).1)
      (fun s h' => (central_natAbs hr₀ (hv s h')).1),norm_mul,norm_div,norm_pow,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hB,abs_of_pos hd₂]
    refine mul_le_mul ?_ hp' (norm_nonneg _) (by positivity)
    rw [div_le_div_iff₀ hd₂ hd]
    linarith only [mul_le_mul_of_nonneg_left (hJ' d h) (by positivity : 0 ≤ B^4)]
  unfold smallE2
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum hs)) hd.le).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 2*B^4/D*Z)) hd.le).trans
  calc
    _ = 8*(D*B^4)*Z := by field_simp; ring
    _ ≤ 8*(x^(t/8)*x^(t/8))*Z := by gcongr
    _ = _ := by
      unfold Z
      rw [← Real.rpow_add hx,show t/8+t/8 = t/4 by ring]
      have hp₀ : x^(t/2) = (x^(t/4))^2 := by
        rw [← Real.rpow_mul_natCast hx.le]
        push_cast
        ring_nf
      rw [hp₀]
      field_simp

end SmallRow

end FactorRow
end MaynardReduction
