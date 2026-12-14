import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleSwitch
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIPhysical00

/-
Section 18. The shifted Poisson identity in the public Maynard proof
(TripleRoughBFICompletion, Meredith2328, Goldbach commit 10ed3398)
guides the choice of normalization. We use the pinned reciprocal Poisson
theorem directly, with the CRT shift of the private paired sum.
-/
namespace MaynardReduction.TripleCRT
open Finset Erdos287 MeasureTheory
open scoped SchwartzMap FourierTransform Classical
noncomputable section

theorem translation (f : 𝓢(ℝ, ℂ)) (a w : ℝ) :
    𝓕 (Poisson.translate f a) w = Real.fourierChar (a * w) • 𝓕 f w := by
  have h := congrFun (Fourier.fourierIntegral_comp_add_right Real.fourierChar
    volume (f : ℝ → ℂ) a) w
  rw [SchwartzMap.fourier_coe,SchwartzMap.fourier_coe,Real.fourier_real_eq,Real.fourier_real_eq]
  simpa only [Fourier.fourierIntegral_def,Function.comp_apply,
    Poisson.translate_apply,add_comm a] using h

def affineSample (c μ B : ℕ) (z : ℤ) : ℤ := (c:ℤ) * μ + (B:ℤ) * z

def smoothDual {c : ℕ} [NeZero c] (B μ : ℕ) (D : ℝ) (b : ZMod c) (ℓ : ℤ) : ℂ :=
  (Real.fourierChar ((ℓ:ℝ) * ((μ:ℝ)/(B:ℝ))) •
    (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (((D / (B:ℝ)) / (c:ℝ)) * (ℓ:ℝ))) *
    Kloosterman.sum c (ℓ:ZMod c) b

set_option maxHeartbeats 700000 in
theorem affine_poisson {c B : ℕ} [NeZero c] (hB : 0 < B) (μ : ℕ)
    {D : ℝ} (hD : 0 < D) (b : ZMod c) :
    (∑' z : ℤ, if IsUnit (z:ZMod c) then
      ZMod.stdAddChar (b * (z:ZMod c)⁻¹) *
        DICutoff.schwartzPhi DICutoff.order ((affineSample c μ B z:ℝ) / D) else 0) =
    ((D / ((B:ℝ) * (c:ℝ)) : ℝ) : ℂ) * ∑' ℓ : ℤ, smoothDual B μ D b ℓ := by
  have hc : (0:ℝ) < c := Nat.cast_pos.mpr (NeZero.pos c)
  have hb : (0:ℝ) < B := Nat.cast_pos.mpr hB
  have h := DIPoisson.rescaled_reciprocal_poisson
    (Poisson.translate (DICutoff.schwartzPhi DICutoff.order) ((c:ℝ) * μ / D))
    (div_pos hD hb) b
  have harg (z : ℤ) : (c:ℝ) * μ / D + (z:ℝ) / (D / (B:ℝ)) =
      (affineSample c μ B z:ℝ) / D := by
    unfold affineSample
    push_cast
    rw [div_div_eq_mul_div]
    ring
  have hphase (ℓ : ℤ) : (c:ℝ) * μ / D * ((D / (B:ℝ) / (c:ℝ)) * ℓ) =
      (ℓ:ℝ) * ((μ:ℝ)/(B:ℝ)) := by
    field_simp [hD.ne', hc.ne', hb.ne']
  simp_rw [Poisson.translate_apply, harg, translation, hphase] at h
  simpa only [smoothDual, Complex.real_smul, div_div] using h

theorem dual_summable {c B : ℕ} [NeZero c] (hB : 0 < B) (μ : ℕ)
    {D : ℝ} (hD : 0 < D) (b : ZMod c) :
    Summable (fun ℓ : ℤ => ‖smoothDual B μ D b ℓ‖) := by
  have h := DIPoisson.summable_norm_rescaled_frequency
    (DICutoff.schwartzPhi DICutoff.order) (div_pos hD (Nat.cast_pos.mpr hB)) b
  refine h.congr fun ℓ => ?_
  simp only [smoothDual, norm_mul, Circle.smul_def, smul_eq_mul, Circle.norm_coe, one_mul]

def band (c μ B : ℕ) (D : ℝ) : Finset ℕ :=
  (Icc 1 ⌊5*D⌋₊).filter fun d : ℕ => d.Coprime c ∧ (B:ℤ) ∣ (d:ℤ) - c * (μ:ℤ)

theorem back_shift {c μ B d : ℕ} {D : ℝ} (hd : d ∈ band c μ B D) :
    affineSample c μ B (shifted d c μ B) = (d:ℤ) := by
  have h := (mem_filter.mp hd).2.2
  unfold affineSample shifted
  rw [Int.mul_ediv_cancel' h]
  ring

theorem affine_unit {c μ B : ℕ} {z : ℤ} (hc : B.Coprime c) :
    IsUnit (affineSample c μ B z:ZMod c) ↔ IsUnit (z:ZMod c) := by
  have hb := (ZMod.isUnit_iff_coprime _ _).mpr hc
  simp only [affineSample,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,
    zero_mul,zero_add,IsUnit.mul_iff,hb,true_and]

set_option maxHeartbeats 1400000 in
theorem band_to_affine {c B : ℕ} [NeZero c] (hB : 0 < B) (hc : B.Coprime c)
    (μ : ℕ) {D : ℝ} (hD : 0 < D) (b : ZMod c) :
    (∑ d ∈ band c μ B D,
      ZMod.stdAddChar (b * (shifted d c μ B:ZMod c)⁻¹) *
        DICutoff.schwartzPhi DICutoff.order ((d:ℝ)/D)) =
    ((D / ((B:ℝ) * (c:ℝ)) : ℝ) : ℂ) * ∑' ℓ : ℤ, smoothDual B μ D b ℓ := by
  let F : ℤ → ℂ := fun z => if IsUnit (z:ZMod c) then
    ZMod.stdAddChar (b * (z:ZMod c)⁻¹) *
      DICutoff.schwartzPhi DICutoff.order ((affineSample c μ B z:ℝ) / D) else 0
  let S := (band c μ B D).image (fun d => shifted d c μ B)
  have hs : ∀ z ∉ S, F z = 0 := by
    intro z hz
    unfold F
    split_ifs with hu
    · let d := affineSample c μ B z
      by_cases hp : 0 < d
      · by_cases ht : d ≤ (⌊5*D⌋₊:ℤ)
        · exfalso
          apply hz
          have hd : (d.toNat:ℤ) = d := Int.toNat_of_nonneg hp.le
          have hd' : (d.toNat:ℤ) - (c:ℤ)*μ = B*z := by rw [hd]; unfold d affineSample; ring
          have hcop : d.toNat.Coprime c := by
            apply (ZMod.isUnit_iff_coprime _ _).mp
            rw [← Int.cast_natCast d.toNat,hd]
            exact (affine_unit (μ:=μ) (z:=z) hc).mpr hu
          refine mem_image.mpr ⟨d.toNat, mem_filter.mpr
            ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hcop,z,hd'⟩,?_⟩
          unfold shifted
          rw [hd', Int.mul_ediv_cancel_left _ (by exact_mod_cast hB.ne')]
        · have hupp : 5 ≤ (d:ℝ)/D := by
            rw [le_div_iff₀ hD]
            have hf : (⌊5*D⌋₊:ℝ)+1 ≤ d := by exact_mod_cast (show (⌊5*D⌋₊:ℤ)+1 ≤ d by omega)
            exact (Nat.lt_floor_add_one _).le.trans hf
          rw [DICutoff.schwartzPhi_apply,DICutoff.phi_eq_zero_right hupp,
            Complex.ofReal_zero,mul_zero]
      · have hlo : (d:ℝ)/D ≤ 1/2 :=
          (div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr (le_of_not_gt hp)) hD.le).trans
            (by norm_num)
        rw [DICutoff.schwartzPhi_apply,DICutoff.phi_eq_zero_left hlo,
          Complex.ofReal_zero,mul_zero]
    · rfl
  rw [← affine_poisson hB μ hD b]
  change _ = ∑' z : ℤ, F z
  rw [tsum_eq_sum hs]
  have hi : Set.InjOn (fun d => shifted d c μ B) (band c μ B D : Set ℕ) := by
    intro i hi j hj hij
    dsimp only at hij
    apply Int.ofNat.inj
    change (i:ℤ) = (j:ℤ)
    rw [← back_shift hi, ← back_shift hj, hij]
  unfold S
  rw [sum_image hi]
  refine sum_congr rfl fun d hd => ?_
  have hu : IsUnit (shifted d c μ B:ZMod c) := by
    apply (affine_unit (μ:=μ) (z:=shifted d c μ B) hc).mp
    rw [back_shift hd, Int.cast_natCast, ZMod.isUnit_iff_coprime]
    exact (mem_filter.mp hd).2.1
  simp only [F,hu,ite_true,back_shift hd,Int.cast_natCast]


/- The CRT shift has no h or c argument. Inconsistent pairs vanish before
passing to the dual sum, with no loss by a triangle inequality. -/
structure Compatible (k e₁ e₂ n₁ n₂ : ℕ) : Prop where
  hk : 0 < k
  h₁ : 0 < e₁
  h₂ : 0 < e₂
  u₁ : n₁.Coprime (k*e₁)
  u₂ : n₂.Coprime (k*e₂)
  same : n₁ ≡ n₂ [MOD k*Nat.gcd e₁ e₂]

def shiftOf (k e₁ e₂ n₁ n₂ : ℕ) : ℕ :=
  if ht : Compatible k e₁ e₂ n₁ n₂ then
    (paired_block ht.hk ht.h₁ ht.h₂ ht.u₁ ht.u₂ ht.same).choose
  else 0

theorem shift_bounds {k e₁ e₂ n₁ n₂ : ℕ} (ht : Compatible k e₁ e₂ n₁ n₂) :
    shiftOf k e₁ e₂ n₁ n₂ < block k e₁ e₂ ∧
    (shiftOf k e₁ e₂ n₁ n₂).Coprime (block k e₁ e₂) := by
  rw [shiftOf, dite_eq_left ht]
  have h := (paired_block ht.hk ht.h₁ ht.h₂ ht.u₁ ht.u₂ ht.same).choose_spec
  exact ⟨h.1,h.2.1⟩

structure Accepted (c k : ℕ) (i j : Entry) : Prop where
  cond : Compatible k i.e j.e i.n j.n
  hB : c.Coprime (block k i.e j.e)
  hR : c.Coprime (tower i.e j.e i.n j.n)

theorem accepted_of_live {c k d : ℕ} {i j : Entry} (hk : 0 < k)
    (hi : 0 < i.e) (hj : 0 < j.e) (hl : Live c k d i.e i.n) (hr : Live c k d j.e j.n) :
    Accepted c k i j := by
  have hs : simultaneous c d (k*i.e) (k*j.e) i.n j.n :=
    ⟨hl.2.1,hl.2.2.1,hl.2.2.2,hr.2⟩
  refine ⟨⟨hk,hi,hj,hl.2.2.1.coprime_mul_left,hr.2.2.1.coprime_mul_left,?_⟩,?_,?_⟩
  · simpa only [Nat.gcd_mul_left] using compatibility hs
  · unfold block
    rw [← Nat.lcm_mul_left]
    exact (hl.1.mul_right hr.1).coprime_dvd_right (Nat.lcm_dvd_mul _ _)
  · have hn := hl.2.1.coprime_mul_left_right.mul_right hr.2.1.coprime_mul_left_right
    have he := hl.1.coprime_mul_left_right.coprime_div_right (Nat.gcd_dvd_left i.e j.e)
    have hf := hr.1.coprime_mul_left_right.coprime_div_right (Nat.gcd_dvd_right i.e j.e)
    exact ((hn.coprime_dvd_right (Nat.lcm_dvd_mul _ _)).mul_right he).mul_right hf

def transformed (c k : ℕ) [NeZero c] (a : ℤ) (D : ℝ) (i j : Entry) : ℂ :=
  if Accepted c k i j then
    ((D / ((block k i.e j.e:ℝ) * (c:ℝ)) : ℝ):ℂ) *
      ∑' ℓ : ℤ, smoothDual (block k i.e j.e) (shiftOf k i.e j.e i.n j.n) D
        ((freq a i.h j.h i.e j.e i.n j.n:ZMod c) * (tower i.e j.e i.n j.n:ZMod c)⁻¹) ℓ
  else 0

set_option maxHeartbeats 1000000 in
theorem paired_poisson {c k : ℕ} [NeZero c] (hk : 0 < k) {D : ℝ} (hD : 0 < D)
    (a : ℤ) {i j : Entry} (hi : 0 < i.e) (hj : 0 < j.e) :
    (∑ d ∈ Icc 1 ⌊5*D⌋₊, row c k d a i * star (row c k d a j) *
        DICutoff.schwartzPhi DICutoff.order ((d:ℝ)/D)) = transformed c k a D i j := by
  by_cases ha : Accepted c k i j
  · have ht := ha.cond
    have hb : 0 < block k i.e j.e := Nat.mul_pos hk (Nat.lcm_pos hi hj)
    have hc₁ := ha.hB.coprime_dvd_right (Nat.mul_dvd_mul_left k (Nat.dvd_lcm_left i.e j.e))
    have hc₂ := ha.hB.coprime_dvd_right (Nat.mul_dvd_mul_left k (Nat.dvd_lcm_right i.e j.e))
    let q := paired_block ht.hk ht.h₁ ht.h₂ ht.u₁ ht.u₂ ht.same
    have he := q.choose_spec.2.2 c ha.hB ha.hR a i.h j.h (Icc 1 ⌊5*D⌋₊)
      (fun d : ℕ => DICutoff.schwartzPhi DICutoff.order ((d:ℝ)/D))
    rw [transformed, ite_eq_left ha, shiftOf, dite_eq_left ht, ← band_to_affine hb ha.hB.symm _ hD]
    refine Eq.trans ?_ he
    rw [sum_filter]
    apply sum_congr rfl
    intro d _
    have hl : simultaneous c d (k*i.e) (k*j.e) i.n j.n ↔
        Live c k d i.e i.n ∧ Live c k d j.e j.n := by
      exact ⟨fun h => ⟨⟨hc₁,h.1,h.2.1,h.2.2.1⟩,hc₂,h.2.2.2⟩,
        fun h => ⟨h.1.2.1,h.1.2.2.1,h.1.2.2.2,h.2.2⟩⟩
    simp only [hl]
    by_cases hx : Live c k d i.e i.n <;> by_cases hy : Live c k d j.e j.n <;>
      simp [row,hx,hy]
  · rw [transformed, ite_eq_right ha]
    apply sum_eq_zero
    intro d _
    by_cases hx : Live c k d i.e i.n
    · have hy : ¬Live c k d j.e j.n := fun hy => ha (accepted_of_live hk hi hj hx hy)
      simp [row,hy]
    · simp [row,hx]

def square (c k : ℕ) [NeZero c] (a : ℤ) (D : ℝ) (I : Finset Entry) (β : Entry → ℂ) : ℝ :=
  ∑ d ∈ Icc 1 ⌊5*D⌋₊, DICutoff.phi DICutoff.order ((d:ℝ)/D) * ‖∑ i ∈ I, β i * row c k d a i‖^2

set_option maxHeartbeats 600000 in
theorem square_poisson {c k : ℕ} [NeZero c] (hk : 0 < k) {D : ℝ} (hD : 0 < D)
    (a : ℤ) {I : Finset Entry} (hI : ∀ i ∈ I, 0 < i.e) (β : Entry → ℂ) :
    (square c k a D I β:ℂ) =
      ∑ p ∈ I ×ˢ I, β p.1 * star (β p.2) * transformed c k a D p.1 p.2 := by
  have hs : (square c k a D I β:ℂ) =
      ∑ p ∈ I ×ˢ I, ∑ d ∈ Icc 1 ⌊5*D⌋₊, (DICutoff.phi DICutoff.order ((d:ℝ)/D):ℂ) *
        ((β p.1 * row c k d a p.1) * star (β p.2 * row c k d a p.2)) := by
    unfold square
    rw [Complex.ofReal_sum,sum_comm]
    apply sum_congr rfl
    intro d _
    rw [Complex.ofReal_mul,Complex.ofReal_pow,← Complex.mul_conj',← Complex.star_def,
      star_sum,sum_mul,sum_product]
    simp only [mul_sum]
  rw [hs]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hi,hj⟩ := mem_product.mp hp
  rw [← paired_poisson hk hD a (hI _ hi) (hI _ hj),mul_sum]
  apply sum_congr rfl
  intro d _
  rw [star_mul,DICutoff.schwartzPhi_apply]
  ring

end
end MaynardReduction.TripleCRT
