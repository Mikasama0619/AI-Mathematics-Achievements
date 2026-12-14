import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.CriticalRange

/- The natural-number side spells out the finite expressions in
TwinSwitch.ETwo, keeping the local algebra independent of spectral imports.
The local rectangle uses half-open dyadic bands in integer coordinates.
The target triples have closed endpoints, run in the order u,v,k and
are no longer restricted to coprime u,v. -/
namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

noncomputable def diCarrier (R : ℝ) : Finset ℤ :=
  (Icc 1 ⌈5*R⌉₊).image (fun c : ℕ => (c:ℤ))

noncomputable def diMajor (ψ : ℕ → ℝ) (c d : ℤ) : ℝ := ψ c.toNat * ψ d.toNat

noncomputable def diPhysical (R : ℝ) (ψ : ℕ → ℝ) :=
  kloosterman (diCarrier R) (diCarrier R) (fun c d => diMajor ψ c d)

noncomputable def diNaturalInv (q a : ℕ) : ℕ :=
  if hq : q = 0 then 0 else
    let _ : NeZero q := ⟨hq⟩
    ((a : ZMod q)⁻¹).val

noncomputable def diNaturalPhase (a q : ℕ) (w : ℤ) : ℂ :=
  Complex.exp (((2*Real.pi*((w:ℝ)*(diNaturalInv q a:ℝ)/(q:ℝ)) : ℝ) : ℂ) * Complex.I)

noncomputable def diNaturalKernel (ψ : ℕ → ℝ) (R : ℝ) (u v : ℕ) (w : ℤ) : ℂ :=
  ∑ c ∈ Icc 1 ⌈5*R⌉₊, ∑ d ∈ Icc 1 ⌈5*R⌉₊,
    if Nat.Coprime (d*u) (c*v) then
      (ψ c:ℂ) * (ψ d:ℂ) * diNaturalPhase (d*u) (c*v) w
    else 0

noncomputable def diNaturalWindow (U : ℝ) : Finset ℕ :=
  (Icc 1 ⌊2*U⌋₊).filter fun u => U ≤ (u:ℝ)

theorem di_phase_reindex (a q : ℕ) (w : ℤ) (hq : 0 < q) :
    exponential w (a:ℤ) (q:ℤ).natAbs = diNaturalPhase a q w := by
  simp only [diNaturalPhase,diNaturalInv,dite_eq_right hq.ne',exponential,Int.natAbs_natCast,
    Int.cast_natCast]
  congr 3
  ring

theorem di_kernel_reindex (ψ : ℕ → ℝ) (R : ℝ) (u v : ℕ) (w : ℤ) (hv : 0 < v) :
    diPhysical R ψ w ((u:ℤ),(v:ℤ)) = diNaturalKernel ψ R u v w := by
  classical
  unfold diPhysical kloosterman diNaturalKernel diCarrier
  rw [sum_image (show Set.InjOn (fun c : ℕ => (c:ℤ)) _ from
    fun _ _ _ _ h => Nat.cast_injective h)]
  apply sum_congr rfl
  intro c hc
  rw [sum_image (show Set.InjOn (fun c : ℕ => (c:ℤ)) _ from
    fun _ _ _ _ h => Nat.cast_injective h)]
  apply sum_congr rfl
  intro d _
  have h₁ : (u:ℤ) * (d:ℤ) = ((d*u:ℕ):ℤ) := by rw [Nat.cast_mul,mul_comm]
  have h₂ : (v:ℤ) * (c:ℤ) = ((c*v:ℕ):ℤ) := by rw [Nat.cast_mul,mul_comm]
  have h₃ : 0 < c*v := Nat.mul_pos (mem_Icc.mp hc).1 hv
  simp only [diMajor,Int.toNat_natCast,Complex.ofReal_mul,h₁,h₂,Nat.isCoprime_iff_coprime,
    di_phase_reindex _ _ _ h₃]

theorem diCarrier_pos {R : ℝ} {c : ℤ} (h : c ∈ diCarrier R) : 0 < c := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp h
  exact_mod_cast (show 0 < k from (mem_Icc.mp hk).1)

theorem diCarrier_card {R : ℝ} (hr : 1 ≤ R) : ((diCarrier R).card:ℝ) ≤ 6*R := by
  apply (Nat.cast_le.mpr card_image_le).trans
  rw [Nat.card_Icc,Nat.add_sub_cancel]
  linarith only [hr,Nat.ceil_lt_add_one (show 0 ≤ 5*R by linarith)]

theorem diCarrier_central {R : ℝ} (hr : 1 ≤ R) {c : ℤ} (hc : central R c) :
    c ∈ diCarrier R ∧ (c.toNat:ℤ) = c := by
  have h₀ : (1:ℤ) ≤ c := by exact_mod_cast hr.trans hc.1
  have he := Int.toNat_of_nonneg (by omega : 0 ≤ c)
  refine ⟨mem_image.mpr ⟨c.toNat,mem_Icc.mpr ⟨by omega,?_⟩,he⟩,he⟩
  have ht : (c.toNat:ℝ) = c := by exact_mod_cast he
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [ht]
  exact hc.2.trans ((show 2*R ≤ 5*R by linarith).trans (Nat.le_ceil _))

theorem diMajor_bounds {ψ : ℕ → ℝ} (h : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1) (c d : ℤ) :
    0 ≤ diMajor ψ c d ∧ diMajor ψ c d ≤ 1 :=
  ⟨mul_nonneg (h _).1 (h _).1,
    (mul_le_of_le_one_left (h _).1 (h _).2).trans (h _).2⟩

theorem diMajor_central {R : ℝ} {ψ : ℕ → ℝ} (hr : 1 ≤ R)
    (h : ∀ z : ℕ, R ≤ (z:ℝ) → (z:ℝ) ≤ 2*R → ψ z = 1)
    {c d : ℤ} (hc : central R c) (hd : central R d) : diMajor ψ c d = 1 := by
  have he {z : ℤ} (hz : central R z) : ψ z.toNat = 1 := by
    have h₀ : (z.toNat:ℝ) = z := by exact_mod_cast (diCarrier_central hr hz).2
    exact h _ (h₀.symm ▸ hz.1) (h₀.symm ▸ hz.2)
  rw [diMajor,he hc,he hd,one_mul]

noncomputable def diNaturalMass (ψ : ℕ → ℝ) (R U V W : ℝ) : ℝ :=
  ∑ u ∈ diNaturalWindow U, ∑ v ∈ diNaturalWindow V, ∑ k ∈ diNaturalWindow W,
    ‖diNaturalKernel ψ R u v (k:ℤ)‖^2

theorem di_moment_duality (ψ : ℕ → ℝ) (R U V W J : ℝ) (hj : 0 ≤ J) :
    diNaturalMass ψ R U V W ≤ J ↔ ∀ B : ℕ → ℕ → ℤ → ℂ,
      ‖∑ u ∈ diNaturalWindow U, ∑ v ∈ diNaturalWindow V, ∑ k ∈ diNaturalWindow W,
        B u v k * diNaturalKernel ψ R u v k‖^2 ≤ J *
        ∑ u ∈ diNaturalWindow U, ∑ v ∈ diNaturalWindow V, ∑ k ∈ diNaturalWindow W,
          ‖B u v k‖^2 := by
  constructor
  · intro hm B
    let D := diNaturalWindow U ×ˢ diNaturalWindow V ×ˢ diNaturalWindow W
    let f := fun z : ℕ × ℕ × ℕ => B z.1 z.2.1 z.2.2
    let g := fun z : ℕ × ℕ × ℕ => diNaturalKernel ψ R z.1 z.2.1 z.2.2
    have h₁ := norm_sum_le D (fun z => f z * g z)
    simp only [norm_mul] at h₁
    have h₂ := (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans
      (sum_mul_sq_le_sq_mul_sq D (fun z => ‖f z‖) (fun z => ‖g z‖))
    simp only [D,f,g,sum_product] at h₂
    apply h₂.trans
    rw [mul_comm J]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  intro h
  let B := fun u v k => star (diNaturalKernel ψ R u v k)
  have he : (∑ u ∈ diNaturalWindow U, ∑ v ∈ diNaturalWindow V, ∑ k ∈ diNaturalWindow W,
        B u v k * diNaturalKernel ψ R u v k) = (diNaturalMass ψ R U V W : ℂ) := by
    simp only [diNaturalMass,B,Complex.star_def,Complex.conj_mul',
      Complex.ofReal_sum,Complex.ofReal_pow]
  have hM : 0 ≤ diNaturalMass ψ R U V W := by unfold diNaturalMass; positivity
  have hs := h B
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hM] at hs
  simp only [B,norm_star] at hs
  change diNaturalMass ψ R U V W ^ 2 ≤ J * diNaturalMass ψ R U V W at hs
  nlinarith

theorem di_band_to_nat {j : ℕ} {z : ℤ} (hz : z ∈ band j) :
    0 < z.toNat ∧ (z.toNat:ℤ) = z ∧ z.toNat ∈ diNaturalWindow (scale j) := by
  obtain ⟨hz₁,hz₂⟩ := mem_Ico.mp hz
  have hp : 0 < z := lt_of_lt_of_le (by positivity) hz₁
  have he := Int.toNat_of_nonneg hp.le
  have h₁ : scale j ≤ (z.toNat:ℝ) := by
    unfold scale
    exact_mod_cast (show (2:ℤ)^j ≤ (z.toNat:ℤ) by rwa [he])
  have h₂ : (z.toNat:ℝ) ≤ 2*scale j := by
    unfold scale
    rw [← pow_succ']
    exact_mod_cast (show (z.toNat:ℤ) ≤ 2^(j+1) by rw [he]; exact hz₂.le)
  exact ⟨by omega,he,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,Nat.le_floor h₂⟩,h₁⟩⟩

def diIndex (z : Triple) := (z.2.1.toNat,z.2.2.toNat,z.1.toNat)

set_option maxHeartbeats 600000 in
theorem di_rectangle_le (ψ : ℕ → ℝ) (R : ℝ) (i : Block) :
    rectMass i (diPhysical R ψ) ≤
      diNaturalMass ψ R (scale i.2.2.1) (scale i.2.2.2) (scale i.2.1) := by
  let D := diNaturalWindow (scale i.2.2.1) ×ˢ diNaturalWindow (scale i.2.2.2) ×ˢ
    diNaturalWindow (scale i.2.1)
  let f := fun z : ℕ × ℕ × ℕ => ‖diNaturalKernel ψ R z.1 z.2.1 z.2.2‖^2
  have haux (z : Triple) (hz : z ∈ rectangle i) :
      diIndex z ∈ D ∧ 0 < z.2.2.toNat ∧
      ((z.1.toNat:ℤ),(z.2.1.toNat:ℤ),(z.2.2.toNat:ℤ)) = z := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hz).1
    obtain ⟨h₂,h₃⟩ := mem_product.mp h₂
    obtain ⟨_,e₁,k⟩ := di_band_to_nat h₁
    obtain ⟨_,e₂,u⟩ := di_band_to_nat h₂
    obtain ⟨hv,e₃,v⟩ := di_band_to_nat h₃
    exact ⟨mem_product.mpr ⟨u,mem_product.mpr ⟨v,k⟩⟩,hv,by rw [e₁,e₂,e₃]⟩
  have hi : Set.InjOn diIndex (rectangle i : Set Triple) := by
    intro z hz y hy he
    have h := congrArg (fun w : ℕ × ℕ × ℕ => ((w.2.2:ℤ),(w.1:ℤ),(w.2.1:ℤ))) he
    exact (haux z hz).2.2.symm.trans (h.trans (haux y hy).2.2)
  have hsub : (rectangle i).image diIndex ⊆ D := image_subset_iff.mpr fun z h => (haux z h).1
  have hsum : (∑ z ∈ D, f z) =
      diNaturalMass ψ R (scale i.2.2.1) (scale i.2.2.2) (scale i.2.1) := by
    simp only [D,f,sum_product,diNaturalMass]
  rw [← hsum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
  rw [sum_image hi,rectMass]
  refine le_of_eq (sum_congr rfl ?_)
  intro z hz
  simp only [diIndex]
  rw [← di_kernel_reindex ψ R z.2.1.toNat z.2.2.toNat (z.1.toNat:ℤ) (haux z hz).2.1]
  have ht := (haux z hz).2.2
  have h₁ := congrArg Prod.fst ht
  have h₂ := congrArg Prod.snd ht
  dsimp only at h₁ h₂
  rw [h₁,h₂]

/- The spectral cutoff has the longer carrier 1 ≤ c,d ≤ ⌈5R⌉.
Only the counting parameter is padded. Its square times the shortened
loss factor and therefore the frequency bound are unchanged.
The cost of rescaling the outer coefficients is x^(t/4). -/
theorem di_padding_range {n q r t : ℝ} (hf : FouvryRange n q r t) :
    FouvryRange n q (r+t/8) (3*t/4) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := hf
  constructor <;> linarith

theorem di_padding_square {x : ℝ} (hx : 0 < x) (r t : ℝ) :
    (x^(r+t/8))^2 = (x^r)^2*x^(t/4) := by
  rw [Real.rpow_add hx,mul_pow,← Real.rpow_mul_natCast hx.le (t/8)]
  push_cast
  rw [show t/8*2 = t/4 by ring]

theorem di_padding_cutoff {x : ℝ} (hx : 0 < x) (n q r t : ℝ) :
    x^q*(x^(r+t/8))^2*x^n*x^(3*t/4)/x = x^q*(x^r)^2*x^n*x^t/x := by
  rw [di_padding_square hx]
  have he : x^(t/4)*x^(3*t/4) = x^t := by
    rw [← Real.rpow_add hx,show t/4+3*t/4 = t by ring]
  rw [← he]
  ring

theorem di_padding_cover {x r t : ℝ} (hx : 0 < x) (hr : 1 ≤ x^r)
    (hpad : 3 ≤ x^(t/8)) :
    ((diCarrier (x^r)).card:ℝ) ≤ 2*x^(r+t/8) ∧ x^r ≤ 2*x^(r+t/8) := by
  rw [Real.rpow_add hx]
  have h := mul_le_mul_of_nonneg_left hpad (show 0 ≤ x^r by positivity)
  constructor <;> linarith only [diCarrier_card hr,h,hr]

theorem di_padding_coef {x q r t : ℝ} (hx : 0 < x) {z : ℂ}
    (hz : ‖z‖ ≤ 1/(x^q*(x^r)^2)) :
    ‖z / ((x^(t/4):ℝ):ℂ)‖ ≤ 1/(x^q*(x^(r+t/8))^2) := by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < x^(t/4)),
    di_padding_square hx]
  apply (div_le_div_of_nonneg_right hz (by positivity : 0 ≤ x^(t/4))).trans
  exact le_of_eq (by field_simp)

theorem di_restore_norm {x n q t A B : ℝ} (hx : 0 < x)
    {P : Finset Triple} {u f : Coef}
    (hs : ‖weighted P (fun p => u p / ((x^(t/4):ℝ):ℂ)) f‖ ≤
      B*x^(t/4)*(A*(x^n)^2/(x^q*(x^(3*t/4))^2))) :
    ‖weighted P u f‖ ≤ B*A*(x^n)^2/(x^q*x^t) := by
  have he : weighted P (fun p => u p / ((x^(t/4):ℝ):ℂ)) f =
      weighted P u f / ((x^(t/4):ℝ):ℂ) := by
    simp only [weighted,div_mul_eq_mul_div,sum_div]
  have hp : 0 < x^(t/4) := by positivity
  rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_le_iff₀ hp] at hs
  have he' : (x^(3*t/4))^2 = (x^(t/4))^2*x^t := by
    rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_mul_natCast hx.le,← Real.rpow_add hx]
    congr 1
    push_cast
    ring
  apply hs.trans
  rw [he']
  exact le_of_eq (by field_simp)

end FactorRow
end MaynardReduction
