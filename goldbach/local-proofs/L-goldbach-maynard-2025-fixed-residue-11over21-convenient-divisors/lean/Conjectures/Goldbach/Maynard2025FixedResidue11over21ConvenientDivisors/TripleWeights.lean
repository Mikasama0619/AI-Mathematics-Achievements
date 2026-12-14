import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleAbel
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.BumpDifference
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PhaseLaw
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleSwitch
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set

/- Section 18. Normalize the Fourier weight of q and h exactly, including
the 1 over q and the moving gap threshold. The shape and all derivative
bounds below are for the existing private smooth cutoff. -/
namespace MaynardReduction.TripleCRT
open Finset MeasureTheory
open scoped ContDiff Classical
noncomputable section

def beta (t : ℝ) : ℂ := (FactorRow.bump t : ℂ)

theorem beta_smooth : ContDiff ℝ ∞ beta :=
  Complex.ofRealCLM.contDiff.comp FactorRow.bump_smooth

theorem beta_support {t : ℝ} (ht : beta t ≠ 0) : 3/4 < t ∧ t < 9/4 :=
  FactorRow.bump_support (fun he => ht (by rw [beta,he,Complex.ofReal_zero]))

theorem beta_compact : HasCompactSupport beta := by
  apply HasCompactSupport.intro (isCompact_Icc (a := (3:ℝ)/4) (b := 9/4))
  intro x hx
  by_contra h
  exact hx ⟨(beta_support h).1.le,(beta_support h).2.le⟩

def shape (u t : ℝ) := beta t * beta (t*u)

def shapeD (u t : ℝ) :=
  deriv beta t * beta (t*u) + beta t * (u • deriv beta (t*u))

def shapeDD (u t : ℝ) :=
  (deriv (deriv beta) t * beta (t*u) + deriv beta t * (u • deriv beta (t*u))) +
  (deriv beta t * (u • deriv beta (t*u)) + beta t * (u • u • deriv (deriv beta) (t*u)))

theorem shape_deriv (u t : ℝ) :
    HasDerivAt (shape u) (shapeD u t) t ∧ HasDerivAt (shapeD u) (shapeDD u t) t := by
  have h₁ (x : ℝ) := (beta_smooth.differentiable (by simp) x).hasDerivAt
  have hd : ContDiff ℝ ∞ (deriv beta) := ContDiff.deriv' (by simpa using beta_smooth)
  have h₂ (x : ℝ) := (hd.differentiable (by simp) x).hasDerivAt
  have htu : HasDerivAt (fun x : ℝ => x*u) u t := by
    simpa only [one_mul] using (hasDerivAt_id' t).mul_const u
  have h₃ := (h₁ (t*u)).scomp t htu
  have h₄ := (h₂ (t*u)).scomp t htu
  exact ⟨(h₁ t).mul h₃, ((h₂ t).mul h₃).add ((h₁ t).mul (h₄.const_smul u))⟩

set_option maxHeartbeats 900000 in
theorem shape_bounds :
    ∃ K : ℝ, 0 < K ∧ ∀ u ∈ Set.Icc (0:ℝ) 3, ∀ t : ℝ,
      ‖shape u t‖ ≤ K ∧ ‖shapeD u t‖ ≤ K ∧ ‖shapeDD u t‖ ≤ K := by
  have hd : ContDiff ℝ ∞ (deriv beta) := ContDiff.deriv' (by simpa using beta_smooth)
  have hd' : ContDiff ℝ ∞ (deriv (deriv beta)) := ContDiff.deriv' (by simpa using hd)
  obtain ⟨T₀,h₀⟩ := beta_compact.exists_bound_of_continuous beta_smooth.continuous
  obtain ⟨T₁,h₁⟩ := beta_compact.deriv.exists_bound_of_continuous hd.continuous
  obtain ⟨T₂,h₂⟩ := beta_compact.deriv.deriv.exists_bound_of_continuous hd'.continuous
  let T := max 1 (max T₀ (max T₁ T₂))
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have b₀ (z : ℝ) : ‖beta z‖ ≤ T := (h₀ z).trans ((le_max_left _ _).trans (le_max_right _ _))
  have b₁ (z : ℝ) : ‖deriv beta z‖ ≤ T :=
    (h₁ z).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have b₂ (z : ℝ) : ‖deriv (deriv beta) z‖ ≤ T :=
    (h₂ z).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨16*T^2,by positivity,?_⟩
  intro u hu t
  have hu' : ‖u‖ ≤ 3 := by rw [Real.norm_eq_abs,abs_of_nonneg hu.1]; exact hu.2
  have hprod : ‖deriv beta t * (u • deriv beta (t*u))‖ ≤ T*(3*T) := by
    rw [norm_mul,norm_smul]
    exact mul_le_mul (b₁ t) (mul_le_mul hu' (b₁ _) (norm_nonneg _) (by norm_num))
      (by positivity) hT.le
  refine ⟨?_,?_,?_⟩
  · rw [shape,norm_mul]
    exact (mul_le_mul (b₀ t) (b₀ _) (norm_nonneg _) hT.le).trans (by nlinarith [sq_nonneg T])
  · unfold shapeD
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_smul]
    exact (add_le_add (mul_le_mul (b₁ t) (b₀ _) (norm_nonneg _) hT.le)
      (mul_le_mul (b₀ t) (mul_le_mul hu' (b₁ _) (norm_nonneg _) (by norm_num))
        (by positivity) hT.le)).trans (by nlinarith [sq_nonneg T])
  · unfold shapeDD
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
    have ha : ‖deriv (deriv beta) t * beta (t*u)‖ ≤ T*T := by
      rw [norm_mul]
      exact mul_le_mul (b₂ t) (b₀ _) (norm_nonneg _) hT.le
    have hb : ‖beta t * (u • u • deriv (deriv beta) (t*u))‖ ≤ T*(3*(3*T)) := by
      rw [norm_mul,norm_smul,norm_smul]
      exact mul_le_mul (b₀ t) (mul_le_mul hu'
        (mul_le_mul hu' (b₂ _) (norm_nonneg _) (by norm_num))
        (by positivity) (by norm_num)) (by positivity) hT.le
    exact (add_le_add (add_le_add ha hprod) (add_le_add hprod hb)).trans (le_of_eq (by ring))

def hat (ξ : ℝ) := ∫ y : ℝ, beta y * FactorRow.circle (-(ξ*y))

def arch (Q M t : ℝ) (h : ℤ) : ℂ :=
  beta t * hat ((h:ℝ)*M/(t*Q)) / ((t*Q:ℝ):ℂ)

def profile (Q M u : ℝ) (h : ℤ) := FactorRow.circle (-((h:ℝ)*M/Q*u))

theorem arch_at_q {Q : ℝ} (hQ : 0 < Q) (M : ℝ) (q : ℕ) (h : ℤ) :
    arch Q M ((q:ℝ)/Q) h = beta ((q:ℝ)/Q) * hat ((h:ℝ)*M/(q:ℝ)) / (q:ℂ) := by
  rw [arch,div_mul_cancel₀ _ hQ.ne',Complex.ofReal_natCast]

set_option maxHeartbeats 600000 in
theorem arch_profile (Q M t : ℝ) (h : ℤ) :
    arch Q M t h = (Q:ℂ)⁻¹ * ∫ u in Set.Icc (0:ℝ) 3, shape u t * profile Q M u h := by
  by_cases hz : beta t = 0
  · simp [arch,shape,hz]
  have ht := beta_support hz
  have ht' : 0 < t := by linarith [ht.1]
  have hs : ∀ u : ℝ, u ∉ Set.Icc (0:ℝ) 3 → shape u t * profile Q M u h = 0 := by
    intro u hu
    have h0 : beta (t*u) = 0 := by
      by_contra hn
      obtain ⟨hl,hr⟩ := beta_support hn
      apply hu
      exact ⟨(nonneg_of_mul_nonneg_right (by linarith : 0 ≤ t*u) ht'),
        (mul_le_mul_iff_right₀ ht').mp (by linarith [ht.1])⟩
    rw [shape,h0,mul_zero,zero_mul]
  let f : ℝ → ℂ := fun y => beta y * FactorRow.circle (-(((h:ℝ)*M/(t*Q))*y))
  have he (u : ℝ) : shape u t * profile Q M u h = beta t * f (t*u) := by
    have he' : (h:ℝ)*M/(t*Q)*(t*u) = (h:ℝ)*M/Q*u := by
      rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv]
      calc
        _ = (t⁻¹*t) * ((h:ℝ)*M*Q⁻¹*u) := by ring
        _ = _ := by rw [inv_mul_cancel₀ ht'.ne',one_mul]
    simp only [shape,profile,f,he',mul_assoc]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr ht'),
    Complex.real_smul,Complex.ofReal_inv,arch,Complex.ofReal_mul]
  change beta t * hat _ / ((t:ℂ)*Q) = (Q:ℂ)⁻¹ * (beta t * ((t:ℂ)⁻¹ * hat _))
  ring

theorem arch_zero_extend {Q : ℝ} (hQ : 0 < Q) (M : ℝ) (q : ℕ) (h : ℤ) :
    (if q ∈ Icc 1 ⌊3*Q⌋₊ then arch Q M ((q:ℝ)/Q) h else 0) =
      arch Q M ((q:ℝ)/Q) h := by
  by_cases hz : beta ((q:ℝ)/Q) = 0
  · simp [arch,hz]
  obtain ⟨hl,hr⟩ := beta_support hz
  have hl' : 0 < (q:ℝ) := by linarith [(lt_div_iff₀ hQ).mp hl]
  have hr' : (q:ℝ) ≤ 3*Q := by linarith [(div_lt_iff₀ hQ).mp hr]
  exact ite_eq_left (mem_Icc.mpr ⟨Nat.cast_pos.mp hl',Nat.le_floor hr'⟩)

theorem arch_release {c d k : ℕ} [NeZero c] {i : Entry} {Q : ℝ}
    (hQ : 0 < Q) (hk : 0 < k) (he : 0 < i.e) (hlt : d*i.n < c)
    (a : ℤ) (g : ℕ) (M : ℝ) :
    let q := mate g c d i.e i.n k
    (if q ∈ Icc 1 ⌊3*Q⌋₊ then arch Q M ((q:ℝ)/Q) i.h else 0) * row c k d a i =
      arch Q M ((g:ℝ) / (((k*i.e:ℕ):ℝ) * Q) * ((c:ℝ) - (d:ℝ)*i.n)) i.h * row c k d a i := by
  intro q
  rw [arch_zero_extend hQ]
  by_cases hl : Live c k d i.e i.n
  · have hdiv := (Nat.modEq_iff_dvd' hlt.le).mp hl.2.2.2
    have heq : q*(k*i.e) = g*(c-d*i.n) := by
      unfold q mate
      rw [mul_assoc,Nat.div_mul_cancel hdiv]
    have heq' : (q:ℝ) * ((k*i.e:ℕ):ℝ) = (g:ℝ) * ((c:ℝ) - (d:ℝ)*i.n) := by
      simpa only [Nat.cast_mul,Nat.cast_sub hlt.le] using
        congrArg (fun z : ℕ => (z:ℝ)) heq
    have hp : (0:ℝ) < ((k*i.e:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hk he)
    rw [show (q:ℝ) / Q = (g:ℝ) / (((k*i.e:ℕ):ℝ)*Q) * ((c:ℝ) - (d:ℝ)*i.n) by
      field_simp
      exact heq']
  · simp [row,hl]

private theorem pass_integral {α : Type*} (S : Finset α) (Q : ℝ) (f : α → ℂ)
    (g : α → ℝ → ℂ) (hc : ∀ x ∈ S, Continuous (g x))
    (he : ∀ x ∈ S, f x = (Q:ℂ)⁻¹ * ∫ u in Set.Icc (0:ℝ) 3, g x u) :
    (∑ x ∈ S, f x) = (Q:ℂ)⁻¹ * ∫ u in Set.Icc (0:ℝ) 3, ∑ x ∈ S, g x u := by
  rw [integral_finsetSum S (fun x hx => (hc x hx).integrableOn_Icc),mul_sum]
  exact sum_congr rfl he

theorem continuous_wave (Q M t : ℝ) (h : ℤ) (z : ℂ) :
    Continuous (fun u => shape u t * (profile Q M u h * z)) := by
  have hb := beta_smooth.continuous
  unfold shape profile FactorRow.circle
  fun_prop

variable {α ι : Type*}

set_option maxHeartbeats 900000 in
theorem integrate_gate (X : Finset α) (I : Finset ι) (J : Finset ℤ) (P : ℤ → α → ι → ℂ)
    (Q M : ℝ) (t : α → ι → ℝ) (D : α → ι → Prop) [∀ x i, Decidable (D x i)] :
    (∑ x ∈ X, ∑ i ∈ I, if D x i then
        ∑ h ∈ J, arch Q M (t x i) h * P h x i else 0) =
    (Q:ℂ)⁻¹ * ∫ u in Set.Icc (0:ℝ) 3, ∑ x ∈ X, ∑ i ∈ I, if D x i then
        shape u (t x i) * (∑ h ∈ J, profile Q M u h * P h x i) else 0 := by
  let g (x : α) (i : ι) (u : ℝ) := if D x i then
    shape u (t x i) * (∑ h ∈ J, profile Q M u h * P h x i) else 0
  have hg (x : α) (i : ι) : Continuous (g x i) := by
    by_cases hd : D x i
    · simp only [g,hd,ite_true,mul_sum]
      exact continuous_finsetSum _ fun h _ => continuous_wave Q M (t x i) h (P h x i)
    · simp only [g,hd,ite_false]
      exact continuous_const
  apply pass_integral X Q _ (fun x u => ∑ i ∈ I, g x i u)
  · exact fun x _ => continuous_finsetSum _ fun i _ => hg x i
  intro x _
  apply pass_integral I Q _ (g x) (fun i _ => hg x i)
  intro i _
  by_cases hd : D x i
  · simp only [g,hd,ite_true,mul_sum]
    apply pass_integral J Q _ (fun h u => shape u (t x i) * (profile Q M u h * P h x i))
      (fun h _ => continuous_wave Q M (t x i) h (P h x i))
    intro h _
    rw [arch_profile,mul_assoc,← integral_mul_const]
    simp only [mul_assoc]
  · simp [g,hd]

set_option maxHeartbeats 1000000 in
theorem archimedean_gap :
    ∃ K : ℝ, 0 < K ∧ ∀ {X : Finset α} {I : Finset ι} (J : Finset ℤ)
      (P : ℤ → α → ι → ℂ) {Q M B : ℝ}, 0 < Q →
      (∀ u ∈ Set.Icc (0:ℝ) 3, RectBound X I (fun x i =>
        ∑ h ∈ J, profile Q M u h * P h x i) B) →
      ∀ {c d : α → ℕ} {C D : ℕ}, (∀ x ∈ X, c x ≤ C) →
      (∀ x ∈ X, d x ≤ D) → (∀ x ∈ X, 0 < d x) →
      ∀ {a : ι → ℝ} {n : ι → ℕ} {R S : ℝ}, 0 ≤ R → 0 ≤ S →
      (∀ i ∈ I, ‖a i‖ ≤ R) → (∀ i ∈ I, ‖a i * n i‖ ≤ S) →
      ∀ (m : ℕ), (∀ i ∈ I, 0 < n i ∧ n i < 2^m) → ∀ Δ : ℝ,
      ‖∑ x ∈ X, ∑ i ∈ I, if Δ ≤ (c x:ℝ) - (d x:ℝ) * n i then
          ∑ h ∈ J, arch Q M (a i * ((c x:ℝ) - (d x:ℝ) * n i)) h * P h x i else 0‖ ≤
        3/Q * ((m:ℝ)+1) * (K * (1 + C * R) * (1 + D * S) * B) := by
  obtain ⟨K,hK,hb⟩ := shape_bounds
  refine ⟨K,hK,?_⟩
  intro X I J P Q M B hQ h c d C D hc hd hd' a n R S hR hS ha hn' m hn Δ
  rw [integrate_gate X I J P Q M (fun x i => a i * ((c x:ℝ) - (d x:ℝ)*n i))
      (fun x i => Δ ≤ (c x:ℝ) - (d x:ℝ)*n i),norm_mul,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hQ]
  let W := ((m:ℝ)+1) * (K * (1 + C * R) * (1 + D * S) * B)
  have hu (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 3) :=
    (h u hu).gap hc hd hd' hK.le hR hS
      (fun t => (hb u hu t).1) (fun t => (hb u hu t).2.1) (fun t => (hb u hu t).2.2)
      (fun t => (shape_deriv u t).1) (fun t => (shape_deriv u t).2) ha hn' m hn Δ
  refine (mul_le_mul_of_nonneg_left
    (norm_setIntegral_le_of_norm_le_const (C:=W) isCompact_Icc.measure_lt_top hu)
    (inv_nonneg.mpr hQ.le)).trans ?_
  rw [Real.volume_real_Icc_of_le (by norm_num : (0:ℝ) ≤ 3)]
  unfold W
  exact le_of_eq (by ring)

end
end MaynardReduction.TripleCRT
