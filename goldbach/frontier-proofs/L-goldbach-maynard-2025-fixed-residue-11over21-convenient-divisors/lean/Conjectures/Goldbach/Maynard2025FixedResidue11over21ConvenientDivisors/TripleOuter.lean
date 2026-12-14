import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleWeights
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.D2Fourier
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PositiveTiles
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/- Section 18. Retain the small reciprocity phase exactly by shifting
the second bump. A discrete mixed variation bound handles the moving
shift. No loss grows with h and no Taylor remainder is introduced. -/
namespace MaynardReduction.TripleCRT
open Finset MeasureTheory
open scoped ContDiff Classical
noncomputable section

structure Grid (f : ℕ → ℕ → ℂ) (K R S : ℝ) : Prop where
  base : ∀ c d, ‖f c d‖ ≤ K
  hor : ∀ c d, ‖f (c+1) d - f c d‖ ≤ K*R
  ver : ∀ c d, ‖f c (d+1) - f c d‖ ≤ K*S
  mix : ∀ c d, ‖(f (c+1) (d+1) - f c (d+1)) - (f (c+1) d - f c d)‖ ≤ K*R*S

theorem beta_grid :
    ∃ K : ℝ, 0 < K ∧ ∀ {p q : ℕ → ℝ} {R S : ℝ}, 0 ≤ R →
      (∀ c, ‖p (c+1)-p c‖ ≤ R) → (∀ d, ‖q (d+1)-q d‖ ≤ S) →
      Grid (fun c d => beta (p c + q d)) K R S := by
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
  have db (x : ℝ) := (beta_smooth.differentiable (by simp) x).hasDerivAt
  have ddb (x : ℝ) := (hd.differentiable (by simp) x).hasDerivAt
  refine ⟨T,hT,?_⟩
  intro p q R S hR hp hq
  refine ⟨fun _ _ => b₀ _,?_,?_,?_⟩
  · intro c d
    have h := increment db b₁ (p c + q d) (p (c+1)-p c)
    rw [show p c+q d+(p (c+1)-p c) = p (c+1)+q d by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hp c) hT.le)
  · intro c d
    have h := increment db b₁ (p c + q d) (q (d+1)-q d)
    rw [show p c+q d+(q (d+1)-q d) = p c+q (d+1) by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hq d) hT.le)
  · intro c d
    have h := rectangle_increment db ddb b₂ (p c + q d) (p (c+1)-p c) (q (d+1)-q d)
    rw [show p c+q d+(q (d+1)-q d) = p c+q (d+1) by ring,
      show p c+q (d+1)+(p (c+1)-p c) = p (c+1)+q (d+1) by ring,
      show p c+q d+(p (c+1)-p c) = p (c+1)+q d by ring] at h
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hp c) hT.le)
      (hq d) (norm_nonneg _) (mul_nonneg hT.le hR))

private theorem prod_step {K U : ℝ} (hK : 0 ≤ K) (hU : 0 ≤ U)
    {x y z w : ℂ} (hx : ‖x‖ ≤ K) (hw : ‖w‖ ≤ K)
    (hy : ‖y-x‖ ≤ K*U) (hz : ‖w-z‖ ≤ K*U) :
    ‖y*w-x*z‖ ≤ 4*K^2*U := by
  rw [show y*w-x*z = (y-x)*w+x*(w-z) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul hy hw (norm_nonneg _) (mul_nonneg hK hU))
    (mul_le_mul hx hz (norm_nonneg _) hK)).trans (by nlinarith [mul_nonneg (sq_nonneg K) hU])

set_option maxHeartbeats 600000 in
theorem Grid.mul {f g : ℕ → ℕ → ℂ} {K R S : ℝ} (hf : Grid f K R S) (hg : Grid g K R S)
    (hK : 0 ≤ K) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    Grid (fun c d => f c d * g c d) (4*K^2) R S := by
  refine ⟨?_,fun c d => prod_step hK hR (hf.base c d) (hg.base (c+1) d)
    (hf.hor c d) (hg.hor c d),fun c d => prod_step hK hS (hf.base c d)
    (hg.base c (d+1)) (hf.ver c d) (hg.ver c d),?_⟩
  · intro c d
    rw [norm_mul]
    exact (mul_le_mul (hf.base c d) (hg.base c d) (norm_nonneg _) hK).trans
      (by nlinarith [sq_nonneg K])
  intro c d
  have he : f (c+1) (d+1)*g (c+1) (d+1) - f c (d+1)*g c (d+1) -
      (f (c+1) d*g (c+1) d - f c d*g c d) =
      (((f (c+1) (d+1)-f c (d+1))-(f (c+1) d-f c d))*g (c+1) (d+1) +
        (f (c+1) d-f c d)*(g (c+1) (d+1)-g (c+1) d)) +
      ((f c (d+1)-f c d)*(g (c+1) (d+1)-g c (d+1)) +
        f c d*((g (c+1) (d+1)-g c (d+1))-(g (c+1) d-g c d))) := by ring
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
  simp only [norm_mul]
  exact (add_le_add
    (add_le_add (mul_le_mul (hf.mix c d) (hg.base (c+1) (d+1)) (norm_nonneg _) (by positivity))
      (mul_le_mul (hf.hor c d) (hg.ver (c+1) d) (norm_nonneg _) (by positivity)))
    (add_le_add (mul_le_mul (hf.ver c d) (hg.hor c (d+1)) (norm_nonneg _) (by positivity))
      (mul_le_mul (hf.base c d) (hg.mix c d) (norm_nonneg _) hK))).trans (le_of_eq (by ring))

variable {α ι : Type*} {X : Finset α} {I : Finset ι} {A : α → ι → ℂ} {B : ℝ}

theorem RectBound.grid (h : RectBound X I A B)
    {c d : α → ℕ} {C D : ℕ} (hc : ∀ x ∈ X, c x ≤ C) (hd : ∀ x ∈ X, d x ≤ D)
    {K R S : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) (hS : 0 ≤ S)
    {F : ι → ℕ → ℕ → ℂ} (hf : ∀ i ∈ I, Grid (F i) K R S) :
    RectBound X I (fun x i => F i (c x) (d x) * A x i)
      (K * (1 + C*R) * (1 + D*S) * B) := by
  rw [show K * (1 + C*R) * (1 + D*S) * B =
      (K*B + D*(K*S*B)) + C*((K*R)*B + D*(K*R*S*B)) by ring]
  apply RectBound.steps (F:=fun u x i => F i u (d x) * A x i) hc
  · exact h.slice hd (fun v i => F i 0 v) hK (mul_nonneg hK hS)
      (fun i hi => (hf i hi).base _ _) (fun _ _ i hi => (hf i hi).ver _ _)
  intro u _
  simp only [← sub_mul]
  exact h.slice hd (fun v i => F i (u+1) v - F i u v) (mul_nonneg hK hR)
    (mul_nonneg (mul_nonneg hK hR) hS)
    (fun i hi => (hf i hi).hor _ _) (fun _ _ i hi => (hf i hi).mix _ _)

def drift (v L : ℝ) (c : ℕ) : ℝ := v / max (c:ℝ) L

theorem drift_bounds {v L : ℝ} (hL : 0 < L) (hv : |v| ≤ L) (c : ℕ) :
    |drift v L c| ≤ 1 ∧ ‖drift v L (c+1) - drift v L c‖ ≤ L⁻¹ := by
  let x := max (c:ℝ) L
  let y := max ((c+1:ℕ):ℝ) L
  have hx : 0 < x := hL.trans_le (le_max_right _ _)
  have hy : 0 < y := hL.trans_le (le_max_right _ _)
  have ha : |v/x| ≤ 1 := by
    rw [abs_div,abs_of_pos hx,div_le_one hx]
    exact hv.trans (le_max_right _ _)
  refine ⟨ha,?_⟩
  have hh : |x-y| ≤ 1 := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    push_cast
    rw [show (c:ℝ) - (c+1) = -1 by ring,abs_neg,abs_one]
  change ‖v/y - v/x‖ ≤ L⁻¹
  rw [Real.norm_eq_abs,show v/y - v/x = v/x*(x-y)/y by field_simp,
    abs_div,abs_mul,abs_of_pos hy]
  exact (div_le_div₀ (by norm_num : (0:ℝ) ≤ 1*1)
    (mul_le_mul ha hh (abs_nonneg _) zero_le_one) hL (show L ≤ y from le_max_right _ _)).trans_eq
      (by rw [one_mul,one_div])

def shiftedShape (u δ t : ℝ) := beta t * beta (t*u+δ)

set_option maxHeartbeats 1000000 in
theorem shifted_grid :
    ∃ T : ℝ, 0 < T ∧ ∀ {v L a R S u : ℝ} {n : ℕ}, 0 < L → |v| ≤ L →
      ‖a‖ ≤ R → ‖a * n‖ ≤ S → |u| ≤ 5 →
      Grid (fun c d : ℕ => shiftedShape u (drift v L c)
        (a*((c:ℝ)-(d:ℝ)*n))) T (5*R+L⁻¹) (5*S) := by
  obtain ⟨K,hK,h⟩ := beta_grid
  refine ⟨4*K^2,by positivity,?_⟩
  intro v L a R S u n hL hv ha hn hu
  have hR := (norm_nonneg _).trans ha
  have hS := (norm_nonneg _).trans hn
  have hR' : 0 ≤ 5*R+L⁻¹ := by positivity
  have hS' : 0 ≤ 5*S := by positivity
  let p (c : ℕ) := a*c
  let q (d : ℕ) := -(a*n)*d
  have hp (c : ℕ) : ‖p (c+1) - p c‖ ≤ R := by
    rw [show p (c+1) - p c = a by unfold p; push_cast; ring]
    exact ha
  have hq (d : ℕ) : ‖q (d+1) - q d‖ ≤ S := by
    rw [show q (d+1) - q d = -(a*n) by unfold q; push_cast; ring,norm_neg]
    exact hn
  have h₀ := h (p:=p) (q:=q) (S:=5*S) hR'
    (fun c => (hp c).trans (by linarith [inv_pos.mpr hL])) (fun d => (hq d).trans (by linarith))
  let P (c : ℕ) := p c*u + drift v L c
  let Q (d : ℕ) := q d*u
  have hU : ‖u‖ ≤ 5 := by rwa [Real.norm_eq_abs]
  have hP (c : ℕ) : ‖P (c+1) - P c‖ ≤ 5*R+L⁻¹ := by
    rw [show P (c+1)-P c = u*(p (c+1)-p c)+(drift v L (c+1)-drift v L c) by unfold P; ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact add_le_add (mul_le_mul hU (hp c) (norm_nonneg _) (by norm_num)) (drift_bounds hL hv c).2
  have hQ (d : ℕ) : ‖Q (d+1) - Q d‖ ≤ 5*S := by
    rw [show Q (d+1)-Q d = u*(q (d+1)-q d) by unfold Q; ring,norm_mul]
    exact mul_le_mul hU (hq d) (norm_nonneg _) (by norm_num)
  have h₁ := h (p:=P) (q:=Q) hR' hP hQ
  have he : (fun c d : ℕ => shiftedShape u (drift v L c) (a*((c:ℝ)-(d:ℝ)*n))) =
      (fun c d : ℕ => beta (p c + q d) * beta (P c + Q d)) := by
    funext c d
    simp only [shiftedShape,P,Q,p,q]
    ring_nf
  rw [he]
  exact h₀.mul h₁ hK.le hR' hS'

def corrected (Q M t δ : ℝ) (h : ℤ) :=
  arch Q M t h * FactorRow.circle (((h:ℝ)*M/(t*Q))*δ)

theorem corrected_at_q {Q M L : ℝ} {c : ℕ} (hQ : 0 < Q) (hM : 0 < M) (hc : L ≤ (c:ℝ))
    (q : ℕ) (a h : ℤ) :
    corrected Q M ((q:ℝ)/Q) (drift ((a:ℝ)/M) L c) h =
      arch Q M ((q:ℝ)/Q) h * correction a h q c := by
  rw [corrected,drift,max_eq_left hc,div_mul_cancel₀ _ hQ.ne',correction]
  congr 2
  push_cast
  simp only [div_eq_mul_inv,mul_inv]
  calc
    _ = (M*M⁻¹) * ((a:ℝ)*h*((q:ℝ)⁻¹*(c:ℝ)⁻¹)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hM.ne',one_mul]

set_option maxHeartbeats 700000 in
theorem corrected_profile (Q M t : ℝ) {δ : ℝ} (hd : |δ| ≤ 1) (h : ℤ) :
    corrected Q M t δ h =
      (Q:ℂ)⁻¹ * ∫ u in Set.Icc (-5:ℝ) 5, shiftedShape u δ t * profile Q M u h := by
  by_cases hz : beta t = 0
  · simp [corrected,arch,shiftedShape,hz]
  have ht := beta_support hz
  have ht' : 0 < t := by linarith [ht.1]
  have hs : ∀ u : ℝ, u ∉ Set.Icc (-5:ℝ) 5 → shiftedShape u δ t * profile Q M u h = 0 := by
    intro u hu
    have h0 : beta (t*u+δ) = 0 := by
      by_contra hn
      obtain ⟨hl,hr⟩ := beta_support hn
      apply hu
      exact ⟨(mul_le_mul_iff_right₀ ht').mp (by linarith [ht.1,(abs_le.mp hd).2]),
        (mul_le_mul_iff_right₀ ht').mp (by linarith [ht.1,(abs_le.mp hd).1])⟩
    rw [shiftedShape,h0,mul_zero,zero_mul]
  let ξ := (h:ℝ)*M/(t*Q)
  let f : ℝ → ℂ := fun y => beta y * FactorRow.circle (-(ξ*y))
  have he (u : ℝ) : shiftedShape u δ t * profile Q M u h =
      beta t * (f (t*u+δ) * FactorRow.circle (ξ*δ)) := by
    have he' : ξ*(t*u) = (h:ℝ)*M/Q*u := by
      unfold ξ
      rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv]
      calc
        _ = (t⁻¹*t) * ((h:ℝ)*M*Q⁻¹*u) := by ring
        _ = _ := by rw [inv_mul_cancel₀ ht'.ne',one_mul]
    unfold shiftedShape profile f
    rw [mul_assoc (beta (t*u+δ)),← circle_add,
      show -(ξ*(t*u+δ))+ξ*δ = -((h:ℝ)*M/Q*u) by rw [mul_add,he']; ring,mul_assoc]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  simp_rw [he]
  rw [integral_const_mul,integral_mul_const,
    Measure.integral_comp_mul_left (fun y => f (y+δ)), integral_add_right_eq_self f,
    abs_of_pos (inv_pos.mpr ht'),Complex.real_smul,Complex.ofReal_inv,corrected,arch,Complex.ofReal_mul]
  change beta t * hat ξ / ((t:ℂ)*Q) * FactorRow.circle (ξ*δ) =
    (Q:ℂ)⁻¹ * (beta t * (((t:ℂ)⁻¹ * hat ξ) * FactorRow.circle (ξ*δ)))
  ring

private theorem combine {β : Type*} (J : Finset β) (Q : ℝ) (f : β → ℂ)
    (g : β → ℝ → ℂ) (hc : ∀ h ∈ J, Continuous (g h))
    (he : ∀ h ∈ J, f h = (Q:ℂ)⁻¹ * ∫ u in Set.Icc (-5:ℝ) 5, g h u) :
    (∑ h ∈ J, f h) = (Q:ℂ)⁻¹ * ∫ u in Set.Icc (-5:ℝ) 5, ∑ h ∈ J, g h u := by
  rw [integral_finsetSum J (fun h hh => (hc h hh).integrableOn_Icc),mul_sum]
  exact sum_congr rfl he

set_option maxHeartbeats 800000 in
theorem integrate_corrected (X : Finset α) (I : Finset ι) (J : Finset ℤ) (P : ℤ → α → ι → ℂ)
    (Q M : ℝ) (t : α → ι → ℝ) (δ : α → ℝ) (hd : ∀ x ∈ X, |δ x| ≤ 1)
    (D : α → ι → Prop) [∀ x i, Decidable (D x i)] :
    (∑ x ∈ X, ∑ i ∈ I, if D x i then
        ∑ h ∈ J, corrected Q M (t x i) (δ x) h * P h x i else 0) =
    (Q:ℂ)⁻¹ * ∫ u in Set.Icc (-5:ℝ) 5, ∑ x ∈ X, ∑ i ∈ I, if D x i then
        shiftedShape u (δ x) (t x i) * (∑ h ∈ J, profile Q M u h * P h x i) else 0 := by
  let g (x : α) (i : ι) (u : ℝ) := if D x i then
    shiftedShape u (δ x) (t x i) * (∑ h ∈ J, profile Q M u h * P h x i) else 0
  have hw (x : α) (i : ι) (h : ℤ) :
      Continuous (fun u => shiftedShape u (δ x) (t x i) * (profile Q M u h * P h x i)) := by
    have hb := beta_smooth.continuous
    unfold shiftedShape profile FactorRow.circle
    fun_prop
  have hg (x : α) (i : ι) : Continuous (g x i) := by
    by_cases hz : D x i
    · simp only [g,hz,ite_true,mul_sum]
      exact continuous_finsetSum _ fun h _ => hw x i h
    · simp only [g,hz,ite_false]
      exact continuous_const
  apply combine X Q _ (fun x u => ∑ i ∈ I, g x i u)
  · exact fun x _ => continuous_finsetSum _ fun i _ => hg x i
  intro x hx
  apply combine I Q _ (g x) (fun i _ => hg x i)
  intro i _
  by_cases hz : D x i
  · simp only [g,hz,ite_true,mul_sum]
    apply combine J Q _ (fun h u => shiftedShape u (δ x) (t x i) * (profile Q M u h * P h x i))
      (fun h _ => hw x i h)
    intro h _
    rw [corrected_profile _ _ _ (hd x hx),mul_assoc,← integral_mul_const]
    simp only [mul_assoc]
  · simp [g,hz]

set_option maxHeartbeats 1400000 in
theorem corrected_gap :
    ∃ T : ℝ, 0 < T ∧ ∀ {X : Finset α} {I : Finset ι} {B : ℝ} (J : Finset ℤ) (P : ℤ → α → ι → ℂ) {Q M L v : ℝ},
      0 < Q → 0 < L → |v| ≤ L →
      (∀ u ∈ Set.Icc (-5:ℝ) 5, RectBound X I (fun x i =>
        ∑ h ∈ J, profile Q M u h * P h x i) B) →
      ∀ {c d : α → ℕ} {C D : ℕ}, (∀ x ∈ X, c x ≤ C) →
      (∀ x ∈ X, d x ≤ D) → (∀ x ∈ X, 0 < d x) →
      ∀ {a : ι → ℝ} {n : ι → ℕ} {R S : ℝ}, 0 ≤ R → 0 ≤ S →
      (∀ i ∈ I, ‖a i‖ ≤ R) → (∀ i ∈ I, ‖a i * n i‖ ≤ S) →
      ∀ (m : ℕ), (∀ i ∈ I, 0 < n i ∧ n i < 2^m) → ∀ Δ : ℝ,
      ‖∑ x ∈ X, ∑ i ∈ I, if Δ ≤ (c x:ℝ) - (d x:ℝ)*n i then
          ∑ h ∈ J, corrected Q M (a i*((c x:ℝ)-(d x:ℝ)*n i)) (drift v L (c x)) h *
            P h x i else 0‖ ≤
        10/Q * ((m:ℝ)+1) * (T * (1 + C*(5*R+L⁻¹)) * (1 + D*(5*S)) * B) := by
  obtain ⟨T,hT,hgrid⟩ := shifted_grid
  refine ⟨T,hT,?_⟩
  intro X I B J P Q M L v hQ hL hv h c d C D hc hd hd' a n R S hR hS ha hn' m hn Δ
  rw [integrate_corrected X I J P Q M (fun x i => a i*((c x:ℝ)-(d x:ℝ)*n i))
      (fun x => drift v L (c x)) (fun x _ => (drift_bounds hL hv (c x)).1)
      (fun x i => Δ ≤ (c x:ℝ) - (d x:ℝ)*n i),norm_mul,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hQ]
  let W := ((m:ℝ)+1) * (T * (1 + C*(5*R+L⁻¹)) * (1 + D*(5*S)) * B)
  apply le_trans (b:=Q⁻¹ * (W * volume.real (Set.Icc (-5:ℝ) 5)))
  · apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hQ.le)
    apply norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
    intro u hu
    have hG := (h u hu).grid hc hd hT.le (by positivity : 0 ≤ 5*R+L⁻¹)
      (by positivity : 0 ≤ 5*S)
      (F:=fun i r s => shiftedShape u (drift v L r) (a i*((r:ℝ)-(s:ℝ)*n i)))
      (fun i hi => hgrid hL hv (ha i hi) (hn' i hi) (abs_le.mpr hu))
    let t (x : α) := ⌊((c x:ℝ) - Δ) / (d x:ℝ)⌋₊ + 1
    refine le_trans (le_of_eq (congrArg norm ?_)) (hG.prefix_cut m n t (fun i hi => (hn i hi).2))
    refine sum_congr rfl fun x hx => sum_congr rfl fun i hi => ?_
    apply if_congr _ rfl rfl
    unfold t
    rw [Nat.lt_succ_iff,Nat.le_floor_iff' (hn i hi).1.ne',le_div_iff₀ (Nat.cast_pos.mpr (hd' x hx))]
    constructor <;> intro h' <;> linarith
  · rw [Real.volume_real_Icc_of_le (by norm_num : (-5:ℝ) ≤ 5)]
    unfold W
    exact le_of_eq (by ring)

end
end MaynardReduction.TripleCRT

/- Section 18. The moving q weight and the correction are paid before
Cauchy. Obtain one actual column and one actual linear h twist from a
compact maximum. No pointwise replacement of a signed inner sum by a
larger support occurs. -/
namespace MaynardReduction.TripleCRT
open Finset
open scoped Classical
noncomputable section

structure Node where
  k : ℕ
  c : ℕ
  nz : NeZero c

abbrev Site := Node × ℕ
abbrev Column := ℕ × ℕ × ℕ

def kernelAt (a : ℤ) (x : Site) (z : ℕ × ℕ) (h : ℤ) : ℂ :=
  @row x.1.c x.1.k x.2 x.1.nz a ⟨z.1,z.2,h⟩

def packet (Z : Finset (ℕ × ℕ)) (J : Finset ℤ) (a : ℤ)
    (L : ℕ × ℕ → ℂ) (W : ℤ → ℂ) (Q M u : ℝ) (q : Column → ℂ) (x : Site) :=
  ∑ z ∈ Z, ∑ h ∈ J,
    (q (x.1.k,z) * L z) * (profile Q M u h * W h) * kernelAt a x z h

def packetMass (X : Finset Site) (Z : Finset (ℕ × ℕ)) (J : Finset ℤ) (a : ℤ)
    (L : ℕ × ℕ → ℂ) (W : ℤ → ℂ) (Q M u : ℝ) (q : Column → ℂ) :=
  ∑ x ∈ X, ‖packet Z J a L W Q M u q x‖^2

def matrix (A : Site → ℂ) (a : ℤ) (L : ℕ × ℕ → ℂ) (W : ℤ → ℂ)
    (h : ℤ) (x : Site) (i : Column) :=
  if i.1 = x.1.k then A x * L i.2 * W h * kernelAt a x i.2 h else 0

variable {X : Finset Site} {K : Finset ℕ} {Z : Finset (ℕ × ℕ)} {J : Finset ℤ}
  {a : ℤ} {L : ℕ × ℕ → ℂ} {W : ℤ → ℂ} {Q M : ℝ}

theorem collapse_column {x : Site} (hk : x.1.k ∈ K) (u : ℝ)
    (A p : Site → ℂ) (q : Column → ℂ) :
    (∑ i ∈ K ×ˢ Z, p x * q i * ∑ h ∈ J, profile Q M u h * matrix A a L W h x i) =
      (p x * A x) * packet Z J a L W Q M u q x := by
  rw [sum_product,sum_eq_single_of_mem x.1.k hk]
  · rw [packet,mul_sum]
    apply sum_congr rfl
    intro z _
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro h _
    simp only [matrix,ite_true]
    ring
  intro k _ hne
  simp [matrix,hne]

lemma profile_continuous (Q M : ℝ) (h : ℤ) : Continuous (fun u => profile Q M u h) := by
  unfold profile FactorRow.circle
  fun_prop

lemma compact_peak {ι : Type} (F : ℝ → (ι → ℂ) → ℝ)
    (hc : Continuous (fun p : ℝ × (ι → ℂ) => F p.1 p.2)) :
    ∃ u ∈ Set.Icc (-5:ℝ) 5, ∃ w : ι → ℂ, (∀ i, ‖w i‖ ≤ 1) ∧
      ∀ t ∈ Set.Icc (-5:ℝ) 5, ∀ q : ι → ℂ, (∀ i, ‖q i‖ ≤ 1) →
        F t q ≤ F u w := by
  let B : Set (ι → ℂ) := {q | ∀ i, q i ∈ Metric.closedBall (0:ℂ) 1}
  have hb : IsCompact B := isCompact_pi_infinite (X:=fun _ : ι => ℂ)
    (s:=fun _ => Metric.closedBall (0:ℂ) 1) (fun _ => isCompact_closedBall _ _)
  let S : Set (ℝ × (ι → ℂ)) := Set.Icc (-5:ℝ) 5 ×ˢ B
  have hs : IsCompact S := isCompact_Icc.prod hb
  have hn : S.Nonempty := by
    refine ⟨(0,fun _ => 0),⟨by norm_num,by norm_num⟩,?_⟩
    intro i
    simp
  obtain ⟨p,hp,hm⟩ := hs.exists_isMaxOn hn hc.continuousOn
  refine ⟨p.1,hp.1,p.2,fun i => ?_,?_⟩
  · simpa only [Metric.mem_closedBall,dist_zero_right] using hp.2 i
  intro t ht q hq
  have hmem : (t,q) ∈ S := ⟨ht,fun i => by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hq i⟩
  exact hm hmem

lemma pulse_continuous {ι : Type} (i : ι) (A B C : ℂ) (Q M : ℝ) (h : ℤ) :
    Continuous (fun p : ℝ × (ι → ℂ) =>
      (p.2 i * A) * (profile Q M p.1 h * B) * C) := by
  have he : Continuous (fun p : ℝ × (ι → ℂ) => p.2 i) :=
    (continuous_apply i).comp continuous_snd
  have hp : Continuous (fun p : ℝ × (ι → ℂ) => profile Q M p.1 h) :=
    (profile_continuous Q M h).comp continuous_fst
  exact ((he.mul continuous_const).mul (hp.mul continuous_const)).mul continuous_const

lemma packet_continuous (x : Site) :
    Continuous (fun p : ℝ × (Column → ℂ) => packet Z J a L W Q M p.1 p.2 x) := by
  unfold packet
  refine continuous_finsetSum _ fun z _ => continuous_finsetSum _ fun h _ => ?_
  exact pulse_continuous (ι:=Column) (x.1.k,z) (L z) (W h) (kernelAt a x z h) Q M h

theorem peak_column (X : Finset Site) (Z : Finset (ℕ × ℕ)) (J : Finset ℤ)
    (a : ℤ) (L : ℕ × ℕ → ℂ) (W : ℤ → ℂ) (Q M : ℝ) :
    ∃ u ∈ Set.Icc (-5:ℝ) 5, ∃ w : Column → ℂ, (∀ i, ‖w i‖ ≤ 1) ∧
      ∀ t ∈ Set.Icc (-5:ℝ) 5, ∀ q : Column → ℂ, (∀ i, ‖q i‖ ≤ 1) →
        packetMass X Z J a L W Q M t q ≤ packetMass X Z J a L W Q M u w := by
  refine compact_peak (packetMass X Z J a L W Q M) ?_
  unfold packetMass
  refine continuous_finsetSum _ fun x _ => ?_
  exact (packet_continuous (Z:=Z) (J:=J) (a:=a) (L:=L) (W:=W) (Q:=Q) (M:=M) x).norm.pow 2

theorem scale_column (hk : ∀ x ∈ X, x.1.k ∈ K)
    {u : ℝ} {w : Column → ℂ}
    (hm : ∀ t ∈ Set.Icc (-5:ℝ) 5, ∀ q : Column → ℂ, (∀ i, ‖q i‖ ≤ 1) →
        packetMass X Z J a L W Q M t q ≤ packetMass X Z J a L W Q M u w)
    {t : ℝ} (ht : t ∈ Set.Icc (-5:ℝ) 5) {q : Column → ℂ} {s : ℝ}
    (hs : 0 ≤ s) (hq : ∀ i ∈ K ×ˢ Z, ‖q i‖ ≤ s) :
    packetMass X Z J a L W Q M t q ≤ s^2 * packetMass X Z J a L W Q M u w := by
  let q' (i : Column) := if i ∈ K ×ˢ Z then q i / (s:ℂ) else 0
  have hq' (i : Column) : ‖q' i‖ ≤ 1 := by
    unfold q'
    split_ifs with hi
    · by_cases hz : s = 0
      · simp [hz]
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
      exact (div_le_one (lt_of_le_of_ne hs (Ne.symm hz))).mpr (hq i hi)
    · simp
  have hscale (i : Column) (hi : i ∈ K ×ˢ Z) : q i = (s:ℂ) * q' i := by
    unfold q'
    rw [ite_eq_left hi]
    by_cases hz : s = 0
    · have hzero := norm_le_zero_iff.mp (show ‖q i‖ ≤ 0 from (hq i hi).trans_eq hz)
      simp [hzero]
    rw [mul_div_cancel₀ _ (by exact_mod_cast hz : (s:ℂ) ≠ 0)]
  have he (x : Site) (hx : x ∈ X) : packet Z J a L W Q M t q x =
      (s:ℂ) * packet Z J a L W Q M t q' x := by
    rw [packet,packet,mul_sum]
    apply sum_congr rfl
    intro z hz
    rw [mul_sum]
    apply sum_congr rfl
    intro h _
    rw [hscale _ (mem_product.mpr ⟨hk x hx,hz⟩)]
    ring
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hm t ht q' hq') (sq_nonneg s))
  rw [packetMass,packetMass,mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [he x hx,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs,mul_pow]

set_option maxHeartbeats 1000000 in
theorem rect_of_peak (hk : ∀ x ∈ X, x.1.k ∈ K)
    {u : ℝ} {w : Column → ℂ}
    (hm : ∀ t ∈ Set.Icc (-5:ℝ) 5, ∀ q : Column → ℂ, (∀ i, ‖q i‖ ≤ 1) →
        packetMass X Z J a L W Q M t q ≤ packetMass X Z J a L W Q M u w)
    (A : Site → ℂ) (t : ℝ) (ht : t ∈ Set.Icc (-5:ℝ) 5) :
    RectBound X (K ×ˢ Z) (fun x i => ∑ h ∈ J, profile Q M t h * matrix A a L W h x i)
      (Real.sqrt ((∑ x ∈ X, ‖A x‖^2) * packetMass X Z J a L W Q M u w)) := by
  intro p q r s hr hs hp hq
  let f (x : Site) := p x * A x
  let g (x : Site) := packet Z J a L W Q M t q x
  have he : (∑ x ∈ X, ∑ i ∈ K ×ˢ Z,
      p x * q i * ∑ h ∈ J, profile Q M t h * matrix A a L W h x i) =
      ∑ x ∈ X, f x * g x :=
    sum_congr rfl (fun x hx => collapse_column (hk x hx) t A p q)
  have hf : (∑ x ∈ X, ‖f x‖^2) ≤ r^2 * (∑ x ∈ X, ‖A x‖^2) := by
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    unfold f
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hp x hx) 2)
      (sq_nonneg _)
  have hg : (∑ x ∈ X, ‖g x‖^2) ≤ s^2 * packetMass X Z J a L W Q M u w :=
    scale_column hk hm ht hs hq
  have ht' := norm_sum_le X (fun x => f x * g x)
  simp only [norm_mul] at ht'
  have hcs := (pow_le_pow_left₀ (norm_nonneg _) ht' 2).trans
    (sum_mul_sq_le_sq_mul_sq X (fun x => ‖f x‖) (fun x => ‖g x‖))
  rw [he]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  refine (hcs.trans (mul_le_mul hf hg (by positivity) (by positivity))).trans ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt (by unfold packetMass; positivity)]
  exact le_of_eq (by ring)

def slope (g : ℕ) (Q : ℝ) (i : Column) := (g:ℝ) / (((i.1 * i.2.1 : ℕ):ℝ) * Q)

set_option maxHeartbeats 1000000 in
theorem original_column {c d n e : ℕ} [NeZero c] {L₀ : ℝ}
    (hQ : 0 < Q) (hM : 0 < M) (hc : L₀ ≤ (c:ℝ)) (hlt : d*n < c)
    (he : 0 < e) (ha : a ≠ 0) (h : ℤ) :
    (∑ q ∈ (Icc 1 ⌊3*Q⌋₊).filter (fun q : ℕ => q.Coprime a.natAbs ∧ Live c q d e n),
      arch Q M ((q:ℝ)/Q) h * FactorRow.exponential (a*h) c q) =
    ∑ g ∈ a.natAbs.divisors, (ArithmeticFunction.moebius g:ℂ) *
      ∑ k ∈ (Icc 1 c).filter (fun k => g ∣ k),
        corrected Q M (slope g Q (k,e,n) * ((c:ℝ) - (d:ℝ)*n))
          (drift ((a:ℝ)/M) L₀ c) h * row c k d (a/(g:ℤ)) ⟨e,n,h⟩ := by
  have hpos : ∀ q ∈ Icc 1 ⌊3*Q⌋₊, 0 < q := fun _ hq => (mem_Icc.mp hq).1
  rw [switch_modulus ha hpos he hlt le_rfl h (fun q => arch Q M ((q:ℝ)/Q) h)]
  apply sum_congr rfl
  intro g _
  apply congrArg ((ArithmeticFunction.moebius g:ℂ) * ·)
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro k hk
  by_cases hg : g ∣ k
  · simp only [hg,true_and,ite_true]
    let q := mate g c d e n k
    by_cases hl : Live c k d e n
    · have hdiv := (Nat.modEq_iff_dvd' hlt.le).mp hl.2.2.2
      have heq : q*(k*e) = g*(c-d*n) := by
        unfold q mate
        rw [mul_assoc,Nat.div_mul_cancel hdiv]
      have heq' : (q:ℝ) * ((k*e:ℕ):ℝ) = (g:ℝ) * ((c:ℝ) - (d:ℝ)*n) := by
        simpa only [Nat.cast_mul,Nat.cast_sub hlt.le] using
          congrArg (fun z : ℕ => (z:ℝ)) heq
      have hp : (0:ℝ) < ((k*e:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (mem_Icc.mp hk).1 he)
      have hs : slope g Q (k,e,n) * ((c:ℝ) - (d:ℝ)*n) = (q:ℝ)/Q := by
        change (g:ℝ) / (((k*e:ℕ):ℝ)*Q) * ((c:ℝ)-(d:ℝ)*n) = _
        symm
        field_simp
        exact heq'
      rw [hs,corrected_at_q hQ hM hc]
      by_cases hq : q ∈ Icc 1 ⌊3*Q⌋₊
      · exact ite_eq_left hq
      · have h0 := arch_zero_extend hQ M q h
        rw [ite_eq_right hq] at h0
        rw [ite_eq_right hq,← h0,zero_mul,zero_mul]
    · simp [row,hl]
  · simp [hg]

def switchedBlock (X : Finset Site) (Z : Finset (ℕ × ℕ)) (J : Finset ℤ)
    (A : Site → ℂ) (a : ℤ) (L : ℕ × ℕ → ℂ) (W : ℤ → ℂ) (g : ℕ) (Q M Δ L₀ : ℝ) :=
  ∑ x ∈ X, ∑ z ∈ Z,
    if Δ ≤ (x.1.c:ℝ) - (x.2:ℝ) * z.2 then
      ∑ h ∈ J, corrected Q M (slope g Q (x.1.k,z) * ((x.1.c:ℝ) - (x.2:ℝ) * z.2))
        (drift ((a:ℝ)/M) L₀ x.1.c) h *
        (A x * L z * W h * kernelAt (a/(g:ℤ)) x z h)
    else 0

set_option maxHeartbeats 1500000 in
theorem switched_block_bound :
    ∃ T : ℝ, 0 < T ∧ ∀ (X : Finset Site) (K : Finset ℕ) (Z : Finset (ℕ × ℕ)) (J : Finset ℤ)
      (A : Site → ℂ) (a : ℤ) (L : ℕ × ℕ → ℂ) (W : ℤ → ℂ) (g : ℕ)
      {Q M L₀ R S : ℝ} {C D : ℕ}, 0 < Q → 0 < L₀ → |(a:ℝ)/M| ≤ L₀ →
      (∀ x ∈ X, x.1.k ∈ K) → (∀ x ∈ X, x.1.c ≤ C) → (∀ x ∈ X, x.2 ≤ D) →
      (∀ x ∈ X, 0 < x.2) → 0 ≤ R → 0 ≤ S →
      (∀ i ∈ K ×ˢ Z, ‖slope g Q i‖ ≤ R) → (∀ i ∈ K ×ˢ Z, ‖slope g Q i * i.2.2‖ ≤ S) →
      ∀ (m : ℕ), (∀ z ∈ Z, 0 < z.2 ∧ z.2 < 2^m) → ∀ Δ : ℝ,
      ∃ u ∈ Set.Icc (-5:ℝ) 5, ∃ q : Column → ℂ, (∀ i, ‖q i‖ ≤ 1) ∧
      ‖switchedBlock X Z J A a L W g Q M Δ L₀‖ ≤
        10/Q * ((m:ℝ)+1) * (T * (1 + C*(5*R+L₀⁻¹)) * (1 + D*(5*S)) *
          Real.sqrt ((∑ x ∈ X, ‖A x‖^2) * packetMass X Z J (a/(g:ℤ)) L W Q M u q)) := by
  obtain ⟨T,hT,hgap⟩ := corrected_gap (α:=Site) (ι:=Column)
  refine ⟨T,hT,?_⟩
  intro X K Z J A a L W g Q M L₀ R S C D hQ hL hv hk hc hd hd' hR hS hs ht m hn Δ
  obtain ⟨u,hu,q,hq,hm⟩ := peak_column X Z J (a/(g:ℤ)) L W Q M
  refine ⟨u,hu,q,hq,?_⟩
  have hb := hgap J (matrix A (a/(g:ℤ)) L W) hQ hL hv (rect_of_peak hk hm A)
    (c:=fun x => x.1.c) (d:=fun x => x.2) hc hd hd' (a:=slope g Q) (n:=fun i => i.2.2)
    hR hS hs ht m (fun i hi => hn i.2 (mem_product.mp hi).2) Δ
  refine le_trans (le_of_eq (congrArg norm ?_)) hb
  unfold switchedBlock
  apply sum_congr rfl
  intro x hx
  rw [sum_product,sum_eq_single_of_mem x.1.k (hk x hx)]
  · simp only [matrix,ite_true]
  intro k _ hne
  simp [matrix,hne]

end
end MaynardReduction.TripleCRT

/- Section 18. Start at the two original convolution indices, not at
an already expanded Cauchy square. Both orientations, the sign of h,
the original q support and the reciprocal correction are retained. -/
namespace MaynardReduction.TripleCRT
open Finset MeasureTheory
open scoped Classical
noncomputable section

theorem hat_eq_packetHat (ξ : ℝ) : hat ξ = FactorRow.packetHat ξ := by
  have hs : ∀ y : ℝ, y ∉ Set.Ioc (0:ℝ) 3 → beta y * FactorRow.circle (-(ξ*y)) = 0 := by
    intro y hy
    have h0 : beta y = 0 := by
      by_contra hn
      obtain ⟨hl,hr⟩ := beta_support hn
      exact hy ⟨by linarith,by linarith⟩
    rw [h0,zero_mul]
  rw [hat,← setIntegral_eq_integral_of_forall_compl_eq_zero hs,
    FactorRow.packetHat,intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 3)]
  simp only [beta,neg_mul]

theorem circle_star (t : ℝ) : star (FactorRow.circle t) = FactorRow.circle (-t) := by
  unfold FactorRow.circle
  rw [Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring_nf

theorem hat_star (ξ : ℝ) : star (hat ξ) = hat (-ξ) := by
  rw [Complex.star_def,hat,← integral_conj,hat]
  apply integral_congr_ae
  filter_upwards with y
  rw [map_mul,beta,Complex.conj_ofReal,← Complex.star_def,circle_star,neg_mul]

theorem arch_star (Q M t : ℝ) (h : ℤ) : star (arch Q M t h) = arch Q M t (-h) := by
  rw [Complex.star_def,arch,arch,map_div₀,map_mul,Complex.conj_ofReal,
    beta,Complex.conj_ofReal,← Complex.star_def,hat_star,Int.cast_neg,neg_mul,neg_div]

def originalQ (Q M : ℝ) (a : ℤ) (c b e : ℕ) (h : ℤ) :=
  ∑ q ∈ (Icc 1 ⌊3*Q⌋₊).filter (fun q : ℕ => q.Coprime a.natAbs ∧ Live c q 1 e b),
    arch Q M ((q:ℝ)/Q) h * FactorRow.exponential (a*h) c q

theorem originalQ_star (Q M : ℝ) (a : ℤ) (c b e : ℕ) (h : ℤ) :
    star (originalQ Q M a c b e h) = originalQ Q M a b c e (-h) := by
  have hs (q : ℕ) : Live b q 1 e c ↔ Live c q 1 e b := by
    simp only [Live,one_mul]
    exact ⟨fun h => ⟨h.2.2.1,h.2.1.symm,h.1,h.2.2.2.symm⟩,
      fun h => ⟨h.2.2.1,h.2.1.symm,h.1,h.2.2.2.symm⟩⟩
  unfold originalQ
  simp_rw [hs]
  rw [star_sum]
  apply sum_congr rfl
  intro q hq
  have hp : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
  let _ : NeZero q := ⟨hp.ne'⟩
  have hm : b ≡ c [MOD q] := by
    have hl := (mem_filter.mp hq).2.2.2.2.2
    rw [one_mul] at hl
    exact hl.of_dvd (dvd_mul_right _ _)
  have he : (b:ZMod q) = (c:ZMod q) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
  rw [star_mul',arch_star,← FactorRow.exp_neg,mul_neg,
    FactorRow.char_exponential,FactorRow.char_exponential,Int.cast_natCast,Int.cast_natCast,he]

def coefficient (Q M : ℝ) (a : ℤ) (J : Finset ℤ) (W : ℤ → ℂ) (c b e : ℕ) :=
  ∑ h ∈ J, W h * originalQ Q M a c b e h

theorem coefficient_star {J : Finset ℤ} {W : ℤ → ℂ}
    (hj : ∀ h ∈ J, -h ∈ J) (hw : ∀ h ∈ J, star (W h) = W (-h))
    (Q M : ℝ) (a : ℤ) (c b e : ℕ) :
    star (coefficient Q M a J W c b e) = coefficient Q M a J W b c e := by
  rw [coefficient,coefficient,star_sum]
  refine sum_bij' (fun h _ => -h) (fun h _ => -h) hj hj
    (fun h _ => neg_neg h) (fun h _ => neg_neg h) ?_
  intro h hh
  rw [star_mul',hw _ hh,originalQ_star]

def originalE2 (C E : Finset ℕ) (J : Finset ℤ) (Q M Δ : ℝ)
    (a : ℤ) (A : ℕ → ℂ) (W : ℤ → ℂ) :=
  ∑ c ∈ C, ∑ b ∈ C, star (A b) *
    ∑ e ∈ E, if Δ ≤ |(c:ℝ) - b| then A c * coefficient Q M a J W c b e else 0

def positiveE2 (C E : Finset ℕ) (J : Finset ℤ) (Q M Δ : ℝ)
    (a : ℤ) (A : ℕ → ℂ) (W : ℤ → ℂ) :=
  ∑ c ∈ C, ∑ b ∈ C, star (A b) *
    ∑ e ∈ E, if Δ ≤ (c:ℝ) - b then A c * coefficient Q M a J W c b e else 0

set_option maxHeartbeats 600000 in
theorem e2_split {J : Finset ℤ} {W : ℤ → ℂ} {Δ : ℝ}
    (hj : ∀ h ∈ J, -h ∈ J) (hw : ∀ h ∈ J, star (W h) = W (-h))
    (hΔ : 0 < Δ) (C E : Finset ℕ) (Q M : ℝ) (a : ℤ) (A : ℕ → ℂ) :
    originalE2 C E J Q M Δ a A W =
      positiveE2 C E J Q M Δ a A W + star (positiveE2 C E J Q M Δ a A W) := by
  unfold originalE2 positiveE2
  simp_rw [mul_sum,star_sum]
  conv_rhs =>
    arg 2
    rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rcases le_total (b:ℝ) c with h | h
  · have hn : ¬ Δ ≤ (b:ℝ)-c := by linarith
    simp [abs_of_nonneg (sub_nonneg.mpr h),hn]
  have hn : ¬ Δ ≤ (c:ℝ)-b := by linarith
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),ite_eq_right hn]
  by_cases ht : Δ ≤ (b:ℝ)-c
  · rw [ite_eq_left ht,ite_eq_left ht,star_mul',star_mul',star_star,
      coefficient_star hj hw]
    ring
  · simp [ht]

def convolution (D N : Finset ℕ) (η lam : ℕ → ℂ) (b : ℕ) :=
  ∑ d ∈ D, ∑ n ∈ N, if d*n = b then η d * lam n else 0

theorem expand_convolution {C D N : Finset ℕ}
    (h : ∀ d ∈ D, ∀ n ∈ N, d*n ∈ C) (η lam F : ℕ → ℂ) :
    (∑ b ∈ C, star (convolution D N η lam b) * F b) =
      ∑ d ∈ D, ∑ n ∈ N, star (η d) * star (lam n) * F (d*n) := by
  simp only [convolution,star_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [sum_eq_single_of_mem (d*n) (h d hd n hn)]
  · rw [ite_eq_left rfl,star_mul']
  intro b _ hb
  rw [ite_eq_right (Ne.symm hb),star_zero,zero_mul]

def siteOf {C : Finset ℕ} (hc : ∀ c ∈ C, 0 < c) (r : Σ _ : ↥C × ℕ, ℕ) : Site :=
  (⟨r.2,r.1.1.val,⟨(hc _ r.1.1.property).ne'⟩⟩,r.1.2)

def sites {C : Finset ℕ} (hc : ∀ c ∈ C, 0 < c) (D : Finset ℕ) (g : ℕ) :=
  ((C.attach ×ˢ D).sigma fun p =>
    (Icc 1 p.1.val).filter (fun k => g ∣ k)).image (siteOf hc)

theorem sum_sites {C : Finset ℕ} (hc : ∀ c ∈ C, 0 < c) (D : Finset ℕ) (g : ℕ)
    (F : Site → ℂ) :
    (∑ x ∈ sites hc D g, F x) =
    ∑ c ∈ C.attach, ∑ d ∈ D, ∑ k ∈ (Icc 1 c.val).filter (fun k => g ∣ k),
      F (⟨k,c.val,⟨(hc _ c.property).ne'⟩⟩,d) := by
  have hi : Function.Injective (siteOf hc) := by
    rintro ⟨⟨c,d⟩,k⟩ ⟨⟨b,v⟩,j⟩ hh
    have h₁ : c = b := Subtype.ext (congrArg (fun x : Site => x.1.c) hh)
    have h₂ : d = v := congrArg (fun x : Site => x.2) hh
    have h₃ : k = j := congrArg (fun x : Site => x.1.k) hh
    subst b v j
    rfl
  rw [sites,sum_image hi.injOn,sum_sigma,sum_product]
  rfl

def switchedTerm (Q M Δ L₀ : ℝ) (a : ℤ) (A η lam : ℕ → ℂ) (J : Finset ℤ)
    (W : ℤ → ℂ) (g : ℕ) (x : Site) (e n : ℕ) :=
  if Δ ≤ (x.1.c:ℝ) - (x.2:ℝ)*n then
    ∑ h ∈ J, corrected Q M (slope g Q (x.1.k,e,n) * ((x.1.c:ℝ) - (x.2:ℝ)*n))
      (drift ((a:ℝ)/M) L₀ x.1.c) h *
        (A x.1.c * star (η x.2) * star (lam n) * W h * kernelAt (a/(g:ℤ)) x (e,n) h)
  else 0

set_option maxHeartbeats 1600000 in
theorem switch_coefficient {Q M Δ L₀ : ℝ} {c d n e : ℕ} [hc : NeZero c] {a : ℤ}
    (hQ : 0 < Q) (hM : 0 < M) (hΔ : 0 < Δ) (hl : L₀ ≤ (c:ℝ))
    (he : 0 < e) (ha : a ≠ 0) (J : Finset ℤ) (W : ℤ → ℂ) (A η lam : ℕ → ℂ) :
    star (η d) * star (lam n) * (if Δ ≤ (c:ℝ) - ((d*n:ℕ):ℝ) then
        A c * coefficient Q M a J W c (d*n) e else 0) =
    ∑ g ∈ a.natAbs.divisors, ∑ k ∈ (Icc 1 c).filter (fun k => g ∣ k),
      (ArithmeticFunction.moebius g:ℂ) *
        switchedTerm Q M Δ L₀ a A η lam J W g (⟨k,c,hc⟩,d) e n := by
  rw [Nat.cast_mul]
  by_cases ht : Δ ≤ (c:ℝ) - (d:ℝ)*n
  · have hlt : d*n < c := by exact_mod_cast (show (d:ℝ)*n < (c:ℝ) by linarith)
    have hs (h : ℤ) : originalQ Q M a c (d*n) e h =
        ∑ g ∈ a.natAbs.divisors, (ArithmeticFunction.moebius g:ℂ) *
          ∑ k ∈ (Icc 1 c).filter (fun k => g ∣ k),
            corrected Q M (slope g Q (k,e,n) * ((c:ℝ) - (d:ℝ)*n))
              (drift ((a:ℝ)/M) L₀ c) h * row c k d (a/(g:ℤ)) ⟨e,n,h⟩ := by
      refine Eq.trans ?_ (original_column hQ hM hl hlt he ha h)
      unfold originalQ
      refine sum_congr ?_ (fun _ _ => rfl)
      ext q
      refine mem_filter.trans (Iff.trans ?_ mem_filter.symm)
      simp only [Live,one_mul]
    simp only [ht,ite_true,coefficient,hs,switchedTerm,kernelAt,mul_sum]
    rw [sum_comm (s:=J) (t:=a.natAbs.divisors)]
    apply sum_congr rfl
    intro g _
    rw [sum_comm (s:=J) (t:=(Icc 1 c).filter (fun k => g ∣ k))]
    refine sum_congr rfl fun k _ => sum_congr rfl fun h _ => ?_
    ring
  · simp [switchedTerm,ht]

set_option maxHeartbeats 1800000 in
theorem positiveE2_switch {C D E N : Finset ℕ} {Q M Δ L₀ : ℝ} {a : ℤ}
    (hc : ∀ c ∈ C, 0 < c) (he : ∀ e ∈ E, 0 < e)
    (hz : ∀ d ∈ D, ∀ n ∈ N, d*n ∈ C) (hl : ∀ c ∈ C, L₀ ≤ (c:ℝ))
    (hQ : 0 < Q) (hM : 0 < M) (hΔ : 0 < Δ) (ha : a ≠ 0)
    (J : Finset ℤ) (W : ℤ → ℂ) (η lam : ℕ → ℂ) :
    positiveE2 C E J Q M Δ a (convolution D N η lam) W =
      ∑ g ∈ a.natAbs.divisors, (ArithmeticFunction.moebius g:ℂ) *
        switchedBlock (sites hc D g) (E ×ˢ N) J
          (fun x => convolution D N η lam x.1.c * star (η x.2)) a
          (fun z => star (lam z.2)) W g Q M Δ L₀ := by
  let A := convolution D N η lam
  have hb (g : ℕ) : switchedBlock (sites hc D g) (E ×ˢ N) J
      (fun x => convolution D N η lam x.1.c * star (η x.2)) a
      (fun z => star (lam z.2)) W g Q M Δ L₀ =
      ∑ c ∈ C.attach, ∑ d ∈ D, ∑ k ∈ (Icc 1 c.val).filter (fun k => g ∣ k),
        ∑ e ∈ E, ∑ n ∈ N, switchedTerm Q M Δ L₀ a A η lam J W g
          (⟨k,c.val,⟨(hc _ c.property).ne'⟩⟩,d) e n := by
    rw [switchedBlock,sum_sites]
    simp_rw [sum_product]
    rfl
  rw [positiveE2,← sum_attach C]
  simp_rw [expand_convolution hz,hb,mul_sum]
  rw [sum_comm (s:=a.natAbs.divisors) (t:=C.attach)]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm (s:=a.natAbs.divisors) (t:=D)]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm (s:=N) (t:=E)]
  simp_rw [sum_comm (s:=(Icc 1 c.val).filter _) (t:=E)]
  rw [sum_comm (s:=a.natAbs.divisors) (t:=E)]
  refine sum_congr rfl fun e hein => ?_
  simp_rw [sum_comm (s:=(Icc 1 c.val).filter _) (t:=N)]
  rw [sum_comm (s:=a.natAbs.divisors) (t:=N)]
  refine sum_congr rfl fun n _ => ?_
  let _ : NeZero c.val := ⟨(hc _ c.property).ne'⟩
  exact switch_coefficient hQ hM hΔ (hl _ c.property) (he e hein) ha J W A η lam

end
end MaynardReduction.TripleCRT
