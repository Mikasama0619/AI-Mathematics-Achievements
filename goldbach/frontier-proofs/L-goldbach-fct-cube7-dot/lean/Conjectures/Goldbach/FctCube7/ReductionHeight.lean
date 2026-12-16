import Conjectures.Goldbach.FctCube7.Transfer
import Conjectures.Goldbach.FctCube7.OcticPolar
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Conjectures.Goldbach.FctCube7.ReductionGeometry
import Conjectures.Goldbach.FctCube7.ReductionField
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Finite.Prod
import Conjectures.Goldbach.FctCube7.OcticTensor
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Rat.Lemmas
import Conjectures.Goldbach.FctCube7.HKFrame
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.Int.ModEq

/-!
An integral change of coordinates for the Halberstadt and Kraus
quartic in Poonen, Schaefer and Stoll, equation 7.4. The numerator
of the Frey discriminant gives a ninth power of content after this
change, without excluding any prime over two, three or seven.
-/

namespace FctCubeSeven.HK
open Matrix

variable {R : Type} [CommRing R]

def form (A B x y z : R) :=
  A*x^4+7*B*x^3*z+3*x^2*y^2-3*A^2*x^2*z^2-6*B*x*y*z^2-5*A*B*x*z^3+
    2*y^3*z+3*A*y^2*z^2+2*A^2*y*z^3-4*B^2*z^4

def red (t c p q u v w : R) :=
  2*u^3*w-6*t*u*v^3+3*c*u^2*v^2+3*c^4*p*u^2*w^2+
  u*v*w^2*(-6*c^3*p*t-6*c^3*q)+u*w^3*(2*c^8*p^2-6*c*p*t^2-6*c*q*t)+
  c^6*p*v^4+v^3*w*(4*c^4*p*t+7*c^4*q)+v^2*w^2*(-3*c^9*p^2+27*c^2*p*t^2+27*c^2*q*t)+
  v*w^3*(-8*c^7*p^2*t-5*c^7*p*q+36*p*t^3+36*q*t^2)+
  w^4*(-c^5*p^2*t^2-5*c^5*p*q*t-4*c^5*q^2)

def delta (t c p q : R) :=
  108*t^4*p+108*t^3*q+c^7*(-36*t^2*p^2+27*q^2)+4*c^14*p^3

def coord (t c : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0,c^2,t; c^3,-t*c^2,t^2; 0,0,1]

theorem coord_det (t c : R) : (coord t c).det = -c^5 := by
  simp [coord,det_fin_three]
  ring

theorem coord_vec (t c : R) (v : Fin 3 → R) :
    coord t c *ᵥ v = ![t*v 2+c^2*v 1,t^2*v 2-t*c^2*v 1+c^3*v 0,v 2] := by
  funext i
  fin_cases i <;> simp [coord,mulVec,dotProduct,Fin.sum_univ_three] <;> ring

set_option maxHeartbeats 1200000 in
theorem form_change (t c p q u v w : R) :
    form (-3*t^2+c^7*p) (2*t^3+c^7*q) (t*w+c^2*v) (t^2*w-t*c^2*v+c^3*u) w =
    c^9 * red t c p q u v w := by
  unfold form red
  ring

theorem disc_change (t c p q : R) :
    4*(-3*t^2+c^7*p)^3+27*(2*t^3+c^7*q)^2 = c^7*delta t c p q := by
  unfold delta
  ring

theorem marked_point (t c p q : R) : red t c p q 1 0 0 = 0 := by simp [red]

theorem strong_parameters {a b c : ℤ} (h : Signed a b c) :
    ∃ t p q : ℤ, 3*b = -3*t^2+c^7*(3*p) ∧ -2*a = 2*t^3+c^7*(2*q) ∧ IsCoprime t c := by
  obtain ⟨_,_,_,_,hac,hbc,he⟩ := h
  have hc : IsCoprime b c := Int.isCoprime_iff_gcd_eq_one.mpr hbc
  have h₇ : IsCoprime b (c^7) := hc.pow_right
  obtain ⟨r,s,hr⟩ := h₇
  let t := a*r
  have ht : a-b*t=c^7*(a*s) := by
    unfold t
    linear_combination -a*hr
  have hd : c^7 ∣ b^2*(b+t^2) := by
    refine ⟨1-a*s*(a+b*t),?_⟩
    linear_combination he-(a+b*t)*ht
  have hcp : IsCoprime (c^7) (b^2) := hc.symm.pow_left.pow_right
  obtain ⟨u,hu⟩ := hcp.dvd_of_dvd_mul_left hd
  refine ⟨t,u,-(t*u+a*s),?_,?_,?_⟩
  · linear_combination 3*hu
  · linear_combination -2*ht-2*t*hu
  · obtain ⟨m,n,hm⟩ := (Int.isCoprime_iff_gcd_eq_one.mpr hac : IsCoprime a c)
    refine ⟨m*b,n+m*c^6*a*s,?_⟩
    linear_combination hm-m*ht

theorem primitive_parameters {a b c : ℤ} (h : Signed a b c) :
    ∃ t p q : ℤ, 3*b = -3*t^2+c^7*p ∧ -2*a = 2*t^3+c^7*q ∧ IsCoprime t c := by
  obtain ⟨t,p,q,hp,hq,ht⟩ := strong_parameters h
  exact ⟨t,3*p,2*q,hp,hq,ht⟩

theorem parameters {a b c : ℤ} (h : Signed a b c) :
    ∃ t p q : ℤ, 3*b = -3*t^2+c^7*p ∧ -2*a = 2*t^3+c^7*q := by
  obtain ⟨t,p,q,hp,hq,_⟩ := primitive_parameters h
  exact ⟨t,p,q,hp,hq⟩

theorem integral_model {a b c : ℤ} (h : Signed a b c) :
    ∃ t p q : ℤ, 3*b = -3*t^2+c^7*p ∧ -2*a = 2*t^3+c^7*q ∧
      delta t c p q = 108 ∧ IsCoprime t c ∧
      ∀ u v w : ℤ, form (3*b) (-2*a) (t*w+c^2*v) (t^2*w-t*c^2*v+c^3*u) w =
        c^9 * red t c p q u v w := by
  obtain ⟨t,p,q,hp,hq,ht⟩ := primitive_parameters h
  have hc : c ≠ 0 := by have := h.2.2.1; omega
  have he := h.2.2.2.2.2.2
  have hd : delta t c p q = 108 := by
    apply mul_left_cancel₀ (pow_ne_zero 7 hc)
    rw [← disc_change,← hp,← hq]
    linear_combination 108*he
  refine ⟨t,p,q,hp,hq,hd,ht,fun u v w => ?_⟩
  rw [hp,hq]
  exact form_change _ _ _ _ _ _ _

end FctCubeSeven.HK

/-!
The invariant of the integral Halberstadt and Kraus family.
We use the same polarized fourth-power contraction as the
Klein tables. The intermediate quartic below is obtained by
contracting just two copies first. Source: Poonen, Schaefer
and Stoll, section 7, including equation 7.4.
-/

namespace FctCubeSeven.HK
open Matrix Octic.Pull

variable {R : Type} [CommRing R]

def powers (A B : R) : Powers R :=
  ⟨![12*A^2-60*A*B+24*A-96*B-12,6*A^2-12*A-12*B-18,
    -12*A^2+15*A*B-12*A-96*B^2+9*B+24,12*B+6,6,0,
    -6*A^2+6*A+6*B+12,-2*A^2+6*A+6*B-4,2*A^2-2,
    -6*A^2-30*A*B-15*B,-6*A^2+10*A*B-B,5*A*B+7*B,-6*B,0,-6*B],
    ![![1,0,0],![0,1,0],![0,0,1],![1,1,0],![1,-1,0],
      ![1,2,0],![0,1,1],![0,1,-1],![0,1,2],![1,0,1],
      ![-1,0,1],![2,0,1],![1,1,1],![1,-1,1],![1,1,-1]]⟩

set_option maxHeartbeats 1800000 in
theorem quart_form (A B : R) (v : V R) :
    quart (powers A B) v = 24*form A B (v 0) (v 1) (v 2) := by
  simp [quart,powers,Fin.sum_univ_succ,dotProduct,form]
  ring

def dual (A B x y z : R) :=
  3*A^4*y^4-6*A^3*x^2*y^2-8*A^3*y^3*z+2*A^2*B*x*y^3-A^2*x^4+6*A^2*y^2*z^2+
  19*A*B^2*y^4+2*A*B*x^3*y-12*A*B*x*y^2*z+6*A*x^2*z^2-8*A*y*z^3-
  36*B^2*x^2*y^2-42*B^2*y^3*z-12*B*x^3*z+18*B*x*y*z^2+3*z^4

set_option maxHeartbeats 4800000 in
theorem pair (A B : R) (v : V R) :
    ∑ i, (powers A B).coeff i * quart (powers A B) (exterior v ((powers A B).row i)) =
    288 * dual A B (v 0) (v 1) (v 2) := by
  simp only [quart_form]
  simp [powers,Fin.sum_univ_succ,exterior,form,dual]
  ring

set_option maxHeartbeats 3600000 in
theorem cube_form (A B : R) :
    cube (powers A B) = 5184*(-4*(4*A^3+27*B^2)) := by
  rw [cube,contraction_eval]
  simp only [mul_assoc,← Finset.mul_sum,pair]
  simp [powers,Fin.sum_univ_succ,dual]
  ring

variable {K : Type} [Field K]

def reducedPowers (t c p q : K) :=
  rescale (coord t c) ((c^9)⁻¹) (powers (-3*t^2+c^7*p) (2*t^3+c^7*q))

theorem quart_red (t c p q : K) (hc : c ≠ 0) (v : V K) :
    quart (reducedPowers t c p q) v = 24 * red t c p q (v 0) (v 1) (v 2) := by
  rw [reducedPowers,quart_rescale,quart_form,coord_vec]
  change (c^9)⁻¹*(24*form _ _ (t*v 2+c^2*v 1) (t^2*v 2-t*c^2*v 1+c^3*v 0) (v 2)) = _
  rw [form_change,mul_left_comm,← mul_assoc ((c^9)⁻¹),inv_mul_cancel₀ (pow_ne_zero _ hc),one_mul]

theorem cube_red (t c p q : K) (hc : c ≠ 0) :
    cube (reducedPowers t c p q) = 5184*(-4*delta t c p q) := by
  rw [reducedPowers,cube_rescale,coord_det,cube_form,disc_change]
  field_simp

theorem certificate {a b c : ℤ} (h : Signed a b c) :
    ∃ t p q : ℤ, 3*b = -3*t^2+c^7*p ∧ -2*a = 2*t^3+c^7*q ∧ IsCoprime t c ∧
      ∃ P : Powers ℚ, (∀ v : V ℚ, quart P v = 24*red (t:ℚ) c p q (v 0) (v 1) (v 2)) ∧
        cube P = 5184*(-432) := by
  obtain ⟨t,p,q,hp,hq,hd,ht,_⟩ := integral_model h
  have hc : (c:ℚ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by have := h.2.2.1; omega)
  have hd' : delta (t:ℚ) c p q = 108 := by
    unfold delta at hd ⊢
    exact_mod_cast hd
  refine ⟨t,p,q,hp,hq,ht,reducedPowers (t:ℚ) c p q,quart_red _ _ _ _ hc,?_⟩
  rw [cube_red _ _ _ _ hc,hd']
  norm_num

end FctCubeSeven.HK

/-!
A rational matrix from the Halberstadt and Kraus quartic to the
universal Jacobian frame. The marked integral point lands on the
third axis. Reference: Poonen, Schaefer and Stoll, equation 7.4.
-/

namespace FctCubeSeven.HK
open Matrix Octic Octic.Pull

variable {R : Type} [CommRing R]

def bridge (A B j : R) : M R :=
  !![0,0,144*j*A^2; -54*j*B,0,12*j*A^2; 9*B,-6*A,-4*A^2]

def weight (A j : R) := -15552*A^5*j^5*(j-1728)^2

theorem bridge_det (A B j : R) : (bridge A B j).det = 46656*j^2*A^3*B := by
  simp [bridge,det_fin_three]
  ring

theorem bridge_vec (A B j : R) (v : V R) :
    bridge A B j *ᵥ v =
      ![144*j*A^2*v 2,j*(-54*B*v 0+12*A^2*v 2),9*B*v 0-6*A*v 1-4*A^2*v 2] := by
  funext i
  fin_cases i <;> simp [bridge,mulVec,dotProduct,Fin.sum_univ_three] <;> ring

set_option maxHeartbeats 2000000 in
theorem universal_form (A B j x y z : R) (h : (4*A^3+27*B^2)*j=6912*A^3) :
    universal j (144*j*A^2*z) (j*(-54*B*x+12*A^2*z)) (9*B*x-6*A*y-4*A^2*z) =
      weight A j * form A B x y z := by
  unfold universal weight form
  linear_combination
    36*j^4*(-64*A^5*j^2*z^4 + 221184*A^5*j*z^4 - 191102976*A^5*z^4 -
      324*A^4*j^2*x^2*z^2 + 559872*A^4*j*x^2*z^2 + 108*A^3*j^2*x^4 -
      186624*A^3*j*x^4 + 756*A^2*B*j^2*x^3*z - 1306368*A^2*B*j*x^3*z +
      324*A^2*j^2*x^2*y^2 - 559872*A^2*j*x^2*y^2 - 729*B^2*j^2*x^4)*h

theorem universal_vec (A B j : R) (h : (4*A^3+27*B^2)*j=6912*A^3) (v : V R) :
    let w := bridge A B j *ᵥ v
    universal j (w 0) (w 1) (w 2) = weight A j * form A B (v 0) (v 1) (v 2) := by
  dsimp only
  rw [bridge_vec]
  exact universal_form A B j _ _ _ h

theorem universal_red (A B j t c p q : R) (h : (4*A^3+27*B^2)*j=6912*A^3)
    (hp : A = -3*t^2+c^7*p) (hq : B = 2*t^3+c^7*q) (v : V R) :
    let w := (bridge A B j * coord t c) *ᵥ v
    universal j (w 0) (w 1) (w 2) = weight A j*c^9*red t c p q (v 0) (v 1) (v 2) := by
  dsimp only
  rw [← mulVec_mulVec]
  have he := universal_vec A B j h (coord t c *ᵥ v)
  dsimp only at he
  rw [he,coord_vec,mul_assoc (weight A j)]
  congr 1
  rw [hp,hq]
  exact form_change t c p q _ _ _

theorem marked (A B j t c : R) :
    (bridge A B j * coord t c) *ᵥ ![1,0,0] = ![0,0,-6*A*c^3] := by
  rw [← mulVec_mulVec,coord_vec,bridge_vec]
  simp

theorem frey_matrix {a b c t p q : ℤ} (hs : Signed a b c)
    (hp : 3*b = -3*t^2+c^7*p) (hq : -2*a = 2*t^3+c^7*q) :
    ∃ N : M ℚ, ∃ s r : ℚ, N.det ≠ 0 ∧ s ≠ 0 ∧ r ≠ 0 ∧
      N *ᵥ ![1,0,0] = ![0,0,r] ∧
      ∀ v : V ℚ, universal (invj b c) ((N *ᵥ v) 0) ((N *ᵥ v) 1) ((N *ᵥ v) 2) =
        s*red (t:ℚ) c p q (v 0) (v 1) (v 2) := by
  obtain ⟨hj,hk,_⟩ := invj_facts hs
  have hj' := sub_ne_zero.mpr hk
  obtain ⟨ha,hb,hc,_,_,_,he⟩ := hs
  have ha0 : (-2*(a:ℚ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (by exact_mod_cast (show a ≠ 0 by omega))
  have hb0 : (3*(b:ℚ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (by exact_mod_cast (show b ≠ 0 by omega))
  have hc0 : (c:ℚ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  have he' : (a:ℚ)^2 + (b:ℚ)^3 = (c:ℚ)^7 := by exact_mod_cast he
  have hg : (4*(3*(b:ℚ))^3+27*(-2*(a:ℚ))^2)*invj b c = 6912*(3*(b:ℚ))^3 := by
    have h₁ : 4*(3*(b:ℚ))^3+27*(-2*(a:ℚ))^2 = 108*(c:ℚ)^7 := by linear_combination 108*he'
    rw [h₁,invj]
    field_simp
    ring
  refine ⟨bridge (3*(b:ℚ)) (-2*(a:ℚ)) (invj b c) * coord (t:ℚ) c,
    weight (3*(b:ℚ)) (invj b c)*(c:ℚ)^9,-6*(3*b:ℚ)*(c:ℚ)^3,?_,?_,?_,marked _ _ _ _ _,?_⟩
  · rw [det_mul,bridge_det,coord_det]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero _ hj)) (pow_ne_zero _ hb0)) ha0) (neg_ne_zero.mpr (pow_ne_zero _ hc0))
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero _ hb0)) (pow_ne_zero _ hj)) (pow_ne_zero _ hj')) (pow_ne_zero _ hc0)
  · exact mul_ne_zero (mul_ne_zero (by norm_num) hb0) (pow_ne_zero _ hc0)
  · intro v
    exact universal_red _ _ _ _ _ _ _ hg (by exact_mod_cast hp) (by exact_mod_cast hq) v

end FctCubeSeven.HK

/-!
Real descent for the integral Halberstadt and Kraus model.
Poonen, Schaefer and Stoll, sections 3 and 7. A real octic root
and the two odd degrees of the Klein chart yield a real frame.
Its scale is fixed by the cubic contraction, not chosen up to
an uncontrolled real factor.
-/
namespace FctCubeSeven.HK
open Matrix Octic Octic.Flex Octic.Pull Polynomial

private theorem real_ratio (t : ℝ) (ht : t ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ r+1 ≠ 0 ∧ t*(r^3-5*r^2-8*r-1) = 49*r*(r+1) := by
  let f : ℝ[X] := X^3 - C (5+49/t)*X^2 - C (8+49/t)*X - 1
  have hd : f.natDegree = 3 := by unfold f; compute_degree!
  obtain ⟨r,hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree
    (f := f) (by rw [hd]; exact ⟨1,rfl⟩)
  simp only [IsRoot,f,eval_sub,eval_pow,eval_mul,eval_X,eval_C,eval_one] at hr
  field_simp at hr
  have he : t*(r^3-5*r^2-8*r-1) = 49*r*(r+1) := by linear_combination hr
  refine ⟨r,?_,?_,he⟩
  · intro h
    rw [h] at he
    exact ht (by linear_combination -he)
  · intro h
    rw [show r = -1 by linear_combination h] at he
    exact ht (by linear_combination he)

private theorem real_chart (j : ℝ) (h₀ : j ≠ 0) (h₁ : j ≠ 1728) :
    ∃ P : V ℝ, Above P j := by
  obtain ⟨t,_,_,hh⟩ := exactly_two_real j h₀ h₁
  have ht := (hh t).mpr (Or.inl rfl)
  have hn : t ≠ 0 := by intro e; unfold IsParam at ht; rw [e] at ht; norm_num at ht
  obtain ⟨r,hr,hr',he⟩ := real_ratio t hn
  let f : ℝ[X] := X^7 + C (r^2*(r+1))
  have hd : f.natDegree = 7 := by unfold f; compute_degree!
  obtain ⟨u,hu⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree
    (f := f) (by rw [hd]; exact ⟨3,rfl⟩)
  simp only [IsRoot,f,eval_add,eval_pow,eval_X,eval_C] at hu
  have hun : u ≠ 0 := by
    rintro rfl
    rw [zero_pow (by decide : (7:ℕ) ≠ 0),zero_add] at hu
    exact (mul_ne_zero (pow_ne_zero 2 hr) hr') hu
  have hf : klein (r*u) r (u^3) = 0 := by
    unfold klein
    linear_combination r*u^3*hu
  have hD : t*phi6 (r*u) r (u^3) = 49*((r*u)*r*u^3)^2 := by
    unfold phi6
    linear_combination (t*(r*u^8+r^5*u-6*r^4*u-r^3*u)-49*r^4*u)*hu-r^5*u*he
  have hb : ((r*u)*r*u^3)^2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (mul_ne_zero (mul_ne_zero hr hun) hr) (pow_ne_zero _ hun))
  have hs : phi6 (r*u) r (u^3) ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hD
    exact mul_ne_zero (by norm_num) hb hD.symm
  have hj := recover_j _ _ _ _ _ hb ht hD
    (covariant_identity _ _ _ hf (no_zero _ _ _ hf hs))
  exact ⟨![r*u,r,u^3],hf,hs,hj,h₀,h₁⟩

private theorem real_iso {a b c t p q : ℤ} (hs : Signed a b c)
    (hp : 3*b = -3*t^2+c^7*p) (hq : -2*a = 2*t^3+c^7*q) :
    ∃ M : M ℝ, ∃ d : ℝ, ∀ v : V ℝ, red (t:ℝ) c p q (v 0) (v 1) (v 2) =
        d * F (M *ᵥ v) := by
  let A := 3*(b:ℝ)
  let B := -2*(a:ℝ)
  let j : ℝ := invj b c
  have hc : (c:ℝ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by have := hs.2.2.1; omega)
  have ha : A ≠ 0 := mul_ne_zero (by norm_num) (by
    exact_mod_cast (show b ≠ 0 by have := hs.2.1; omega))
  obtain ⟨hj,hk,_⟩ := invj_facts hs
  have hj0 : j ≠ 0 := Rat.cast_ne_zero.mpr hj
  have hj1 : j ≠ 1728 := by unfold j; exact_mod_cast hk
  obtain ⟨P,hP⟩ := real_chart j hj0 hj1
  obtain ⟨e,_,hE⟩ := universal_eval _ P hP
  let L := bridge A B j * coord (t:ℝ) c
  have hw : weight A j * (c:ℝ)^9 ≠ 0 := by
    unfold weight
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero _ ha)) (pow_ne_zero _ hj0)) (pow_ne_zero _ (sub_ne_zero.mpr hj1)))
      (pow_ne_zero _ hc)
  have hdisc : 4*A^3 + 27*B^2 = 108*(c:ℝ)^7 := by
    have hh : (a:ℝ)^2 + (b:ℝ)^3 = (c:ℝ)^7 := by exact_mod_cast hs.2.2.2.2.2.2
    unfold A B
    linear_combination 108*hh
  have hg : (4*A^3+27*B^2)*j = 6912*A^3 := by
    rw [hdisc]
    unfold j invj A
    push_cast
    field_simp
    ring
  refine ⟨(frame P)⁻¹ * (orient j * L), e/(weight A j * (c:ℝ)^9),?_⟩
  intro v
  have hr := universal_red A B j (t:ℝ) c p q hg (by unfold A; exact_mod_cast hp)
    (by unfold B; exact_mod_cast hq) v
  let w := L *ᵥ v
  change universal j (w 0) (w 1) (w 2) =
    weight A j * (c:ℝ)^9 * red (t:ℝ) c p q (v 0) (v 1) (v 2) at hr
  have ho : orient j *ᵥ w = ![w 0,w 1+6*j*w 2,14*w 2] := by
    ext i
    fin_cases i <;> simp [orient,mulVec] <;> rfl
  rw [←mulVec_mulVec,←mulVec_mulVec,ho,div_mul_eq_mul_div,eq_div_iff hw,mul_comm]
  rw [hE] at hr
  exact hr.symm

private theorem scale_det {M : M ℝ} {d t c p q : ℝ} (hc : c ≠ 0)
    (hd : delta t c p q = 108)
    (he : ∀ v : V ℝ, red t c p q (v 0) (v 1) (v 2) = d * F (M *ᵥ v)) :
    d^3*M.det^4 = -432 := by
  have h (v : V ℝ) : quart (reducedPowers t c p q) v =
      quart (rescale M d (embed (table 10))) v := by
    rw [quart_red _ _ _ _ hc,quart_rescale,quart_table,he,mul_left_comm]
    rfl
  have H := cube_ext h
  rw [cube_red _ _ _ _ hc,hd,cube_rescale,certified_cube,
    show cv 10 = 1 from rfl,Int.cast_one] at H
  linarith

private theorem absorb (N : M ℝ) (d : ℝ) (hd : d^3*N.det^4 = -432) :
    ∃ M : M ℝ, M.det^4 = 432 ∧ ∀ v : V ℝ, d * F (N *ᵥ v) = -F (M *ᵥ v) := by
  have hs : d < 0 := by
    by_contra! h
    have ht : 0 ≤ d^3*N.det^4 := by positivity
    rw [hd] at ht
    norm_num at ht
  let y := Real.sqrt (Real.sqrt (-d))
  have hy : y^4 = -d := by
    rw [show y^4 = (y^2)^2 by ring]
    exact (congrArg (fun x : ℝ => x^2) (Real.sq_sqrt (Real.sqrt_nonneg (-d)))).trans
      (Real.sq_sqrt (by linarith))
  refine ⟨y • N,?_,?_⟩
  · rw [det_smul,Fintype.card_fin,mul_pow,show (y^3)^4 = (y^4)^3 by ring,hy]
    linear_combination -hd
  intro v
  rw [smul_mulVec]
  have hF : F (y • (N *ᵥ v)) = y^4 * F (N *ᵥ v) :=
    scale4 y ((N *ᵥ v) 0) ((N *ᵥ v) 1) ((N *ᵥ v) 2)
  rw [hF,hy,neg_mul,neg_neg]

theorem real_model {a b c : ℤ} (h : Signed a b c) :
    ∃ t p q : ℤ, 3*b = -3*t^2+c^7*(3*p) ∧ -2*a = 2*t^3+c^7*(2*q) ∧
      delta t c (3*p) (2*q) = 108 ∧ IsCoprime t c ∧
      ∃ N : M ℝ, N.det^4 = 432 ∧ ∀ v : V ℝ,
        red (t:ℝ) c (3*p) (2*q) (v 0) (v 1) (v 2) = -F (N *ᵥ v) := by
  obtain ⟨t,p,q,hp,hq,ht⟩ := strong_parameters h
  have hc : c ≠ 0 := by have := h.2.2.1; omega
  have hd : delta t c (3*p) (2*q) = 108 := by
    apply mul_left_cancel₀ (pow_ne_zero 7 hc)
    rw [←disc_change,←hp,←hq]
    linear_combination 108*h.2.2.2.2.2.2
  obtain ⟨N,d,he⟩ := real_iso h hp hq
  have hd' : delta (t:ℝ) c (↑(3*p:ℤ)) (↑(2*q:ℤ)) = 108 := by
    unfold delta at hd ⊢
    exact_mod_cast hd
  obtain ⟨M,hM,hF⟩ := absorb N d (scale_det (by exact_mod_cast hc) hd' he)
  refine ⟨t,p,q,hp,hq,hd,ht,M,hM,fun v => ?_⟩
  rw [←hF,←he]
  push_cast
  rfl

end FctCubeSeven.HK

/-!
The sharp three-dimensional Gram inequality for an integral
basis minimizing total squared length. The positive and negative
triple-product cases use only explicit products of nonnegative
quantities. This is the Hermite bound in dimension three, for
the fixed determinant of the Halberstadt and Kraus models.
-/

namespace FctCubeSeven.HK

private theorem gram_plus (A B x y z : ℝ) (ha : 0 ≤ A) (hb : A ≤ B)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ex : x ≤ A) (ey : y ≤ A) (ez : z ≤ B) :
    0 ≤ 2*A*B^2-B*x^2-B*y^2-A*z^2+x*y*z := by
  have b := ha.trans hb
  have p := sub_nonneg.mpr ex
  have q := sub_nonneg.mpr ey
  have r := sub_nonneg.mpr ez
  have u := sub_nonneg.mpr hb
  have v := sub_nonneg.mpr (mul_le_mul ex (ey.trans hb) hy ha)
  rw [show 2*A*B^2-B*x^2-B*y^2-A*z^2+x*y*z =
    B*x*(A-x)+B*y*(A-y)+A*z*(B-z)+(B-z)*(A*B-x*y)+B*(A-x)*(A-y)+A*B*(B-A) by ring]
  positivity

private theorem gram_minus (A B x y z : ℝ) (ha : 0 ≤ A) (hb : A ≤ B)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ex : x ≤ A) (ey : y ≤ A) (ez : z ≤ B) (h : x+y+z ≤ A+B) :
    0 ≤ 2*A*B^2-B*x^2-B*y^2-A*z^2-x*y*z := by
  have b := ha.trans hb
  have p := sub_nonneg.mpr ex
  have q := sub_nonneg.mpr ey
  have r := sub_nonneg.mpr ez
  have u := sub_nonneg.mpr hb
  have v : 0 ≤ 2*B-z := by linarith
  rcases le_total (x+y) A with hs | hs
  · have m := sub_nonneg.mpr hs
    rw [show 2*A*B^2-B*x^2-B*y^2-A*z^2-x*y*z =
      B*(A-(x+y))*(A+(x+y))+(2*B-z)*x*y+A*(B-z)*(B+z)+A*B*(B-A) by ring]
    positivity
  · let t := x+y-A
    have ht : 0 ≤ t := sub_nonneg.mpr hs
    have m : 0 ≤ A-t := by unfold t; linarith
    have n : 0 ≤ B-t-z := by unfold t; linarith
    rw [show 2*A*B^2-B*x^2-B*y^2-A*z^2-x*y*z =
      (A-x)*(A-y)*(2*B-z)+B*t*(A-t)+A*(B-t-z)*(B+z)+A*B*(B-A) by unfold t; ring]
    positivity

private theorem two_positive (A B x y z : ℝ) (ha : 0 ≤ A) (hb : A ≤ B)
    (hx : -A ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ex : x ≤ A) (ey : y ≤ A) (ez : z ≤ B) (h : 0 ≤ A+B+x-y-z) :
    0 ≤ 2*A*B^2-B*x^2-B*y^2-A*z^2+x*y*z := by
  rcases le_total 0 x with hx'|hx'
  · exact gram_plus A B x y z ha hb hx' hy hz ex ey ez
  · have e := gram_minus A B (-x) y z ha hb (by linarith) hy hz (by linarith) ey ez
      (by linarith)
    linarith only [e]

theorem gram (A B C x y z : ℝ) (ha : 0 ≤ A) (h₁ : A ≤ B) (h₂ : B ≤ C)
    (hx : -A ≤ x ∧ x ≤ A) (hy : -A ≤ y ∧ y ≤ A) (hz : -B ≤ z ∧ z ≤ B)
    (e₁ : 0 ≤ A+B+x+y+z) (e₂ : 0 ≤ A+B+x-y-z)
    (e₃ : 0 ≤ A+B-x+y-z) (e₄ : 0 ≤ A+B-x-y+z) :
    0 ≤ 2*A*B*C-C*x^2-B*y^2-A*z^2+x*y*z := by
  have b : 0 ≤ 2*A*B-x^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1),
      mul_nonneg ha (sub_nonneg.mpr h₁),sq_nonneg A]
  have h : 0 ≤ 2*A*B^2-B*x^2-B*y^2-A*z^2+x*y*z := by
    rcases le_total 0 y with ey|ey <;> rcases le_total 0 z with ez|ez
    · exact two_positive A B x y z ha h₁ hx.1 ey ez hx.2 hy.2 hz.2 e₂
    · have h := two_positive A B (-x) y (-z) ha h₁ (by linarith [hx.2]) ey
        (by linarith) (by linarith [hx.1]) hy.2 (by linarith [hz.1]) (by linarith only [e₄])
      linarith only [h]
    · have h := two_positive A B (-x) (-y) z ha h₁ (by linarith [hx.2])
        (by linarith) ez (by linarith [hx.1]) (by linarith [hy.1]) hz.2 (by linarith only [e₃])
      linarith only [h]
    · have h := two_positive A B x (-y) (-z) ha h₁ hx.1 (by linarith)
        (by linarith) hx.2 (by linarith [hy.1]) (by linarith [hz.1]) (by linarith only [e₁])
      linarith only [h]
  linarith only [h,mul_nonneg (sub_nonneg.mpr h₂) b]

theorem gram_short (A B C p q r D : ℝ) (ha : 0 ≤ A) (h₁ : A ≤ B) (h₂ : B ≤ C)
    (hx : -A ≤ 2*p ∧ 2*p ≤ A) (hy : -A ≤ 2*q ∧ 2*q ≤ A) (hz : -B ≤ 2*r ∧ 2*r ≤ B)
    (e₁ : 0 ≤ A+B+2*p+2*q+2*r) (e₂ : 0 ≤ A+B+2*p-2*q-2*r)
    (e₃ : 0 ≤ A+B-2*p+2*q-2*r) (e₄ : 0 ≤ A+B-2*p-2*q+2*r)
    (hg : A*B*C+2*p*q*r-A*r^2-B*q^2-C*p^2=D^2) (hd : D^4=432) :
    A^2 ≤ 12 := by
  have h := gram A B C _ _ _ ha h₁ h₂ hx hy hz e₁ e₂ e₃ e₄
  have hab : A^3 ≤ A*B*C := by
    rw [show A^3=A*A*A by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ ha) (h₁.trans h₂) ha
      (mul_nonneg ha (ha.trans h₁))
  have he : A^3 ≤ 2*D^2 := by linarith only [h,hg,hab]
  have hp := pow_le_pow_left₀ (pow_nonneg ha 3) he 2
  have hs : (A^2)^3 ≤ (12:ℝ)^3 := by linarith only [hp,hd]
  exact le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by norm_num) hs

end FctCubeSeven.HK

/-!
A minimum sum basis for a three-dimensional lattice.
Bounding each coefficient with the corresponding row of the
inverse gives a finite search region without a compactness claim.
-/
namespace FctCubeSeven.HK.Lattice
open Matrix Octic.Pull

noncomputable section

def iv (x : V ℤ) : V ℝ := fun i => x i
def vec (N : M ℝ) (x : V ℤ) : V ℝ := N *ᵥ iv x
def pairing (N : M ℝ) (x y : V ℤ) : ℝ := vec N x ⬝ᵥ vec N y
def len (N : M ℝ) (x : V ℤ) := pairing N x x
def cost (N : M ℝ) (x y z : V ℤ) := len N x + len N y + len N z
def Basis3 (x y z : V ℤ) := volume x y z ^ 2 = 1
def Min3 (N : M ℝ) (x y z : V ℤ) : Prop :=
  Basis3 x y z ∧ ∀ a b c, Basis3 a b c → cost N x y z ≤ cost N a b c

theorem length_eq (N : M ℝ) (x : V ℤ) :
    len N x = (vec N x 0)^2 + (vec N x 1)^2 + (vec N x 2)^2 := by
  simp [len, pairing, dotProduct, Fin.sum_univ_three, sq]

theorem len_nonneg (N : M ℝ) (x : V ℤ) : 0 ≤ len N x := by
  rw [length_eq]
  positivity

private theorem coord_bound (a b c T : ℝ) (h : a^2+b^2+c^2 ≤ T) : |a| ≤ T+1 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg b, sq_nonneg c]

private theorem finite_sublevel (N : M ℝ) (hn : N.det ≠ 0) (T : ℝ) :
    {x : V ℤ | len N x ≤ T}.Finite := by
  let B (i : Fin 3) := |N⁻¹ i 0| * (T+1) + |N⁻¹ i 1| * (T+1) + |N⁻¹ i 2| * (T+1)
  let box (i : Fin 3) := Set.Icc (-⌈B i⌉) ⌈B i⌉
  have fin : {x : V ℤ | ∀ i, x i ∈ box i}.Finite :=
    Set.Finite.pi' (t := box) (fun _ => Set.finite_Icc _ _)
  refine fin.subset ?_
  intro x hx i
  change len N x ≤ T at hx
  rw [length_eq] at hx
  have hw (j : Fin 3) : |vec N x j| ≤ T+1 := by
    fin_cases j
    · exact coord_bound _ _ _ _ hx
    · exact coord_bound (vec N x 1) (vec N x 0) (vec N x 2) T (by linarith only [hx])
    · exact coord_bound (vec N x 2) (vec N x 0) (vec N x 1) T (by linarith only [hx])
  have hrow (j : Fin 3) : |N⁻¹ i j * vec N x j| ≤ |N⁻¹ i j| * (T+1) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hw j) (abs_nonneg _)
  have eq : N⁻¹ *ᵥ vec N x = iv x := by
    rw [vec, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn), one_mulVec]
  have hbox : |(x i : ℝ)| ≤ B i := by
    change |iv x i| ≤ _
    rw [← eq]
    change |N⁻¹ i ⬝ᵥ vec N x| ≤ _
    rw [dotProduct, Fin.sum_univ_three]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (hrow 0) (hrow 1))) (hrow 2))
  have h : |x i| ≤ ⌈B i⌉ := by
    exact_mod_cast hbox.trans (Int.le_ceil (B i))
  exact abs_le.mp h

private theorem exists_min (N : M ℝ) (hn : N.det ≠ 0) :
    ∃ x y z : V ℤ, Min3 N x y z := by
  let e : V ℤ := ![1,0,0]
  let f : V ℤ := ![0,1,0]
  let g : V ℤ := ![0,0,1]
  have he : Basis3 e f g := by simp [Basis3,volume,det_fin_three,e,f,g]
  let T := cost N e f g
  let R := {p : V ℤ × V ℤ × V ℤ |
    Basis3 p.1 p.2.1 p.2.2 ∧ cost N p.1 p.2.1 p.2.2 ≤ T}
  have hf := finite_sublevel N hn T
  have fR : R.Finite := by
    refine (hf.prod (hf.prod hf)).subset ?_
    rintro ⟨a,b,c⟩ ⟨_,hp⟩
    change len N a + len N b + len N c ≤ T at hp
    have ha := len_nonneg N a
    have hb := len_nonneg N b
    have hc := len_nonneg N c
    exact ⟨show len N a ≤ T by linarith, show len N b ≤ T by linarith,
      show len N c ≤ T by linarith⟩
  obtain ⟨⟨x,y,z⟩,⟨hb,ht⟩,hbest⟩ := Set.exists_min_image R
    (fun p => cost N p.1 p.2.1 p.2.2) fR ⟨⟨e,f,g⟩, he, le_rfl⟩
  refine ⟨x,y,z,hb,?_⟩
  intro a b c h
  rcases le_total (cost N a b c) T with hp|hp
  · exact hbest (a,b,c) ⟨h,hp⟩
  · exact le_trans ht hp

variable {N : M ℝ} {x y z : V ℤ}

theorem Min3.cycle (h : Min3 N x y z) : Min3 N y z x := by
  have hc : cost N y z x = cost N x y z := by unfold cost; ring
  exact ⟨by unfold Basis3; rw [← rotate]; exact h.1, fun a b c hb => hc.le.trans (h.2 a b c hb)⟩

theorem Min3.swap (h : Min3 N x y z) : Min3 N y x z := by
  have hc : cost N y x z = cost N x y z := by unfold cost; ring
  have hv : volume y x z = -volume x y z := by simp [volume,det_fin_three]; ring
  exact ⟨by unfold Basis3; rw [hv,neg_sq]; exact h.1, fun a b c hb => hc.le.trans (h.2 a b c hb)⟩

theorem sorted_min (N : M ℝ) (hn : N.det ≠ 0) :
    ∃ x y z : V ℤ, Min3 N x y z ∧ len N x ≤ len N y ∧ len N y ≤ len N z := by
  obtain ⟨x,y,z,h⟩ := exists_min N hn
  rcases le_total (len N x) (len N y) with hxy|hyx
  · rcases le_total (len N y) (len N z) with hyz|hzy
    · exact ⟨x,y,z,h,hxy,hyz⟩
    rcases le_total (len N x) (len N z) with hxz|hzx
    · exact ⟨x,z,y,h.swap.cycle,hxz,hzy⟩
    · exact ⟨z,x,y,h.cycle.cycle,hzx,hxy⟩
  rcases le_total (len N x) (len N z) with hxz|hzx
  · exact ⟨y,x,z,h.swap,hyx,hxz⟩
  rcases le_total (len N y) (len N z) with hyz|hzy
  · exact ⟨y,z,x,h.cycle,hyz,hzx⟩
  · exact ⟨z,y,x,h.cycle.swap,hzy,hyx⟩

end
end FctCubeSeven.HK.Lattice

/-!
Shearing one column of a minimum sum integral basis supplies all
six edge and four signed inequalities of ternary reduction.
Apply the sharp Gram inequality at fourth power determinant 432.
-/

namespace FctCubeSeven.HK
open Matrix Octic.Pull

namespace Lattice

variable (N : M ℝ) (x y z : V ℤ)

theorem pairing_comm : pairing N y x = pairing N x y := dotProduct_comm _ _

theorem vec_add : vec N (x+y) = vec N x + vec N y := by
  have he : iv (x+y) = iv x + iv y := by ext i; simp [iv]
  simp only [vec,he,mulVec_add]

theorem vec_sub : vec N (x-y) = vec N x - vec N y := by
  have he : iv (x-y) = iv x - iv y := by ext i; simp [iv]
  simp only [vec,he,mulVec_sub]

theorem pairing_add : pairing N (x+y) z = pairing N x z + pairing N y z := by
  simp only [pairing,vec_add,add_dotProduct]

theorem pairing_sub : pairing N (x-y) z = pairing N x z - pairing N y z := by
  simp only [pairing,vec_sub,sub_dotProduct]

theorem len_add : len N (x+y) = len N x + len N y + 2*pairing N x y := by
  simp only [len,pairing,vec_add,add_dotProduct,dotProduct_add,
    dotProduct_comm (vec N y) (vec N x)]
  ring

theorem len_sub : len N (x-y) = len N x + len N y - 2*pairing N x y := by
  simp only [len,pairing,vec_sub,sub_dotProduct,dotProduct_sub,
    dotProduct_comm (vec N y) (vec N x)]
  ring

variable {N x y z}

theorem Min3.shear (h : Min3 N x y z) (a b : ℤ) :
    len N z ≤ len N (z+a • x+b • y) := by
  have hv : volume x y (z+a • x+b • y) = volume x y z := by
    simp [volume,det_fin_three]
    ring
  have hb : Basis3 x y (z+a • x+b • y) := by unfold Basis3; rw [hv]; exact h.1
  exact le_of_add_le_add_left (h.2 x y _ hb)

theorem Min3.edge (h : Min3 N x y z) :
    -len N x ≤ 2*pairing N x z ∧ 2*pairing N x z ≤ len N x := by
  have hp : len N z ≤ len N (z+x) := by simpa using h.shear 1 0
  have hm : len N z ≤ len N (z-x) := by simpa [sub_eq_add_neg] using h.shear (-1) 0
  rw [len_add,pairing_comm N x z] at hp
  rw [len_sub,pairing_comm N x z] at hm
  constructor <;> linarith only [hp,hm]

theorem Min3.faces (h : Min3 N x y z) :
    0 ≤ len N x+len N y+2*pairing N x y+2*pairing N x z+2*pairing N y z ∧
    0 ≤ len N x+len N y+2*pairing N x y-2*pairing N x z-2*pairing N y z ∧
    0 ≤ len N x+len N y-2*pairing N x y+2*pairing N x z-2*pairing N y z ∧
    0 ≤ len N x+len N y-2*pairing N x y-2*pairing N x z+2*pairing N y z := by
  have h₁ : len N z ≤ len N (z+x+y) := by simpa using h.shear 1 1
  have h₂ : len N z ≤ len N (z-x-y) := by simpa [sub_eq_add_neg] using h.shear (-1) (-1)
  have h₃ : len N z ≤ len N (z+x-y) := by simpa [sub_eq_add_neg] using h.shear 1 (-1)
  have h₄ : len N z ≤ len N (z-x+y) := by simpa [sub_eq_add_neg] using h.shear (-1) 1
  simp only [len_add,len_sub,pairing_add,pairing_sub,pairing_comm N x z,
    pairing_comm N y z] at h₁ h₂ h₃ h₄
  exact ⟨by linarith only [h₁], by linarith only [h₂],
    by linarith only [h₃], by linarith only [h₄]⟩

theorem Basis3.gram_eq (h : Basis3 x y z) (N : M ℝ) :
    len N x*len N y*len N z+2*pairing N x y*pairing N x z*pairing N y z-
      len N x*(pairing N y z)^2-len N y*(pairing N x z)^2-len N z*(pairing N x y)^2 =
      N.det^2 := by
  let T : M ℝ := Matrix.of ![vec N x,vec N y,vec N z]
  have hv : volume (iv x) (iv y) (iv z) = (volume x y z : ℤ) := by
    simp [volume,det_fin_three,iv]
  have hd : T.det^2 = N.det^2 := by
    have he := det_volume Nᵀ (iv x) (iv y) (iv z)
    rw [transpose_transpose,det_transpose,hv] at he
    change (volume (N *ᵥ iv x) (N *ᵥ iv y) (N *ᵥ iv z))^2 = _
    rw [he,mul_pow,← Int.cast_pow,show volume x y z ^ 2 = 1 from h,Int.cast_one,one_mul]
  have hm : T*Tᵀ =
      !![len N x, pairing N x y, pairing N x z;
         pairing N x y, len N y, pairing N y z;
         pairing N x z, pairing N y z, len N z] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T,Matrix.mul_apply,len,pairing,dotProduct,Fin.sum_univ_three] <;> ring
  have hg : (T*Tᵀ).det = N.det^2 := by rw [det_mul,det_transpose,← sq,hd]
  rw [hm,det_fin_three] at hg
  simp at hg
  linarith only [hg]

theorem Min3.short (h : Min3 N x y z) (h₁ : len N x ≤ len N y)
    (h₂ : len N y ≤ len N z) (hd : N.det^4 = 432) :
    len N x ^ 2 ≤ 12 := by
  obtain ⟨e₁,e₂,e₃,e₄⟩ := h.faces
  exact gram_short _ _ _ _ _ _ _ (len_nonneg N x) h₁ h₂
    h.swap.cycle.edge h.edge h.swap.edge e₁ e₂ e₃ e₄ (h.1.gram_eq N) hd

end Lattice

open FctCubeSeven.HK.Lattice

theorem short (N : M ℝ) (hd : N.det^4 = 432) :
    ∃ v : V ℤ, v ≠ 0 ∧
      let w := N *ᵥ (fun i => (v i : ℝ))
      (w 0^2+w 1^2+w 2^2)^2 ≤ 12 := by
  have hn : N.det ≠ 0 := by intro hh; rw [hh] at hd; norm_num at hd
  obtain ⟨x,y,z,h,h₁,h₂⟩ := sorted_min N hn
  have hne : x ≠ 0 := by
    intro hx
    have hv := h.1
    simp [Basis3,volume,det_fin_three,hx] at hv
  have hs := h.short h₁ h₂ hd
  rw [length_eq] at hs
  exact ⟨x,hne,hs⟩

end FctCubeSeven.HK

/-!
Klein covariant bounds for the integral Halberstadt and Kraus
family of Poonen, Schaefer and Stoll. The inequalities below
are exact polynomial sums of squares, including the quartic
constant one third and the sextic constant one third.
-/
namespace FctCubeSeven.HK
open Matrix Octic Octic.Pull

private theorem upper_F (x y z : ℝ) :
    3*klein x y z ≤ (x^2+y^2+z^2)^2 := by
  let U (p q r : ℝ) := p^2+q*r-p*q
  have he : 2*((x^2+y^2+z^2)^2-3*klein x y z) =
      (U x y z-U y z x)^2+(U y z x-U z x y)^2+(U z x y-U x y z)^2 := by
    unfold U klein
    ring
  linarith only [he,sq_nonneg (U x y z-U y z x),sq_nonneg (U y z x-U z x y),
    sq_nonneg (U z x y-U x y z)]

theorem bound_F (x y z : ℝ) :
    3*|klein x y z| ≤ (x^2+y^2+z^2)^2 := by
  have hn := upper_F |x| |y| |z|
  rw [sq_abs,sq_abs,sq_abs] at hn
  apply le_trans _ hn
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold klein
  calc
    _ ≤ |x^3*y+y^3*z| + |z^3*x| := abs_add_le _ _
    _ ≤ (|x^3*y|+|y^3*z|)+|z^3*x| := add_le_add_left (abs_add_le _ _) _
    _ = _ := by simp only [abs_mul,abs_pow]

private def s6 (x y z t : ℝ) :=
  (2*x^3+t*3*x^2*z)^2+3*x^2*(2*z^2-y^2)^2

private theorem s6_nn (x y z t : ℝ) : 0 ≤ s6 x y z t := by unfold s6; positivity

theorem bound_H (x y z : ℝ) : 3*|phi6 x y z| ≤ (x^2+y^2+z^2)^3 := by
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 3),← abs_mul,abs_le]
  constructor
  · have he : 4*(x^2+y^2+z^2)^3+12*phi6 x y z =
        s6 x y z 1+s6 y z x 1+s6 z x y 1 := by
      unfold s6 phi6
      ring
    linarith only [he,s6_nn x y z 1,s6_nn y z x 1,s6_nn z x y 1]
  · have he : 4*(x^2+y^2+z^2)^3-12*phi6 x y z =
        s6 x y z (-1)+s6 y z x (-1)+s6 z x y (-1)+120*x^2*y^2*z^2 := by
      unfold s6 phi6
      ring
    linarith only [he,s6_nn x y z (-1),s6_nn y z x (-1),s6_nn z x y (-1),
      show 0 ≤ x^2*y^2*z^2 by positivity]

private def s14 (x y z t : ℝ) :=
  2*(z^7-t*z^7)^2 + 34*(y^6*z+t*2*x*y^5*z)^2 +
  41*(y*z^6+t*4*x*y^3*z^3)^2 + 110*(y^2*z^5+t*2*x*y^2*z^4)^2 +
  116*(y^3*z^4+t*x*y*z^5)^2 + 188*(y^4*z^3-t*x^2*y^4*z)^2 +
  126*(y^5*z^2-t*2*x^2*y^3*z^2)^2 + 310*(x*y^4*z^2-t*x*y^4*z^2)^2 +
  18*(2*y^3*z^4-t*y^4*z^3)^2 + 126*(x*y^3*z^3+t*2*x^2*y^2*z^3)^2 +
  252*(x^2*y^2*z^3)^2 + 10*(x*y^4*z^2)^2 + 58*(x*y^3*z^3)^2 +
  2*(x*y^2*z^4)^2 + 8*(y^6*z)^2 + 4*(y^4*z^3)^2 + 22*(y^3*z^4)^2 +
  16*(y^2*z^5)^2 + (y*z^6)^2 + 2*(z^7)^2

private theorem s14_nn (x y z t : ℝ) :
    0 ≤ s14 x y z t := by unfold s14; positivity

set_option maxHeartbeats 1800000 in
theorem bound_J (x y z : ℝ) : 2*|phi14 x y z| ≤ 3*(x^2+y^2+z^2)^7 := by
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 2),← abs_mul,abs_le]
  constructor
  · have he : 6*(x^2+y^2+z^2)^7+4*phi14 x y z =
        s14 x y z (-1)+s14 y z x (-1)+s14 z x y (-1) := by
      unfold s14 phi14
      ring
    linarith only [he,s14_nn x y z (-1),s14_nn y z x (-1),s14_nn z x y (-1)]
  · have he : 6*(x^2+y^2+z^2)^7-4*phi14 x y z =
        s14 x y z 1+s14 y z x 1+s14 z x y 1 := by
      unfold s14 phi14
      ring
    linarith only [he,s14_nn x y z 1,s14_nn y z x 1,s14_nn z x y 1]

theorem bounded_real (d x y z : ℝ) (hd : d^4 = 432) (hs : (x^2+y^2+z^2)^2 ≤ 12) :
    |klein x y z| ≤ 4 ∧ |-d^2*phi6 x y z| ≤ 288 ∧ |d^6*phi14 x y z| ≤ 80621568 := by
  refine ⟨by linarith only [bound_F x y z,hs],?_,?_⟩
  · have h : (3*|-d^2*phi6 x y z|)^2 ≤ 864^2 := by
      rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg d),mul_left_comm (3:ℝ)]
      calc
        _ ≤ (d^2*(x^2+y^2+z^2)^3)^2 :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left (bound_H x y z) (sq_nonneg d)) _
        _ = d^4*((x^2+y^2+z^2)^2)^3 := by ring
        _ ≤ 432*(12:ℝ)^3 := by
          rw [hd]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs _) (by norm_num)
        _ = _ := by norm_num
    nlinarith only [h]
  · have h : (2*|d^6*phi14 x y z|)^2 ≤ 161243136^2 := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ d^6),mul_left_comm (2:ℝ)]
      calc
        _ ≤ (d^6*(3*(x^2+y^2+z^2)^7))^2 :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left (bound_J x y z) (by positivity)) _
        _ = (d^4)^3*(9*((x^2+y^2+z^2)^2)^7) := by ring
        _ ≤ (432:ℝ)^3*(9*12^7) := by
          rw [hd]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hs _) (by norm_num)) (by norm_num)
        _ = _ := by norm_num
    nlinarith only [h]

/- Divide the HK Hessian by six. In its symmetric matrix the
second diagonal, third diagonal and last off-diagonal depend
modulo three only on the first row. Consequently the derivative
of its determinant is a multiple of six. -/
def liftV (v : V ℤ) : V ℝ := fun i => (v i:ℝ)

structure Six (R : Type) where
  a : R
  d : R
  e : R
  l : R
  m : R
  n : R

def seed (c q : ℤ) (v : Six ℤ) : M ℝ :=
  sym v.a (↑(c*v.e+3*v.l : ℤ)) (↑(c^2*q*v.d+3*v.m : ℤ)) v.d v.e
    (↑(c^3*q*v.a+3*v.n : ℤ))

def raw6 {R : Type} [CommRing R] (t c p q A B C D E G : R) : Six R :=
  ⟨3*c^4*p*C+c*B+E,
   c*D-3*t*B+C*(-3*c^3*p*t-2*c^3*q),
   3*c^4*p*E+A+G*(-3*c^3*p*t-2*c^3*q)+C*(9*c^8*p^2-9*c*p*t^2-6*c*q*t),
   2*c^6*p*B-c^5*p*E-t*D+G*(3*c^4*p*t+3*c^4*q)+
     C*(-6*c^9*p^2+12*c^2*p*t^2+8*c^2*q*t),
   c^4*p*A+D*(-c^3*p*t-c^3*q)+E*(3*c^8*p^2-3*c*p*t^2-2*c*q*t)+
     B*(-3*c^9*p^2+9*c^2*p*t^2+7*c^2*q*t)+
     G*(-12*c^7*p^2*t-5*c^7*p*q+18*p*t^3+12*q*t^2)+
     C*(-6*c^5*p^2*t^2-19*c^5*p*q*t-10*c^5*q^2),
   E*(-c^3*p*t-c^3*q)+B*(2*c^4*p*t+2*c^4*q)+
     G*(-3*c^9*p^2+9*c^2*p*t^2+6*c^2*q*t)+
     C*(-12*c^7*p^2*t-6*c^7*p*q+18*p*t^3+12*q*t^2)⟩

def rawv (t c p q : ℤ) (v : V ℤ) : Six ℤ :=
  raw6 t c p q (v 0^2) (v 1^2) (v 2^2) (2*v 0*v 1) (2*v 0*v 2) (2*v 1*v 2)

def raww (t c p q : ℤ) (v w : V ℤ) : Six ℤ :=
  raw6 t c p q (v 0*w 0) (v 1*w 1) (v 2*w 2)
    (v 0*w 1+v 1*w 0) (v 0*w 2+v 2*w 0) (v 1*w 2+v 2*w 1)

def scaled (t c p q : ℤ) (v : V ℤ) := (6:ℝ) • seed c q (rawv t c p q v)

set_option maxHeartbeats 2500000 in
theorem change_scaled (t c p q : ℤ) (v w : V ℤ) :
    scaled t c p q (v+w)-scaled t c p q v-scaled t c p q w =
      (12:ℝ) • seed c q (raww t c p q v w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scaled,seed,sym,rawv,raww,raw6] <;> ring

private def R4 (t c p q : ℤ) (v : V ℝ) :=
  red (t:ℝ) c (3*p) (2*q) (v 0) (v 1) (v 2)

set_option maxHeartbeats 2500000 in
private theorem scaled_form (t c p q : ℤ) (v : V ℤ) (w : V ℝ) :
    Octic.Pull.form (scaled t c p q v) w =
      R4 t c p q (liftV v+w)+R4 t c p q (liftV v-w)-2*R4 t c p q (liftV v)-2*R4 t c p q w := by
  rw [scaled,Octic.Pull.form,smul_mulVec,dotProduct_smul,smul_eq_mul]
  change 6*Octic.Pull.form (seed c q (rawv t c p q v)) w = _
  simp [seed,rawv,raw6,form_sym,R4,red,liftV]
  ring

theorem scaled_eq (t c p q : ℤ) (N : M ℝ)
    (hr : ∀ v : V ℝ, red (t:ℝ) c (3*p) (2*q) (v 0) (v 1) (v 2) = - F (N *ᵥ v))
    (v : V ℤ) : scaled t c p q v = mat N (Octic.Pull.D (N *ᵥ liftV v)) (-1) := by
  have hs : (scaled t c p q v).IsSymm := IsSymm.smul (symm _ _ _ _ _ _) _
  have hn : (Octic.Pull.D (N *ᵥ liftV v)).IsSymm := symm _ _ _ _ _ _
  apply ext_m hs (self_adjoint _ _ _ hn)
  intro w
  rw [scaled_form,form_mat,D_formula]
  have he : ∀ z : V ℝ, R4 t c p q z = - F (N *ᵥ z) := hr
  simp only [he,mulVec_add,mulVec_sub]
  ring

private theorem mixed_three (c q : ℤ) (v w : Six ℤ) :
    ∃ i : ℤ, mixed (seed c q v) (seed c q w) = 3 * (i:ℝ) := by
  obtain ⟨a,d,e,l,m,n⟩ := v
  obtain ⟨x,y,z,g,h,i⟩ := w
  refine ⟨g*(a*c^2*d*q+3*a*m-e^2)+h*(a*c*e+3*a*l-d^2)+i*(-2*a^2*c^3*q-6*a*n+2*d*e)+
    x*(-a^2*c^6*q^2-4*a*c^3*n*q+c^3*d*e*q+c^2*d*l*q+c*e*m+3*l*m-3*n^2)+
    y*(a*c^3*e*q+a*c^2*l*q-c^2*d^2*q-2*d*m+2*e*n)+
    z*(a*c^3*d*q+a*c*m-c*e^2+2*d*n-2*e*l),?_⟩
  simp [seed,mixed_sym]
  ring

private theorem gradient_int (t c p q : ℤ) (N : M ℝ)
    (hr : ∀ v : V ℝ, red (t:ℝ) c (3*p) (2*q) (v 0) (v 1) (v 2) = - F (N *ᵥ v))
    (v w : V ℤ) :
    ∃ i : ℤ, N.det^2*((N *ᵥ liftV w) ⬝ᵥ G (N *ᵥ liftV v)) = 24*(i:ℝ) := by
  obtain ⟨i,hi⟩ := mixed_three c q (rawv t c p q v) (raww t c p q v w)
  let A := scaled t c p q
  have hm : mixed (A v) (A (v+w)-A v-A w) = 1296 * (i:ℝ) := by
    dsimp only [A]
    rw [change_scaled,scaled,mixed,adjugate_smul,smul_mul_assoc,mul_smul_comm,trace_smul,
      trace_smul,smul_eq_mul,smul_eq_mul,Fintype.card_fin]
    unfold mixed at hi
    rw [hi]
    norm_num
    ring
  have hl : liftV (v+w) = liftV v + liftV w := by ext; simp [liftV]
  dsimp only [A] at hm
  rw [scaled_eq t c p q N hr v, scaled_eq t c p q N hr (v+w),scaled_eq t c p q N hr w,
    mat_sub,mat_sub,hl,mulVec_add,mixed_mat] at hm
  have hg := G_formula (N *ᵥ liftV v) (N *ᵥ liftV w)
  unfold mix at hg
  rw [← hg] at hm
  refine ⟨i,?_⟩
  linear_combination hm/54

theorem gradient_vec (t c p q : ℤ) (N : M ℝ)
    (hr : ∀ v : V ℝ, red (t:ℝ) c (3*p) (2*q) (v 0) (v 1) (v 2) = - F (N *ᵥ v))
    (v : V ℤ) :
    ∃ u : V ℤ, ((-1:ℝ)^3*N.det^2) • (Nᵀ *ᵥ G (N *ᵥ liftV v)) = (-24:ℝ) • liftV u := by
  choose u hu using fun i : Fin 3 => gradient_int t c p q N hr v (Pi.single i 1)
  refine ⟨u,?_⟩
  ext i
  have he := hu i
  have hi : liftV (Pi.single i 1) = Pi.single i 1 := by
    ext j
    by_cases h : j=i <;> simp [liftV,h]
  rw [hi,dotProduct_comm,← dotProduct_transpose_mulVec,single_dotProduct,one_mul] at he
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  change _ = (-24:ℝ)*(u i:ℝ)
  linear_combination -he

private theorem int_seed (c q : ℤ) (v : Six ℤ) :
    ∃ A : M ℤ, A.map (Int.castRingHom ℝ) = seed c q v := by
  refine ⟨sym v.a (c*v.e+3*v.l) (c^2*q*v.d+3*v.m) v.d v.e (c^3*q*v.a+3*v.n),?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem int_six (c q : ℤ) (s : Six ℤ) :
    ∃ g : ℤ, six ((6:ℝ) • seed c q s) = 4*(g:ℝ) := by
  obtain ⟨A,hA⟩ := int_seed c q s
  refine ⟨-A.det,?_⟩
  have hd : (A.map (Int.castRingHom ℝ)).det = (A.det:ℝ) :=
    ((Int.castRingHom ℝ).map_det A).symm
  rw [six,det_smul,Fintype.card_fin,← hA,hd,Int.cast_neg]
  ring

private theorem int_fourteen (c q : ℤ) (s : Six ℤ) (u : V ℤ) :
    ∃ h : ℤ, fourteen ((6:ℝ) • seed c q s) ((-24:ℝ) • liftV u) = 2304*(h:ℝ) := by
  obtain ⟨A,hA⟩ := int_seed c q s
  let f := Int.castRingHom ℝ
  have he : f (u ⬝ᵥ (A.adjugate *ᵥ u)) =
      liftV u ⬝ᵥ ((seed c q s).adjugate *ᵥ liftV u) := by
    have had : A.adjugate.map f = (A.map f).adjugate := f.map_adjugate A
    rw [← hA,RingHom.map_dotProduct]
    change liftV u ⬝ᵥ (f ∘ (A.adjugate *ᵥ u)) =
      liftV u ⬝ᵥ ((A.map f).adjugate *ᵥ liftV u)
    rw [← had]
    congr 1
    exact funext (f.map_mulVec A.adjugate u)
  refine ⟨-(u ⬝ᵥ (A.adjugate *ᵥ u)),?_⟩
  rw [fourteen,Octic.Pull.form,adjugate_smul,Fintype.card_fin,
    smul_mulVec,mulVec_smul,smul_dotProduct,dotProduct_smul,dotProduct_smul,
    ← he,Int.cast_neg]
  simp only [smul_eq_mul,f,Int.coe_castRingHom]
  ring

theorem integral_values (t c p q : ℤ) (N : M ℝ)
    (hr : ∀ v : V ℝ, red (t:ℝ) c (3*p) (2*q) (v 0) (v 1) (v 2) = - F (N *ᵥ v))
    (v : V ℤ) :
    let w := N *ᵥ (fun i => (v i : ℝ))
    ∃ f g h : ℤ, (f:ℝ) = - F w ∧ 4*(g:ℝ) = -N.det^2*H w ∧
      2304*(h:ℝ) = N.det^6*J w := by
  obtain ⟨u,hu⟩ := gradient_vec t c p q N hr v
  obtain ⟨g,hg⟩ := int_six c q (rawv t c p q v)
  obtain ⟨h,hh⟩ := int_fourteen c q (rawv t c p q v) u
  refine ⟨red t c (3*p) (2*q) (v 0) (v 1) (v 2),g,h,?_,?_,?_⟩
  · rw [← hr]
    unfold red
    push_cast
    rfl
  · change six (scaled t c p q v) = _ at hg
    rw [← hg,scaled_eq _ _ _ _ _ hr,six_mat,six_D]
    change _ = -N.det^2 * H (N *ᵥ liftV v)
    ring
  · change fourteen (scaled t c p q v) _ = _ at hh
    rw [← hh,scaled_eq _ _ _ _ _ hr,← hu,fourteen_mat,fourteen_D]
    change _ = N.det^6*J (N *ᵥ liftV v)
    ring

theorem short_values (t c p q : ℤ) (N : M ℝ) (hd : N.det^4 = 432)
    (hr : ∀ v : V ℝ, red (t:ℝ) c (3*p) (2*q) (v 0) (v 1) (v 2) = - F (N *ᵥ v))
    (v : V ℤ) (hs : let w := N *ᵥ (fun i => (v i : ℝ)); (w 0^2+w 1^2+w 2^2)^2 ≤ 12) :
    let w := N *ᵥ (fun i => (v i : ℝ))
    ∃ f g h : ℤ, |f| ≤ 4 ∧ |g| ≤ 72 ∧ |h| ≤ 34992 ∧
      (f:ℝ) = - F w ∧ 4*(g:ℝ) = -N.det^2*H w ∧ 2304*(h:ℝ) = N.det^6*J w := by
  let w := N *ᵥ (fun i => (v i : ℝ))
  obtain ⟨f,g,h,hf,hg,hh⟩ := integral_values t c p q N hr v
  obtain ⟨h1,h2,h3⟩ := bounded_real N.det (w 0) (w 1) (w 2) hd hs
  refine ⟨f,g,h,?_,?_,?_,hf,hg,hh⟩
  · have hu : |(f:ℝ)| ≤ 4 := by rw [hf,abs_neg]; exact h1
    exact_mod_cast hu
  · have hu : |4*(g:ℝ)| ≤ 288 := by rw [hg]; exact h2
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)] at hu
    exact_mod_cast (show |(g:ℝ)| ≤ 72 by linarith only [hu])
  · have hu : |2304*(h:ℝ)| ≤ 80621568 := by rw [hh]; exact h3
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2304)] at hu
    exact_mod_cast (show |(h:ℝ)| ≤ 34992 by linarith only [hu])

end FctCubeSeven.HK

/-!
Klein invariant relation, with the scales of the reduced integral
model. Source: Poonen, Schaefer and Stoll, section 7.
The square root on the right lattice is rational: along every
integer direction the three weighted gradients are recovered by
interpolation at integers. This step is needed in addition to the
real algebraic identity.
-/
namespace FctCubeSeven.HK
open Matrix Octic Octic.Flex Octic.Pull Polynomial

def relation (f g h : ℤ) : ℤ :=
  h^3+g^7-21*f*g^4*h-66*f^2*g*h^2+938*f^3*g^5+612*f^4*g^2*h+
    9288*f^6*g^3+3888*f^7*h+23328*f^9*g

private noncomputable def original (a b c : ℝ) : ℝ :=
  c^3-1728*b^7+1008*a*b^4*c+88*a^2*b*c^2+60032*a^3*b^5+1088*a^4*b^2*c-
    22016*a^6*b^3-256*a^7*c+2048*a^9*b

set_option maxHeartbeats 9000000 in
private theorem klein_syzygy (x y z : ℝ) :
    (jacobian 1 x y z).det^2 =
      196*original (klein x y z) (phi6 x y z) (phi14 x y z) := by
  rw [det_fin_three]
  simp [jacobian,grad4,grad6,grad14,original,klein,phi6,phi14]
  ring

def integral_at (N : M ℝ) : Prop :=
  ∀ v : V ℤ, let w := N *ᵥ (fun i => (v i : ℝ))
    ∃ f g h : ℤ, (f:ℝ) = - F w ∧ 4*(g:ℝ) = -N.det^2*H w ∧
      2304*(h:ℝ) = N.det^6*J w

private theorem slope_rat (p : ℝ[X]) (a : ℝ)
    (h : ∀ n : ℕ, ∃ z : ℤ, (z:ℝ) = a*p.eval (n:ℝ)) :
    ∃ q : ℚ, (q:ℝ) = a*p.derivative.eval 0 := by
  choose z hz using h
  let g : ℝ[X] := C a * p
  let s := Finset.range (g.natDegree+1)
  let f := Lagrange.interpolate s (fun n : ℕ => (n:ℚ)) (fun n => (z n : ℚ))
  let ψ := algebraMap ℚ ℝ
  have hr : Set.InjOn (fun n : ℕ => (n:ℚ)) s :=
    (Nat.cast_injective (R := ℚ)).injOn
  have hg : g = f.map ψ := by
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq s
      (Nat.cast_injective (R := ℝ)).injOn ?_ ?_ ?_
    · apply lt_of_le_of_lt degree_le_natDegree
      unfold s
      rw [Finset.card_range]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
    · exact lt_of_le_of_lt degree_map_le (Lagrange.degree_interpolate_lt _ hr)
    intro i hi
    have he := Lagrange.eval_interpolate_at_node (fun n => (z n : ℚ)) hr hi
    change f.eval (i:ℚ) = _ at he
    change g.eval (i:ℝ) = _
    rw [show (i:ℝ) = ψ (i:ℚ) by simp, eval_map_apply, he]
    simp only [g,eval_mul,eval_C, map_natCast,map_intCast,hz]
  refine ⟨f.derivative.eval 0,?_⟩
  have he := congrArg (fun u : ℝ[X] => u.derivative.eval 0) hg
  dsimp only [g] at he
  rw [derivative_C_mul,eval_mul,eval_C,derivative_map] at he
  change ψ (f.derivative.eval 0) = _
  rw [he,←eval_map_apply,map_zero]

private theorem grad_col (N : M ℝ) (h : integral_at N) (v w : V ℤ) :
    let x := N *ᵥ (fun i => (v i : ℝ))
    let y := N *ᵥ (fun i => (w i : ℝ))
    ∀ i : Fin 3, ∃ r : ℚ, (r:ℝ) =
      (diagonal ![(1:ℝ),N.det^2,N.det^6] *ᵥ (jacobian 1 (x 0) (x 1) (x 2) *ᵥ y)) i := by
  let x := N *ᵥ (fun i => (v i : ℝ))
  let y := N *ᵥ (fun i => (w i : ℝ))
  obtain ⟨p,q,r,hp,hq,hr,hp',hq',hr'⟩ := directional_polys x y
  have hv (n : ℕ) : ∃ f g h : ℤ, (f:ℝ) = - p.eval (n:ℝ) ∧
      4 * (g:ℝ) = -N.det^2 * q.eval (n:ℝ) ∧ 2304 * (h:ℝ) = N.det^6 * r.eval (n:ℝ) := by
    have he : N *ᵥ (fun i => ((v + (n:ℤ) • w) i : ℝ)) = x + (n:ℝ) • y := by
      have hc : (fun i => ((v + (n:ℤ) • w) i : ℝ)) =
          (fun i => (v i : ℝ)) + (n:ℝ) • (fun i => (w i : ℝ)) := by
        ext i
        simp [zsmul_eq_mul]
      rw [hc,mulVec_add,mulVec_smul]
    have hw := h (v+(n:ℤ) • w)
    dsimp only at hw
    rw [he] at hw
    rw [hp,hq,hr]
    exact hw
  dsimp only
  intro i
  rw [mulVec_diagonal]
  fin_cases i
  · change ∃ r : ℚ, (r:ℝ) = 1 * (jacobian 1 (x 0) (x 1) (x 2) *ᵥ y) 0
    rw [hp']
    apply slope_rat
    intro n
    obtain ⟨f,_,_,hf,_,_⟩ := hv n
    exact ⟨-f,by rw [Int.cast_neg,hf,neg_neg,one_mul]⟩
  · change ∃ r : ℚ, (r:ℝ) = N.det^2 * (jacobian 1 (x 0) (x 1) (x 2) *ᵥ y) 1
    rw [hq']
    apply slope_rat
    intro n
    obtain ⟨_,g,_,_,hg,_⟩ := hv n
    refine ⟨-4*g,?_⟩
    push_cast
    linear_combination -hg
  · change ∃ r : ℚ, (r:ℝ) = N.det^6 * (jacobian 1 (x 0) (x 1) (x 2) *ᵥ y) 2
    rw [hr']
    apply slope_rat
    intro n
    obtain ⟨_,_,z,_,_,hz⟩ := hv n
    exact ⟨2304*z,by push_cast;exact hz⟩

theorem rational_gradient (N : M ℝ) (h : integral_at N) (v : V ℤ) :
    let w := N *ᵥ (fun i => (v i : ℝ))
    ∃ B : M ℚ, base B =
      diagonal ![(1:ℝ),N.det^2,N.det^6] * (jacobian 1 (w 0) (w 1) (w 2) * N) := by
  let w := N *ᵥ (fun i => (v i : ℝ))
  let A := diagonal ![(1:ℝ),N.det^2,N.det^6] * (jacobian 1 (w 0) (w 1) (w 2) * N)
  have hc (i j : Fin 3) : ∃ r : ℚ, (r:ℝ) = A i j := by
    have he := grad_col N h v (Pi.single j 1) i
    have hs : (fun i : Fin 3 => ((Pi.single j 1 : V ℤ) i : ℝ)) =
        (Pi.single j 1 : V ℝ) := by
      ext a
      simp [Pi.single_apply]
    rw [hs] at he
    change ∃ r : ℚ, (r:ℝ) = (A.col j) i
    rw [←mulVec_single_one A j]
    unfold A
    rw [←mulVec_mulVec,←mulVec_mulVec]
    exact he
  choose B hB using hc
  refine ⟨Matrix.of B,?_⟩
  ext i j
  exact hB i j

private theorem reduction (d a b c : ℝ) (hd : d^4 = 432) (f g h : ℤ)
    (hf : (f:ℝ) = -a) (hg : 4*(g:ℝ) = -d^2*b) (hh : 2304*(h:ℝ) = d^6*c) :
    (relation f g h : ℝ) = d^18 * original a b c / 110592^2 := by
  have h6 : d^6 = d^2 * 432 := by rw [← hd]; ring
  have h10 : d^10 = d^2 * 432^2 := by rw [←hd]; ring
  have h14 : d^14 = d^2 * 432^3 := by rw [←hd]; ring
  have h18 : d^18 = d^2 * 432^4 := by rw [←hd]; ring
  have eg : (g:ℝ) = -d^2*b/4 := by rw [←hg]; ring
  have eh : (h:ℝ) = d^6*c/2304 := by rw [←hh]; ring
  unfold relation original
  push_cast
  rw [hf,eg,eh]
  ring_nf
  simp only [h6,h10,h14,h18]
  ring

theorem rational_determinant (N : M ℝ) (h : integral_at N) (v : V ℤ) :
    let w := N *ᵥ (fun i => (v i : ℝ))
    ∃ z : ℚ, (z:ℝ) = N.det^9 * (jacobian 1 (w 0) (w 1) (w 2)).det := by
  obtain ⟨B,hB⟩ := rational_gradient N h v
  refine ⟨B.det,?_⟩
  change (algebraMap ℚ ℝ) B.det = _
  rw [RingHom.map_det]
  change (base B : M ℝ).det = _
  rw [hB,det_mul,det_mul,det_diagonal,Fin.prod_univ_three]
  simp
  ring

theorem exact_relation (d : ℝ) (hd : d^4=432) (w : V ℝ) (f g z : ℤ)
    (hf : (f:ℝ) = - F w) (hg : 4*(g:ℝ) = -d^2*H w) (hz : 2304*(z:ℝ) = d^6*J w) :
    (relation f g z : ℝ) =
      (d^9 * (jacobian 1 (w 0) (w 1) (w 2)).det / (14*110592))^2 := by
  rw [reduction d (F w) (H w) (J w) hd f g z hf hg hz]
  have he := klein_syzygy (w 0) (w 1) (w 2)
  change (jacobian 1 (w 0) (w 1) (w 2)).det^2 = 196 * original (F w) (H w) (J w) at he
  linear_combination -(d ^ 18 / ((14*110592)^2)) * he

theorem square_relation (N : M ℝ) (h : integral_at N) (hd : N.det^4=432)
    (v : V ℤ) (f g z : ℤ) :
    let w := N *ᵥ (fun i => (v i : ℝ))
    (f:ℝ) = - F w → 4*(g:ℝ) = -N.det^2*H w → 2304*(z:ℝ) = N.det^6*J w →
    IsSquare (relation f g z) := by
  let w := N *ᵥ (fun i => (v i : ℝ))
  intro _ hf hg hz
  obtain ⟨q,hq⟩ := rational_determinant N h v
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨q/(14*110592),?_⟩
  apply Rat.cast_injective (α := ℝ)
  push_cast
  rw [exact_relation N.det hd w f g z hf hg hz,hq,sq]

end FctCubeSeven.HK

/-!
A uniformly bounded set of integral invariants for the actual Frey
quartic of every signed solution, via ternary lattice reduction.
The norm, lattice basis and rational frame information are retained,
including the case of zero Jacobian.
Source: Poonen, Schaefer and Stoll, section 7.
-/
namespace FctCubeSeven.HK
open Matrix Octic Octic.Pull
open Octic.Flex (jacobian)
open FctCubeSeven.HK.Lattice

theorem short_primitive (N : M ℝ) (hd : N.det^4 = 432) :
    ∃ v : V ℤ, (∃ y z : V ℤ, Lattice.Basis3 v y z) ∧ v ≠ 0 ∧
      let w := N *ᵥ (fun i => (v i : ℝ))
      (w 0^2+w 1^2+w 2^2)^2 ≤ 12 := by
  have hn : N.det ≠ 0 := by intro hh; rw [hh] at hd; norm_num at hd
  obtain ⟨x,y,z,h,h₁,h₂⟩ := sorted_min N hn
  have hne : x ≠ 0 := by
    intro hx
    have hv := h.1
    simp [Basis3,volume,det_fin_three,hx] at hv
  have hs := h.short h₁ h₂ hd
  rw [length_eq] at hs
  exact ⟨x,⟨y,z,h.1⟩,hne,hs⟩

structure Candidate (a b c : ℤ) where
  t : ℤ
  p : ℤ
  q : ℤ
  N : M ℝ
  v : V ℤ
  f : ℤ
  g : ℤ
  h : ℤ
  first : 3*b = -3*t^2+c^7*(3*p)
  second : -2*a = 2*t^3+c^7*(2*q)
  disc : delta t c (3*p) (2*q) = 108
  coprime : IsCoprime t c
  determinant : N.det^4 = 432
  shape : ∀ u : V ℝ, red (t:ℝ) c (3*p) (2*q) (u 0) (u 1) (u 2) = - F (N *ᵥ u)
  primitive : ∃ y z : V ℤ, Lattice.Basis3 v y z
  nonzero : v ≠ 0
  size : let w := N *ᵥ (fun i => (v i : ℝ))
         (w 0^2+w 1^2+w 2^2)^2 ≤ 12
  values : let w := N *ᵥ (fun i => (v i : ℝ))
           (f:ℝ) = - F w ∧ 4*(g:ℝ) = -N.det^2*H w ∧ 2304*(h:ℝ) = N.det^6*J w
  bounds : |f| ≤ 4 ∧ |g| ≤ 72 ∧ |h| ≤ 34992
  square : IsSquare (relation f g h)

theorem candidates {a b c : ℤ} (hs : Signed a b c) : Nonempty (Candidate a b c) := by
  obtain ⟨t,p,q,hp,hq,hd,ht,N,hN,hR⟩ := real_model hs
  obtain ⟨v,hv,hv0,hsize⟩ := short_primitive N hN
  obtain ⟨f,g,h,bf,bg,bh,hf,hg,hh⟩ := short_values t c p q N hN hR v hsize
  have hi : integral_at N := integral_values t c p q N hR
  have hsq := square_relation N hi hN v f g h hf hg hh
  exact ⟨⟨t,p,q,N,v,f,g,h,hp,hq,hd,ht,hN,hR,hv,hv0,hsize,⟨hf,hg,hh⟩,⟨bf,bg,bh⟩,hsq⟩⟩

variable {a b c : ℤ}

noncomputable def Candidate.w (s : Candidate a b c) : V ℝ :=
  s.N *ᵥ (fun i => (s.v i : ℝ))

theorem Candidate.det_relation (s : Candidate a b c) :
    (relation s.f s.g s.h : ℝ) =
      (s.N.det^9 * (jacobian 1 (s.w 0) (s.w 1) (s.w 2)).det / (14*110592))^2 :=
  exact_relation _ s.determinant s.w _ _ _ s.values.1 s.values.2.1 s.values.2.2

theorem Candidate.recover (s : Candidate a b c) (hn : relation s.f s.g s.h ≠ 0) :
    ∃ C : M ℚ, C.det ≠ 0 ∧ ∀ r : V ℝ, let u := base C *ᵥ r
      red (s.t:ℝ) c (3*s.p) (2*s.q) (u 0) (u 1) (u 2) =
        -432 * F ((jacobian 1 (s.w 0) (s.w 1) (s.w 2)).adjugate *ᵥ
          ![-s.N.det^8*r 0,-s.N.det^6*r 1,s.N.det^2*r 2]) := by
  have ht : (jacobian 1 (s.w 0) (s.w 1) (s.w 2)).det ≠ 0 := by
    intro he
    have hu := s.det_relation
    rw [he,mul_zero,zero_div,zero_pow (by decide : (2:ℕ) ≠ 0)] at hu
    exact hn (Int.cast_eq_zero.mp hu)
  obtain ⟨B,hB⟩ := rational_gradient s.N (integral_values s.t c s.p s.q s.N s.shape) s.v
  obtain ⟨C,hC,he⟩ := rational_recovery s.N s.w B s.determinant hB ht
  exact ⟨C,hC,fun r => (s.shape (base C *ᵥ r)).trans (he r)⟩

end FctCubeSeven.HK

/-!
Local evaluations of the integral quartic and its Hessian covariants.
Instead of dividing in the residue ring at two and three, we evaluate
integer polynomials whose agreement with the real covariants is proved
before any change of characteristic.
-/

namespace FctCubeSeven.HK.Local
open Matrix Octic Octic.Pull

variable {R : Type} [CommRing R]

def part (c q : R) (s r : Six R) : R :=
  let ⟨a,d,e,l,m,n⟩ := s
  let ⟨x,y,z,g,h,i⟩ := r
  g*(a*c^2*d*q+3*a*m-e^2)+h*(a*c*e+3*a*l-d^2)+i*(-2*a^2*c^3*q-6*a*n+2*d*e)+
    x*(-a^2*c^6*q^2-4*a*c^3*n*q+c^3*d*e*q+c^2*d*l*q+c*e*m+3*l*m-3*n^2)+
    y*(a*c^3*e*q+a*c^2*l*q-c^2*d^2*q-2*d*m+2*e*n)+
    z*(a*c^3*d*q+a*c*m-c*e^2+2*d*n-2*e*l)

def val6 (c q : R) (s : Six R) : R :=
  let a := s.a
  let d := s.d
  let e := s.e
  let b := c*e+3*s.l
  let k := c^2*q*d+3*s.m
  let f := c^3*q*a+3*s.n
  a*f^2+b*e^2+k*d^2-a*b*k-2*d*e*f

def val14 (c q : R) (s : Six R) (u v w : R) : R :=
  let a := s.a
  let d := s.d
  let e := s.e
  let b := c*e+3*s.l
  let k := c^2*q*d+3*s.m
  let f := c^3*q*a+3*s.n
  u^2*(f^2-b*k)+v^2*(e^2-a*k)+w^2*(d^2-a*b)+
    2*(u*v*(k*d-e*f)+u*w*(b*e-d*f)+v*w*(a*f-d*e))

def values (t c p q u v w : R) : R × R × R :=
  let s := raw6 t c p q (u^2) (v^2) (w^2) (2*u*v) (2*u*w) (2*v*w)
  let x := part c q s (raw6 t c p q u 0 0 v w 0)
  let y := part c q s (raw6 t c p q 0 v 0 u 0 w)
  let z := part c q s (raw6 t c p q 0 0 w 0 u v)
  (red t c (3*p) (2*q) u v w, val6 c q s, val14 c q s x y z)

def disc (t c p q : R) : R :=
  3*t^4*p+2*t^3*q+c^7*(q^2-3*t^2*p^2)+c^14*p^3

private theorem mixed_part (c q : ℤ) (v w : Six ℤ) :
    mixed (seed c q v) (seed c q w) = 3 * ((part c q v w:ℤ):ℝ) := by
  obtain ⟨a,d,e,l,m,n⟩ := v
  obtain ⟨x,y,z,g,h,i⟩ := w
  simp [seed,mixed_sym,part]
  ring

private theorem along (t c p q : ℤ) (N : M ℝ)
    (hr : ∀ v : V ℝ, red (t:ℝ) c (3*p) (2*q) (v 0) (v 1) (v 2) = - F (N *ᵥ v))
    (v w : V ℤ) :
    N.det^2*((N *ᵥ liftV w) ⬝ᵥ G (N *ᵥ liftV v)) =
      24*((part c q (rawv t c p q v) (raww t c p q v w):ℤ):ℝ) := by
  let i := part c q (rawv t c p q v) (raww t c p q v w)
  have hi := mixed_part c q (rawv t c p q v) (raww t c p q v w)
  let A := scaled t c p q
  have hm : mixed (A v) (A (v+w)-A v-A w) = 1296 * (i:ℝ) := by
    dsimp only [A]
    rw [change_scaled,scaled,mixed,adjugate_smul,smul_mul_assoc,mul_smul_comm,trace_smul,
      trace_smul,smul_eq_mul,smul_eq_mul,Fintype.card_fin]
    unfold mixed at hi
    rw [hi]
    norm_num
    ring
  have hl : liftV (v+w) = liftV v + liftV w := by ext; simp [liftV]
  dsimp only [A] at hm
  rw [scaled_eq t c p q N hr v, scaled_eq t c p q N hr (v+w),scaled_eq t c p q N hr w,
    mat_sub,mat_sub,hl,mulVec_add,mixed_mat] at hm
  have hg := G_formula (N *ᵥ liftV v) (N *ᵥ liftV w)
  unfold mix at hg
  rw [← hg] at hm
  unfold i at hm
  linear_combination hm/54

private theorem along_vec (t c p q : ℤ) (N : M ℝ)
    (hr : ∀ v : V ℝ, red (t:ℝ) c (3*p) (2*q) (v 0) (v 1) (v 2) = - F (N *ᵥ v))
    (v : V ℤ) :
    let s := rawv t c p q v
    let x := part c q s (raw6 t c p q (v 0) 0 0 (v 1) (v 2) 0)
    let y := part c q s (raw6 t c p q 0 (v 1) 0 (v 0) 0 (v 2))
    let z := part c q s (raw6 t c p q 0 0 (v 2) 0 (v 0) (v 1))
    ((-1:ℝ)^3*N.det^2) • (Nᵀ *ᵥ G (N *ᵥ liftV v)) = (-24:ℝ) • liftV ![x,y,z] := by
  let u : V ℤ := fun i => part c q (rawv t c p q v) (raww t c p q v (Pi.single i 1))
  let s := rawv t c p q v
  have hu : u = ![
      part c q s (raw6 t c p q (v 0) 0 0 (v 1) (v 2) 0),
      part c q s (raw6 t c p q 0 (v 1) 0 (v 0) 0 (v 2)),
      part c q s (raw6 t c p q 0 0 (v 2) 0 (v 0) (v 1))] := by
    ext i
    fin_cases i <;> simp [u,s,raww,Pi.single_apply]
  dsimp only
  rw [← hu]
  ext i
  have he := along t c p q N hr v (Pi.single i 1)
  have hi : liftV (Pi.single i 1) = Pi.single i 1 := by
    ext j
    by_cases h : j=i <;> simp [liftV,h]
  rw [hi,dotProduct_comm,← dotProduct_transpose_mulVec,single_dotProduct,one_mul] at he
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  change _ = (-24:ℝ)*(u i:ℝ)
  change _ = 24*(u i:ℝ) at he
  linear_combination -he

private theorem six_val (c q : ℤ) (s : Six ℤ) :
    six ((6:ℝ) • seed c q s) = 4*((val6 c q s:ℤ):ℝ) := by
  rw [six,det_smul,Fintype.card_fin]
  simp [seed,sym,det_fin_three,val6]
  ring

private theorem fourteen_val (c q : ℤ) (s : Six ℤ) (x y z : ℤ) :
    fourteen ((6:ℝ) • seed c q s) ((-24:ℝ) • liftV ![x,y,z]) =
      2304*((val14 c q s x y z:ℤ):ℝ) := by
  rw [fourteen,Octic.Pull.form,adjugate_smul,Fintype.card_fin,
    smul_mulVec,mulVec_smul,smul_dotProduct,dotProduct_smul,dotProduct_smul]
  unfold seed sym
  rw [adjugate_fin_three_of]
  simp [liftV,mulVec,dotProduct,Fin.sum_univ_three,val14]
  ring

theorem on_model (t c p q : ℤ) (N : M ℝ)
    (hr : ∀ v : V ℝ, red (t:ℝ) c (3*p) (2*q) (v 0) (v 1) (v 2) = - F (N *ᵥ v))
    (v : V ℤ) (f g h : ℤ) :
    let w := N *ᵥ (fun i => (v i : ℝ))
    (f:ℝ) = - F w → 4*(g:ℝ) = -N.det^2*H w → 2304*(h:ℝ) = N.det^6*J w →
    values t c p q (v 0) (v 1) (v 2) = (f,g,h) := by
  intro w hf hg hh
  let s := rawv t c p q v
  let x := part c q s (raw6 t c p q (v 0) 0 0 (v 1) (v 2) 0)
  let y := part c q s (raw6 t c p q 0 (v 1) 0 (v 0) 0 (v 2))
  let z := part c q s (raw6 t c p q 0 0 (v 2) 0 (v 0) (v 1))
  have hu := along_vec t c p q N hr v
  have hs : six (scaled t c p q v) = 4*((val6 c q s:ℤ):ℝ) := six_val c q s
  have ht : fourteen (scaled t c p q v) ((-24:ℝ) • liftV ![x,y,z]) =
      2304*((val14 c q s x y z:ℤ):ℝ) := fourteen_val c q s x y z
  rw [scaled_eq _ _ _ _ _ hr,six_mat,six_D] at hs
  dsimp only at hu
  rw [scaled_eq _ _ _ _ _ hr,← hu,fourteen_mat,fourteen_D] at ht
  change (red t c (3*p) (2*q) (v 0) (v 1) (v 2), val6 c q s, val14 c q s x y z) = _
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply Int.cast_injective (α:=ℝ)
    change ((red t c (3*p) (2*q) (v 0) (v 1) (v 2):ℤ):ℝ) = (f:ℝ)
    rw [hf,← hr]
    unfold red
    push_cast
    rfl
  · change val6 c q s = g
    change _ = - N.det^2 * H (N *ᵥ liftV v) at hg
    exact_mod_cast (show ((val6 c q s:ℤ):ℝ) = (g:ℝ) by linarith only [hs,hg])
  · change val14 c q s x y z = h
    change _ = N.det^6 * J (N *ᵥ liftV v) at hh
    exact_mod_cast (show ((val14 c q s x y z:ℤ):ℝ) = (h:ℝ) by linarith only [ht,hh])

private def lift (R : Type) [CommRing R] (x : Six ℤ) : Six R :=
  ⟨x.a,x.d,x.e,x.l,x.m,x.n⟩

private theorem raw_cast (t c p q a b d x y z : ℤ) :
    lift R (raw6 t c p q a b d x y z) =
    raw6 (t:R) c p q a b d x y z := by
  simp [lift,raw6]

private theorem part_cast (c q : ℤ) (s r : Six ℤ) :
    ((part c q s r:ℤ):R) = part (c:R) q (lift R s) (lift R r) := by
  cases s
  cases r
  simp [part,lift]

private theorem six_cast (c q : ℤ) (s : Six ℤ) :
    ((val6 c q s:ℤ):R) = val6 (c:R) q (lift R s) := by
  simp [val6,lift]

private theorem fourteen_cast (c q : ℤ) (s : Six ℤ) (x y z : ℤ) :
    ((val14 c q s x y z:ℤ):R) = val14 (c:R) q (lift R s) x y z := by
  simp [val14,lift]

theorem local_values (t c p q u v w f g h : ℤ)
    (he : values t c p q u v w = (f,g,h)) :
    values (t:R) c p q u v w = ((f:R),(g:R),(h:R)) := by
  let map3 : ℤ × ℤ × ℤ → R × R × R := fun x => (x.1,x.2.1,x.2.2)
  change _ = map3 (f,g,h)
  rw [← he]
  simp only [map3,values,red,six_cast,fourteen_cast,part_cast,raw_cast,
    Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_neg,Int.cast_pow,Int.cast_ofNat,
    Int.cast_zero]

theorem local_disc (t c p q : ℤ)
    (he : delta t c (3*p) (2*q) = 108) :
    disc (t:R) c p q = 1 := by
  have hd : disc t c p q = 1 := by
    have : 108 * disc t c p q = 108 := by
      unfold disc
      unfold delta at he
      linear_combination he
    omega
  have hh := congrArg (fun a : ℤ => (a:R)) hd
  simpa [disc] using hh

end FctCubeSeven.HK.Local

/-!
Integral gradient lattice for the Halberstadt and Kraus model.
For the fourteenth covariant the linear term on every integer
line is even. This is proved in the integer polynomial ring
before interpolation against the directional Jacobian.
-/

namespace FctCubeSeven.HK.Local
open Matrix Octic Octic.Pull
open Polynomial Octic.Flex


private def Good (x : ℤ[X]) : Prop := (2:ℤ) ∣ x.derivative.eval 0

private theorem gc (n : ℤ) : Good (C n) := by simp [Good]
private theorem gn (n : ℕ) [n.AtLeastTwo] : Good (OfNat.ofNat n) := by simp [Good]

private theorem gs (x : ℤ[X]) : Good (x^2) := by
  unfold Good
  rw [sq,derivative_mul,eval_add,eval_mul,eval_mul]
  exact ⟨x.derivative.eval 0 * x.eval 0,by ring⟩

private theorem gt (x : ℤ[X]) : Good (2*x) := by
  unfold Good
  simp

private theorem ga {x y : ℤ[X]} (hx : Good x) (hy : Good y) : Good (x+y) := by
  unfold Good
  rw [map_add,eval_add]
  exact dvd_add hx hy

private theorem gb {x y : ℤ[X]} (hx : Good x) (hy : Good y) : Good (x-y) := by
  unfold Good
  rw [map_sub,eval_sub]
  exact dvd_sub hx hy

private theorem gz {x : ℤ[X]} (hx : Good x) : Good (-x) := by
  unfold Good
  rw [map_neg,eval_neg]
  exact dvd_neg.mpr hx

private theorem gm {x y : ℤ[X]} (hx : Good x) (hy : Good y) : Good (x*y) := by
  unfold Good
  rw [derivative_mul,eval_add,eval_mul,eval_mul]
  exact dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_right hy _)

private theorem gp {x : ℤ[X]} (n : ℕ) (hx : Good x) : Good (x^n) := by
  induction n with
  | zero => simp [Good]
  | succ n ih => rw [pow_succ]; exact gm ih hx

set_option maxHeartbeats 800000 in
private theorem raw_good (t c p q : ℤ) (a b d x y z : ℤ[X])
    (ha : Good a) (hb : Good b) (hd : Good d) (hx : Good x) (hy : Good y) (hz : Good z) :
    let r := raw6 (C t) (C c) (C p) (C q) a b d x y z
    Good r.a ∧ Good r.d ∧ Good r.e ∧ Good r.l ∧ Good r.m ∧ Good r.n := by
  exact ⟨ga (ga (gm (gm (gm (gn 3) (gp 4 (gc c))) (gc p)) hd) (gm (gc c) hb)) hy,
     ga (gb (gm (gc c) hx) (gm (gm (gn 3) (gc t)) hb)) (gm hd (gb (gm (gm (gm (gz (gn 3)) (gp 3
       (gc c))) (gc p)) (gc t)) (gm (gm (gn 2) (gp 3 (gc c))) (gc q)))),
     ga (ga (ga (gm (gm (gm (gn 3) (gp 4 (gc c))) (gc p)) hy) ha) (gm hz (gb (gm (gm (gm (gz
       (gn 3)) (gp 3 (gc c))) (gc p)) (gc t)) (gm (gm (gn 2) (gp 3 (gc c))) (gc q))))) (gm hd (gb
       (gb (gm (gm (gn 9) (gp 8 (gc c))) (gp 2 (gc p))) (gm (gm (gm (gn 9) (gc c)) (gc p)) (gp 2
       (gc t)))) (gm (gm (gm (gn 6) (gc c)) (gc q)) (gc t)))),
     ga (ga (gb (gb (gm (gm (gm (gn 2) (gp 6 (gc c))) (gc p)) hb) (gm (gm (gp 5 (gc c)) (gc p))
       hy)) (gm (gc t) hx)) (gm hz (ga (gm (gm (gm (gn 3) (gp 4 (gc c))) (gc p)) (gc t)) (gm (gm
       (gn 3) (gp 4 (gc c))) (gc q))))) (gm hd (ga (ga (gm (gm (gz (gn 6)) (gp 9 (gc c))) (gp 2
       (gc p))) (gm (gm (gm (gn 12) (gp 2 (gc c))) (gc p)) (gp 2 (gc t)))) (gm (gm (gm (gn 8) (gp
       2 (gc c))) (gc q)) (gc t)))),
     ga (ga (ga (ga (ga (gm (gm (gp 4 (gc c)) (gc p)) ha) (gm hx (gb (gm (gm (gz (gp 3 (gc c)))
       (gc p)) (gc t)) (gm (gp 3 (gc c)) (gc q))))) (gm hy (gb (gb (gm (gm (gn 3) (gp 8 (gc c)))
       (gp 2 (gc p))) (gm (gm (gm (gn 3) (gc c)) (gc p)) (gp 2 (gc t)))) (gm (gm (gm (gn 2) (gc
       c)) (gc q)) (gc t))))) (gm hb (ga (ga (gm (gm (gz (gn 3)) (gp 9 (gc c))) (gp 2 (gc p)))
       (gm (gm (gm (gn 9) (gp 2 (gc c))) (gc p)) (gp 2 (gc t)))) (gm (gm (gm (gn 7) (gp 2 (gc
       c))) (gc q)) (gc t))))) (gm hz (ga (ga (gb (gm (gm (gm (gz (gn 12)) (gp 7 (gc c))) (gp 2
       (gc p))) (gc t)) (gm (gm (gm (gn 5) (gp 7 (gc c))) (gc p)) (gc q))) (gm (gm (gn 18) (gc
       p)) (gp 3 (gc t)))) (gm (gm (gn 12) (gc q)) (gp 2 (gc t)))))) (gm hd (gb (gb (gm (gm (gm
       (gz (gn 6)) (gp 5 (gc c))) (gp 2 (gc p))) (gp 2 (gc t))) (gm (gm (gm (gm (gn 19) (gp 5 (gc
       c))) (gc p)) (gc q)) (gc t))) (gm (gm (gn 10) (gp 5 (gc c))) (gp 2 (gc q))))),
     ga (ga (ga (gm hy (gb (gm (gm (gz (gp 3 (gc c))) (gc p)) (gc t)) (gm (gp 3 (gc c)) (gc
       q)))) (gm hb (ga (gm (gm (gm (gn 2) (gp 4 (gc c))) (gc p)) (gc t)) (gm (gm (gn 2) (gp 4
       (gc c))) (gc q))))) (gm hz (ga (ga (gm (gm (gz (gn 3)) (gp 9 (gc c))) (gp 2 (gc p))) (gm
       (gm (gm (gn 9) (gp 2 (gc c))) (gc p)) (gp 2 (gc t)))) (gm (gm (gm (gn 6) (gp 2 (gc c)))
       (gc q)) (gc t))))) (gm hd (ga (ga (gb (gm (gm (gm (gz (gn 12)) (gp 7 (gc c))) (gp 2 (gc
       p))) (gc t)) (gm (gm (gm (gn 6) (gp 7 (gc c))) (gc p)) (gc q))) (gm (gm (gn 18) (gc p))
       (gp 3 (gc t)))) (gm (gm (gn 12) (gc q)) (gp 2 (gc t)))))⟩

private theorem values_good (t c p q : ℤ) (u v w : ℤ[X]) :
    Good (values (C t) (C c) (C p) (C q) u v w).2.2 := by
  have hg := raw_good t c p q (u^2) (v^2) (w^2) (2*u*v) (2*u*w) (2*v*w)
    (gs _) (gs _) (gs _) (by rw [mul_assoc]; apply gt) (by rw [mul_assoc]; apply gt)
    (by rw [mul_assoc]; apply gt)
  dsimp only at hg
  obtain ⟨ha,hd,he,hl,hm,hn⟩ := hg
  have hb := ga (gm (gc c) he) (gm (gn 3) hl)
  have hk := ga (gm (gm (gp 2 (gc c)) (gc q)) hd) (gm (gn 3) hm)
  dsimp only [values,val14]
  exact ga (ga (ga (gm (gs _) (gb (gs _) (gm hb hk))) (gm (gs _) (gb (gs _) (gm ha hk))))
    (gm (gs _) (gb (gs _) (gm ha hb)))) (gt _)

private theorem eval_values (t c p q : ℤ) (u v w : ℤ[X]) (n : ℤ) :
    (values (C t) (C c) (C p) (C q) u v w).2.2.eval n =
    (values t c p q (u.eval n) (v.eval n) (w.eval n)).2.2 := by
  simp only [values,val14,part,raw6,eval_add,eval_mul,eval_sub,eval_neg,eval_pow,
    eval_C,eval_ofNat,eval_zero]

private theorem slope_good (P : ℤ[X]) (Q : ℝ[X]) (d : ℝ) (hp : Good P)
    (he : ∀ n : ℤ, 2304*((P.eval n:ℤ):ℝ) = d*Q.eval (n:ℝ)) :
    ∃ z : ℤ, 4608*(z:ℝ) = d*Q.derivative.eval 0 := by
  let ψ := Int.castRingHom ℝ
  have hQ : C (2304:ℝ) * P.map ψ = C d * Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Int.cast_injective (α:=ℝ))).mono
    rintro _ ⟨n,rfl⟩
    change (C (2304:ℝ) * P.map ψ).eval (ψ n) = (C d * Q).eval (ψ n)
    rw [eval_C_mul,eval_C_mul,eval_map_apply]
    exact he n
  obtain ⟨z,hz⟩ := hp
  have h := congrArg (fun t : ℝ[X] => t.derivative.eval 0) hQ
  rw [derivative_C_mul,derivative_C_mul,eval_C_mul,eval_C_mul,derivative_map] at h
  rw [show (0:ℝ) = ψ 0 from (map_zero ψ).symm,eval_map_apply,hz,map_zero] at h
  refine ⟨z,?_⟩
  norm_num [ψ,← mul_assoc] at h
  exact h

variable {a b c : ℤ}

private theorem eval_end (s : Candidate a b c) (u : V ℤ) :
    let x := s.w
    let y := s.N *ᵥ liftV u
    ∃ z : ℤ, 4608*(z:ℝ) =
      s.N.det^6*(jacobian 1 (x 0) (x 1) (x 2) *ᵥ y) 2 := by
  let x := s.w
  let y := s.N *ᵥ liftV u
  obtain ⟨_,_,R,_,_,hr,_,_,hr'⟩ := directional_polys x y
  let l := fun i => C (s.v i)+X*C (u i)
  dsimp only
  rw [hr']
  apply slope_good _ _ _ (values_good s.t c s.p s.q (l 0) (l 1) (l 2))
  intro n
  have hl : ∀ i, (l i).eval n = (s.v + n • u) i := by
    intro i
    simp [l,zsmul_eq_mul]
  have he : x + (n:ℝ) • y = s.N *ᵥ liftV (s.v + n • u) := by
    have hn : liftV (s.v + n • u) = liftV s.v + (n:ℝ) • liftV u := by
      ext i
      simp [liftV,zsmul_eq_mul]
    rw [hn,mulVec_add,mulVec_smul]
    rfl
  rw [eval_values,hl,hl,hl,hr,he]
  obtain ⟨f,g,h,hf,hg,hh⟩ := integral_values s.t c s.p s.q s.N s.shape (s.v+n • u)
  rw [on_model _ _ _ _ _ s.shape _ _ _ _ hf hg hh]
  exact hh

private theorem grad_col (s : Candidate a b c) (u : V ℤ) :
    let x := s.w
    let y := s.N *ᵥ liftV u
    ∀ i : Fin 3, ∃ z : ℤ, ![(2:ℝ),24,4608] i*(z:ℝ) =
      ![(-1:ℝ),-s.N.det^2,s.N.det^6] i*(jacobian 1 (x 0) (x 1) (x 2) *ᵥ y) i := by
  let x := s.w
  let y := s.N *ᵥ liftV u
  dsimp only
  intro i
  fin_cases i
  · let S := rawv s.t c s.p s.q s.v
    let A : M ℤ := sym S.a (c*S.e+3*S.l) (c^2*s.q*S.d+3*S.m) S.d S.e (c^3*s.q*S.a+3*S.n)
    have hm : liftV u ⬝ᵥ (seed c s.q S *ᵥ liftV s.v) = ((u ⬝ᵥ (A *ᵥ s.v):ℤ):ℝ) := by
      simp [A,liftV,seed,sym,mulVec,dotProduct,Fin.sum_univ_three]
    have he : y ⬝ᵥ (Octic.Pull.D x *ᵥ x) =
        3 * (jacobian 1 (x 0) (x 1) (x 2) *ᵥ y) 0 := by
      simp [Octic.Pull.D,sym,mulVec,dotProduct,Fin.sum_univ_three,jacobian,grad4]
      ring
    have hs := congrArg (fun B : M ℝ => liftV u ⬝ᵥ (B *ᵥ liftV s.v))
      (scaled_eq s.t c s.p s.q s.N s.shape s.v)
    dsimp only [scaled,mat] at hs
    rw [smul_mulVec,dotProduct_smul,smul_mulVec,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      ← mulVec_mulVec,← mulVec_mulVec,dotProduct_transpose_mulVec] at hs
    rw [dotProduct_comm (Octic.Pull.D _ *ᵥ _) _] at hs
    change 6*(liftV u ⬝ᵥ (seed c s.q S *ᵥ liftV s.v)) = -1*(y ⬝ᵥ (Octic.Pull.D x *ᵥ x)) at hs
    rw [hm,he] at hs
    refine ⟨u ⬝ᵥ (A *ᵥ s.v),?_⟩
    change 2*((u ⬝ᵥ (A *ᵥ s.v):ℤ):ℝ) = -1*(jacobian 1 (x 0) (x 1) (x 2) *ᵥ y) 0
    linear_combination hs/3
  · have hg : y ⬝ᵥ G x = (jacobian 1 (x 0) (x 1) (x 2) *ᵥ y) 1 := by
      simp [G,mulVec,dotProduct,Fin.sum_univ_three,jacobian,grad6]
      ring
    obtain ⟨v,hv⟩ := gradient_vec s.t c s.p s.q s.N s.shape s.v
    have h := congrArg (fun z : V ℝ => liftV u ⬝ᵥ z) hv
    rw [dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,dotProduct_transpose_mulVec,
      dotProduct_comm (G _)] at h
    have hdot : liftV u ⬝ᵥ liftV v = ((u ⬝ᵥ v:ℤ):ℝ) := by
      simp [liftV,dotProduct,Fin.sum_univ_three]
    rw [hdot] at h
    change (-1:ℝ)^3*s.N.det^2*(y ⬝ᵥ G x) = _ at h
    rw [hg] at h
    refine ⟨-(u ⬝ᵥ v),?_⟩
    change 24*((-(u ⬝ᵥ v):ℤ):ℝ) =
      -s.N.det^2 * (jacobian 1 (x 0) (x 1) (x 2) *ᵥ y) 1
    rw [Int.cast_neg]
    linear_combination -h
  · exact eval_end s u

end FctCubeSeven.HK.Local

namespace FctCubeSeven.HK
open Matrix Octic Octic.Flex Octic.Pull

theorem Candidate.gradient {a b c : ℤ} (s : Candidate a b c) :
    ∃ B : M ℤ, diagonal ![(2:ℝ),24,4608]*B.map (Int.castRingHom ℝ) =
      diagonal ![(-1:ℝ),-s.N.det^2,s.N.det^6]*
        (jacobian 1 (s.w 0) (s.w 1) (s.w 2)*s.N) := by
  let A := jacobian 1 (s.w 0) (s.w 1) (s.w 2)
  have hc (i j : Fin 3) : ∃ z : ℤ, ![(2:ℝ),24,4608] i*(z:ℝ) =
      ![(-1:ℝ),-s.N.det^2,s.N.det^6] i*(A*s.N) i j := by
    have hs : liftV (Pi.single j 1) = Pi.single j 1 := by
      ext k
      by_cases h : k=j <;> simp [liftV,h]
    have he := Local.grad_col s (Pi.single j 1) i
    rw [hs,mulVec_mulVec,mulVec_single_one] at he
    exact he
  choose B hB using hc
  refine ⟨Matrix.of B,?_⟩
  ext i j
  rw [diagonal_mul,diagonal_mul]
  exact hB i j

end FctCubeSeven.HK

/-!
Finite orbit reduction for local tests on the integral Halberstadt
and Kraus family. The shear is performed over the integers before
reduction, preserving the model itself and the primitive vector.
The torus and projective actions below are polynomial identities
over every commutative ring, including rings with zero divisors.
-/

namespace FctCubeSeven.HK.Local
open Matrix Octic Octic.Pull

variable {R : Type} [CommRing R]

private def weigh (r l : R) (s : Six R) : Six R :=
  ⟨l*r^8*s.a, l*r^9*s.d, l*r^4*s.e, l*r^10*s.l, l*s.m, l*r^5*s.n⟩

set_option maxHeartbeats 1600000 in
private theorem weigh_raw (r l t c p q A B C D E K : R) :
    raw6 (r^7*t) (r^6*c) p q (l*r^4*A) (l*r^2*B) (l*r^12*C) (l*r^3*D) (l*r^8*E) (l*r^7*K) =
    weigh r l (raw6 t c (r^28*p) (r^21*q) A B C D E K) := by
  unfold weigh raw6
  congr 1 <;> ring

private theorem weigh_part (r l k c q : R) (s u : Six R) :
    part (r^6*c) q (weigh r l s) (weigh r k u) = l^2*k*r^18*part c (r^21*q) s u := by
  simp only [part,weigh]
  ring

private theorem weigh_six (r l c q : R) (s : Six R) :
    val6 (r^6*c) q (weigh r l s) = l^3*r^18*val6 c (r^21*q) s := by
  simp only [val6,weigh]
  ring

private theorem weigh_fourteen (r l k c q : R) (s : Six R) (x y z : R) :
    val14 (r^6*c) q (weigh r l s) (k*r^4*x) (k*r^5*y) (k*z) =
      l^2*k^2*r^18*val14 c (r^21*q) s x y z := by
  simp only [val14,weigh]
  ring

private theorem weigh_four (r d t c p q u v w : R) :
    red (r^7*t) (r^6*c) (3*p) (2*q) (d*(r^8*u)) (d*(r^7*v)) (d*(r^12*w)) =
      (d*r^9)^4*red t c (3*(r^28*p)) (2*(r^21*q)) u v w := by
  unfold red
  ring

def action (r : R) (x : R × R × R) : R × R × R :=
  (r^4*x.1,r^6*x.2.1,r^14*x.2.2)

set_option maxHeartbeats 1800000 in
theorem weigh_values (r d t c p q u v w : R) :
    values (r^7*t) (r^6*c) p q (d*(r^8*u)) (d*(r^7*v)) (d*(r^12*w)) =
      action (d*r^9) (values t c (r^28*p) (r^21*q) u v w) := by
  let l := d^2*r^12
  let k := d^5*r^42
  have h := weigh_raw r l t c p q (u^2) (v^2) (w^2) (2*u*v) (2*u*w) (2*v*w)
  have hx := weigh_raw r (d*r^4) t c p q u 0 0 v w 0
  have hy := weigh_raw r (d*r^5) t c p q 0 v 0 u 0 w
  have hz := weigh_raw r d t c p q 0 0 w 0 u v
  let U := d*(r^8*u)
  let V := d*(r^7*v)
  let W := d*(r^12*w)
  rw [show l*r^4*u^2=U^2 by unfold l U;ring,
    show l*r^2*v^2=V^2 by unfold l V;ring,
    show l*r^12*w^2=W^2 by unfold l W;ring,
    show l*r^3*(2*u*v)=2*U*V by unfold l U V;ring,
    show l*r^8*(2*u*w)=2*U*W by unfold l U W;ring,
    show l*r^7*(2*v*w)=2*V*W by unfold l V W;ring] at h
  simp only [mul_zero] at hx hy hz
  rw [show d*r^4*r^4*u=U by unfold U;ring,
    show d*r^4*r^3*v=V by unfold V;ring,
    show d*r^4*r^8*w=W by unfold W;ring] at hx
  rw [show d*r^5*r^2*v=V by unfold V;ring,
    show d*r^5*r^3*u=U by unfold U;ring,
    show d*r^5*r^7*w=W by unfold W;ring] at hy
  rw [show d*r^12*w=W by unfold W; ring,
    show d*r^8*u=U by unfold U;ring,show d*r^7*v=V by unfold V;ring] at hz
  change values (r^7*t) (r^6*c) p q U V W = _
  simp only [values,h,hx,hy,hz,weigh_part,weigh_six,action]
  rw [show l^2*(d*r^4)*r^18=k*r^4 by unfold l k;ring,
    show l^2*(d*r^5)*r^18=k*r^5 by unfold l k;ring,
    show l^2*d*r^18=k by unfold l k;ring,weigh_fourteen]
  have hf := weigh_four r d t c p q u v w
  change red _ _ _ _ U V W = _ at hf
  rw [hf,show l^3*r^18=(d*r^9)^6 by unfold l;ring,
    show l^2*k^2*r^18=(d*r^9)^14 by unfold l k;ring]

def first (t c d p : R) := p+2*t*d+c^7*d^2
def second (t c d q : R) := q-3*t^2*d-3*t*c^7*d^2-c^14*d^3

def shear (t c d : R) : M R :=
  !![1,c^6*d,-c^4*d*(3*t+2*c^7*d); 0,1,-c^5*d; 0,0,1]

private theorem shear_vec (t c d : R) (x : V R) :
    shear t c d *ᵥ x = ![x 0 + c^6*d*x 1 - c^4*d*(3*t+2*c^7*d)*x 2,x 1-c^5*d*x 2,x 2] := by
  ext i
  fin_cases i <;> simp [shear,mulVec,dotProduct,Fin.sum_univ_three] <;> ring

private theorem shear_inv (t c d : R) :
    shear (t+c^7*d) c (-d) * shear t c d = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear, Matrix.mul_apply,Fin.sum_univ_three]
  ring

private theorem shear_red (t c p q d : ℝ) (hc : c ≠ 0) (x : V ℝ) :
    red (t+c^7*d) c (3*first t c d p) (2*second t c d q) (x 0) (x 1) (x 2) =
      let y := shear (t+c^7*d) c (-d) *ᵥ x
      red t c (3*p) (2*q) (y 0) (y 1) (y 2) := by
  dsimp only
  apply mul_left_cancel₀ (pow_ne_zero 9 hc)
  rw [← form_change,← form_change,shear_vec]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,tail_cons,head_cons]
  unfold first second
  congr 1 <;> ring

variable {a b c : ℤ}

private theorem shift (s : Candidate a b c) (hc : c ≠ 0) (d : ℤ) :
    let y := shear s.t c d *ᵥ s.v
    values (s.t+c^7*d) c (first s.t c d s.p) (second s.t c d s.q) (y 0) (y 1) (y 2) =
      (s.f,s.g,s.h) := by
  let y := shear s.t c d *ᵥ s.v
  let t' := (s.t:ℝ)+c^7*(d:ℝ)
  let A := shear t' (c:ℝ) (-(d:ℝ))
  have hA : A.det = 1 := by simp [A,shear,det_fin_three]
  have hm : ∀ x : V ℝ, red ((s.t+c^7*d:ℤ):ℝ) c
      (3*((first s.t c d s.p:ℤ):ℝ)) (2*((second s.t c d s.q:ℤ):ℝ))
      (x 0) (x 1) (x 2) = -F ((s.N*A) *ᵥ x) := by
    intro x
    rw [← mulVec_mulVec,← s.shape]
    unfold first second
    push_cast
    exact shear_red _ _ _ _ _ (Int.cast_ne_zero.mpr hc) x
  have hy : liftV y = shear (s.t:ℝ) (c:ℝ) (d:ℝ) *ᵥ liftV s.v := by
    ext i
    fin_cases i <;> simp [y,shear_vec,liftV]
  have hw : (s.N*A) *ᵥ liftV y = s.w := by
    rw [hy,← mulVec_mulVec,mulVec_mulVec (liftV s.v) A _,show A*shear (s.t:ℝ) c d = 1 from
      shear_inv (s.t:ℝ) c d,one_mulVec]
    rfl
  have hd : (s.N*A).det = s.N.det := by rw [det_mul,hA,mul_one]
  apply on_model _ _ _ _ _ hm
  · change (s.f:ℝ) = - F ((s.N*A) *ᵥ liftV y)
    rw [hw]
    exact s.values.1
  · change 4*(s.g:ℝ) = -(s.N*A).det^2*H ((s.N*A) *ᵥ liftV y)
    rw [hd,hw]
    exact s.values.2.1
  · change 2304*(s.h:ℝ) = (s.N*A).det^6*J ((s.N*A) *ᵥ liftV y)
    rw [hd,hw]
    exact s.values.2.2

def prim (k u v w : R) : Prop := k*u ≠ 0 ∨ k*v ≠ 0 ∨ k*w ≠ 0

private theorem primitive (s : Candidate a b c) (k : R) (hk : k ≠ 0) :
    prim k (s.v 0) (s.v 1) (s.v 2) := by
  obtain ⟨x,y,h⟩ := s.primitive
  change volume s.v x y ^ 2 = 1 at h
  unfold prim
  by_contra! ht
  have he : k * ((volume s.v x y:ℤ) : R) = 0 := by
    simp [volume,det_fin_three]
    obtain ⟨h₀,h₁,h₂⟩ := ht
    linear_combination ((x 1:R)*y 2-(x 2:R)*y 1)*h₀ +
      ((x 2:R)*y 0-(x 0:R)*y 2)*h₁ + ((x 0:R)*y 1-(x 1:R)*y 0)*h₂
  apply hk
  have hh : ((volume s.v x y:ℤ):R)^2 = 1 := by simpa using congrArg (fun z : ℤ => (z:R)) h
  rw [← mul_one k,← hh,sq,← mul_assoc,he,zero_mul]

private theorem prim_shear (s : Candidate a b c) (k : R) (hk : k ≠ 0) (d : ℤ) :
    let y := shear s.t c d *ᵥ s.v
    prim k (y 0) (y 1) (y 2) := by
  have hp := primitive s k hk
  simp only [shear_vec,cons_val_zero,cons_val_one,cons_val_two,tail_cons,head_cons]
  push_cast
  unfold prim at *
  by_contra! ht
  obtain ⟨h₀,h₁,h₂⟩ := ht
  have hx : k * (s.v 1:R) = 0 := by linear_combination h₁ + (c:R)^5*d*h₂
  have hy : k * (s.v 0:R) = 0 := by
    linear_combination h₀ - (c:R)^6*d*hx + (c:R)^4*d*(3*s.t+2*(c:R)^7*d)*h₂
  exact hp.elim (· hy) (fun h => h.elim (· hx) (· h₂))

theorem shifted {n : ℕ} [NeZero n] (s : Candidate a b c) (hc : c ≠ 0)
    (k : ZMod n) (hk : k ≠ 0) (d : ZMod n) :
    ∃ u v w : ZMod n, prim k u v w ∧
      values ((s.t:ZMod n)+(c:ZMod n)^7*d) c (first s.t c d s.p) (second s.t c d s.q) u v w =
        ((s.f:ZMod n),(s.g:ZMod n),(s.h:ZMod n)) := by
  let j : ℤ := d.val
  have hj : (j:ZMod n) = d := by simp [j]
  let y := shear s.t c j *ᵥ s.v
  refine ⟨y 0,y 1,y 2,prim_shear s k hk j,?_⟩
  have hv := local_values (R:=ZMod n) _ _ _ _ _ _ _ _ _ _ (shift s hc j)
  unfold first second at hv ⊢
  push_cast at hv
  rw [hj] at hv
  exact hv

end FctCubeSeven.HK.Local

/-!
Exact finite square sieve for the Halberstadt and Kraus covariants.
The interval is represented by a nonnegative offset.  CRT joins and
the larger prime residue certificates only discard nonsquares.
The final test computes an integer square root.
-/
namespace FctCubeSeven.HK.Squares

def bit (b i : ℕ) : Bool := decide (b / 2^i % 2 = 1)

def residue (m : ℕ) (x : ℤ) : ℕ := (x % (m:ℤ)).toNat

def value (k : ℕ) : ℤ := (k:ℤ) - 34992

abbrev squareRule (p b : ℕ) : Prop :=
  ∀ (r : Fin p), bit b (r.val*r.val % p) = true

theorem square_sound {p b : ℕ} (hp : 0 < p) (hb : squareRule p b)
    {x : ℤ} (hx : IsSquare x) : bit b (residue p x) = true := by
  obtain ⟨u,rfl⟩ := hx
  have hpz : (p:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne'
  have hpos := Int.emod_nonneg u hpz
  have hr : residue p u < p := by
    unfold residue
    exact (Int.toNat_lt_toNat (by exact_mod_cast hp)).mpr
      (Int.emod_lt_of_pos u (by exact_mod_cast hp))
  have hs : ((residue p u):ℤ) = u % (p:ℤ) := Int.toNat_of_nonneg hpos
  have hc : ((residue p u * residue p u % p : ℕ):ℤ) = (u*u) % (p:ℤ) := by
    rw [Int.natCast_mod,Int.natCast_mul,hs,← Int.mul_emod]
  have he := congrArg Int.toNat hc
  simp only [Int.toNat_natCast] at he
  change bit b ((u*u % (p:ℤ)).toNat) = true
  rw [← he]
  exact hb ⟨residue p u,hr⟩

private theorem horner (f g h : ℤ) :
    relation f g h =
      ((h + (-66*f^2*g))*h + (-21*f*g^4 + 612*f^4*g^2 + 3888*f^7))*h +
      (g^7 + 938*f^3*g^5 + 9288*f^6*g^3 + 23328*f^9*g) := by
  unfold relation
  ring

private theorem relation_mod {p : ℕ} (f g : ℤ) {i j : ℕ} (h : i ≡ j [MOD p]) :
    residue p (relation f g (value i)) = residue p (relation f g (value j)) := by
  have hh : value i ≡ value j [ZMOD (p:ℤ)] :=
    (Int.natCast_modEq_iff.mpr h).sub_right 34992
  have hr := ((((hh.add_right (-66*f^2*g)).mul hh).add_right
    (-21*f*g^4 + 612*f^4*g^2 + 3888*f^7)).mul hh).add_right
    (g^7 + 938*f^3*g^5 + 9288*f^6*g^3 + 23328*f^9*g)
  rw [horner,horner]
  apply congrArg Int.toNat
  exact hr.eq

def localPass (p m : ℕ) (f g h : ℤ) : Bool :=
  bit m ((residue p f * p + residue p g)*p + residue p h)

def passes (p b : ℕ) (f g : ℤ) (r : ℕ) : Bool :=
  bit b (residue p (relation f g (value r)))

private theorem passes_mod {p b : ℕ} (f g : ℤ) {i j : ℕ} (h : i ≡ j [MOD p]) :
    passes p b f g i = passes p b f g j := by
  unfold passes
  rw [relation_mod f g h]

def hints (m b p l : ℕ) (f g : ℤ) : List ℕ :=
  (List.range m).filter (fun r => localPass p l f g (value r) && passes m b f g r)

private theorem hints_sound {m b p l : ℕ} (hm : 0 < m) (hp : p ∣ m)
    (hb : squareRule m b) (f g : ℤ) (k : ℕ)
    (hs : IsSquare (relation f g (value k))) (hl : localPass p l f g (value k) = true) :
    k % m ∈ hints m b p l f g := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (Nat.mod_lt _ hm),Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
  · have he := (Nat.mod_modEq k m).of_dvd hp
    have hr : value (k % m) ≡ value k [ZMOD (p:ℤ)] :=
      (Int.natCast_modEq_iff.mpr he).sub_right 34992
    have hv : residue p (value (k % m)) = residue p (value k) :=
      congrArg Int.toNat hr.eq
    simpa only [localPass,hv] using hl
  · rw [passes_mod f g (Nat.mod_modEq k m)]
    exact square_sound hm hb hs

def hintsSquare (p b : ℕ) (f g : ℤ) : List ℕ :=
  (List.range p).filter (passes p b f g)

private theorem hintsSquare_sound {p b : ℕ} (hp : 0 < p) (hb : squareRule p b)
    (f g : ℤ) (k : ℕ) (hs : IsSquare (relation f g (value k))) :
    k % p ∈ hintsSquare p b f g :=
  List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ hp),
    (passes_mod f g (Nat.mod_modEq k p)).trans (square_sound hp hb hs)⟩

def combine (m n a b : ℕ) (xs ys : List ℕ) : List ℕ :=
  xs.flatMap (fun r => ys.map (fun s => (a*r+b*s) % (m*n)))

private theorem combine_sound {m n a b k : ℕ} {xs ys : List ℕ}
    (hc : m.Coprime n) (ham : a ≡ 1 [MOD m]) (han : a ≡ 0 [MOD n])
    (hbm : b ≡ 0 [MOD m]) (hbn : b ≡ 1 [MOD n]) (hx : k % m ∈ xs) (hy : k % n ∈ ys) :
    k % (m*n) ∈ combine m n a b xs ys := by
  apply List.mem_flatMap_of_mem hx
  apply List.mem_map.mpr
  refine ⟨k % n,hy,?_⟩
  have h1 : a*(k % m)+b*(k % n) ≡ k [MOD m] := by
    have h := (ham.mul_right (k % m)).add (hbm.mul_right (k % n))
    simp only [one_mul,zero_mul,add_zero] at h
    exact h.trans (Nat.mod_modEq _ _)
  have h2 : a*(k % m)+b*(k % n) ≡ k [MOD n] := by
    have h := (han.mul_right (k % m)).add (hbn.mul_right (k % n))
    simp only [one_mul,zero_mul,zero_add] at h
    exact h.trans (Nat.mod_modEq _ _)
  exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h1,h2⟩

structure Locals where
  m8 : ℕ
  m9 : ℕ
  m5 : ℕ
  m7 : ℕ

def locally (L : Locals) (f g h : ℤ) : Prop :=
  localPass 8 L.m8 f g h = true ∧ localPass 9 L.m9 f g h = true ∧
  localPass 5 L.m5 f g h = true ∧ localPass 7 L.m7 f g h = true

def residues (L : Locals) (f g : ℤ) : List ℕ :=
  let s16 := hints 16 531 8 L.m8 f g
  let s9 := hints 9 147 9 L.m9 f g
  let s5 := hints 5 19 5 L.m5 f g
  let s7 := hints 7 23 7 L.m7 f g
  let s11 := hintsSquare 11 571 f g
  let t := combine 16 9 81 64 s16 s9
  let u := combine 144 5 145 576 t s5
  let v := combine 720 7 721 4320 u s7
  combine 5040 11 25201 30240 v s11

private theorem residues_sound (L : Locals) (f g : ℤ) (k : ℕ)
    (hs : IsSquare (relation f g (value k))) (hl : locally L f g (value k)) :
    k % 55440 ∈ residues L f g := by
  have h16 := hints_sound (m := 16) (b := 531) (by decide) (by decide : 8 ∣ 16)
    (by decide +kernel : squareRule 16 531) f g k hs hl.1
  have h9 := hints_sound (m := 9) (b := 147) (by decide) (by decide : 9 ∣ 9)
    (by decide +kernel : squareRule 9 147) f g k hs hl.2.1
  have h5 := hints_sound (m := 5) (b := 19) (by decide) (by decide : 5 ∣ 5)
    (by decide +kernel : squareRule 5 19) f g k hs hl.2.2.1
  have h7 := hints_sound (m := 7) (b := 23) (by decide) (by decide : 7 ∣ 7)
    (by decide +kernel : squareRule 7 23) f g k hs hl.2.2.2
  have h11 := hintsSquare_sound (by decide) (by decide +kernel : squareRule 11 571) f g k hs
  have ht := combine_sound (m := 16) (n := 9) (a := 81) (b := 64)
    (by decide) (by decide) (by decide) (by decide) (by decide) h16 h9
  have hu := combine_sound (m := 144) (n := 5) (a := 145) (b := 576)
    (by decide) (by decide) (by decide) (by decide) (by decide) ht h5
  have hv := combine_sound (m := 720) (n := 7) (a := 721) (b := 4320)
    (by decide) (by decide) (by decide) (by decide) (by decide) hu h7
  exact combine_sound (m := 5040) (n := 11) (a := 25201) (b := 30240)
    (by decide) (by decide) (by decide) (by decide) (by decide) hv h11

def spread (xs : List ℕ) : List ℕ :=
  xs.flatMap (fun r => if r + 55440 < 69985 then [r,r+55440] else [r])

private theorem spread_sound {xs : List ℕ} {k : ℕ} (hk : k < 69985) (hm : k % 55440 ∈ xs) :
    k ∈ spread xs := by
  apply List.mem_flatMap_of_mem hm
  by_cases h : k < 55440
  · rw [Nat.mod_eq_of_lt h]
    split <;> simp
  · have he : k % 55440 = k - 55440 := by omega
    have hsum : k % 55440 + 55440 = k := by omega
    simp [hsum,hk]

def qrTail : List (ℕ × ℕ) :=
  [(13,5659),(17,107287),(19,199411),(23,340831),(29,332473075),(31,303908791),
   (37,96068509339),(41,1870503675703),(43,3678700564051),(47,4626135339999)]

def validate (f g : ℤ) (ts : List ℕ) : Bool :=
  (qrTail.zip ts).all (fun (rule,t) =>
    (List.range rule.1).all (fun r => !passes rule.1 rule.2 f g r || bit t r))

def accepts (ts : List ℕ) (k : ℕ) : Bool :=
  (qrTail.zip ts).all (fun (rule,t) => bit t (k % rule.1))

private theorem zip_left {α β : Type} {xs : List α} {ys : List β} {a : α} {b : β}
    (h : (a,b) ∈ xs.zip ys) : a ∈ xs := by
  induction xs generalizing ys with
  | nil => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      rcases List.mem_cons.mp h with e | h
      · exact List.mem_cons.mpr (Or.inl (congrArg Prod.fst e))
      · exact List.mem_cons.mpr (Or.inr (ih h))

private theorem tail_sound (rule : ℕ × ℕ) (hr : rule ∈ qrTail) :
    0 < rule.1 ∧ squareRule rule.1 rule.2 := by
  simp only [qrTail,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h <;> subst rule <;> decide +kernel

private theorem accepts_sound (f g : ℤ) (ts : List ℕ) (k : ℕ)
    (hs : IsSquare (relation f g (value k))) (ht : validate f g ts = true) :
    accepts ts k = true := by
  apply List.all_eq_true.mpr
  rintro ⟨rule,t⟩ hpair
  obtain ⟨hp,hb⟩ := tail_sound rule (zip_left hpair)
  have hcheck := List.all_eq_true.mp ht _ hpair
  have hk := List.all_eq_true.mp hcheck (k % rule.1) (List.mem_range.mpr (Nat.mod_lt _ hp))
  have hp0 : passes rule.1 rule.2 f g (k % rule.1) = true :=
    (passes_mod f g (Nat.mod_modEq k rule.1)).trans (square_sound hp hb hs)
  simpa [hp0] using hk

def isSquareExact (x : ℤ) : Bool := decide (Int.sqrt x * Int.sqrt x = x)

private theorem isSquareExact_sound {x : ℤ} (h : IsSquare x) : isSquareExact x = true := by
  obtain ⟨y,hy⟩ := h
  exact decide_eq_true (Int.exists_mul_self x |>.mp ⟨y,hy.symm⟩)

def output (f g : ℤ) (ts : List ℕ) (r : List ℕ) : List ℤ :=
  ((spread r).filter (fun k => accepts ts k && isSquareExact (relation f g (value k)))).map value

def checked (L : Locals) (f g : ℤ) (ts : List ℕ) (ys : List ℤ) : Bool :=
  let r := residues L f g
  (r.isEmpty || validate f g ts) && (output f g ts r == ys)

theorem complete (L : Locals) (f g h : ℤ) (ts : List ℕ) (ys : List ℤ)
    (hc : checked L f g ts ys = true) (hh : |h| ≤ 34992)
    (hs : IsSquare (relation f g h)) (hl : locally L f g h) :
    h ∈ ys := by
  let k := (h + 34992).toNat
  have h0 : 0 ≤ h + 34992 := by have := (abs_le.mp hh).1; omega
  have hv : value k = h := by simp [value,k,Int.toNat_of_nonneg h0]
  have hk : k < 69985 := by
    have := (abs_le.mp hh).2
    dsimp [k]
    omega
  have hs' : IsSquare (relation f g (value k)) := hv.symm ▸ hs
  have hm := residues_sound L f g k hs' (hv.symm ▸ hl)
  have hne : (residues L f g).isEmpty = false := by
    cases he : residues L f g with
    | nil => simp [he] at hm
    | cons a l => rfl
  have hc' := Bool.and_eq_true_iff.mp hc
  have hc1 : validate f g ts = true := by
    have := hc'.1
    change ((residues L f g).isEmpty || validate f g ts) = true at this
    simpa only [hne,Bool.false_or] using this
  have hc2 : output f g ts (residues L f g) = ys := by simpa using hc'.2
  rw [← hc2,← hv]
  apply List.mem_map.mpr
  exact ⟨k,List.mem_filter.mpr ⟨spread_sound hk hm,Bool.and_eq_true_iff.mpr
    ⟨accepts_sound f g ts k hs' hc1,isSquareExact_sound hs'⟩⟩,rfl⟩


structure Row where
  masks : List ℕ
  hits : List ℤ

def run (L : Locals) (f : ℤ) : ℤ → List Row → Bool
  | _, [] => true
  | g, r :: rs => checked L f g r.masks r.hits && run L f (g+1) rs

private theorem run_unsplit (L : Locals) (f g : ℤ) (xs ys : List Row) :
    run L f g (xs ++ ys) =
      (run L f g xs && run L f (g + (xs.length:ℤ)) ys) := by
  induction xs generalizing g with
  | nil => simp [run]
  | cons r rs ih =>
    simp only [List.cons_append,run,ih,List.length_cons,Int.natCast_succ]
    rw [show g+1+(rs.length:ℤ) = g+((rs.length:ℤ)+1) by ring]
    exact (Bool.and_assoc _ _ _).symm

theorem run_append {L : Locals} {f g : ℤ} {xs ys : List Row}
    (hx : run L f g xs = true) (hy : run L f (g + (xs.length:ℤ)) ys = true) :
    run L f g (xs ++ ys) = true := by rw [run_unsplit,hx,hy]; rfl

theorem run_at (L : Locals) (f g : ℤ) (xs : List Row) (j : ℕ) (hj : j < xs.length)
    (hr : run L f g xs = true) :
    checked L f (g+(j:ℤ)) xs[j].masks xs[j].hits = true := by
  induction xs generalizing g j with
  | nil => simp at hj
  | cons r rs ih =>
    have h : (checked L f g r.masks r.hits && run L f (g+1) rs) = true := hr
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    cases j with
    | zero => simpa using h1
    | succ j =>
      have hlt : j < rs.length := Nat.lt_of_succ_lt_succ hj
      have he := ih (g:=g+1) (j:=j) hlt h2
      rw [show g+1+(j:ℤ) = g+(j.succ:ℤ) by push_cast; ring] at he
      exact he

end FctCubeSeven.HK.Squares

/-!
Exclusion of every rational flex of the integral quartic by the
rational cyclic subgroup obstruction. For real coefficients the
Klein flexes are just the coordinate triangle and its three real
reflected vertices. The covectors at any such vertex yield a
rational parameter at the distinguished point of the Frey model.
Source: Poonen, Schaefer and Stoll, sections 6 and 7; the derivative
product and its descent are the argument here.
-/
namespace FctCubeSeven.HK
open Matrix Octic Octic.Pull
open Octic.Flex (jacobian grad4 grad6 grad14 d row d_ne klein_row phi6_row phi14_row
  scale4 scale6 IsParam param_of_point Above)

private theorem flex_coord (x y z : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hf : klein x y z = 0) (hg : phi6 x y z = 0) :
    ∃ t : ℝ, t^3+t^2-2*t-1 = 0 ∧ y=t*x ∧ z=(1-t^2)*x := by
  let u := x/y
  let r := x^3/(y^2*z)
  let a := r/y
  have hu : u ≠ 0 := div_ne_zero hx hy
  have hr : r ≠ 0 := div_ne_zero (pow_ne_zero _ hx) (mul_ne_zero (pow_ne_zero _ hy) hz)
  have hu1 : r*u=a*x := by dsimp [a,u]; field_simp
  have hr1 : r=a*y := by dsimp [a]; field_simp
  have hz1 : u^3=a*z := by dsimp [a,r,u]; field_simp
  have h4 : klein (r*u) r (u^3) = 0 := by
    rw [hu1,hz1,show klein (a*x) r (a*z) = klein (a*x) (a*y) (a*z) from
      congrArg (fun v => klein (a*x) v (a*z)) hr1, scale4,hf,mul_zero]
  have h6 : phi6 (r*u) r (u^3) = 0 := by
    rw [hu1,hz1,show phi6 (a*x) r (a*z) = phi6 (a*x) (a*y) (a*z) from
      congrArg (fun v => phi6 (a*x) v (a*z)) hr1, scale6,hg,mul_zero]
  have he : u^7 = -(r^2*(r+1)) := by
    apply mul_left_cancel₀ (mul_ne_zero hr (pow_ne_zero 3 hu))
    unfold klein at h4
    linear_combination h4
  have hm : r^3-5*r^2-8*r-1 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 5 hr) hu)
    unfold phi6 at h6
    linear_combination (r*u^8+u*(r^5-6*r^4-r^3))*he-h6
  let t := (3*r^2-17*r-15)/7
  have ht : t^3+t^2-2*t-1 = 0 := by
    unfold t
    linear_combination ((27*r^3-324*r^2+855*r+673)/343)*hm
  have hrt : r=6-2*t-3*t^2 := by
    unfold t
    linear_combination ((27*r-171)/49)*hm
  have h1 : r*t^2*(1-t^2)=1 := by
    rw [hrt]
    linear_combination (3*t^3-t^2-2*t+1)*ht
  have h2 : u*t=1 := by
    apply (show Odd (7:ℕ) from ⟨3,rfl⟩).strictMono_pow.injective
    change (u*t)^7=(1:ℝ)^7
    rw [mul_pow,he,one_pow,hrt]
    linear_combination
      (27*t^10+27*t^9-108*t^8-31*t^7+126*t^6-56*t^5+25*t^4-11*t^3+5*t^2-2*t+1)*ht
  have hy' : y=t*x := by
    unfold u at h2
    field_simp at h2
    linear_combination -h2
  refine ⟨t,ht,hy',?_⟩
  unfold r at h1
  field_simp at h1
  rw [hy'] at h1
  have ht0 : t ≠ 0 := by intro h; rw [h,mul_zero] at h2; norm_num at h2
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ht0) (pow_ne_zero 2 hx))
  linear_combination -h1

private noncomputable def triform (x y z : ℝ) (Q : V ℝ) :=
  let m := jacobian 1 x y z *ᵥ Q
  m 0 * m 1 * m 2

set_option maxHeartbeats 2800000 in
private theorem reflected (x t : ℝ) (ht : t^3+t^2-2*t-1 = 0) (Q : V ℝ) :
    triform x (t*x) ((1-t^2)*x) Q = 14*x^21*d t^18*
      (row t (Q 0) (Q 1) (Q 2)*row t (Q 2) (Q 0) (Q 1)*row t (Q 1) (Q 2) (Q 0)) := by

  have h40 : grad4 x (t*x) ((1-t^2)*x) = 1*x^3*d t^2*(t) := by
    unfold grad4 d
    linear_combination (x^3*(-t^3 + 3*t - 1))*ht
  have h41 : grad4 (t*x) ((1-t^2)*x) x = 1*x^3*d t^2*(1 - t^2) := by
    unfold grad4 d
    linear_combination (x^3*(t^3 - 3*t^2 - 2*t + 3))*ht
  have h42 : grad4 ((1-t^2)*x) x (t*x) = 1*x^3*d t^2*(1) := by
    unfold grad4 d
    linear_combination (x^3*(2*t + 1))*ht
  have h60 : grad6 x (t*x) ((1-t^2)*x) = 1*x^5*d t^4*(1 - t^2) := by
    unfold grad6 d
    linear_combination (x^5*(t^7 - 5*t^6 + 4*t^5 + 11*t^4 - 15*t^3 - 18*t^2 + 10*t + 11))*ht
  have h61 : grad6 (t*x) ((1-t^2)*x) x = 1*x^5*d t^4*(1) := by
    unfold grad6 d
    linear_combination (x^5*(-t^7 + t^6 + t^5 + 4*t^4 - 9*t^3 - 12*t^2 + 12*t + 15))*ht
  have h62 : grad6 ((1-t^2)*x) x (t*x) = 1*x^5*d t^4*(t) := by
    unfold grad6 d
    linear_combination (x^5*(4*t^6 - 10*t^4 - 6*t^3 + 15*t^2 + 13*t - 1))*ht
  have h140 : grad14 x (t*x) ((1-t^2)*x) = 14*x^13*d t^12*(1) := by
    unfold grad14 d
    linear_combination (x^13*(-14*t^21 + 250*t^20 - 616*t^19 - 262*t^18 + 4884*t^17 - 9676*t^16 - 14054*t^15 + 65604*t^14 + 12664*t^13 - 229964*t^12 + 24442*t^11 + 538168*t^10 - 59982*t^9 - 895350*t^8 - 35294*t^7 + 1033836*t^6 + 290108*t^5 - 726388*t^4 - 425454*t^3 + 195124*t^2 + 231974*t + 57204))*ht
  have h141 : grad14 (t*x) ((1-t^2)*x) x = 14*x^13*d t^12*(t) := by
    unfold grad14 d
    linear_combination (x^13*(-14*t^22 + 182*t^21 - 798*t^20 + 566*t^19 + 6874*t^18 - 14432*t^17 - 23990*t^16 + 82368*t^15 + 40272*t^14 - 267540*t^13 - 23376*t^12 + 593740*t^11 - 4264*t^10 - 952346*t^9 - 78998*t^8 + 1074006*t^7 + 310716*t^6 - 745686*t^5 - 429212*t^4 + 201594*t^3 + 231164*t^2 + 56094*t + 284))*ht
  have h142 : grad14 ((1-t^2)*x) x (t*x) = 14*x^13*d t^12*(1 - t^2) := by
    unfold grad14 d
    linear_combination (x^13*(-168*t^22 + 924*t^21 - 476*t^20 - 7378*t^19 + 13752*t^18 + 24360*t^17 - 85376*t^16 - 36200*t^15 + 308966*t^14 + 406*t^13 - 776412*t^12 + 72084*t^11 + 1429134*t^10 - 17162*t^9 - 1914782*t^8 - 323204*t^7 + 1748628*t^6 + 708274*t^5 - 918104*t^4 - 653100*t^3 + 137884*t^2 + 231030*t + 57204))*ht
  simp [Flex.row,triform,jacobian,mulVec,dotProduct,Fin.sum_univ_three,h40,h41,h42,h60,h61,h62,h140,h141,h142]
  ring

private theorem axis (x y z : ℝ) (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hf : klein x y z = 0) (hp : x=0 ∨ y=0 ∨ z=0) (Q : V ℝ) :
    phi14 x y z ≠ 0 ∧ triform x y z Q ^ 2 =
      196 * phi14 x y z ^ 3 * (Q 0 * Q 1 * Q 2) ^ 2 := by
  have hs : x = 0 ∧ y = 0 ∨ x = 0 ∧ z = 0 ∨ y = 0 ∧ z = 0 := by
    rcases hp with hx|hy|hz
    · simp [klein,hx] at hf
      exact hf.elim (fun he => .inl ⟨hx,he⟩) (fun he => .inr (.inl ⟨hx,he⟩))
    · simp [klein,hy] at hf
      grind
    · simp [klein,hz] at hf
      grind
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [phi14,triform,jacobian,mulVec,dotProduct,Fin.sum_univ_three,grad4,grad6,grad14] at hn ⊢ <;>
    exact ⟨hn,by ring⟩

private theorem flex_parameter (x y z : ℝ) (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hf : klein x y z = 0) (hg : phi6 x y z = 0) (Q : V ℝ) (j : ℝ) (hQ : Above Q j) :
    phi14 x y z ≠ 0 ∧ ∃ u : ℝ, IsParam j u ∧
      u * (4 * phi14 x y z ^ 3 * H Q) = triform x y z Q ^ 2 := by
  by_cases hp : x=0 ∨ y=0 ∨ z=0
  · obtain ⟨hj,ht⟩ := axis x y z hn hf hp Q
    let u := 49 * (Q 0 * Q 1 * Q 2) ^ 2 / H Q
    have hu : u * H Q = 49 * (Q 0 * Q 1 * Q 2) ^ 2 := div_mul_cancel₀ _ hQ.six
    refine ⟨hj,u,param_of_point _ _ _ _ _ hQ.quartic hQ.six hQ.ratio hu,?_⟩
    rw [ht]
    linear_combination 4*phi14 x y z^3*hu
  push Not at hp
  obtain ⟨t,ht,rfl,rfl⟩ := flex_coord x y z hp.1 hp.2.1 hp.2.2 hf hg
  have hd := d_ne t ht
  have hx := hp.1
  have hw : phi14 x (t*x) ((1-t^2)*x) = d t^14*x^14 := by
    simpa [Flex.row,show phi14 x 0 0=x^14 by simp [phi14]] using phi14_row t ht x 0 0
  let X := row t (Q 0) (Q 1) (Q 2)
  let Y := row t (Q 2) (Q 0) (Q 1)
  let Z := row t (Q 1) (Q 2) (Q 0)
  have h4 : klein X Y Z = 0 := by
    unfold X Y Z
    rw [klein_row t ht,hQ.quartic,mul_zero]
  have h6 : phi6 X Y Z = d t ^ 6 * H Q := phi6_row t ht _ _ _
  have h14 : phi14 X Y Z = d t ^ 14 * J Q := phi14_row t ht _ _ _
  have h6' : phi6 X Y Z ≠ 0 := h6 ▸ mul_ne_zero (pow_ne_zero _ hd) hQ.six
  have h14' : phi14 X Y Z ^3 = j * phi6 X Y Z ^7 := by
    rw [h14,h6,mul_pow,show J Q ^3=j*H Q^7 from hQ.ratio]
    ring
  let u := 49*(X*Y*Z)^2 / phi6 X Y Z
  have hu : u * phi6 X Y Z = 49*(X*Y*Z)^2 := div_mul_cancel₀ _ h6'
  refine ⟨by rw [hw]; exact mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ hx),
    u,param_of_point _ _ _ _ _ h4 h6' h14' hu,?_⟩
  rw [hw,reflected x t ht Q]
  rw [h6] at hu
  change u * (4 * (d t ^ 14*x^14)^3 * H Q) = (14*x^21*d t^18*(X*Y*Z))^2
  linear_combination (4*d t^36*x^42)*hu

private theorem marked_values (t c p q : ℤ) :
    Local.values t c p q 1 0 0 = (0,c,t^2-c^7*p) := by
  simp [Local.values,Local.val6,Local.val14,Local.part,raw6,red]
  ring


variable {a b c : ℤ}

private noncomputable def distinguished (s : Candidate a b c) :=
  s.N *ᵥ (Pi.single 0 1 : V ℝ)

private theorem marked_flex (s : Candidate a b c) (hs : Signed a b c) :
    Above (distinguished s) (invj b c : ℝ) ∧
    -(4*(c:ℝ)) = s.N.det^2*H (distinguished s) := by
  let e : V ℤ := Pi.single 0 1
  obtain ⟨f,g,h,hf,hg,hh⟩ := integral_values s.t c s.p s.q s.N s.shape e
  have he : (fun i => (e i : ℝ)) = (Pi.single 0 1 : V ℝ) := by
    ext i
    simp [e,Pi.single_apply]
  have hv := Local.on_model s.t c s.p s.q s.N s.shape e f g h hf hg hh
  have hb : s.t^2-c^7*s.p = -b := by
    have h0 : 3*b = -3*s.t^2+c^7*(3*s.p) := s.first
    apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
    linear_combination h0
  simp [e,marked_values,hb] at hv
  obtain ⟨rfl,rfl,rfl⟩ := hv
  rw [he] at hf hg hh
  simp only [Int.cast_zero,eq_neg_iff_add_eq_zero,zero_add] at hf
  rw [Int.cast_neg] at hh
  let Q := distinguished s
  have hF : F Q = 0 := hf
  have hH : -(4*(c:ℝ)) = s.N.det^2 * H Q := by
    change 4*(c:ℝ) = -s.N.det^2 * H Q at hg
    linear_combination -hg
  have hJ : -2304*(b:ℝ) = s.N.det^6 * J Q := by
    change 2304* -(b:ℝ) = s.N.det^6 * J Q at hh
    linear_combination hh
  have hc : (c:ℝ) ≠ 0 := by
    have hc' := hs.2.2.1
    exact_mod_cast (show c ≠ 0 by omega)
  have hd : s.N.det ≠ 0 := by
    intro h
    have he' := s.determinant
    rw [h] at he'
    norm_num at he'
  have hQ : H Q ≠ 0 := by
    intro h
    rw [h,mul_zero] at hH
    exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) hc) hH
  have hInv := invj_facts hs
  refine ⟨⟨hF,hQ,?_,by exact_mod_cast hInv.1,by exact_mod_cast hInv.2.1⟩,hH⟩
  change J Q ^ 3 = (invj b c : ℝ) * H Q ^ 7
  unfold invj
  push_cast
  rw [div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ hc)]
  apply mul_left_cancel₀ (pow_ne_zero 18 hd)
  calc
    _ = (s.N.det^6 * J Q)^3 * (c:ℝ)^7 := by ring
    _ = 1728 * (b:ℝ)^3 * 432 * (-(4*(c:ℝ)))^7 := by rw [←hJ]; ring
    _ = _ := by rw [hH,←s.determinant]; ring

private theorem triform_rat (s : Candidate a b c) (v : V ℤ) :
    let w := s.N *ᵥ liftV v
    ∃ r : ℚ, (r:ℝ) = s.N.det^8 *
      triform (w 0) (w 1) (w 2) (distinguished s) := by
  intro w
  obtain ⟨B,hB⟩ := rational_gradient s.N (integral_values s.t c s.p s.q s.N s.shape) v
  have h (i : Fin 3) : (B i 0:ℝ) = ![(1:ℝ),s.N.det^2,s.N.det^6] i *
      (jacobian 1 (w 0) (w 1) (w 2) *ᵥ distinguished s) i := by
    change (base B : M ℝ).col 0 i = _
    rw [←mulVec_single_one,hB,←mulVec_mulVec,←mulVec_mulVec,mulVec_diagonal]
    rfl
  refine ⟨B 0 0 * B 1 0 * B 2 0,?_⟩
  push_cast
  rw [h 0,h 1,h 2]
  simp [triform]
  ring

theorem Candidate.no_flex_any (s : Candidate a b c) (hs : Signed a b c) (v : V ℤ)
    (hf : F (s.N *ᵥ liftV v) = 0) (hg : H (s.N *ᵥ liftV v) = 0) : v = 0 := by
  by_contra hv0
  let w := s.N *ᵥ liftV v
  obtain ⟨_,_,k,_,_,hk⟩ := integral_values s.t c s.p s.q s.N s.shape v
  change 2304*(k:ℝ) = s.N.det^6 * J w at hk
  have hd : s.N.det ≠ 0 := by
    intro h
    have he := s.determinant
    rw [h] at he
    norm_num at he
  have hn : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 := by
    by_contra! h0
    have hw : w = 0 := by
      ext i
      fin_cases i
      · exact h0.1
      · exact h0.2.1
      · exact h0.2.2
    have hu := congrArg (fun r => s.N⁻¹ *ᵥ r) hw
    dsimp only [w] at hu
    rw [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),one_mulVec,mulVec_zero] at hu
    apply hv0
    ext i
    have he := congrFun hu i
    change (v i : ℝ) = 0 at he
    change v i = 0
    exact_mod_cast he
  obtain ⟨hQ,hH⟩ := marked_flex s hs
  obtain ⟨hj,u,hu,htr⟩ := flex_parameter _ _ _ hn hf hg _ _ hQ
  obtain ⟨r,hr⟩ := triform_rat s v
  let b0 : ℚ := (2304*(k:ℚ))^3 * (-(4*(c:ℚ)))
  have h0 : (b0:ℝ) = (s.N.det^6 * J w)^3 * (s.N.det^2 * H (distinguished s)) := by
    unfold b0
    push_cast
    rw [hk,hH]
  have he : ((108 * r^2 / b0 : ℚ):ℝ) = u := by
    push_cast
    rw [div_eq_iff (show (b0:ℝ) ≠ 0 by
      rw [h0]
      exact mul_ne_zero (pow_ne_zero 3 (mul_ne_zero (pow_ne_zero _ hd) hj))
        (mul_ne_zero (pow_ne_zero _ hd) hQ.six)),hr,h0]
    change u * (4 * J w ^ 3 * H (distinguished s)) = _ at htr
    rw [mul_pow,←htr]
    linear_combination -u * s.N.det^16 * J w^3 * H (distinguished s) * s.determinant
  apply no_root hs (108*r^2/b0)
  rw [Polynomial.IsRoot,eval_poly,sub_eq_zero]
  rw [←he] at hu
  unfold IsParam invj at hu
  exact_mod_cast hu

theorem Candidate.no_flex (s : Candidate a b c) (hs : Signed a b c) :
    ¬ (s.f=0 ∧ s.g=0) := by
  rintro ⟨hf,hg⟩
  have hd : s.N.det ≠ 0 := by
    intro h
    have he := s.determinant
    rw [h] at he
    norm_num at he
  have hv : (s.f:ℝ) = -F s.w ∧ 4*(s.g:ℝ) = -s.N.det^2*H s.w ∧
      2304*(s.h:ℝ) = s.N.det^6*J s.w := s.values
  have hf' : F s.w = 0 := by simpa [hf] using hv.1.symm
  have hg' : H s.w = 0 := by simpa [hg,hd] using hv.2.1.symm
  exact s.nonzero (s.no_flex_any hs s.v hf' hg')


/- Transport the integral model along any rational matrix certificate.
The distinguished first coordinate is marked before changing basis, so
the resulting rational point has the required value of the invariant. -/
theorem Candidate.model_point (s : Candidate a b c) (hs : Signed a b c)
    (i : Fin 10) (C : M ℚ) (m : ℚ) (hC : C.det ≠ 0) (hm : m ≠ 0)
    (he : ∀ r : V ℚ, let u := C *ᵥ r
      red (s.t:ℚ) c (3*s.p) (2*s.q) (u 0) (u 1) (u 2) = m*fi i r) :
    ∃ v : V ℚ, v ≠ 0 ∧ fi i v = 0 ∧ TwistJ i (v 0) (v 1) (v 2) = invj b c := by
  let N : M ℝ := s.N * base C
  have hc (r : V ℚ) : N *ᵥ incl r = s.N *ᵥ incl (C *ᵥ r) := by
    have h : (incl (C *ᵥ r) : V ℝ) = base C *ᵥ incl r :=
      funext ((algebraMap ℚ ℝ).map_mulVec C r)
    rw [h,mulVec_mulVec]
  have hd : N.det ≠ 0 := by
    have h1 : s.N.det ≠ 0 := by
      intro h
      have h0 := s.determinant
      rw [h] at h0
      norm_num at h0
    have h2 := (map_ne_zero_iff _ (algebraMap ℚ ℝ).injective).mpr hC
    rw [RingHom.map_det] at h2
    rw [show N = s.N * base C from rfl,det_mul]
    exact mul_ne_zero h1 h2
  have hm' : (m : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hm
  have ht : Compatible i N (-(m:ℝ))⁻¹ := by
    intro r
    rw [hc,inv_mul_eq_div,eq_div_iff (neg_ne_zero.mpr hm')]
    have hu := congrArg (fun q : ℚ => (q:ℝ)) (he r)
    have hw : ∀ u : V ℚ,
        ((red (s.t:ℚ) c (3*s.p) (2*s.q) (u 0) (u 1) (u 2) : ℚ) : ℝ) =
        red (s.t:ℝ) c (3*s.p) (2*s.q) (incl u 0) (incl u 1) (incl u 2) := by
      intro u
      simp [red,incl]
    rw [hw,s.shape,Rat.cast_mul] at hu
    linear_combination hu
  let v := C⁻¹ *ᵥ Pi.single 0 1
  have hv : C *ᵥ v = Pi.single 0 1 := by
    unfold v
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hC),one_mulVec]
  have hv0 : v ≠ 0 := by
    intro h
    rw [h,mulVec_zero] at hv
    have hh := congrFun hv 0
    simp at hh
  have hN : N *ᵥ incl v = distinguished s := by rw [hc,hv,incl_single]; rfl
  have hQ := (marked_flex s hs).1
  refine ⟨v,hv0,?_,?_⟩
  · have h := ht v
    rw [hN,show F (distinguished s) = 0 from hQ.quartic,mul_zero] at h
    exact Rat.cast_eq_zero.mp h
  apply Rat.cast_injective (α := ℝ)
  rw [twist_of_model i N _ hd (inv_ne_zero (neg_ne_zero.mpr hm')) ht v,
    hN,H,div_eq_iff (pow_ne_zero _ hQ.six)]
  exact hQ.ratio

theorem Candidate.known_of_model (s : Candidate a b c) (hs : Signed a b c)
    (i : Fin 10) (C : M ℚ) (m : ℚ) (hC : C.det ≠ 0) (hm : m ≠ 0)
    (he : ∀ r : V ℚ, let u := C *ᵥ r
      red (s.t:ℚ) c (3*s.p) (2*s.q) (u 0) (u 1) (u 2) = m*fi i r)
    (hlist : ∀ v : V ℚ, v ≠ 0 → fi i v = 0 →
      TwistJ i (v 0) (v 1) (v 2) = invj b c → KnownPoint i (v 0) (v 1) (v 2)) :
    IsListed (invj b c) := by
  obtain ⟨v,hv,hf,hj⟩ := s.model_point hs i C m hC hm he
  rw [←hj]
  exact listed_of_known (hlist v hv hf hj)

end FctCubeSeven.HK
