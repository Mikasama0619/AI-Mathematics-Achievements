import Conjectures.Goldbach.FctCube7.Pack0007
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic

section

/-!
A collision with the coordinate flex triangle is a branch point.
Using elementary symmetric functions and the alternating cubic,
the two collision signs force the quadratics over zero or the
quartic over 1728 respectively. The certificates are homogeneous
identities for the degree eight parameter in Poonen, Schaefer
and Stoll, section 7.
-/

namespace FctCubeSeven.Octic.Flex

variable {k : Type} [Field k]

private def disc (u v p : k) := u^2*v^2-4*v^3-4*u^3*p-27*p^2+18*u*v*p
private def first (u v p w : k) := -p*u+u^2*v-2*v^2-u*w
private def second (u v p w : k) :=
  -13*p^2-p*u^3+7*p*u*v+u^4*v-4*u^2*v^2+2*v^3+(p+u^3-2*u*v)*w

set_option maxHeartbeats 1000000 in
private theorem symmetric (x y z : k) :
    let u := x+y+z
    let v := x*y+y*z+z*x
    let p := x*y*z
    let w := (x-y)*(y-z)*(z-x)
    w^2 = disc u v p ∧ 2*klein x y z = first u v p w ∧
    2*phi6 x y z = second u v p w ∧ 2*cubic x y z = -13*p-2*u^3+9*u*v+w := by
  dsimp only
  unfold disc first second klein phi6 cubic
  refine ⟨?_,?_,?_,?_⟩ <;> ring

variable [CharZero k]

set_option maxHeartbeats 5000000 in
private theorem over_zero (u v p w h : k)
    (hw : w^2 = disc u v p) (hf : first u v p w = 0)
    (hh : 2*h = second u v p w) (hc : w = -p + 2*u^3 - 9*u*v) :
    h^2+245*h*p^2+2401*(p^2)^2 = 0 := by
  subst w
  unfold disc at hw
  unfold first at hf
  unfold second at hh
  have hA : -2*(u^4 - 5*u^2*v + v^2) = 0 := by linear_combination hf
  have hC : 4*(7*p^2 + u^6 - 9*u^4*v + 20*u^2*v^2 + v^3) = 0 := by linear_combination hw
  have hH : 2*(h + 7*p^2 - u^6 + 6*u^4*v - 7*u^2*v^2 - v^3) = 0 := by linear_combination hh
  apply mul_left_cancel₀ (show (8 : k) ≠ 0 by norm_num)
  rw [mul_zero]
  linear_combination
    (90*h*u^2 - 372*h*v + 784*p^2*u^2 - 4018*p^2*v - 56*u^2*v^3 + 238*v^4)*hA +
    (47*h + 539*p^2 + 49*u^2*v^2 - 112*v^3)*hC +
    (4*h + 294*p^2 + 98*u^2*v^2 - 462*v^3)*hH

set_option maxHeartbeats 5000000 in
private theorem over_special (u v p w h : k)
    (hw : w^2 = disc u v p) (hf : first u v p w = 0)
    (hh : 2*h = second u v p w) (hc : w = 27*p + 2*u^3 - 9*u*v) :
    (49*p^2)^4+14*(49*p^2)^3*h+63*(49*p^2)^2*h^2+70*(49*p^2)*h^3-7*h^4 = 0 := by
  subst w
  unfold disc at hw
  unfold first at hf
  unfold second at hh
  have hA : -2*(14*p*u + u^4 - 5*u^2*v + v^2) = 0 := by linear_combination hf
  have hC : 4*(189*p^2 + 28*p*u^3 - 126*p*u*v + u^6 - 9*u^4*v + 20*u^2*v^2 + v^3) = 0 := by linear_combination hw
  have hH : 2*(h - 7*p^2 - 14*p*u^3 + 28*p*u*v - u^6 + 6*u^4*v - 7*u^2*v^2 - v^3) = 0 := by linear_combination hh
  apply mul_left_cancel₀ (show (1840 : k) ≠ 0 by norm_num)
  rw [mul_zero]
  linear_combination
    (-330984*h^3*u^2 + 1343256*h^3*v + 3767792*h^2*p^2*u^2 - 230731424*h^2*p^2*v -
        15334060*h^2*p*u^3*v + 60975600*h^2*p*u*v^2 + 435778*h^2*u^2*v^3 - 1951736*h^2*v^4
        + 289835784*h*p^4*u^2 - 8424811864*h*p^4*v - 563093692*h*p^3*u^3*v +
        2295980652*h*p^3*u*v^2 - 60551428*h*p^2*u^2*v^3 + 1486065462*h*p^2*v^4 +
        90477128*h*p*u^3*v^4 - 372392860*h*p*u*v^5 + 5954454*h*u^2*v^6 - 24588702*h*v^7 +
        757659560*p^6*u^2 - 20480337920*p^6*v - 1302206360*p^5*u^3*v +
        4794364820*p^5*u*v^2 - 1425905880*p^4*u^2*v^3 + 36555225000*p^4*v^4 +
        2424961980*p^3*u^3*v^4 - 10214910440*p^3*u*v^5 + 163748200*p^2*u^2*v^6 -
        2584988630*p^2*v^7 - 155029140*p*u^3*v^7 + 662223240*p*u*v^8 - 3827880*u^2*v^9 +
        16268490*v^10)*hA +
    (-168712*h^3 + 2258172*h^2*p^2 + 2361968*h^2*p*u^3 - 12345886*h^2*p*u*v -
        171932*h^2*u^2*v^2 + 539213*h^2*v^3 + 1453144*h*p^4 + 1453144*h*p^3*u^3 -
        293129760*h*p^3*u*v - 405720*h*p^2*u^2*v^2 - 33663091*h*p^2*v^3 -
        12718804*h*p*u^3*v^3 + 68990404*h*p*u*v^4 + 172809*h*u^2*v^5 + 2817693*h*v^6 -
        704381370*p^5*u*v - 26218920*p^4*u^2*v^2 - 27899620*p^4*v^3 + 1239276150*p^3*u*v^4
        - 12653270*p^2*u^2*v^5 + 103086935*p^2*v^6 - 68901840*p*u*v^7 + 3349395*u^2*v^8 -
        7655760*v^9)*hC +
    (-6440*h^3 + 66883656*h^2*p^2 + 4723936*h^2*p*u^3 - 23529520*h^2*p*u*v - 343864*h^2*u^2*v^2
        + 1674240*h^2*v^3 - 246241464*h*p^4 + 2906288*h*p^3*u^3 - 31884692*h*p^3*u*v -
        811440*h*p^2*u^2*v^2 - 360466946*h*p^2*v^3 - 25437608*h*p*u^3*v^3 +
        123816504*h*p*u*v^4 + 345618*h*u^2*v^5 - 1355922*h*v^6 - 757659560*p^6 -
        106556380*p^5*u*v - 52437840*p^4*u^2*v^2 + 1527420160*p^4*v^3 + 53590320*p^3*u*v^4
        - 25306540*p^2*u^2*v^5 + 118345290*p^2*v^6 + 17225460*p*u*v^7 + 6698790*u^2*v^8 -
        31580010*v^9)*hH

private theorem exclude (u v p w h q j t : k)
    (hw : w^2 = disc u v p) (hf : first u v p w = 0)
    (hh : 2*h = second u v p w) (hc : 2*q = -13*p-2*u^3+9*u*v+w)
    (hn : h ≠ 0) (ht : t*h = 49*p^2) (he : IsParam j t)
    (hj0 : j ≠ 0) (hj1 : j ≠ 1728) : q^2 ≠ 49*p^2 := by
  unfold IsParam at he
  have htn : t ≠ 0 := by
    intro hx
    rw [hx] at he
    norm_num at he
  intro hx
  rw [show (49:k) = 7^2 by norm_num,←mul_pow] at hx
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with hq | hq
  · have hb := over_special u v p w h hw hf hh (by linear_combination 2*hq - hc)
    have hs : t^4+14*t^3+63*t^2+70*t-7 = 0 := by
      apply mul_right_cancel₀ (pow_ne_zero 4 hn)
      rw [zero_mul]
      calc
        _ = (t*h)^4+14*(t*h)^3*h+63*(t*h)^2*h^2+70*(t*h)*h^3-7*h^4 := by ring
        _ = 0 := by rw [ht]; exact hb
    apply hj1
    apply mul_right_cancel₀ htn
    calc
      j*t = (t^2+13*t+49)*(t^2+5*t+1)^3 := he.symm
      _ = 1728*t+(t^4+14*t^3+63*t^2+70*t-7)^2 := by ring
      _ = 1728*t := by rw [hs]; ring
  · have hb := over_zero u v p w h hw hf hh (by linear_combination 2*hq - hc)
    have hs : t^2+5*t+1 = 0 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hn)
      rw [zero_mul]
      linear_combination (t*h+49*p^2+5*h)*ht + hb
    exact mul_ne_zero hj0 htn (he.symm.trans (by rw [hs]; ring))

theorem away (x y z j : k) (hf : klein x y z = 0) (hh : phi6 x y z ≠ 0)
    (hj : phi14 x y z ^ 3 = j * phi6 x y z ^ 7) (hj0 : j ≠ 0) (hj1 : j ≠ 1728) :
    (cubic x y z)^2 ≠ 49*(x*y*z)^2 := by
  obtain ⟨hw,hf',hh',hc⟩ := symmetric x y z
  have ht := div_mul_cancel₀ (49*(x*y*z)^2) hh
  exact exclude _ _ _ _ _ _ _ _ hw (hf'.symm.trans (by rw [hf,mul_zero])) hh' hc
    hh ht (param_of_point x y z j _ hf hh hj ht) hj0 hj1

end FctCubeSeven.Octic.Flex

end

section

/-!
Linear algebra for the quartic covariants of Poonen, Schaefer
and Stoll, section 7. Quadratic polarization recovers the Hessian
without choosing coordinates in the coefficient field. A mixed
determinant recovers the first derivative of its determinant.
Neither formula requires an invertible Hessian.
-/
namespace FctCubeSeven.Octic.Pull

open Matrix
abbrev V (k : Type) := Fin 3 → k
abbrev M (k : Type) := Matrix (Fin 3) (Fin 3) k

variable {k : Type} [Field k]

def form (A : M k) (v : V k) := v ⬝ᵥ (A *ᵥ v)
def mixed (A B : M k) := trace (A.adjugate * B)
def six (A : M k) := -A.det / 54
def fourteen (A : M k) (b : V k) := -form A.adjugate b / 9
def mat (N A : M k) (d : k) := d • (Nᵀ * A * N)

theorem self_adjoint (N A : M k) (d : k) (hs : A.IsSymm) : (mat N A d).IsSymm := by
  apply IsSymm.smul
  unfold IsSymm
  rw [transpose_mul,transpose_mul,transpose_transpose,hs.eq,Matrix.mul_assoc]

theorem form_mat (N A : M k) (d : k) (v : V k) :
    form (mat N A d) v = d * form A (N *ᵥ v) := by
  unfold form mat
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul,← mulVec_mulVec,← mulVec_mulVec,
    dotProduct_transpose_mulVec,dotProduct_comm]

theorem adj (N A : M k) (d : k) :
    N * (mat N A d).adjugate * Nᵀ = (d^2*N.det^2) • A.adjugate := by
  unfold mat
  rw [adjugate_smul,adjugate_mul_distrib,adjugate_mul_distrib,mul_smul_comm,
    smul_mul_assoc,← Matrix.mul_assoc N N.adjugate,mul_adjugate,
    smul_mul_assoc,Matrix.one_mul,smul_mul_assoc,Matrix.mul_assoc,
    adjugate_mul,det_transpose,mul_smul_comm,Matrix.mul_one]
  norm_num [smul_smul,pow_two,mul_assoc]

theorem mixed_mat (N A B : M k) (d : k) :
    mixed (mat N A d) (mat N B d) = d^3*N.det^2 * mixed A B := by
  unfold mixed
  change trace ((mat N A d).adjugate * (d • (Nᵀ*B*N))) = _
  rw [mul_smul_comm,trace_smul,smul_eq_mul,← Matrix.mul_assoc,trace_mul_cycle,
    ← Matrix.mul_assoc,adj,smul_mul_assoc,trace_smul,smul_eq_mul]
  ring

theorem six_mat (N A : M k) (d : k) :
    six (mat N A d) = d^3*N.det^2 * six A := by
  unfold six mat
  rw [det_smul,Fintype.card_fin,det_mul,det_mul,det_transpose]
  ring

theorem fourteen_mat (N A : M k) (d : k) (v : V k) :
    fourteen (mat N A d) ((d^3*N.det^2) • (Nᵀ *ᵥ v)) =
    d^8*N.det^6 * fourteen A v := by
  unfold fourteen form
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul,dotProduct_comm _ (_ *ᵥ _),
    dotProduct_transpose_mulVec,mulVec_mulVec,mulVec_mulVec,adj,smul_mulVec,dotProduct_smul]
  simp only [smul_eq_mul]
  ring

theorem mat_sub (N A B : M k) (d : k) :
    mat N A d - mat N B d = mat N (A-B) d := by
  unfold mat
  rw [Matrix.mul_sub,Matrix.sub_mul,smul_sub]

variable [CharZero k]

def incl (t : V ℚ) : V k := fun i => (t i : k)
def base (A : M ℚ) : M k := A.map (algebraMap ℚ k)

theorem incl_add (v w : V ℚ) : (incl (v+w) : V k) = incl v + incl w := by
  ext i
  simp [incl]

theorem incl_sub (v w : V ℚ) : (incl (v-w) : V k) = incl v - incl w := by
  ext i
  simp [incl]

omit [CharZero k] in
theorem incl_single (i : Fin 3) : (incl (Pi.single i 1) : V k) = Pi.single i 1 := by
  ext j
  by_cases he : j = i <;> simp [incl,he]

omit [CharZero k] in
theorem ext_v {a b : V k} (h : ∀ t : V ℚ, incl t ⬝ᵥ a = incl t ⬝ᵥ b) : a = b := by
  ext i
  simpa only [incl_single,single_dotProduct,one_mul] using h (Pi.single i 1)

omit [CharZero k] in
private theorem pol (A : M k) (hs : A.IsSymm) (x y : V k) :
    form A (x+y) - form A x - form A y = 2 * (x ⬝ᵥ (A *ᵥ y)) := by
  simp only [form,mulVec_add,add_dotProduct,dotProduct_add]
  rw [hs.dotProduct_mulVec_comm (x := y) (y := x)]
  ring

theorem ext_m {A B : M k} (ha : A.IsSymm) (hb : B.IsSymm)
    (h : ∀ t : V ℚ, form A (incl t) = form B (incl t)) : A = B := by
  apply Matrix.ext_of_mulVec_single
  intro i
  apply ext_v
  intro t
  have he := h (t+Pi.single i 1)
  rw [incl_add] at he
  have hx := pol A ha (incl t) (incl (Pi.single i 1))
  rw [he,h,h,pol B hb,incl_single] at hx
  exact mul_left_cancel₀ (by norm_num : (2:k) ≠ 0) hx.symm

theorem base_sub (A B : M ℚ) : (base (A-B) : M k) = base A - base B := by
  ext
  simp [base]

theorem cast_dot (a b : V ℚ) :
    ((a ⬝ᵥ b : ℚ) : k) = incl a ⬝ᵥ incl b := by
  exact (algebraMap ℚ k).map_dotProduct a b

theorem cast_form (A : M ℚ) (t : V ℚ) :
    ((form A t : ℚ) : k) = form (base A) (incl t) := by
  unfold form
  rw [cast_dot]
  congr 1
  exact funext ((algebraMap ℚ k).map_mulVec A t)

private theorem cast_adj (A : M ℚ) :
    A.adjugate.map (algebraMap ℚ k) = (A.map (algebraMap ℚ k)).adjugate :=
  (algebraMap ℚ k).map_adjugate A

theorem cast_mixed (A B : M ℚ) :
    ((mixed A B : ℚ) : k) = mixed (base A) (base B) := by
  change algebraMap ℚ k (trace (A.adjugate * B)) = _
  rw [AddMonoidHom.map_trace,Matrix.map_mul,cast_adj]
  rfl

theorem cast_six (A : M ℚ) : ((six A : ℚ) : k) = six (base A) := by
  change algebraMap ℚ k (-A.det / 54) = _
  rw [map_div₀,map_neg,map_ofNat,RingHom.map_det]
  rfl

theorem cast_fourteen (A : M ℚ) (g : V ℚ) :
    ((fourteen A g : ℚ) : k) = fourteen (base A) (incl g) := by
  unfold fourteen
  push_cast
  rw [cast_form]
  unfold base
  rw [cast_adj]

end FctCubeSeven.Octic.Pull

end

section

/-!
The cubic invariant by polarization into fourth powers.
For three fourth powers of linear forms the contraction is
the fourth power of their determinant. Replacing one of the
three sums at a time shows this only depends on the quartic.
See Poonen, Schaefer and Stoll, section 7.
-/
namespace FctCubeSeven.Octic.Pull
open Matrix
variable {k : Type} [CommRing k]

def volume (u v w : V k) := (Matrix.of ![u,v,w]).det

def exterior (u v : V k) : V k :=
  ![u 1*v 2-u 2*v 1,u 2*v 0-u 0*v 2,u 0*v 1-u 1*v 0]

theorem expand (u v w : V k) : volume u v w = w ⬝ᵥ exterior u v := by
  rw [volume,det_fin_three]
  simp [dotProduct,exterior,Fin.sum_univ_three]
  ring

theorem rotate (u v w : V k) : volume u v w = volume v w u := by
  rw [expand,expand]
  simp [dotProduct,exterior,Fin.sum_univ_three]
  ring

theorem det_volume (N : M k) (u v w : V k) :
    volume (Nᵀ *ᵥ u) (Nᵀ *ᵥ v) (Nᵀ *ᵥ w) = volume u v w * N.det := by
  unfold volume
  rw [← det_mul]
  congr 1
  ext i j
  rw [mulVec_transpose,mulVec_transpose,mulVec_transpose]
  fin_cases i <;> rfl

structure Powers (k : Type) where
  coeff : Fin 15 → k
  row : Fin 15 → V k

def quart (p : Powers k) (x : V k) := ∑ i, p.coeff i*(p.row i ⬝ᵥ x)^4

def rescale (N : M k) (d : k) (p : Powers k) : Powers k :=
  ⟨fun i => d*p.coeff i, fun i => Nᵀ *ᵥ p.row i⟩

def contraction (p q r : Powers k) :=
  ∑ i, ∑ j, ∑ l, p.coeff i*q.coeff j*r.coeff l*volume (p.row i) (q.row j) (r.row l)^4

def cube (p : Powers k) := contraction p p p

theorem quart_rescale (N : M k) (d : k) (p : Powers k) (x : V k) :
    quart (rescale N d p) x = d * quart p (N *ᵥ x) := by
  unfold quart rescale
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp only
  rw [dotProduct_comm, dotProduct_transpose_mulVec,mul_assoc]

theorem cube_rescale (N : M k) (d : k) (p : Powers k) :
    cube (rescale N d p) = d^3*N.det^4 * cube p := by
  simp only [cube,contraction,rescale,det_volume,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  refine Finset.sum_congr rfl (fun l _ => ?_)
  ring

theorem cycle (p q r : Powers k) : contraction p q r = contraction q r p := by
  unfold contraction
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [rotate]
  ring

theorem contraction_eval (p q r : Powers k) : contraction p q r =
    ∑ i, ∑ j, p.coeff i*q.coeff j * quart r (exterior (p.row i) (q.row j)) := by
  simp only [contraction,quart,expand,Finset.mul_sum,mul_assoc]

theorem cube_ext {p q : Powers k} (h : ∀ x, quart p x = quart q x) :
    cube p = cube q := by
  have eq (a b : Powers k) : contraction a b p = contraction a b q := by
    simp only [contraction_eval,h]
  unfold cube
  rw [eq,cycle,eq,cycle,eq]

def weights (t : k) : Fin 5 → k :=
  ![(t-1)*(t-2)*(t-3)*(t-4),-4*t*(t-2)*(t-3)*(t-4),
    6*t*(t-1)*(t-3)*(t-4),-4*t*(t-1)*(t-2)*(t-4),t*(t-1)*(t-2)*(t-3)]

theorem interpolation (a b t : k) :
    24*(a+t*b)^4 = ∑ i : Fin 5, weights t i*(a+(i.val:k)*b)^4 := by
  simp [weights,Fin.sum_univ_succ]
  ring

theorem interpolate (p : Powers k) (x y : V k) (t : k) :
    24*quart p (x+t • y) =
      ∑ i : Fin 5, weights t i*quart p (x+(i.val:k) • y) := by
  simp only [quart,dotProduct_add,dotProduct_smul,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin 5))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_left_comm,interpolation,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

section
variable {K : Type} [Field K] [CharZero K]

theorem on_line {p q : Powers K} (x y : V K)
    (h : ∀ t : ℚ, quart p (x+(t:K) • y) = quart q (x+(t:K) • y)) (t : K) :
    quart p (x+t • y) = quart q (x+t • y) := by
  apply mul_left_cancel₀ (by norm_num : (24:K) ≠ 0)
  rw [interpolate,interpolate]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hi := h i.val
  push_cast at hi
  rw [hi]

theorem cube_rat {p q : Powers K}
    (h : ∀ v : V ℚ, quart p (incl v) = quart q (incl v)) : cube p = cube q := by
  apply cube_ext
  intro v
  have hx (x y z : K) : ![x,y,z] = ![0,y,z]+x • ![1,0,0] := by
    ext i
    fin_cases i <;> simp
  have hy (x y z : K) : ![x,y,z] = ![x,0,z]+y • ![0,1,0] := by
    ext i
    fin_cases i <;> simp
  have hz (x y z : K) : ![x,y,z] = ![x,y,0]+z • ![0,0,1] := by
    ext i
    fin_cases i <;> simp
  have ev : v = ![v 0,v 1,v 2] := by
    ext i
    fin_cases i <;> rfl
  rw [ev,hx]
  apply on_line
  intro x
  rw [← hx,hy]
  apply on_line
  intro y
  rw [← hy,hz]
  apply on_line
  intro z
  rw [← hz]
  have he : (![(x:K),(y:K),(z:K)] : V K) = incl ![x,y,z] := by
    ext i
    fin_cases i <;> rfl
  rw [he,h]

end
end FctCubeSeven.Octic.Pull

end

section

/-!
Poonen, Schaefer and Stoll, Table 3. Reduced fractions for j divided by
1728, in curve order. The rational expression at a cusp evaluates to
zero in this field. The signed equation has nonzero z, so this convention
does not add a primitive solution.
-/
namespace FctCubeSeven

def Ratios : List (ℤ × ℕ) :=
  [(-23769846831649063249, 5636430719914752),
   (-2401, 10368), (-39934705050538129, 4878362724257325312),
   (-30526075007211889, 178846717571712),
   (0, 1), (-64000, 9),
   (2197, 81), (12167, 17496), (912673, 648), (343, 243),
   (1, 1), (794537372728, 235260548044817),
   (-1, 8), (2827145944, 4902227890625), (-443688652450511, 410338673),
   (-8, 1), (47115753283486929654647, 61177882701934324623816),
   (8, 9), (2136119224668486943257, 126521958545506730696),
   (-4913, 128), (-389017, 294912)]

def IsListed (j : ℚ) : Prop :=
  ∃ t ∈ Ratios, j = (1728 : ℚ) * t.1 / t.2

def PrimitiveTable : List (ℕ × ℤ × ℤ) :=
  [(71, -17, 2), (2213459, 1414, 65), (15312283, 9262, 113),
   (21063928, -76271, 17)]

theorem ratio_certificate :
    ∀ t ∈ Ratios, 0 < t.2 ∧ Nat.Coprime t.1.natAbs t.2 ∧
    (t.2 = 1 ∨
     (∃ n ∈ [1, 2, 3, 4, 6, 108, 177, 467, 744, 1799], n^7 < t.2 ∧ t.2 < (n+1)^7) ∨
     (t.1 < (t.2 : ℤ) ∧ ∃ r ∈ PrimitiveTable,
       r.2.1^3 = t.1 ∧ r.2.2^7 = (t.2 : ℤ) ∧ (r.1 : ℤ)^2 + t.1 = (t.2 : ℤ))) := by
  decide +kernel

theorem reduced_denominator {y z a : ℤ} {b : ℕ} (hyz : Nat.Coprime y.natAbs z.natAbs)
    (hab : Nat.Coprime a.natAbs b) (e : y^3 * (b : ℤ) = a * z^7) :
    z.natAbs^7 = b := by
  have h : y.natAbs^3 * b = a.natAbs * z.natAbs^7 := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using
      congrArg Int.natAbs e
  have hcop : Nat.Coprime (z.natAbs^7) (y.natAbs^3) :=
    (hyz.symm.pow_left 7).pow_right 3
  apply Nat.dvd_antisymm
  · apply hcop.dvd_of_dvd_mul_left
    rw [h]
    exact Nat.dvd_mul_left _ _
  · apply hab.symm.dvd_of_dvd_mul_left
    rw [← h]
    exact Nat.dvd_mul_left _ _

theorem recover_powers {x y z a : ℤ} {b : ℕ} (hb : 0 < b) (hab : a < (b : ℤ))
    (hxyz : x^2 + y^3 = z^7) (e : y^3 * (b : ℤ) = a * z^7) (hd : z.natAbs^7 = b) :
    y^3 = a ∧ z^7 = (b : ℤ) := by
  have hb0 : (b : ℤ) ≠ 0 := by omega
  rw [← Int.natAbs_pow] at hd
  rcases Int.natAbs_eq_iff.mp hd with hz | hz
  · rw [hz] at e
    exact ⟨Int.eq_of_mul_eq_mul_right hb0 e, hz⟩
  · have hy : y^3 = -a := by
      apply Int.eq_of_mul_eq_mul_right hb0
      rw [e, hz, mul_neg, neg_mul]
    linarith only [sq_nonneg x, hy, hz, hxyz, hab]

theorem identify_row {x y z : ℤ} {r : ℕ × ℤ × ℤ}
    (hr : r ∈ PrimitiveTable) (hx : x^2 = (r.1 : ℤ)^2)
    (hy : y^3 = r.2.1^3) (hz : z^7 = r.2.2^7) : Rows x y z := by
  have hx' : x.natAbs = r.1 := by
    apply (Nat.pow_left_inj (n := 2) (by decide)).mp
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using congrArg Int.natAbs hx
  have hy' : y = r.2.1 := (show Odd 3 from ⟨1, rfl⟩).pow_injective hy
  have hz' : z = r.2.2 := (show Odd 7 from ⟨3, rfl⟩).pow_injective hz
  simp only [PrimitiveTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hx', hy', hz'⟩
  · exact Or.inr (Or.inl ⟨hx', hy', hz'⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hx', hy', hz'⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hx', hy', hz'⟩))

theorem rows_of_listed {x y z : ℤ} (hs : Signed x y z)
    (hj : IsListed (1728 * (y : ℚ)^3 / (z : ℚ)^7)) : Rows x y z := by
  obtain ⟨_, _, hz, _, _, hyz, hxyz⟩ := hs
  obtain ⟨⟨a,b⟩, hm, he⟩ := hj
  obtain ⟨hb, hab, hcases⟩ := ratio_certificate (a, b) hm
  dsimp only at hb hab hcases he
  have hz0 : z ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hzq : (z : ℚ) ≠ 0 := by exact_mod_cast hz0
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [div_eq_div_iff (pow_ne_zero 7 hzq) hbq] at he
  have heq : (y : ℚ)^3 * b = a * (z : ℚ)^7 := by linarith only [he]
  have e : y^3 * (b : ℤ) = a * z^7 := by exact_mod_cast heq
  have hd := reduced_denominator hyz hab e
  rcases hcases with hu | ⟨n, _, hlo, hhi⟩ | ⟨hat, r, hr, hya, hzb, hxr⟩
  · have h1 : z.natAbs = 1 := (Nat.pow_left_inj (n := 7) (by decide)).mp
      (by rw [hd, hu, one_pow])
    omega
  · rw [← hd] at hlo hhi
    by_cases h : z.natAbs ≤ n
    · exact False.elim (hlo.not_ge (Nat.pow_le_pow_left h 7))
    · exact False.elim (hhi.not_ge (Nat.pow_le_pow_left (by omega) 7))
  · obtain ⟨hy', hz'⟩ := recover_powers hb hat hxyz e hd
    exact identify_row hr (by linarith only [hxyz, hy', hz', hxr])
      (hy'.trans hya.symm) (hz'.trans hzb.symm)

theorem of_listed
    (h : ∀ x y z : ℤ, Signed x y z → IsListed (1728 * (y : ℚ)^3 / (z : ℚ)^7)) :
    Goal :=
  of_classification fun x y z hs => rows_of_listed hs (h x y z hs)

end FctCubeSeven

end

section

/-!
Covariant calculation for Poonen, Schaefer and Stoll, Twists of X(7)
and primitive solutions to x² + y³ = z⁷, §§7–8, Tables 2 and 3.
Curve index i is zero-based. The Hessian and gradient forms are given
by their expanded coefficients in descending lexicographic order.
Psi6 is minus the Hessian determinant divided by 54. Psi14 is the
bordered determinant with the gradient of Psi6 divided by 9.
At a cusp the rational expression evaluates to zero in this field.
No assertion of rational point completeness is made here.
-/
namespace FctCubeSeven

def Quartic (i : Fin 10) (x y z : ℚ) : ℚ :=
  match i.val with
  | 0 => 6*x^3*y + x*z^3 + y^3*z
  | 1 => 3*x^3*y + 2*x*z^3 + y^3*z
  | 2 => 3*x^3*y + x*z^3 + 2*y^3*z
  | 3 => 7*x^3*z + 3*x^2*y^2 - 3*x*y*z^2 + y^3*z - z^4
  | 4 => -2*x^3*y - 2*x^3*z + 6*x^2*y*z + 3*x*y^3 - 9*x*y^2*z + 3*x*y*z^2 - x*z^3 + 3*y^3*z - y*z^3
  | 5 => x^4 + 2*x^3*y + 3*x^2*y^2 + 2*x*y^3 + 18*x*y*z^2 + 9*y^2*z^2 - 9*z^4
  | 6 => -3*x^4 - 6*x^3*z + 6*x^2*y^2 - 6*x^2*y*z + 15*x^2*z^2 - 4*x*y^3 - 6*x*y*z^2 - 4*x*z^3 + 6*y^2*z^2 - 6*y*z^3
  | 7 => 2*x^4 - x^3*y - 12*x^2*y^2 + 3*x^2*z^2 - 5*x*y^3 - 6*x*y^2*z + 2*x*z^3 - 2*y^4 + 6*y^3*z + 3*y^2*z^2 + 2*y*z^3
  | 8 => 2*x^4 + 4*x^3*y - 4*x^3*z - 3*x^2*y^2 - 6*x^2*y*z + 6*x^2*z^2 - x*y^3 - 6*x*y*z^2 - 2*y^4 + 2*y^3*z - 3*y^2*z^2 + 6*y*z^3
  | _ => x^3*y - x^3*z + 3*x^2*z^2 + 3*x*y^2*z + 3*x*y*z^2 + 3*x*z^3 - y^4 + y^3*z + 3*y^2*z^2 - 12*y*z^3 + 3*z^4

def qForm (x y z a0 a1 a2 a3 a4 a5 : ℚ) : ℚ :=
    a0*x^2 + a1*x*y + a2*x*z + a3*y^2 +
    a4*y*z + a5*z^2

theorem qForm_scale (r x y z a0 a1 a2 a3 a4 a5 : ℚ) :
    qForm (r*x) (r*y) (r*z) a0 a1 a2 a3 a4 a5 =
    r^2 * qForm x y z a0 a1 a2 a3 a4 a5 := by
  unfold qForm
  ring

def vForm (x y z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : ℚ) : ℚ :=
    a0*x^5 + a1*x^4*y + a2*x^4*z + a3*x^3*y^2 +
    a4*x^3*y*z + a5*x^3*z^2 + a6*x^2*y^3 + a7*x^2*y^2*z +
    a8*x^2*y*z^2 + a9*x^2*z^3 + a10*x*y^4 + a11*x*y^3*z +
    a12*x*y^2*z^2 + a13*x*y*z^3 + a14*x*z^4 + a15*y^5 +
    a16*y^4*z + a17*y^3*z^2 + a18*y^2*z^3 + a19*y*z^4 +
    a20*z^5

theorem vForm_scale (r x y z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : ℚ) :
    vForm (r*x) (r*y) (r*z) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 =
    r^5 * vForm x y z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 := by
  unfold vForm
  ring

structure Jet where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  e : ℚ
  f : ℚ
  u : ℚ
  v : ℚ
  w : ℚ

def Jet.scale (m : Jet) (r : ℚ) : Jet :=
  ⟨r^2*m.a, r^2*m.b, r^2*m.c, r^2*m.d, r^2*m.e, r^2*m.f,
    r^5*m.u, r^5*m.v, r^5*m.w⟩

def Jet.psi6 (m : Jet) : ℚ :=
  (m.a*m.f^2 + m.b*m.e^2 + m.c*m.d^2 - m.a*m.b*m.c - 2*m.d*m.e*m.f) / 54

def Jet.psi14 (m : Jet) : ℚ :=
  (m.u^2*(m.f^2-m.b*m.c) + m.v^2*(m.e^2-m.a*m.c) + m.w^2*(m.d^2-m.a*m.b) +
   2*(m.u*m.v*(m.c*m.d-m.e*m.f) + m.u*m.w*(m.b*m.e-m.d*m.f) +
      m.v*m.w*(m.a*m.f-m.d*m.e))) / 9

theorem Jet.scale_psi6 (m : Jet) (r : ℚ) : (m.scale r).psi6 = r^6*m.psi6 := by
  simp only [Jet.psi6, Jet.scale]
  ring

theorem Jet.scale_psi14 (m : Jet) (r : ℚ) : (m.scale r).psi14 = r^14*m.psi14 := by
  simp only [Jet.psi14, Jet.scale]
  ring

def twistJet (i : Fin 10) (x y z : ℚ) : Jet :=
  match i.val with
  | 0 =>
    ⟨qForm x y z 0 36 0 0 0 0,
     qForm x y z 0 0 0 0 6 0,
     qForm x y z 0 0 6 0 0 0,
     qForm x y z 18 0 0 0 0 0,
     qForm x y z 0 0 0 0 0 3,
     qForm x y z 0 0 0 3 0 0,
     vForm x y z 0 0 180 0 0 0 0 0 0 0 0 0 (-60) 0 0 6 0 0 0 0 0,
     vForm x y z 0 0 0 0 0 0 0 0 (-60) 0 30 0 0 0 0 0 0 0 0 0 1,
     vForm x y z 36 0 0 0 0 0 0 (-60) 0 0 0 0 0 0 0 0 0 0 0 5 0⟩
  | 1 =>
    ⟨qForm x y z 0 18 0 0 0 0,
     qForm x y z 0 0 0 0 6 0,
     qForm x y z 0 0 12 0 0 0,
     qForm x y z 9 0 0 0 0 0,
     qForm x y z 0 0 0 0 0 6,
     qForm x y z 0 0 0 3 0 0,
     vForm x y z 0 0 90 0 0 0 0 0 0 0 0 0 (-60) 0 0 3 0 0 0 0 0,
     vForm x y z 0 0 0 0 0 0 0 0 (-60) 0 15 0 0 0 0 0 0 0 0 0 4,
     vForm x y z 18 0 0 0 0 0 0 (-60) 0 0 0 0 0 0 0 0 0 0 0 20 0⟩
  | 2 =>
    ⟨qForm x y z 0 18 0 0 0 0,
     qForm x y z 0 0 0 0 12 0,
     qForm x y z 0 0 6 0 0 0,
     qForm x y z 9 0 0 0 0 0,
     qForm x y z 0 0 0 0 0 3,
     qForm x y z 0 0 0 6 0 0,
     vForm x y z 0 0 45 0 0 0 0 0 0 0 0 0 (-60) 0 0 12 0 0 0 0 0,
     vForm x y z 0 0 0 0 0 0 0 0 (-60) 0 60 0 0 0 0 0 0 0 0 0 2,
     vForm x y z 9 0 0 0 0 0 0 (-60) 0 0 0 0 0 0 0 0 0 0 0 10 0⟩
  | 3 =>
    ⟨qForm x y z 0 0 42 6 0 0,
     qForm x y z 6 0 0 0 6 0,
     qForm x y z 0 (-6) 0 0 0 (-12),
     qForm x y z 0 12 0 0 0 (-3),
     qForm x y z 21 0 0 0 (-6) 0,
     qForm x y z 0 0 (-6) 3 0 0,
     vForm x y z 294 0 0 0 420 0 (-120) 0 0 210 0 0 (-90) 0 0 0 15 0 0 75 0,
     vForm x y z 0 0 105 (-120) 0 0 0 0 (-90) 0 0 60 0 0 75 6 0 0 30 0 0,
     vForm x y z 0 105 0 0 0 210 0 (-90) 0 0 15 0 0 300 0 0 0 30 0 0 (-12)⟩
  | 4 =>
    ⟨qForm x y z 0 (-12) (-12) 0 12 0,
     qForm x y z 0 18 (-18) 0 18 0,
     qForm x y z 0 6 (-6) 0 (-6) 0,
     qForm x y z (-6) 0 12 9 (-18) 3,
     qForm x y z (-6) 12 0 (-9) 6 (-3),
     qForm x y z 6 (-18) 6 9 0 (-3),
     vForm x y z (-48) 240 (-80) (-240) 0 80 0 0 0 0 180 0 (-120) 0 20 (-72) 0 0 0 0 (-8),
     vForm x y z 48 (-120) 0 0 0 0 360 0 (-120) 0 (-360) 0 0 0 0 162 (-180) 180 0 (-30) 12,
     vForm x y z (-16) 0 40 0 0 0 0 (-120) 0 40 0 0 0 0 (-40) (-36) 90 0 (-60) 60 (-6)⟩
  | 5 =>
    ⟨qForm x y z 12 12 0 6 0 0,
     qForm x y z 6 12 0 0 0 18,
     qForm x y z 0 36 0 18 0 (-108),
     qForm x y z 6 12 0 6 0 18,
     qForm x y z 0 0 0 0 36 0,
     qForm x y z 0 0 36 0 36 0,
     vForm x y z 0 (-120) 0 (-240) 0 1440 0 0 2160 0 120 0 720 0 0 48 0 0 0 (-1080) 0,
     vForm x y z (-24) (-120) 0 0 0 720 240 0 720 0 240 0 0 0 (-1080) 72 0 (-720) 0 (-1080) 0,
     vForm x y z 0 0 720 0 1440 0 0 720 0 0 0 0 0 (-4320) 0 0 (-360) 0 (-2160) 0 (-3888)⟩
  | 6 =>
    ⟨qForm x y z (-36) 0 (-36) 12 (-12) 30,
     qForm x y z 12 (-24) 0 0 0 12,
     qForm x y z 30 (-12) (-24) 12 (-36) 0,
     qForm x y z 0 24 (-12) (-12) 0 (-6),
     qForm x y z (-18) (-12) 60 0 (-12) (-12),
     qForm x y z (-6) 0 (-12) 0 24 (-18),
     vForm x y z 1728 (-3600) (-2520) 1440 1440 2160 (-1440) 4320 (-2160) (-3600) 480 (-960) (-1440) 4800 (-600) (-96) 0 960 (-960) (-360) (-264),
     vForm x y z (-720) 720 360 (-1440) 2880 (-720) 960 (-1440) (-1440) 2400 (-480) 0 2880 (-1920) (-360) 192 (-480) 0 (-960) 960 (-288),
     vForm x y z (-504) 360 1080 1440 (-1440) (-3600) (-480) (-1440) 7200 (-1200) 0 1920 (-2880) (-1440) (-1320) (-96) 0 (-960) 1920 (-1440) 1560⟩
  | 7 =>
    ⟨qForm x y z 24 (-6) 0 (-24) 0 6,
     qForm x y z (-24) (-30) (-12) (-24) 36 6,
     qForm x y z 6 0 12 6 12 0,
     qForm x y z (-3) (-48) 0 (-15) (-12) 0,
     qForm x y z 0 0 12 (-6) 0 6,
     qForm x y z 0 (-12) 0 18 12 6,
     vForm x y z 390 480 810 1500 840 0 (-120) 1620 (-720) (-240) 870 2520 720 480 0 48 330 720 240 120 0,
     vForm x y z 96 750 210 (-120) 1080 (-240) 1740 3780 720 240 240 1320 2160 480 120 (-1554) (-990) 960 240 0 48,
     vForm x y z 162 210 0 540 (-480) (-240) 1260 720 720 0 330 1440 720 480 0 (-198) 480 240 0 240 48⟩
  | 8 =>
    ⟨qForm x y z 24 24 (-24) (-6) (-12) 12,
     qForm x y z (-6) (-6) 0 (-24) 12 (-6),
     qForm x y z 12 (-12) 0 (-6) 36 0,
     qForm x y z 12 (-12) (-12) (-3) 0 (-6),
     qForm x y z (-12) (-12) 24 0 (-12) 0,
     qForm x y z (-6) 0 (-12) 6 (-12) 18,
     vForm x y z 192 (-480) 240 240 1440 480 (-600) 720 (-720) (-1440) (-660) 1680 (-720) 0 720 (-30) 360 (-240) 0 360 (-144),
     vForm x y z (-96) 120 360 (-600) 480 (-240) (-1320) 2520 (-720) 0 (-150) 1440 (-720) 0 360 66 (-330) (-960) 720 0 (-144),
     vForm x y z 48 360 240 240 (-480) (-1440) 840 (-720) 0 1440 360 (-480) 0 1440 (-720) (-66) (-480) 720 0 (-720) 432⟩
  | _ =>
    ⟨qForm x y z 0 6 (-6) 0 0 6,
     qForm x y z 0 0 6 (-12) 6 6,
     qForm x y z 6 6 18 6 (-72) 36,
     qForm x y z 3 0 0 0 6 3,
     qForm x y z (-3) 0 12 3 6 9,
     qForm x y z 0 6 6 3 12 (-36),
     vForm x y z 6 15 30 0 (-60) (-60) 30 0 (-90) 180 30 60 (-180) (-180) 270 9 (-120) 150 (-180) 315 (-126),
     vForm x y z 3 0 (-15) 30 0 (-30) 60 90 (-180) (-90) 45 (-480) 450 (-360) 315 (-12) (-45) (-60) (-450) 180 45,
     vForm x y z 6 (-15) (-30) 0 (-60) 180 30 (-180) (-270) 540 (-120) 300 (-540) 1260 (-630) (-9) (-30) (-450) 360 225 1026⟩

def psi0 (i : Fin 10) : ℚ :=
  match i.val with
  | 0 => 6
  | 1 => 6
  | 2 => 6
  | 3 => -27
  | 4 => -24
  | 5 => 144
  | 6 => -432
  | 7 => -216
  | 8 => -216
  | _ => -54

def TwistJ (i : Fin 10) (x y z : ℚ) : ℚ :=
  let m := twistJet i x y z
  m.psi14^3 / (psi0 i * m.psi6^7)

theorem twistJet_scale (i : Fin 10) (r x y z : ℚ) :
    twistJet i (r*x) (r*y) (r*z) = (twistJet i x y z).scale r := by
  unfold twistJet
  split <;> simp only [qForm_scale, vForm_scale, Jet.scale]

theorem TwistJ_scale (i : Fin 10) {r : ℚ} (hr : r ≠ 0) (x y z : ℚ) :
    TwistJ i (r*x) (r*y) (r*z) = TwistJ i x y z := by
  simp only [TwistJ, twistJet_scale, Jet.scale_psi6, Jet.scale_psi14]
  generalize (twistJet i x y z).psi14 = a
  generalize (twistJet i x y z).psi6 = b
  rw [show (r^14*a)^3 = r^42*a^3 by ring,
      show psi0 i * (r^6*b)^7 = r^42*(psi0 i * b^7) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 42 hr)]

def PointTable : List (Fin 10 × ℚ × ℚ × ℚ × (ℤ × ℕ)) :=
  [(0, 1, 0, 0, (0, 1)),
   (0, 0, 1, 0, (0, 1)),
   (0, 0, 0, 1, (0, 1)),
   (0, 1, -1, 2, (-23769846831649063249, 5636430719914752)),
   (1, 1, 0, 0, (0, 1)),
   (1, 0, 1, 0, (0, 1)),
   (1, 0, 0, 1, (0, 1)),
   (1, 1, 1, -1, (-2401, 10368)),
   (1, 1, -2, -1, (-39934705050538129, 4878362724257325312)),
   (2, 1, 0, 0, (0, 1)),
   (2, 0, 1, 0, (0, 1)),
   (2, 0, 0, 1, (0, 1)),
   (2, 1, 1, -1, (-30526075007211889, 178846717571712)),
   (3, 1, 0, 0, (0, 1)),
   (3, 0, 1, 0, (0, 1)),
   (3, 0, 1, 1, (-64000, 9)),
   (4, 1, 0, 0, (2197, 81)),
   (4, 0, 1, 0, (12167, 17496)),
   (4, 0, 0, 1, (912673, 648)),
   (4, 1, 1, 1, (343, 243)),
   (5, 0, 1, 0, (1, 1)),
   (5, 1, -1, 0, (1, 1)),
   (5, 0, 1, 1, (794537372728, 235260548044817)),
   (5, 0, 1, -1, (794537372728, 235260548044817)),
   (6, 0, 1, 0, (-1, 8)),
   (6, 0, 0, 1, (2827145944, 4902227890625)),
   (6, 0, 1, 1, (-443688652450511, 410338673)),
   (7, 0, 0, 1, (-8, 1)),
   (7, 2, -1, 0, (47115753283486929654647, 61177882701934324623816)),
   (8, 0, 0, 1, (8, 9)),
   (8, 1, 1, 0, (2136119224668486943257, 126521958545506730696)),
   (9, 1, 0, 0, (-4913, 128)),
   (9, 1, 1, 0, (-389017, 294912))]

set_option maxHeartbeats 6000000 in
theorem point_certificate :
    ∀ t ∈ PointTable, Quartic t.1 t.2.1 t.2.2.1 t.2.2.2.1 = 0 ∧
    t.2.2.2.2 ∈ Ratios ∧
    TwistJ t.1 t.2.1 t.2.2.1 t.2.2.2.1 = (1728 : ℚ) * t.2.2.2.2.1 / t.2.2.2.2.2 := by
  decide +kernel

def KnownPoint (i : Fin 10) (x y z : ℚ) : Prop :=
  ∃ a b c : ℚ, ∃ t : ℤ × ℕ, (i, a, b, c, t) ∈ PointTable ∧
    ∃ r : ℚ, r ≠ 0 ∧ x = r*a ∧ y = r*b ∧ z = r*c

theorem listed_of_known {i : Fin 10} {x y z : ℚ} (h : KnownPoint i x y z) :
    IsListed (TwistJ i x y z) := by
  obtain ⟨a,b,c,t,ht,r,hr,rfl,rfl,rfl⟩ := h
  obtain ⟨_,hm,hj⟩ := point_certificate (i,a,b,c,t) ht
  exact ⟨t,hm,(TwistJ_scale i hr a b c).trans hj⟩

end FctCubeSeven

end

section

/- Source: unramified fibers of the level seven Klein quartic
in Poonen, Schaefer and Stoll, sections 4 and 7. The involution
and diagonal action reduce any collision of two labels to a
collision of the coordinate triangle and its first companion. -/

namespace FctCubeSeven.Octic.Flex

variable {k : Type} [Field k] [CharZero k]

theorem separated (x y z j : k)
    (hf : klein x y z = 0) (hh : phi6 x y z ≠ 0)
    (hj : phi14 x y z ^ 3 = j * phi6 x y z ^ 7) (hj0 : j ≠ 0) (hj1 : j ≠ 1728)
    (s : k) (hs : s^7=1) :
    label s x y z ^ 2 ≠ 49 * (x*y*z)^2 := by
  obtain ⟨f,h,g⟩ := diagonal s hs x y z
  have he : (s*x)*(s^4*y)*(s^2*z) = x*y*z := by
    linear_combination (x*y*z)*hs
  have hu := away (s*x) (s^4*y) (s^2*z) j (f.trans hf) (by rwa [h])
    (by rw [g,h,hj]) hj0 hj1
  rw [he] at hu
  exact hu

theorem companion_ne_triangle (x y z j : k)
    (hf : klein x y z = 0) (hh : phi6 x y z ≠ 0)
    (hj : phi14 x y z ^ 3 = j * phi6 x y z ^ 7) (hj0 : j ≠ 0) (hj1 : j ≠ 1728)
    (s : k) (hs : s^7=1) :
    companionValue s x y z ≠ triangleValue x y z := by
  unfold companionValue triangleValue
  exact fun he => separated x y z j hf hh hj hj0 hj1 s hs ((div_left_inj₀ hh).mp he)

private theorem second_separated (x y z j : k)
    (hf : klein x y z = 0) (hh : phi6 x y z ≠ 0)
    (hj : phi14 x y z ^ 3 = j * phi6 x y z ^ 7) (hj0 : j ≠ 0) (hj1 : j ≠ 1728)
    (s : k) (hs : s^7=1) (hs' : s ≠ 1) :
    companionValue s x y z ≠ companionValue 1 x y z := by
  let t := s+s^6
  have ht : t^3+t^2-2*t-1=0 := row_parameter s hs hs'
  have h₁ : klein (row t x y z) (row t z x y) (row t y z x) = 0 := by
    rw [klein_row t ht,hf,mul_zero]
  have h₂ : phi6 (row t x y z) (row t z x y) (row t y z x) ≠ 0 := by
    rw [phi6_row t ht]
    exact mul_ne_zero (pow_ne_zero _ (d_ne t ht)) hh
  have h₃ : phi14 (row t x y z) (row t z x y) (row t y z x)^3 =
      j*phi6 (row t x y z) (row t z x y) (row t y z x)^7 := by
    rw [phi14_row t ht,phi6_row t ht,mul_pow,hj]
    ring
  have h₅ : (s^5)^7=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,hs,one_pow]
  intro he
  unfold companionValue at he
  rw [label_one,div_left_inj₀ hh] at he
  apply separated _ _ _ j h₁ h₂ h₃ hj0 hj1 _ h₅
  rw [row_switch s t x y z hs ht rfl,show (49:k)=7^2 by norm_num,←mul_pow,
    triple t ht,mul_pow,he,mul_pow,neg_sq]

theorem companion_inj (x y z j : k)
    (hf : klein x y z = 0) (hh : phi6 x y z ≠ 0)
    (hj : phi14 x y z ^ 3 = j * phi6 x y z ^ 7) (hj0 : j ≠ 0) (hj1 : j ≠ 1728)
    (s t : k) (hs : s^7=1) (ht : t^7=1)
    (he : companionValue s x y z = companionValue t x y z) : s=t := by
  have ht' : t ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : (7:ℕ) ≠ 0)] at ht
    exact zero_ne_one ht
  by_contra hst
  obtain ⟨f,h,g⟩ := diagonal t ht x y z
  apply second_separated (t*x) (t^4*y) (t^2*z) j (f.trans hf) (by rwa [h])
    (by rw [g,h,hj]) hj0 hj1 (s/t) (by rw [div_pow,hs,ht,div_one])
    (fun h' => hst ((div_eq_one_iff_eq ht').mp h'))
  rw [value_mul _ _ _ _ _ ht,value_mul _ _ _ _ _ ht,one_mul,div_mul_cancel₀ _ ht',he]

theorem unique_lift (x y z u v w j : k)
    (hf : klein x y z = 0) (hg : klein u v w = 0)
    (hh : phi6 x y z ≠ 0) (hi : phi6 u v w ≠ 0)
    (hj : phi14 x y z ^ 3 = j * phi6 x y z ^ 7) (hj0 : j ≠ 0) (hj1 : j ≠ 1728)
    (ht : triangleValue u v w = triangleValue x y z)
    (h₁ : companionValue 1 u v w = companionValue 1 x y z)
    (a : k) (ha : a^7 = 1) (ha' : a ≠ 1)
    (h₂ : companionValue a u v w = companionValue a x y z) :
    ∃ d : k, d ≠ 0 ∧ u=d*x ∧ v=d*y ∧ w=d*z :=
  rigid_point _ _ _ _ _ _ hf hg hh hi (companion_inj _ _ _ _ hf hh hj hj0 hj1)
    ht h₁ a ha ha' h₂

end FctCubeSeven.Octic.Flex

end

section

/-!
The eight parameters and the full geometric orbit, for the
Klein quartic of Poonen, Schaefer and Stoll, sections 4 and 7.
A field containing one primitive seventh root suffices. No
splitting hypothesis for the octic is imposed.
-/

namespace FctCubeSeven.Octic.Flex

open Polynomial Finset

variable {k : Type} [Field k] [CharZero k]

private theorem exhaust (S : Finset k) (hS : S.card = 8) (j : k)
    (h : ∀ a ∈ S, IsParam j a) (s : k) (hs : IsParam j s) : s ∈ S := by
  let P : k[X] := (X^2+13*X+49)*(X^2+5*X+1)^3-C j*X
  have hd : P.natDegree = 8 := by unfold P; compute_degree!
  have hn : P ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at hd
    exact (by decide : (0:ℕ) ≠ 8) hd
  have he (a : k) (ha : IsParam j a) : P.eval a = 0 := by
    simp only [P,eval_sub,eval_pow,eval_mul,eval_add,eval_X,eval_C,eval_ofNat,eval_one]
    exact sub_eq_zero.mpr ha
  have hr := roots_eq_of_natDegree_le_card_of_ne_zero
    (fun a ha => he a (h a ha)) (le_of_eq (hd.trans hS.symm)) hn
  have hm := (mem_roots hn).mpr (show P.IsRoot s from he s hs)
  rw [hr] at hm
  exact hm

theorem all_eight (ζ x y z j : k) (hζ : IsPrimitiveRoot ζ 7)
    (hf : klein x y z = 0) (hh : phi6 x y z ≠ 0)
    (hj : phi14 x y z ^ 3 = j * phi6 x y z ^ 7) (hj0 : j ≠ 0) (hj1 : j ≠ 1728)
    (s : k) (hs : IsParam j s) :
    s = triangleValue x y z ∨ ∃ l : k, l^7=1 ∧ s = companionValue l x y z := by
  classical
  let U := nthRootsFinset 7 (1 : k)
  let g := fun l => companionValue l x y z
  let T := triangleValue x y z
  have hu (l : k) : l ∈ U ↔ l^7=1 := mem_nthRootsFinset (by decide) 1
  have hi : Set.InjOn g U := fun a ha b hb =>
    companion_inj _ _ _ _ hf hh hj hj0 hj1 a b ((hu a).mp ha) ((hu b).mp hb)
  have hn : T ∉ U.image g := by
    intro ht
    obtain ⟨l,hl,he⟩ := mem_image.mp ht
    exact companion_ne_triangle _ _ _ _ hf hh hj hj0 hj1 l ((hu l).mp hl) he
  have hc : (insert T (U.image g)).card = 8 := by
    rw [card_insert_of_notMem hn,card_image_of_injOn hi]
    exact congrArg (· + 1) hζ.card_nthRootsFinset
  have hr : ∀ a ∈ insert T (U.image g), IsParam j a := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact param_of_point x y z _ _ hf hh hj (div_mul_cancel₀ _ hh)
    obtain ⟨l,hl,rfl⟩ := mem_image.mp ha
    obtain ⟨f,u,v⟩ := diagonal l ((hu l).mp hl) x y z
    have ht := row_parameter ζ hζ.pow_eq_one (hζ.ne_one (by decide))
    have h := companion _ ht _ _ _ j (f.trans hf) (by rwa [u]) (by rw [u,v,hj])
    rw [u] at h
    exact h
  rcases mem_insert.mp (exhaust _ hc j hr s hs) with h | h
  · exact Or.inl h
  obtain ⟨l,hl,he⟩ := mem_image.mp h
  exact Or.inr ⟨l,(hu l).mp hl,he.symm⟩

theorem triangle_row (t x y z : k) (ht : t^3+t^2-2*t-1 = 0) :
    triangleValue (row t x y z) (row t z x y) (row t y z x) =
    companionValue 1 x y z := by
  unfold triangleValue companionValue
  rw [show (49:k) = 7^2 by norm_num,←mul_pow,triple t ht,phi6_row t ht,mul_pow,
    ←pow_mul,label_one]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (d_ne t ht))

def SmallOrbit (x y z u v w : k) : Prop :=
  DiagonalOrbit x y z u v w ∨ DiagonalOrbit y z x u v w ∨ DiagonalOrbit z x y u v w

private theorem small_of_eq (x y z u v w : k)
    (hf : klein x y z = 0) (hg : klein u v w = 0)
    (hh : phi6 x y z ≠ 0) (hi : phi6 u v w ≠ 0)
    (ht : triangleValue u v w = triangleValue x y z) : SmallOrbit x y z u v w := by
  unfold triangleValue at ht
  rw [div_eq_div_iff hi hh] at ht
  apply same_triangle_orbit _ _ _ _ _ _ (no_zero _ _ _ hf hh) (no_zero _ _ _ hg hi) hf hg
  apply mul_left_cancel₀ (show (49:k) ≠ 0 by norm_num)
  linear_combination ht

def FullOrbit (t x y z u v w : k) : Prop :=
  SmallOrbit x y z u v w ∨ ∃ l : k, l^7=1 ∧
    SmallOrbit (row t (l*x) (l^4*y) (l^2*z))
      (row t (l^2*z) (l*x) (l^4*y)) (row t (l^4*y) (l^2*z) (l*x)) u v w

/-- All geometric lifts above the same unramified value are in the
eight translates of the twenty one element triangle orbit. -/
theorem fiber_cover (ζ x y z u v w j : k) (hζ : IsPrimitiveRoot ζ 7)
    (hf : klein x y z = 0) (hg : klein u v w = 0)
    (hh : phi6 x y z ≠ 0) (hi : phi6 u v w ≠ 0)
    (hj : phi14 x y z ^ 3 = j * phi6 x y z ^ 7)
    (hk : phi14 u v w ^ 3 = j * phi6 u v w ^ 7)
    (hj0 : j ≠ 0) (hj1 : j ≠ 1728) :
    FullOrbit (ζ+ζ^6) x y z u v w := by
  have hp : IsParam j (triangleValue u v w) :=
    param_of_point _ _ _ _ _ hg hi hk (div_mul_cancel₀ _ hi)
  rcases all_eight ζ x y z j hζ hf hh hj hj0 hj1 _ hp with ht | ⟨l,hl,ht⟩
  · exact Or.inl (small_of_eq _ _ _ _ _ _ hf hg hh hi ht)
  refine Or.inr ⟨l,hl,small_of_eq _ _ _ _ _ _ ?_ hg ?_ hi ?_⟩
  · rw [klein_row _ (row_parameter ζ hζ.pow_eq_one (hζ.ne_one (by decide))),
      (diagonal l hl x y z).1,hf,mul_zero]
  · have hr := row_parameter ζ hζ.pow_eq_one (hζ.ne_one (by decide))
    rw [phi6_row _ hr,(diagonal l hl x y z).2.1]
    exact mul_ne_zero (pow_ne_zero _ (d_ne _ hr)) hh
  · rw [triangle_row _ _ _ _ (row_parameter ζ hζ.pow_eq_one (hζ.ne_one (by decide))),
      value_mul _ _ _ _ _ hl,one_mul,ht]

end FctCubeSeven.Octic.Flex

end

section

/-!
Covariant actions on all triples. The projective line labels
are the flex triangles of Poonen, Schaefer and Stoll, section 7.
The diagonal and cycle give translations and square dilations.
-/

namespace FctCubeSeven.Octic.Flex

open Matrix

abbrev Idx := Option (ZMod 7)

variable {k : Type} [Field k]

def atLabel (ζ : k) (v : Fin 3 → k) : Idx → k
  | none => triangleValue (v 0) (v 1) (v 2)
  | some i => companionValue (ζ^i.val) (v 0) (v 1) (v 2)

structure CompanionCompatible (ζ : k) (M : Matrix (Fin 3) (Fin 3) k) (σ : Idx → Idx) : Prop where
  unit : IsUnit M
  quartic : ∀ v : Fin 3 → k, klein ((M *ᵥ v) 0) ((M *ᵥ v) 1) ((M *ᵥ v) 2) = klein (v 0) (v 1) (v 2)
  six : ∀ v : Fin 3 → k, phi6 ((M *ᵥ v) 0) ((M *ᵥ v) 1) ((M *ᵥ v) 2) = phi6 (v 0) (v 1) (v 2)
  fourteen : ∀ v : Fin 3 → k, phi14 ((M *ᵥ v) 0) ((M *ᵥ v) 1) ((M *ᵥ v) 2) = phi14 (v 0) (v 1) (v 2)
  perm : ∀ v i, atLabel ζ (M *ᵥ v) i = atLabel ζ v (σ i)

theorem CompanionCompatible.comp {ζ : k} {M N : Matrix (Fin 3) (Fin 3) k} {σ τ : Idx → Idx}
    (h : CompanionCompatible ζ M σ) (g : CompanionCompatible ζ N τ) :
    CompanionCompatible ζ (N * M) (σ ∘ τ) := by
  refine ⟨g.unit.mul h.unit,?_,?_,?_,?_⟩
  · intro v
    rw [← mulVec_mulVec,g.quartic,h.quartic]
  · intro v
    rw [← mulVec_mulVec,g.six,h.six]
  · intro v
    rw [← mulVec_mulVec,g.fourteen,h.fourteen]
  · intro v i
    rw [← mulVec_mulVec,g.perm,h.perm]
    rfl

theorem compatible_id (ζ : k) : CompanionCompatible ζ 1 id := by
  exact ⟨isUnit_one,fun _ => by simp,fun _ => by simp,fun _ => by simp,fun _ _ => by simp⟩

theorem pow_seven (ζ : k) (hζ : ζ^7 = 1) (i : ℕ) : (ζ^i)^7 = 1 := by
  rw [←pow_mul,Nat.mul_comm,pow_mul,hζ,one_pow]

theorem pow_residue (ζ : k) (hζ : IsPrimitiveRoot ζ 7) (n : ℕ) :
    ζ^(n % 7) = ζ^n := by
  rw [hζ.eq_orderOf,pow_mod_orderOf]

def shift (a : ZMod 7) : Idx → Idx := Option.map (· + a)
def twice : Idx → Idx := Option.map (· * 2)

def diagonalM (l : k) : Matrix (Fin 3) (Fin 3) k := !![l,0,0; 0,l^4,0; 0,0,l^2]

theorem diagonal_vec (l : k) (v : Fin 3 → k) :
    diagonalM l *ᵥ v = ![l*v 0,l^4*v 1,l^2*v 2] := by
  ext i
  fin_cases i <;> simp [diagonalM,mulVec,dotProduct,Fin.sum_univ_succ]

theorem triangle_diagonal (l x y z : k) (hl : l^7 = 1) :
    triangleValue (l*x) (l^4*y) (l^2*z) = triangleValue x y z := by
  have h : (l*x)*(l^4*y)*(l^2*z) = x*y*z := by linear_combination (x*y*z)*hl
  unfold triangleValue
  rw [h,(diagonal l hl x y z).2.1]

theorem compatible_shift (ζ : k) (hζ : IsPrimitiveRoot ζ 7) (a : ZMod 7) :
    CompanionCompatible ζ (diagonalM (ζ^a.val)) (shift a) := by
  have hl := pow_seven ζ hζ.pow_eq_one a.val
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply (isUnit_iff_isUnit_det _).mpr
    have h : (diagonalM (ζ^a.val)).det = 1 := by
      rw [det_fin_three]
      simp [diagonalM]
      linear_combination hl
    rw [h]
    exact isUnit_one
  · intro v
    rw [diagonal_vec]
    exact (diagonal _ hl _ _ _).1
  · intro v
    rw [diagonal_vec]
    exact (diagonal _ hl _ _ _).2.1
  · intro v
    rw [diagonal_vec]
    exact (diagonal _ hl _ _ _).2.2
  · intro v i
    rw [diagonal_vec]
    cases i with
    | none => exact triangle_diagonal _ _ _ _ hl
    | some b =>
      change companionValue (ζ^b.val) (ζ^a.val*v 0) ((ζ^a.val)^4*v 1) ((ζ^a.val)^2*v 2) =
        companionValue (ζ^(b+a).val) (v 0) (v 1) (v 2)
      rw [value_mul _ _ _ _ _ hl,ZMod.val_add,pow_residue ζ hζ,pow_add]

def cycleM (k : Type) [Field k] : Matrix (Fin 3) (Fin 3) k := !![0,1,0; 0,0,1; 1,0,0]

theorem cycle_vec (v : Fin 3 → k) :
    cycleM k *ᵥ v = ![v 1,v 2,v 0] := by
  ext i
  fin_cases i <;> simp [cycleM,mulVec,dotProduct,Fin.sum_univ_succ]

theorem compatible_twice (ζ : k) (hζ : IsPrimitiveRoot ζ 7) :
    CompanionCompatible ζ (cycleM k) twice := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply (isUnit_iff_isUnit_det _).mpr
    simp [det_fin_three,cycleM]
  · intro v
    rw [cycle_vec]
    simp [klein]
    ring
  · intro v
    rw [cycle_vec]
    simp [phi6]
    ring
  · intro v
    rw [cycle_vec]
    simp [phi14]
    ring
  · intro v i
    rw [cycle_vec]
    cases i with
    | none =>
      change triangleValue (v 1) (v 2) (v 0) = triangleValue (v 0) (v 1) (v 2)
      unfold triangleValue phi6
      congr 1 <;> ring
    | some a =>
      change companionValue (ζ^a.val) (v 1) (v 2) (v 0) = companionValue (ζ^(a*2).val) _ _ _
      rw [value_cycle _ _ _ _ (pow_seven ζ hζ.pow_eq_one _),ZMod.val_mul,
        pow_residue ζ hζ,show (2:ZMod 7).val=2 by decide,pow_mul]

end FctCubeSeven.Octic.Flex

end

section

/-!
The nonaffine generator of the projective group on the eight
triangles. The real cubic involution induces inversion followed
by multiplication by five. Its determinant after normalization
is minus one; the three even covariants are unchanged.
Source: the Klein quartic action of Poonen, Schaefer and Stoll.
-/

namespace FctCubeSeven.Octic.Flex
open Matrix

variable {k : Type} [Field k]

def reverseIndex : Idx → Idx
  | none => some 0
  | some i => if i = 0 then none else some (5*i^5)

def rawM (t : k) : Matrix (Fin 3) (Fin 3) k :=
  !![1,t,1-t^2; t,1-t^2,1; 1-t^2,1,t]

def reflectionM (t : k) := (d t)⁻¹ • rawM t

theorem raw_vec (t : k) (v : Fin 3 → k) :
    rawM t *ᵥ v =
      ![row t (v 0) (v 1) (v 2),row t (v 2) (v 0) (v 1),row t (v 1) (v 2) (v 0)] := by
  ext i
  fin_cases i <;> simp [rawM,row,mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem raw_det (t : k) (ht : t^3+t^2-2*t-1 = 0) : (rawM t).det = -(d t)^3 := by
  simp [det_fin_three,rawM,d]
  linear_combination (3*t^2-3*t-6)*ht

theorem square_row (t : k) (ht : t^3+t^2-2*t-1 = 0) (x y z : k) :
    row t (row t x y z) (row t z x y) (row t y z x) = (d t)^2*x := by
  unfold row d
  linear_combination (2*x-y-z)*ht

theorem triangle_scale (a x y z : k) (ha : a ≠ 0) :
    triangleValue (a*x) (a*y) (a*z) = triangleValue x y z := by
  have hf : phi6 (a*x) (a*y) (a*z) = a^6 * phi6 x y z := by unfold phi6; ring
  have hb : 49*((a*x)*(a*y)*(a*z))^2 = a^6 * (49*(x*y*z)^2) := by ring
  unfold triangleValue
  rw [hf,hb]
  exact mul_div_mul_left _ _ (pow_ne_zero 6 ha)

theorem label_scale_all (ζ a : k) (v : Fin 3 → k) (i : Idx) (ha : a ≠ 0) :
    atLabel ζ (a • v) i = atLabel ζ v i := by
  cases i with
  | none => exact triangle_scale a _ _ _ ha
  | some i => exact value_scale _ a _ _ _ ha

private def Switch (t a b : k) : Prop :=
  ∀ x y z, companionValue a (row t x y z) (row t z x y) (row t y z x) =
    companionValue b x y z

private theorem switch_sq (t a b : k) (ha : a^7=1) (hb : b^7=1) (h : Switch t a b) :
    Switch t (a^2) (b^4) := by
  intro x y z
  rw [← value_cycle _ _ _ _ ha,h,value_cycle _ _ _ _ hb,
    value_cycle _ _ _ _ (pow_seven _ hb 2),←pow_mul]

variable [CharZero k]

theorem reverse_zero (t : k) (ht : t^3+t^2-2*t-1 = 0) (x y z : k) :
    companionValue 1 (row t x y z) (row t z x y) (row t y z x) = triangleValue x y z := by
  rw [← triangle_row t _ _ _ ht,square_row t ht,square_row t ht,square_row t ht]
  exact triangle_scale _ _ _ _ (pow_ne_zero _ (d_ne t ht))

private theorem switch_reverse (t a b : k) (ht : t^3+t^2-2*t-1 = 0) (h : Switch t a b) :
    Switch t b a := by
  intro x y z
  rw [← h,square_row t ht,square_row t ht,square_row t ht]
  exact value_scale _ _ _ _ _ (pow_ne_zero _ (d_ne t ht))

private theorem switch_one (ζ t : k) (hζ : ζ^7=1)
    (ht : t^3+t^2-2*t-1 = 0) (he : t=ζ+ζ^6) : Switch t (ζ^5) ζ := by
  intro x y z
  unfold companionValue
  rw [row_switch ζ t x y z hζ ht he,phi6_row t ht,mul_pow,neg_sq,←pow_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero 6 (d_ne t ht))

omit [CharZero k] in
private theorem at_vec_some (ζ x y z : k) (i : ZMod 7) (n : ℕ) (hi : i.val=n) :
    atLabel ζ ![x,y,z] (some i) = companionValue (ζ^n) x y z := by
  rw [atLabel,hi]
  rfl

omit [CharZero k] in
private theorem at_some (ζ : k) (v : Fin 3 → k) (i : ZMod 7) (n : ℕ) (hi : i.val=n) :
    atLabel ζ v (some i) = companionValue (ζ^n) (v 0) (v 1) (v 2) := by
  rw [atLabel,hi]

omit [CharZero k] in
private theorem at_vec_none (ζ x y z : k) :
    atLabel ζ ![x,y,z] none = triangleValue x y z := rfl

private theorem switch_three (ζ t : k) (hζ : IsPrimitiveRoot ζ 7)
    (ht : t^3+t^2-2*t-1 = 0) (he : t=ζ+ζ^6) : Switch t (ζ^3) (ζ^4) := by
  have h := switch_sq t (ζ^5) ζ (pow_seven ζ hζ.pow_eq_one 5) hζ.pow_eq_one
    (switch_one ζ t hζ.pow_eq_one ht he)
  rw [show (ζ^5)^2 = ζ^3 by
    rw [←pow_mul]
    exact (pow_residue ζ hζ 10).symm] at h
  exact h

private theorem switch_six (ζ t : k) (hζ : IsPrimitiveRoot ζ 7)
    (ht : t^3+t^2-2*t-1 = 0) (he : t=ζ+ζ^6) : Switch t (ζ^6) (ζ^2) := by
  have h := switch_sq t (ζ^3) (ζ^4) (pow_seven ζ hζ.pow_eq_one 3)
    (pow_seven ζ hζ.pow_eq_one 4) (switch_three ζ t hζ ht he)
  rw [show (ζ^3)^2 = ζ^6 by ring,show (ζ^4)^4 = ζ^2 by
    rw [←pow_mul]
    exact (pow_residue ζ hζ 16).symm] at h
  exact h

private theorem reverse_table (i : ZMod 7) :
    (i.val=0 ∧ reverseIndex (some i) = none) ∨
    (i.val=1 ∧ reverseIndex (some i) = some 5) ∨
    (i.val=2 ∧ reverseIndex (some i) = some 6) ∨
    (i.val=3 ∧ reverseIndex (some i) = some 4) ∨
    (i.val=4 ∧ reverseIndex (some i) = some 3) ∨
    (i.val=5 ∧ reverseIndex (some i) = some 1) ∨
    (i.val=6 ∧ reverseIndex (some i) = some 2) := by
  revert i
  decide +kernel

theorem reverse_labels (ζ t : k) (hζ : IsPrimitiveRoot ζ 7)
    (ht : t^3+t^2-2*t-1 = 0) (he : t=ζ+ζ^6) (v : Fin 3 → k) (i : Idx) :
    atLabel ζ (rawM t *ᵥ v) i = atLabel ζ v (reverseIndex i) := by
  have h₁ := switch_one ζ t hζ.pow_eq_one ht he
  have h₃ := switch_three ζ t hζ ht he
  have h₆ := switch_six ζ t hζ ht he
  rw [raw_vec]
  cases i with
  | none =>
    rw [show reverseIndex none = some 0 by rfl,at_vec_none,at_some ζ v 0 0 rfl,pow_zero]
    exact triangle_row t (v 0) (v 1) (v 2) ht
  | some i =>
    rcases reverse_table i with ⟨h,e⟩|⟨h,e⟩|⟨h,e⟩|⟨h,e⟩|⟨h,e⟩|⟨h,e⟩|⟨h,e⟩
    · rw [e,at_vec_some _ _ _ _ _ _ h,pow_zero,atLabel]
      exact reverse_zero t ht (v 0) (v 1) (v 2)
    · rw [e,at_vec_some _ _ _ _ _ _ h,at_some ζ v 5 5 (by decide),pow_one]
      exact switch_reverse t (ζ^5) ζ ht h₁ (v 0) (v 1) (v 2)
    · rw [e,at_vec_some _ _ _ _ _ _ h,at_some ζ v 6 6 (by decide)]
      exact switch_reverse t (ζ^6) (ζ^2) ht h₆ (v 0) (v 1) (v 2)
    · rw [e,at_vec_some _ _ _ _ _ _ h,at_some ζ v 4 4 (by decide)]
      exact h₃ (v 0) (v 1) (v 2)
    · rw [e,at_vec_some _ _ _ _ _ _ h,at_some ζ v 3 3 (by decide)]
      exact switch_reverse t (ζ^3) (ζ^4) ht h₃ (v 0) (v 1) (v 2)
    · rw [e,at_vec_some _ _ _ _ _ _ h,at_some ζ v 1 1 (by decide),pow_one]
      exact h₁ (v 0) (v 1) (v 2)
    · rw [e,at_vec_some _ _ _ _ _ _ h,at_some ζ v 2 2 (by decide)]
      exact h₆ (v 0) (v 1) (v 2)

omit [CharZero k] in
private theorem invariant_four (a x y z : k) :
    klein (a*x) (a*y) (a*z) = a^4 * klein x y z := by unfold klein; ring

omit [CharZero k] in
private theorem invariant_six (a x y z : k) :
    phi6 (a*x) (a*y) (a*z) = a^6 * phi6 x y z := by unfold phi6; ring

omit [CharZero k] in
private theorem invariant_fourteen (a x y z : k) :
    phi14 (a*x) (a*y) (a*z) = a^14 * phi14 x y z := by unfold phi14; ring

theorem compatible_reverse (ζ : k) (hζ : IsPrimitiveRoot ζ 7) :
    CompanionCompatible ζ (reflectionM (ζ+ζ^6)) reverseIndex := by
  let t := ζ+ζ^6
  have ht : t^3+t^2-2*t-1 = 0 := row_parameter ζ hζ.pow_eq_one (hζ.ne_one (by decide))
  have hd := d_ne t ht
  change CompanionCompatible ζ (reflectionM t) reverseIndex
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det,reflectionM,det_smul,Fintype.card_fin,raw_det _ ht]
    exact (isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hd))
      (neg_ne_zero.mpr (pow_ne_zero _ hd))))
  · intro v
    rw [reflectionM,smul_mulVec,raw_vec]
    simp only [Pi.smul_apply,smul_eq_mul,cons_val_zero,cons_val_one,cons_val_two,tail_cons,head_cons]
    rw [invariant_four,klein_row t ht,←mul_assoc,←mul_pow,inv_mul_cancel₀ hd,one_pow,one_mul]
  · intro v
    rw [reflectionM,smul_mulVec,raw_vec]
    simp only [Pi.smul_apply,smul_eq_mul,cons_val_zero,cons_val_one,cons_val_two,tail_cons,head_cons]
    rw [invariant_six,phi6_row t ht,←mul_assoc,←mul_pow,inv_mul_cancel₀ hd,one_pow,one_mul]
  · intro v
    rw [reflectionM,smul_mulVec,raw_vec]
    simp only [Pi.smul_apply,smul_eq_mul,cons_val_zero,cons_val_one,cons_val_two,tail_cons,head_cons]
    rw [invariant_fourteen,phi14_row t ht,←mul_assoc,←mul_pow,inv_mul_cancel₀ hd,one_pow,one_mul]
  · intro v i
    rw [reflectionM,smul_mulVec,label_scale_all _ _ _ _ (inv_ne_zero hd)]
    exact reverse_labels ζ t hζ ht rfl v i

end FctCubeSeven.Octic.Flex

end
