import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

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
