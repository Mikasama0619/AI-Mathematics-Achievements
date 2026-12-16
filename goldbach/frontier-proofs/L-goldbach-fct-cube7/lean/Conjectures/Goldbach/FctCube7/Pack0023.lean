import Conjectures.Goldbach.FctCube7.Pack0008
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Notation
import Conjectures.Goldbach.FctCube7.Pack0011
import Mathlib.Basic.Real.Basic

section

/- Source: the covariants of the Klein quartic in Poonen, Schaefer
and Stoll, section 7. The cotangent frame below has all rows of the
same degree and therefore works in projective coordinates, without
choosing any scale or square root in the field of definition. -/

namespace FctCubeSeven.Octic.Flex

open Matrix

variable {k : Type} [Field k]

def grad4 (x y z : k) := 3*x^2*y+z^3

def grad6 (x y z : k) := 5*x^4*z+y^5-10*x*y^2*z^2

def grad14 (x y z : k) :=
  14*x^13-374*x^10*y^2*z-2250*x^8*y*z^4+3000*x^7*y^4*z^2+126*x^6*y^7+126*x^6*z^7-
  756*x^5*y^3*z^5-630*x^4*y^6*z^3-1000*x^3*y^9*z+1500*x^3*y^2*z^8-378*x^2*y^5*z^6+
  750*x*y^8*z^4-68*x*y*z^11-34*y^11*z^2-250*y^4*z^9

def jacobian (l x y z : k) : Matrix (Fin 3) (Fin 3) k :=
  !![l^5*grad4 x y z, l^5*grad4 y z x, l^5*grad4 z x y;
    l^4*grad6 x y z, l^4*grad6 y z x, l^4*grad6 z x y;
    grad14 x y z, grad14 y z x, grad14 z x y]

def weight (x y z : k) := phi14 x y z / phi6 x y z ^ 2

def frame (v : Fin 3 → k) : Matrix (Fin 3) (Fin 3) k :=
  jacobian (weight (v 0) (v 1) (v 2)) (v 0) (v 1) (v 2)

private def branch (b h : k) :=
  (49*b)^4+14*(49*b)^3*h+63*(49*b)^2*h^2+70*(49*b)*h^3-7*h^4

private theorem branch_square (b h : k) :
    branch b h ^ 2 = 49*((h^2+13*h*b+49*b^2)*(h^2+245*h*b+2401*b^2)^3-1728*b*h^7) := by
  unfold branch
  ring

private theorem det_weight (l x y z : k) :
    (jacobian l x y z).det = l^9*(jacobian 1 x y z).det := by
  rw [det_fin_three,det_fin_three]
  simp [jacobian]
  ring

set_option maxHeartbeats 8000000 in
private theorem det_coordinate (x y z : k) (hf : klein x y z = 0) :
    (jacobian 1 x y z).det * (x*y*z) = 2*branch ((x*y*z)^2) (phi6 x y z) := by
  rw [det_fin_three]
  simp [jacobian]
  unfold grad4 grad6 grad14 branch phi6
  unfold klein at hf
  linear_combination (14*x^19*z - 112*x^16*y^2*z^2 - 3990*x^14*y*z^5 - 4144*x^13*y^4*z^3 - 798*x^12*y^7*z -
    133140*x^11*y^3*z^6 - 7560*x^10*y^6*z^4 + 23814*x^9*y^9*z^2 + 23814*x^9*y^2*z^9 -
    551446*x^8*y^5*z^7 - 551446*x^7*y^8*z^5 - 798*x^7*y*z^12 - 133140*x^6*y^11*z^3 -
    7560*x^6*y^4*z^10 - 3990*x^5*y^14*z - 551446*x^5*y^7*z^8 - 7560*x^4*y^10*z^6 -
    4144*x^4*y^3*z^13 - 4144*x^3*y^13*z^4 - 133140*x^3*y^6*z^11 - 112*x^2*y^16*z^2 +
    23814*x^2*y^9*z^9 - 112*x^2*y^2*z^16 + 14*x*y^19 - 798*x*y^12*z^7 - 3990*x*y^5*z^14 +
    14*y*z^19)*hf

variable [CharZero k]

theorem det_frame (v : Fin 3 → k) (j : k)
    (hf : klein (v 0) (v 1) (v 2) = 0) (hh : phi6 (v 0) (v 1) (v 2) ≠ 0)
    (hj : phi14 (v 0) (v 1) (v 2) ^ 3 = j * phi6 (v 0) (v 1) (v 2) ^ 7)
    (hj0 : j ≠ 0) (hj1 : j ≠ 1728) :
    (frame v).det ≠ 0 := by
  have hJ : phi14 (v 0) (v 1) (v 2) ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : (3:ℕ) ≠ 0)] at hj
    exact mul_ne_zero hj0 (pow_ne_zero _ hh) hj.symm
  unfold frame
  rw [det_weight]
  apply mul_ne_zero (pow_ne_zero _ (div_ne_zero hJ (pow_ne_zero 2 hh)))
  have hn := no_zero _ _ _ hf hh
  have hD := det_coordinate _ _ _ hf
  have hc := covariant_identity _ _ _ hf hn
  intro h
  rw [h,zero_mul] at hD
  have hB := (mul_eq_zero.mp hD.symm).resolve_left (by norm_num)
  have hE := branch_square ((v 0*v 1*v 2)^2) (phi6 (v 0) (v 1) (v 2))
  rw [hB,zero_pow (by decide : (2:ℕ) ≠ 0),←hc,hj] at hE
  apply mul_ne_zero (show (49:k) ≠ 0 by norm_num)
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hn) (pow_ne_zero 7 hh)) (sub_ne_zero.mpr hj1))
  linear_combination -hE

end FctCubeSeven.Octic.Flex

end

section

/-!
Recover the marked quartic from the three gradients at an
arbitrary point outside the Jacobian divisor. The adjugate
formula uses only the degrees and determinants of the Klein
covariants in section 7 of Poonen, Schaefer and Stoll.
-/
namespace FctCubeSeven.HK
open Matrix Octic Octic.Pull
open Octic.Flex (jacobian)

variable {k : Type} [Field k]

private theorem adj_diag (d e l : k) (q : V k) :
    (diagonal ![d,e,l]).adjugate *ᵥ q = ![e*l*q 0, d*l*q 1, d*e*q 2] := by
  rw [adjugate_fin_three]
  ext i
  fin_cases i <;> simp [diagonal,mulVec,dotProduct,Fin.sum_univ_three]

private theorem adj_pass (N A D : M k) (q : V k) :
    N *ᵥ ((D * (A*N)).adjugate *ᵥ q) =
      N.det • (A.adjugate *ᵥ (D.adjugate *ᵥ q)) := by
  rw [adjugate_mul_distrib,adjugate_mul_distrib,mulVec_mulVec,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,mul_adjugate,smul_mul_assoc,Matrix.one_mul,
    smul_mul_assoc,smul_mulVec,← mulVec_mulVec]

theorem recover_fiber (N : M k) (d e l : k) (v q : V k) :
    d*F (N *ᵥ ((diagonal ![d,e,l]*(jacobian 1 (v 0) (v 1) (v 2)*N)).adjugate *ᵥ q)) =
      d*N.det^4 * F ((jacobian 1 (v 0) (v 1) (v 2)).adjugate *ᵥ
        ![e*l*q 0, d*l*q 1, d*e*q 2]) := by
  rw [adj_pass,adj_diag]
  generalize (jacobian 1 (v 0) (v 1) (v 2)).adjugate *ᵥ
      ![e*l*q 0,d*l*q 1,d*e*q 2] = x
  simp only [F,klein,Pi.smul_apply,smul_eq_mul]
  ring

private theorem adj_base (A : M ℚ) :
    (base A.adjugate : M ℝ) = (base A).adjugate :=
  (algebraMap ℚ ℝ).map_adjugate A

private theorem sign_rows (B : M ℚ) (A : M ℝ) (n : ℝ)
    (hB : base B = diagonal ![(1:ℝ),n^2,n^6] * A) :
    base (diagonal ![(-1:ℚ),-1,1]*B) = diagonal ![(-1:ℝ),-n^2,n^6] * A := by
  have hS : base (diagonal ![(-1:ℚ),-1,1]) = diagonal ![(-1:ℝ),-1,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [base,diagonal]
  have hD : diagonal ![(-1:ℝ),-1,1] * diagonal ![(1:ℝ),n^2,n^6] =
      diagonal ![(-1:ℝ),-n^2,n^6] := by
    rw [diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i <;> simp
  have he (U V : M ℚ) : (base (U*V) : M ℝ) = base U * base V :=
    by unfold base; rw [Matrix.map_mul]
  rw [he,hS,hB,←Matrix.mul_assoc,hD]

theorem rational_recovery (N : M ℝ) (v : V ℝ) (B : M ℚ)
    (hd : N.det^4 = 432)
    (hB : base B = diagonal ![(1:ℝ),N.det^2,N.det^6] *
      (jacobian 1 (v 0) (v 1) (v 2)*N))
    (hT : (jacobian 1 (v 0) (v 1) (v 2)).det ≠ 0) :
    ∃ C : M ℚ, C.det ≠ 0 ∧ ∀ q : V ℝ,
      -F (N *ᵥ (base C *ᵥ q)) =
        -432 * F ((jacobian 1 (v 0) (v 1) (v 2)).adjugate *ᵥ
          ![-N.det^8*q 0,-N.det^6*q 1,N.det^2*q 2]) := by
  let A : M ℚ := diagonal ![(-1:ℚ),-1,1]*B
  have hA : (base A : M ℝ) = diagonal ![(-1:ℝ),-N.det^2,N.det^6] *
      (jacobian 1 (v 0) (v 1) (v 2)*N) := sign_rows B _ _ hB
  have hn : N.det ≠ 0 := by intro he; rw [he] at hd; norm_num at hd
  have ha : (base A : M ℝ).det ≠ 0 := by
    rw [hA,det_mul,det_mul,det_diagonal,Fin.prod_univ_three]
    simp [hn,hT]
  have hu : A.det ≠ 0 := by
    intro he
    apply ha
    change ((algebraMap ℚ ℝ).mapMatrix A).det = 0
    rw [← RingHom.map_det,he,map_zero]
  refine ⟨A.adjugate,by rw [det_adjugate]; exact pow_ne_zero _ hu,?_⟩
  intro q
  rw [adj_base,hA]
  have he := recover_fiber N (-1) (-N.det^2) (N.det^6) v q
  rw [hd,show -N.det^2*N.det^6 = -N.det^8 by ring] at he
  simpa only [neg_mul,one_mul,neg_neg] using he

end FctCubeSeven.HK

end
