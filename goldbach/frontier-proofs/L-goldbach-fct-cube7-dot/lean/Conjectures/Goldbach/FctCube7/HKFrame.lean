import Conjectures.Goldbach.FctCube7.OcticJacobian
import Conjectures.Goldbach.FctCube7.OcticTensor
import Mathlib.Basic.Real.Basic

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
