import Conjectures.Goldbach.FctCube7.OcticPull
import Conjectures.Goldbach.FctCube7.OcticKlein
import Conjectures.Goldbach.FctCube7.Points

/-!
Poonen, Schaefer and Stoll, sections 3 and 7. The covariants for
the standard quartic are checked against the displayed formulas.
The equations for the ten rational twists are finite difference
identities for their tabulated Hessians and gradient vectors.
-/
namespace FctCubeSeven.Octic.Pull
open Matrix
variable {k : Type} [Field k]

def sym (a b c d e f : k) : M k := !![a,d,e;d,b,f;e,f,c]

omit [Field k] in
theorem symm (a b c d e f : k) : (sym a b c d e f).IsSymm := by
  unfold IsSymm sym
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem sub_sym (a b c d e f p q r s t u : k) :
    sym a b c d e f - sym p q r s t u = sym (a-p) (b-q) (c-r) (d-s) (e-t) (f-u) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem form_sym (a b c d e f : k) (v : V k) : form (sym a b c d e f) v =
    a*v 0^2+b*v 1^2+c*v 2^2+2*(d*v 0*v 1+e*v 0*v 2+f*v 1*v 2) := by
  simp [form,sym,mulVec,dotProduct,Fin.sum_univ_three]
  ring

theorem mixed_sym (a b c d e f p q r s t u : k) :
    mixed (sym a b c d e f) (sym p q r s t u) =
    (b*c-f^2)*p+(a*c-e^2)*q+(a*b-d^2)*r+
    2*((e*f-c*d)*s+(d*f-b*e)*t+(d*e-a*f)*u) := by
  unfold mixed sym
  rw [adjugate_fin_three_of]
  simp [trace, Fin.sum_univ_three]
  ring

theorem fourteen_sym (a b c d e f u v w : k) :
    fourteen (sym a b c d e f) ![u,v,w] =
    (u^2*(f^2-b*c)+v^2*(e^2-a*c)+w^2*(d^2-a*b)+
      2*(u*v*(c*d-e*f)+u*w*(b*e-d*f)+v*w*(a*f-d*e)))/9 := by
  unfold fourteen form sym
  rw [adjugate_fin_three_of]
  simp [mulVec,dotProduct,Fin.sum_univ_three]
  ring

def mix (D : V k → M k) (x v : V k) := D (x+v) - D x - D v

def F (v : V k) := klein (v 0) (v 1) (v 2)
def H (v : V k) := phi6 (v 0) (v 1) (v 2)
def J (v : V k) := phi14 (v 0) (v 1) (v 2)
def D (v : V k) :=
  sym (6*v 0*v 1) (6*v 1*v 2) (6*v 2*v 0) (3*v 0^2) (3*v 2^2) (3*v 1^2)
def G (v : V k) : V k :=
  ![5*v 0^4*v 2+v 1^5-10*v 0*v 1^2*v 2^2,
    5*v 1^4*v 0+v 2^5-10*v 1*v 2^2*v 0^2,
    5*v 2^4*v 1+v 0^5-10*v 2*v 0^2*v 1^2]

theorem D_formula (x v : V k) :
    form (D x) v = F (x+v)+F (x-v)-2*F x-2*F v := by
  simp only [D,form_sym,F,klein,Pi.add_apply,Pi.sub_apply]
  ring

theorem G_formula (x v : V k) :
    -54*(v ⬝ᵥ G x) = mixed (D x) (mix D x v) := by
  simp [mix,G,D,dotProduct,Fin.sum_univ_three,sub_sym,mixed_sym]
  ring

variable [CharZero k]
theorem six_D (x : V k) : six (D x) = H x := by
  rw [six,det_fin_three]
  simp [D,H,sym,phi6]
  ring

set_option maxHeartbeats 1200000 in
theorem fourteen_D (x : V k) : fourteen (D x) (G x) = J x := by
  simp only [D,G,fourteen_sym,J,phi14]
  ring

def fi (i : Fin 10) (v : V ℚ) := Quartic i (v 0) (v 1) (v 2)
def hess (m : Jet) := sym m.a m.b m.c m.d m.e m.f
def grad (m : Jet) : V ℚ := ![m.u,m.v,m.w]
def di (i : Fin 10) (v : V ℚ) := hess (twistJet i (v 0) (v 1) (v 2))
def gi (i : Fin 10) (v : V ℚ) := grad (twistJet i (v 0) (v 1) (v 2))

theorem jet_six (m : Jet) : six (hess m) = m.psi6 := by
  rw [six,det_fin_three]
  simp [hess,sym,Jet.psi6]
  ring

theorem jet_fourteen (m : Jet) : fourteen (hess m) (grad m) = m.psi14 := by
  rw [hess,grad,fourteen_sym]
  rfl

set_option maxHeartbeats 4800000 in
theorem di_formula (i : Fin 10) (x v : V ℚ) :
    form (di i x) v = fi i (x+v)+fi i (x-v)-2*fi i x-2*fi i v := by
  unfold di hess fi
  rw [form_sym]
  unfold twistJet Quartic
  split <;> simp only [Pi.add_apply,Pi.sub_apply,qForm] <;> ring

set_option maxHeartbeats 12000000 in
theorem gi_formula (i : Fin 10) (x v : V ℚ) :
    -54*(v ⬝ᵥ gi i x) = mixed (di i x) (mix (di i) x v) := by
  unfold gi grad mix di hess
  unfold twistJet
  split <;> simp [dotProduct,Fin.sum_univ_three,sub_sym,mixed_sym,qForm,vForm] <;> ring

end FctCubeSeven.Octic.Pull
