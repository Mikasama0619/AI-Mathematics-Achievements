import Conjectures.Goldbach.FctCube7.OcticPull
import Mathlib.Tactic.FinCases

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
