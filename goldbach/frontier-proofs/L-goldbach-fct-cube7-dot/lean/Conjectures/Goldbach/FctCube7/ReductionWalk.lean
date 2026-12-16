import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Conjectures.Goldbach.FctCube7.ReductionHeight
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.BigOperators.Ring.Finset
import Conjectures.Goldbach.FctCube7.ReductionMirrors

/-!
One saturated prime step of an integral Klein frame. An integral
matrix with determinant divisible by p has a left null row modulo p.
An integral lift of its kernel is an explicit lattice of index p.
The quartic identity survives with the fourth power of this index.
-/
namespace FctCubeSeven.HK.Pivot
open Matrix

abbrev V3 (R : Type) := Fin 3 → R
abbrev Mat3 (R : Type) := Matrix (Fin 3) (Fin 3) R

def pivot (k : Fin 3) (p : ℤ) (l : V3 ℤ) : Mat3 ℤ :=
  Matrix.of (fun i j =>
    if i = k then if j = k then p else -l j else if i = j then 1 else 0)

theorem det_pivot (k : Fin 3) (p : ℤ) (l : V3 ℤ) :
    (pivot k p l).det = p := by
  fin_cases k <;> simp [pivot,det_fin_three]

theorem normalized_row (p : ℕ) (hp : Nat.Prime p) (B : Mat3 ℤ) (hd : (p:ℤ) ∣ B.det) :
    ∃ k : Fin 3, ∃ l : V3 ℤ, l k = 1 ∧
      (∀ i, 0 ≤ l i ∧ l i < (p:ℤ)) ∧ ∀ j, (p:ℤ) ∣ (l ᵥ* B) j := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let φ := Int.castRingHom (ZMod p)
  have hB : (B.map φ).det = 0 := by
    change (φ.mapMatrix B).det = 0
    rw [← RingHom.map_det]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd B.det p).mpr hd
  obtain ⟨v,hv,hvB⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hB
  have hn : ∃ k, v k ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨k,hk⟩ := hn
  let u : V3 (ZMod p) := (v k)⁻¹ • v
  have hu : u k = 1 := by
    change (v k)⁻¹ * v k = 1
    exact inv_mul_cancel₀ hk
  have huB : u ᵥ* B.map φ = 0 := by
    change ((v k)⁻¹ • v) ᵥ* B.map φ = 0
    rw [smul_vecMul,hvB,smul_zero]
  let l : V3 ℤ := fun i => (u i).val
  have hlk : l k = 1 := by
    change ((u k).val:ℤ) = 1
    rw [hu,show (1:ZMod p) = ((1:ℕ):ZMod p) by simp,
      ZMod.val_natCast_of_lt hp.one_lt]
    rfl
  have hcast : φ ∘ l = u := by
    funext i
    change ((((u i).val:ℕ):ℤ):ZMod p) = u i
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  refine ⟨k,l,hlk,?_,?_⟩
  · intro i
    change 0 ≤ ((u i).val:ℤ) ∧ ((u i).val:ℤ) < (p:ℤ)
    exact ⟨Int.natCast_nonneg _,by exact_mod_cast (u i).val_lt⟩
  · intro j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    change φ ((l ᵥ* B) j) = 0
    rw [RingHom.map_vecMul,hcast,huB]
    rfl

theorem split (B : Mat3 ℤ) (k : Fin 3) (p : ℤ) (l : V3 ℤ)
    (hl : l k = 1) (hdiv : ∀ j, p ∣ (l ᵥ* B) j) :
    ∃ D : Mat3 ℤ, B = pivot k p l * D ∧ B.det = p * D.det ∧
      ∀ x : V3 ℤ, B.adjugate *ᵥ (pivot k p l *ᵥ x) = p • (D.adjugate *ᵥ x) := by
  choose d hd using hdiv
  let D : Mat3 ℤ := Matrix.of (fun i j => if i = k then d j else B i j)
  have hD : B = pivot k p l * D := by
    ext i j
    have he := hd j
    simp only [vecMul,dotProduct,Fin.sum_univ_three] at he
    fin_cases k
    all_goals
      first | change l 0 = 1 at hl | change l 1 = 1 at hl | change l 2 = 1 at hl
      rw [hl] at he
      fin_cases i
      all_goals simp [pivot,D,Matrix.mul_apply,Fin.sum_univ_three]
      linear_combination he
  refine ⟨D,hD,?_,fun x => ?_⟩
  · rw [hD,det_mul,det_pivot]
  · rw [hD,adjugate_mul_distrib,mulVec_mulVec,Matrix.mul_assoc,adjugate_mul,det_pivot,
      mul_smul_comm,Matrix.mul_one,smul_mulVec]

theorem step (p : ℕ) (hp : Nat.Prime p) (B : Mat3 ℤ) (hd : (p:ℤ) ∣ B.det)
    (c : ℤ) (Q T : V3 ℤ → ℤ)
    (hQ : ∀ (a : ℤ) (x : V3 ℤ), Q (a • x) = a^4 * Q x)
    (hT : ∀ x, c * Q (B.adjugate *ᵥ x) = T x) (v : V3 ℤ) :
    ∃ k : Fin 3, ∃ l : V3 ℤ, ∃ D : Mat3 ℤ,
      l k = 1 ∧ (∀ i, 0 ≤ l i ∧ l i < (p:ℤ)) ∧
      B = pivot k p l * D ∧ B.det = (p:ℤ)*D.det ∧
      B *ᵥ v = pivot k p l *ᵥ (D *ᵥ v) ∧
      ∀ x, (c*(p:ℤ)^4) * Q (D.adjugate *ᵥ x) = T (pivot k p l *ᵥ x) := by
  obtain ⟨k,l,hk,hr,hl⟩ := normalized_row p hp B hd
  obtain ⟨D,hD,hdet,hA⟩ := split B k p l hk hl
  refine ⟨k,l,D,hk,hr,hD,hdet,?_,?_⟩
  · rw [hD,mulVec_mulVec]
  · intro x
    rw [← hT,hA,hQ,mul_assoc]

end FctCubeSeven.HK.Pivot

/-!
A quartic with an integral adjugate frame obeys simultaneous value
and gradient conditions on its lattice columns. The derivative is
obtained by comparing univariate polynomials over the integers, not
by differentiating an equality of integer values without justification.
-/
namespace FctCubeSeven.HK.PrimeFilter
open Matrix Polynomial Pivot

abbrev Quartic (R : Type) := Fin 15 → R

def exponents (i : Fin 15) : V3 ℕ :=
  ![![0,0,4],![0,1,3],![0,2,2],![0,3,1],![0,4,0],
    ![1,0,3],![1,1,2],![1,2,1],![1,3,0],![2,0,2],![2,1,1],![2,2,0],
    ![3,0,1],![3,1,0],![4,0,0]] i

theorem degree (i : Fin 15) : exponents i 0 + exponents i 1 + exponents i 2 = 4 := by
  fin_cases i <;> decide

def evalQ {R : Type} [CommRing R] (Q : Quartic R) (x : V3 R) : R :=
  ∑ i : Fin 15, Q i * x 0 ^ exponents i 0 * x 1 ^ exponents i 1 * x 2 ^ exponents i 2

def grad {R : Type} [CommRing R] (Q : Quartic R) (x : V3 R) (j : Fin 3) : R :=
  ∑ i : Fin 15, Q i * (exponents i j : R) *
    x 0 ^ (exponents i 0 - (if j = 0 then 1 else 0)) *
    x 1 ^ (exponents i 1 - (if j = 1 then 1 else 0)) *
    x 2 ^ (exponents i 2 - (if j = 2 then 1 else 0))

theorem eval_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (Q : Quartic R) (x : V3 R) :
    φ (evalQ Q x) = evalQ (φ ∘ Q) (φ ∘ x) := by
  simp only [evalQ,map_sum,map_mul,map_pow,Function.comp_apply]

theorem grad_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (Q : Quartic R) (x : V3 R) (j : Fin 3) :
    φ (grad Q x j) = grad (φ ∘ Q) (φ ∘ x) j := by
  simp only [grad,map_sum,map_mul,map_pow,map_natCast,Function.comp_apply]

theorem eval_scale (Q : Quartic ℤ) (d : ℤ) (x : V3 ℤ) :
    evalQ Q (d • x) = d^4 * evalQ Q x := by
  simp only [evalQ,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : d^exponents i 0*d^exponents i 1*d^exponents i 2 = d^4 := by
    rw [← pow_add,← pow_add,degree]
  rw [← he]
  ring

private theorem grad_degree {i : Fin 15} {j : Fin 3} (h : 0 < exponents i j) :
    (exponents i 0 - (if j = 0 then 1 else 0)) +
    (exponents i 1 - (if j = 1 then 1 else 0)) +
    (exponents i 2 - (if j = 2 then 1 else 0)) = 3 := by
  have he := degree i
  fin_cases j <;> simp at h ⊢ <;> omega

theorem grad_scale (Q : Quartic ℤ) (d : ℤ) (x : V3 ℤ) (j : Fin 3) :
    grad Q (d • x) j = d^3 * grad Q x j := by
  simp only [grad,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hz : 0 < exponents i j
  · have he : d^(exponents i 0 - (if j = 0 then 1 else 0)) *
        d^(exponents i 1 - (if j = 1 then 1 else 0)) *
        d^(exponents i 2 - (if j = 2 then 1 else 0)) = d^3 := by
      rw [← pow_add,← pow_add,grad_degree hz]
    rw [← he]
    ring
  · have he : exponents i j = 0 := by omega
    simp [he]

def evenGradient (R : Quartic ℤ) : Prop :=
  ∀ (i : Fin 15) (j : Fin 3), (2:ℤ) ∣ R i * (exponents i j : ℤ)

theorem even_grad (R : Quartic ℤ) (hr : evenGradient R) (x : V3 ℤ) (j : Fin 3) :
    (2:ℤ) ∣ grad R x j := by
  apply Finset.dvd_sum
  intro i _
  exact (((hr i j).mul_right _).mul_right _).mul_right _

def basisV (i : Fin 3) : V3 ℤ := Pi.single i 1

noncomputable def line (Q : Quartic ℤ) (x y : V3 ℤ) : ℤ[X] :=
  evalQ (C ∘ Q) (fun j => C (x j) + X * C (y j))

private theorem line_eval (Q : Quartic ℤ) (x y : V3 ℤ) (t : ℤ) :
    (line Q x y).eval t = evalQ Q (x+t • y) := by
  change evalRingHom t (line Q x y) = _
  rw [line,eval_map]
  simp only [Function.comp_apply,coe_evalRingHom,eval_C,eval_add,eval_mul,eval_X,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,evalQ]

private theorem line_term (c : ℤ) (a b d : ℕ) (x y : V3 ℤ) :
    (C c * (C (x 0)+X*C (y 0))^a * (C (x 1)+X*C (y 1))^b *
      (C (x 2)+X*C (y 2))^d : ℤ[X]).coeff 1 =
      c*((a:ℤ)*x 0^(a-1)*x 1^b*x 2^d*y 0 +
      (b:ℤ)*x 0^a*x 1^(b-1)*x 2^d*y 1 +
      (d:ℤ)*x 0^a*x 1^b*x 2^(d-1)*y 2) := by
  rw [show ∀ p : ℤ[X], p.coeff 1 = p.derivative.eval 0 from fun p => by
    rw [← coeff_zero_eq_eval_zero,coeff_derivative]
    simp]
  simp [derivative_mul,derivative_pow]
  ring

private theorem line_coeff (Q : Quartic ℤ) (x y : V3 ℤ) :
    (line Q x y).coeff 1 = ∑ j : Fin 3, grad Q x j * y j := by
  simp only [line,evalQ,Function.comp_apply,Polynomial.finsetSum_coeff,line_term,
    Fin.sum_univ_three,grad,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  norm_num
  ring

private theorem line_basis (Q : Quartic ℤ) (x : V3 ℤ) (j : Fin 3) :
    (line Q x (basisV j)).coeff 1 = grad Q x j := by
  rw [line_coeff]
  change (fun i => grad Q x i) ⬝ᵥ basisV j = _
  exact dotProduct_single_one _ _

private theorem line_match (R W : Quartic ℤ) (B : Mat3 ℤ) (c : ℤ)
    (h : ∀ x, c * evalQ W x = evalQ R (B.adjugate *ᵥ x)) (x y : V3 ℤ) :
    C c * line W x y = line R (B.adjugate *ᵥ x) (B.adjugate *ᵥ y) := by
  apply Polynomial.eq_of_infinite_eval_eq
  have he : ∀ t : ℤ,
      (C c * line W x y).eval t =
        (line R (B.adjugate *ᵥ x) (B.adjugate *ᵥ y)).eval t := by
    intro t
    simpa only [eval_mul,eval_C,line_eval,mulVec_add,mulVec_smul] using h (x+t • y)
  have e : {z : ℤ | (C c * line W x y).eval z = (line R (B.adjugate *ᵥ x) (B.adjugate *ᵥ y)).eval z} =
      Set.univ := Set.eq_univ_of_forall he
  rw [e]
  exact Set.infinite_univ

private theorem adj_column (B : Mat3 ℤ) (i : Fin 3) :
    B.adjugate *ᵥ (B *ᵥ basisV i) = B.det • basisV i := by
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]

theorem column_constraints (R W : Quartic ℤ) (B : Mat3 ℤ) (c : ℤ)
    (hr : evenGradient R) (h : ∀ x, c * evalQ W x = evalQ R (B.adjugate *ᵥ x))
    (i : Fin 3) :
    B.det^4 ∣ c * evalQ W (B *ᵥ basisV i) ∧
      ∀ j : Fin 3, (2*B.det^3) ∣ c * grad W (B *ᵥ basisV i) j := by
  constructor
  · rw [h,adj_column,eval_scale]
    exact dvd_mul_right _ _
  · intro j
    have he := congrArg (fun f : ℤ[X] => f.coeff 1)
      (line_match R W B c h (B *ᵥ basisV i) (basisV j))
    change (C c * line W (B *ᵥ basisV i) (basisV j)).coeff 1 =
      (line R (B.adjugate *ᵥ (B *ᵥ basisV i)) (B.adjugate *ᵥ basisV j)).coeff 1 at he
    rw [coeff_C_mul,line_basis,adj_column,line_coeff] at he
    simp only [grad_scale,mul_assoc,← Finset.mul_sum] at he
    rw [he]
    have hd : (2:ℤ) ∣ ∑ k : Fin 3, grad R (basisV i) k *
        (B.adjugate *ᵥ basisV j) k := by
      apply Finset.dvd_sum
      intro k _
      exact (even_grad R hr (basisV i) k).mul_right _
    simpa only [mul_comm (2:ℤ) (B.det^3)] using mul_dvd_mul_left (B.det^3) hd

private theorem remove_scale {p : ℤ} (hp : p ≠ 0) (e k : ℕ) {z : ℤ}
    (h : p^k ∣ p^e*z) : p^(k-e) ∣ z := by
  by_cases hle : e ≤ k
  · have he : e+(k-e)=k := by omega
    have h' : p^e*p^(k-e) ∣ p^e*z := by rwa [← pow_add,he]
    exact (mul_dvd_mul_iff_left (pow_ne_zero e hp)).mp h'
  · simp [show k-e=0 by omega]

theorem powers_on_column (R W : Quartic ℤ) (B : Mat3 ℤ) (p : ℕ) (e v : ℕ)
    (hp : 0 < p) (hd : (p:ℤ)^v ∣ B.det) (hr : evenGradient R)
    (h : ∀ x, (p:ℤ)^e * evalQ W x = evalQ R (B.adjugate *ᵥ x))
    (i : Fin 3) :
    (p:ℤ)^(4*v-e) ∣ evalQ W (B *ᵥ basisV i) ∧
      ∀ j : Fin 3, (p:ℤ)^(3*v+(if p=2 then 1 else 0)-e) ∣ grad W (B *ᵥ basisV i) j := by
  have hp0 : (p:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne'
  obtain ⟨h4,h3⟩ := column_constraints R W B _ hr h i
  have hd4 : (p:ℤ)^(4*v) ∣ B.det^4 := by
    simpa only [pow_mul' (p:ℤ) 4 v] using pow_dvd_pow_of_dvd hd 4
  have hd3 : (p:ℤ)^(3*v) ∣ B.det^3 := by
    simpa only [pow_mul' (p:ℤ) 3 v] using pow_dvd_pow_of_dvd hd 3
  refine ⟨remove_scale hp0 e _ (hd4.trans h4),fun j => ?_⟩
  have hs : (p:ℤ)^(if p=2 then 1 else 0) ∣ 2 := by
    split <;> simp_all
  have hm : (p:ℤ)^(3*v+(if p=2 then 1 else 0)) ∣ 2*B.det^3 := by
    rw [pow_add,mul_comm ((p:ℤ)^(3*v))]
    exact mul_dvd_mul hs hd3
  exact remove_scale hp0 e _ (hm.trans (h3 j))

theorem certified_step (R Q W : Quartic ℤ) (B : Mat3 ℤ) (p : ℕ) (e v : ℕ)
    (k : Fin 3) (l : V3 ℤ) (hl : l k = 1)
    (hp : 0 < p) (hd : (p:ℤ)^v ∣ B.det) (hr : evenGradient R)
    (hQ : ∀ x, evalQ Q x = evalQ R (B.adjugate *ᵥ x))
    (hW : ∀ x, (p:ℤ)^e * evalQ W x = evalQ Q x)
    (hc : ∀ x, (p:ℤ)^(4*v-e) ∣ evalQ W x →
      (∀ j : Fin 3, (p:ℤ)^(3*v+(if p=2 then 1 else 0)-e) ∣ grad W x j) →
      (p:ℤ) ∣ l ⬝ᵥ x) :
    ∃ D : Mat3 ℤ, B = pivot k p l * D ∧ B.det = (p:ℤ)*D.det ∧
      ∀ x, evalQ Q (pivot k p l *ᵥ x) = (p:ℤ)^4 * evalQ R (D.adjugate *ᵥ x) := by
  have hn (i : Fin 3) : (p:ℤ) ∣ (l ᵥ* B) i := by
    obtain ⟨h4,h3⟩ := powers_on_column R W B p e v hp hd hr
      (fun x => (hW x).trans (hQ x)) i
    have he := hc _ h4 h3
    rw [basisV,mulVec_single_one] at he
    exact he
  obtain ⟨D,hD,hdet,hA⟩ := split B k p l hl hn
  exact ⟨D,hD,hdet,fun x => (hQ _).trans ((congrArg (evalQ R) (hA x)).trans (eval_scale R p _))⟩



def gridVec {n : ℕ} (x : V3 (Fin n)) : V3 ℤ := fun i => (x i).val

theorem grid_restrict (W : Quartic ℤ) (l : V3 ℤ) (p k r s : ℕ) (hp : 0 < p)
    (hk : 0 < k) (hr : r ≤ k) (hs : s ≤ k)
    (hc : ∀ x : V3 (Fin (p^k)),
      (p:ℤ)^r ∣ evalQ W (gridVec x) →
      (∀ j : Fin 3, (p:ℤ)^s ∣ grad W (gridVec x) j) →
      (p:ℤ) ∣ l ⬝ᵥ gridVec x) :
    ∀ x, (p:ℤ)^r ∣ evalQ W x → (∀ j : Fin 3, (p:ℤ)^s ∣ grad W x j) →
      (p:ℤ) ∣ l ⬝ᵥ x := by
  intro x hR hS
  let b : V3 (Fin (p^k)) := fun i =>
    ⟨(x i % ((p^k:ℕ):ℤ)).toNat,by
      have h : 0 < ((p^k:ℕ):ℤ) := by exact_mod_cast (pow_pos hp k)
      exact (Int.toNat_lt_toNat h).mpr (Int.emod_lt_of_pos _ h)⟩
  have hb (i : Fin 3) : gridVec b i = x i % ((p^k:ℕ):ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (pow_ne_zero k hp.ne')))
  have hcast (m : ℕ) (hm : m ≤ k) :
      Int.castRingHom (ZMod (p^m)) ∘ gridVec b = Int.castRingHom (ZMod (p^m)) ∘ x := by
    funext i
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
    rw [hb]
    exact (Int.mod_modEq _ _).of_dvd (by
      push_cast
      exact pow_dvd_pow _ hm)
  have hf : (p:ℤ)^r ∣ evalQ W (gridVec b) := by
    have h0 : ((p^r:ℕ):ℤ) ∣ evalQ W x := by exact_mod_cast hR
    have hh : ((p^r:ℕ):ℤ) ∣ evalQ W (gridVec b) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      let φ := Int.castRingHom (ZMod (p^r))
      change φ (evalQ W (gridVec b)) = 0
      rw [eval_map,hcast r hr,← eval_map]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h0
    exact_mod_cast hh
  have hg (j : Fin 3) : (p:ℤ)^s ∣ grad W (gridVec b) j := by
    have h0 : ((p^s:ℕ):ℤ) ∣ grad W x j := by exact_mod_cast (hS j)
    have hh : ((p^s:ℕ):ℤ) ∣ grad W (gridVec b) j := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      let φ := Int.castRingHom (ZMod (p^s))
      change φ (grad W (gridVec b) j) = 0
      rw [grad_map,hcast s hs,← grad_map]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h0
    exact_mod_cast hh
  have hh := hc b hf hg
  let φ := Int.castRingHom (ZMod p)
  have hh' : φ (l ⬝ᵥ gridVec b) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hh
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  change φ (l ⬝ᵥ x) = 0
  have he := hcast 1 (by omega)
  rw [pow_one] at he
  rw [RingHom.map_dotProduct,← he,← RingHom.map_dotProduct]
  exact hh'

def fourthCoeff {R : Type} [CommRing R] (c : R) (l : V3 R) : Quartic R :=
  ![c*l 2^4,4*c*l 1*l 2^3,6*c*l 1^2*l 2^2,4*c*l 1^3*l 2,c*l 1^4,
    4*c*l 0*l 2^3,12*c*l 0*l 1*l 2^2,12*c*l 0*l 1^2*l 2,4*c*l 0*l 1^3,
    6*c*l 0^2*l 2^2,12*c*l 0^2*l 1*l 2,6*c*l 0^2*l 1^2,
    4*c*l 0^3*l 2,4*c*l 0^3*l 1,c*l 0^4]

set_option maxHeartbeats 1200000 in
theorem eval_fourth {R : Type} [CommRing R] (c : R) (l x : V3 R) :
    evalQ (fourthCoeff c l) x = c * (l ⬝ᵥ x)^4 := by
  simp [evalQ,fourthCoeff,exponents,Fin.sum_univ_succ,dotProduct]
  ring

theorem fourth_forces (W : Quartic ℤ) (l : V3 ℤ) (p : ℕ) (hp : p.Prime)
    (c : ZMod p) (hc : c ≠ 0)
    (hW : (Int.castRingHom (ZMod p)) ∘ W =
      fourthCoeff c ((Int.castRingHom (ZMod p)) ∘ l)) :
    ∀ x, (p:ℤ) ∣ evalQ W x → (p:ℤ) ∣ l ⬝ᵥ x := by
  have : Fact p.Prime := ⟨hp⟩
  intro x hx
  let φ := Int.castRingHom (ZMod p)
  have h0 : φ (evalQ W x) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hx
  rw [eval_map,hW,eval_fourth,← RingHom.map_dotProduct] at h0
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_left hc)


theorem cube_forces (W : Quartic ℤ) (p : ℕ) (hp : p.Prime) (j k : Fin 3)
    (i : Fin 15) (c : ZMod p) (hc : c ≠ 0)
    (he : ∀ l : Fin 3, exponents i l - (if j=l then 1 else 0) = if l=k then 3 else 0)
    (hW : ∀ u : Fin 15, (W u : ZMod p) * (exponents u j : ZMod p) =
      if i=u then c else 0) :
    ∀ x, (p:ℤ) ∣ grad W x j → (p:ℤ) ∣ x k := by
  have : Fact p.Prime := ⟨hp⟩
  intro x hx
  let φ := Int.castRingHom (ZMod p)
  have h0 : φ (grad W x j) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hx
  rw [grad_map] at h0
  have hv : grad (φ ∘ W) (φ ∘ x) j = c * (φ (x k))^3 := by
    unfold grad
    simp only [Function.comp_apply]
    change (∑ u : Fin 15,
      ((W u:ZMod p) * (exponents u j:ZMod p)) *
        φ (x 0) ^ (exponents u 0 - (if j = 0 then 1 else 0)) *
        φ (x 1) ^ (exponents u 1 - (if j = 1 then 1 else 0)) *
        φ (x 2) ^ (exponents u 2 - (if j = 2 then 1 else 0))) = _
    simp only [hW,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,he]
    fin_cases k <;> simp
  rw [hv] at h0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_left hc))

theorem even_scaled_grad (R Q : Quartic ℤ) (B : Mat3 ℤ) (c : ℤ)
    (hr : evenGradient R) (h : ∀ x, evalQ Q x = c * evalQ R (B.adjugate *ᵥ x))
    (x : V3 ℤ) (j : Fin 3) :
    2*c ∣ grad Q x j := by
  let y := basisV j
  have he : line Q x y = C c * line R (B.adjugate *ᵥ x) (B.adjugate *ᵥ y) := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hh : ∀ t : ℤ, (line Q x y).eval t =
        (C c * line R (B.adjugate *ᵥ x) (B.adjugate *ᵥ y)).eval t := by
      intro t
      simpa only [eval_mul,eval_C,line_eval,mulVec_add,mulVec_smul] using h (x+t • y)
    have hset : {t : ℤ | (line Q x y).eval t =
        (C c * line R (B.adjugate *ᵥ x) (B.adjugate *ᵥ y)).eval t} = Set.univ :=
      Set.eq_univ_of_forall hh
    rw [hset]
    exact Set.infinite_univ
  have hh := congrArg (fun f : ℤ[X] => f.coeff 1) he
  change (line Q x (basisV j)).coeff 1 =
    (C c * line R (B.adjugate *ᵥ x) (B.adjugate *ᵥ basisV j)).coeff 1 at hh
  rw [line_basis,coeff_C_mul,line_coeff] at hh
  rw [hh]
  have hd : (2:ℤ) ∣ ∑ k : Fin 3, grad R (B.adjugate *ᵥ x) k *
      (B.adjugate *ᵥ basisV j) k := by
    apply Finset.dvd_sum
    intro k _
    exact (even_grad R hr _ k).mul_right _
  simpa only [mul_comm (2:ℤ) c] using mul_dvd_mul_left c hd

def redCoeff (t c p q : ℤ) : Quartic ℤ :=
  let P := 3*p
  let Z := 2*q
  ![-c^5*P^2*t^2-5*c^5*P*Z*t-4*c^5*Z^2,
    2*(-4*c^7*P^2*t-5*c^7*P*q+18*P*t^3+18*Z*t^2),
    -3*c^9*P^2+27*c^2*P*t^2+27*c^2*Z*t,
    2*(2*c^4*P*t+7*c^4*q),
    c^6*P,
    2*(c^8*P^2-3*c*P*t^2-3*c*Z*t),
    2*(-3*c^3*P*t-3*c^3*Z),
    0,
    2*(-3*t),
    3*c^4*P,
    0,
    3*c,
    2*1,
    0,
    0]

set_option maxHeartbeats 1200000 in
theorem eval_redCoeff (t c p q : ℤ) (x : V3 ℤ) :
    evalQ (redCoeff t c p q) x = FctCubeSeven.HK.red t c (3*p) (2*q) (x 0) (x 1) (x 2) := by
  simp [evalQ,redCoeff,exponents,Fin.sum_univ_succ,FctCubeSeven.HK.red]
  ring

set_option maxHeartbeats 1200000 in
theorem red_even (t c p q : ℤ) : evenGradient (redCoeff t c p q) := by
  intro i j
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact dvd_mul_of_dvd_right (by decide +kernel) _
    | exact (dvd_mul_right (2:ℤ) _).mul_right _
    | norm_num [redCoeff,exponents]

end FctCubeSeven.HK.PrimeFilter

/-!
A compact reduction of a prime grid to three projective charts.
The two tests in each chart are homogeneous and the desired linear
congruence is unchanged by a nonzero scale.
-/
namespace FctCubeSeven.HK.PrimeFilter
open Matrix Pivot

private abbrev Test {p : ℕ} (r s : ℕ) (W : Quartic (ZMod p)) (l z : V3 (ZMod p)) : Prop :=
  (r=0 ∨ evalQ W z = 0) → (s=0 ∨ ∀ j : Fin 3, grad W z j = 0) → l ⬝ᵥ z = 0

abbrev charts (p r s : ℕ) (W : Quartic ℤ) (l : V3 ℤ) : Prop :=
  let φ := Int.castRingHom (ZMod p)
  (∀ a b : Fin p, Test r s (φ ∘ W) (φ ∘ l) ![((a.val:ℕ):ZMod p),((b.val:ℕ):ZMod p),1]) ∧
  (∀ a : Fin p, Test r s (φ ∘ W) (φ ∘ l) ![((a.val:ℕ):ZMod p),1,0]) ∧
  Test r s (φ ∘ W) (φ ∘ l) ![1,0,0]

private theorem scale_mod (p : ℕ) [NeZero p] (W : Quartic ℤ) (a : ZMod p) (z : V3 (ZMod p)) :
    let φ := Int.castRingHom (ZMod p)
    evalQ (φ ∘ W) (a • z) = a^4 * evalQ (φ ∘ W) z ∧
      ∀ j : Fin 3, grad (φ ∘ W) (a • z) j = a^3 * grad (φ ∘ W) z j := by
  let φ := Int.castRingHom (ZMod p)
  let x : V3 ℤ := fun j => (z j).val
  have hx : φ ∘ x = z := by funext j; simp [φ,x]
  have ha : φ (a.val:ℤ) = a := by simp [φ]
  have ha' : φ ∘ ((a.val:ℤ) • x) = a • z := by
    funext j
    change φ ((a.val:ℤ)*x j) = a*z j
    simp only [map_mul,ha,show φ (x j) = z j from congrFun hx j]
  constructor
  · have h := congrArg φ (eval_scale W (a.val:ℤ) x)
    simpa only [eval_map,map_mul,map_pow,ha,ha',hx] using h
  · intro j
    have h := congrArg φ (grad_scale W (a.val:ℤ) x j)
    simpa only [grad_map,map_mul,map_pow,ha,ha',hx] using h

theorem charts_sound (p r s : ℕ) (hp : p.Prime) (W : Quartic ℤ) (l : V3 ℤ)
    (h : charts p r s W l) (x : V3 ℤ)
    (hv : (p:ℤ)^r ∣ evalQ W x) (hg : ∀ j : Fin 3, (p:ℤ)^s ∣ grad W x j) :
    (p:ℤ) ∣ l ⬝ᵥ x := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let φ := Int.castRingHom (ZMod p)
  let z : V3 (ZMod p) := φ ∘ x
  let c := φ ∘ l
  have hv' : r=0 ∨ evalQ (φ ∘ W) z = 0 := by
    by_cases hr : r=0
    · exact Or.inl hr
    · right
      rw [show z=φ ∘ x from rfl,← eval_map]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      simpa only [pow_one] using (pow_dvd_pow (p:ℤ) (Nat.pos_of_ne_zero hr)).trans hv
  have hg' : s=0 ∨ ∀ j : Fin 3, grad (φ ∘ W) z j = 0 := by
    by_cases hs : s=0
    · exact Or.inl hs
    · right
      intro j
      rw [show z=φ ∘ x from rfl,← grad_map]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      simpa only [pow_one] using (pow_dvd_pow (p:ℤ) (Nat.pos_of_ne_zero hs)).trans (hg j)
  have norm (a : ZMod p) (ha : a ≠ 0) (ht : Test r s (φ ∘ W) c (a⁻¹ • z)) :
      c ⬝ᵥ z = 0 := by
    obtain ⟨h0,h1⟩ := scale_mod p W a⁻¹ z
    have he : c ⬝ᵥ (a⁻¹ • z) = 0 := by
      apply ht
      · exact hv'.imp id (fun hx => by rw [h0,hx,mul_zero])
      · exact hg'.imp id (fun hx j => by rw [h1,hx j,mul_zero])
    rw [dotProduct_smul,smul_eq_mul,mul_eq_zero] at he
    exact he.resolve_left (inv_ne_zero ha)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  change φ (l ⬝ᵥ x) = 0
  rw [RingHom.map_dotProduct]
  change c ⬝ᵥ z = 0
  by_cases hz2 : z 2 = 0
  · by_cases hz1 : z 1 = 0
    · by_cases hz0 : z 0 = 0
      · have hz : z = 0 := by
          ext i
          fin_cases i
          · exact hz0
          · exact hz1
          · exact hz2
        rw [hz,dotProduct_zero]
      · apply norm (z 0) hz0
        have he : (z 0)⁻¹ • z = ![1,0,0] := by
          ext i
          fin_cases i <;> simp [hz0,hz1,hz2,Pi.smul_apply,smul_eq_mul]
        rw [he]
        exact h.2.2
    · apply norm (z 1) hz1
      let a : ZMod p := (z 1)⁻¹ * z 0
      have he : (z 1)⁻¹ • z = ![a,1,0] := by
        ext i
        fin_cases i <;> simp [a,hz1,hz2,Pi.smul_apply,smul_eq_mul]
      rw [he]
      simpa only [ZMod.natCast_zmod_val] using h.2.1 ⟨a.val,ZMod.val_lt _⟩
  · apply norm (z 2) hz2
    let a : ZMod p := (z 2)⁻¹ * z 0
    let b : ZMod p := (z 2)⁻¹ * z 1
    have he : (z 2)⁻¹ • z = ![a,b,1] := by
      ext i
      fin_cases i <;> simp [a,b,hz2,Pi.smul_apply,smul_eq_mul]
    rw [he]
    simpa only [ZMod.natCast_zmod_val] using h.1 ⟨a.val,ZMod.val_lt _⟩ ⟨b.val,ZMod.val_lt _⟩

end FctCubeSeven.HK.PrimeFilter

/-!
Exact coefficient substitution for a single modified row.
All coefficients are checked by a universal polynomial identity.
-/
namespace FctCubeSeven.HK.PrimeFilter
open Matrix Pivot Octic Octic.Pull

set_option maxHeartbeats 2400000 in
def transform (Q : Quartic ℤ) (k : Fin 3) (r : V3 ℤ) : Quartic ℤ :=
  if k = 0 then
    ![Q 0+Q 5*r 2+Q 9*r 2^2+Q 12*r 2^3+Q 14*r 2^4,
      Q 1+Q 5*r 1+Q 6*r 2+2*Q 9*r 1*r 2+Q 10*r 2^2+3*Q 12*r 1*r 2^2+Q 13*r 2^3+4*Q 14*r 1*r 2^3,
      Q 2+Q 6*r 1+Q 7*r 2+Q 9*r 1^2+2*Q 10*r 1*r 2+Q 11*r 2^2+3*Q 12*r 1^2*r 2+3*Q 13*r 1*r 2^2+6*Q 14*r 1^2*r 2^2,
      Q 3+Q 7*r 1+Q 8*r 2+Q 10*r 1^2+2*Q 11*r 1*r 2+Q 12*r 1^3+3*Q 13*r 1^2*r 2+4*Q 14*r 1^3*r 2,
      Q 4+Q 8*r 1+Q 11*r 1^2+Q 13*r 1^3+Q 14*r 1^4,
      Q 5*r 0+2*Q 9*r 0*r 2+3*Q 12*r 0*r 2^2+4*Q 14*r 0*r 2^3,
      Q 6*r 0+2*Q 9*r 0*r 1+2*Q 10*r 0*r 2+6*Q 12*r 0*r 1*r 2+3*Q 13*r 0*r 2^2+12*Q 14*r 0*r 1*r 2^2,
      Q 7*r 0+2*Q 10*r 0*r 1+2*Q 11*r 0*r 2+3*Q 12*r 0*r 1^2+6*Q 13*r 0*r 1*r 2+12*Q 14*r 0*r 1^2*r 2,
      Q 8*r 0+2*Q 11*r 0*r 1+3*Q 13*r 0*r 1^2+4*Q 14*r 0*r 1^3,
      Q 9*r 0^2+3*Q 12*r 0^2*r 2+6*Q 14*r 0^2*r 2^2,
      Q 10*r 0^2+3*Q 12*r 0^2*r 1+3*Q 13*r 0^2*r 2+12*Q 14*r 0^2*r 1*r 2,
      Q 11*r 0^2+3*Q 13*r 0^2*r 1+6*Q 14*r 0^2*r 1^2,
      Q 12*r 0^3+4*Q 14*r 0^3*r 2,
      Q 13*r 0^3+4*Q 14*r 0^3*r 1,
      Q 14*r 0^4]
  else if k = 1 then
    ![Q 0+Q 1*r 2+Q 2*r 2^2+Q 3*r 2^3+Q 4*r 2^4,
      Q 1*r 1+2*Q 2*r 1*r 2+3*Q 3*r 1*r 2^2+4*Q 4*r 1*r 2^3,
      Q 2*r 1^2+3*Q 3*r 1^2*r 2+6*Q 4*r 1^2*r 2^2,
      Q 3*r 1^3+4*Q 4*r 1^3*r 2,
      Q 4*r 1^4,
      Q 1*r 0+2*Q 2*r 0*r 2+3*Q 3*r 0*r 2^2+4*Q 4*r 0*r 2^3+Q 5+Q 6*r 2+Q 7*r 2^2+Q 8*r 2^3,
      2*Q 2*r 0*r 1+6*Q 3*r 0*r 1*r 2+12*Q 4*r 0*r 1*r 2^2+Q 6*r 1+2*Q 7*r 1*r 2+3*Q 8*r 1*r 2^2,
      3*Q 3*r 0*r 1^2+12*Q 4*r 0*r 1^2*r 2+Q 7*r 1^2+3*Q 8*r 1^2*r 2,
      4*Q 4*r 0*r 1^3+Q 8*r 1^3,
      Q 2*r 0^2+3*Q 3*r 0^2*r 2+6*Q 4*r 0^2*r 2^2+Q 6*r 0+2*Q 7*r 0*r 2+3*Q 8*r 0*r 2^2+Q 9+Q 10*r 2+Q 11*r 2^2,
      3*Q 3*r 0^2*r 1+12*Q 4*r 0^2*r 1*r 2+2*Q 7*r 0*r 1+6*Q 8*r 0*r 1*r 2+Q 10*r 1+2*Q 11*r 1*r 2,
      6*Q 4*r 0^2*r 1^2+3*Q 8*r 0*r 1^2+Q 11*r 1^2,
      Q 3*r 0^3+4*Q 4*r 0^3*r 2+Q 7*r 0^2+3*Q 8*r 0^2*r 2+Q 10*r 0+2*Q 11*r 0*r 2+Q 12+Q 13*r 2,
      4*Q 4*r 0^3*r 1+3*Q 8*r 0^2*r 1+2*Q 11*r 0*r 1+Q 13*r 1,
      Q 4*r 0^4+Q 8*r 0^3+Q 11*r 0^2+Q 13*r 0+Q 14]
  else
    ![Q 0*r 2^4,
      4*Q 0*r 1*r 2^3+Q 1*r 2^3,
      6*Q 0*r 1^2*r 2^2+3*Q 1*r 1*r 2^2+Q 2*r 2^2,
      4*Q 0*r 1^3*r 2+3*Q 1*r 1^2*r 2+2*Q 2*r 1*r 2+Q 3*r 2,
      Q 0*r 1^4+Q 1*r 1^3+Q 2*r 1^2+Q 3*r 1+Q 4,
      4*Q 0*r 0*r 2^3+Q 5*r 2^3,
      12*Q 0*r 0*r 1*r 2^2+3*Q 1*r 0*r 2^2+3*Q 5*r 1*r 2^2+Q 6*r 2^2,
      12*Q 0*r 0*r 1^2*r 2+6*Q 1*r 0*r 1*r 2+2*Q 2*r 0*r 2+3*Q 5*r 1^2*r 2+2*Q 6*r 1*r 2+Q 7*r 2,
      4*Q 0*r 0*r 1^3+3*Q 1*r 0*r 1^2+2*Q 2*r 0*r 1+Q 3*r 0+Q 5*r 1^3+Q 6*r 1^2+Q 7*r 1+Q 8,
      6*Q 0*r 0^2*r 2^2+3*Q 5*r 0*r 2^2+Q 9*r 2^2,
      12*Q 0*r 0^2*r 1*r 2+3*Q 1*r 0^2*r 2+6*Q 5*r 0*r 1*r 2+2*Q 6*r 0*r 2+2*Q 9*r 1*r 2+Q 10*r 2,
      6*Q 0*r 0^2*r 1^2+3*Q 1*r 0^2*r 1+Q 2*r 0^2+3*Q 5*r 0*r 1^2+2*Q 6*r 0*r 1+Q 7*r 0+Q 9*r 1^2+Q 10*r 1+Q 11,
      4*Q 0*r 0^3*r 2+3*Q 5*r 0^2*r 2+2*Q 9*r 0*r 2+Q 12*r 2,
      4*Q 0*r 0^3*r 1+Q 1*r 0^3+3*Q 5*r 0^2*r 1+Q 6*r 0^2+2*Q 9*r 0*r 1+Q 10*r 0+Q 12*r 1+Q 13,
      Q 0*r 0^4+Q 5*r 0^3+Q 9*r 0^2+Q 12*r 0+Q 14]

def rowOf (k : Fin 3) (p : ℤ) (l : V3 ℤ) : V3 ℤ :=
  fun j => if j = k then p else -l j

set_option maxHeartbeats 5000000 in
theorem eval_transform (Q : Quartic ℤ) (k : Fin 3) (p : ℤ) (l x : V3 ℤ) :
    evalQ (transform Q k (rowOf k p l)) x = evalQ Q (pivot k p l *ᵥ x) := by
  fin_cases k <;> simp [evalQ,transform,rowOf,pivot,exponents,mulVec,dotProduct,
    Fin.sum_univ_succ] <;> ring

def coeffDiv (Q : Quartic ℤ) (d : ℤ) : Quartic ℤ := fun i => Q i / d

abbrev scaledBy (Q W : Quartic ℤ) (d : ℤ) : Prop := ∀ i, d * W i = Q i

theorem coeffDiv_sound (Q W : Quartic ℤ) (d : ℤ) (hc : scaledBy Q W d) (x : V3 ℤ) :
    d * evalQ W x = evalQ Q x := by
  simp only [evalQ,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hc i]
  ring

set_option maxHeartbeats 2400000 in
def source (f g h : ℤ) : Quartic ℤ :=
  let s : ℤ := -432
  let G := 4*g
  let H := 2304*h
  ![Kron.r004 s f G H*4608^4,
    Kron.r013 s f G H*24^1*4608^3,
    Kron.r022 s f G H*24^2*4608^2,
    Kron.r031 s f G H*24^3*4608^1,
    Kron.r040 s f G H*24^4,
    Kron.r103 s f G H*2^1*4608^3,
    Kron.r112 s f G H*2^1*24^1*4608^2,
    Kron.r121 s f G H*2^1*24^2*4608^1,
    Kron.r130 s f G H*2^1*24^3,
    Kron.r202 s f G H*2^2*4608^2,
    Kron.r211 s f G H*2^2*24^1*4608^1,
    Kron.r220 s f G H*2^2*24^2,
    Kron.r301 s f G H*2^3*4608^1,
    Kron.r310 s f G H*2^3*24^1,
    Kron.r400 s f G H*2^4]

set_option maxHeartbeats 1800000 in
theorem source_eval (f g h : ℤ) (x : V3 ℤ) :
    evalQ (source f g h) x = encoded f g h x := by
  simp [source,encoded,Kron.reconstructed,evalQ,exponents,Fin.sum_univ_succ]
  ring

set_option maxRecDepth 4096 in
private def original0 (f g h : ℤ) : ℤ :=
  -3*g^(3 : ℕ)*h^(1 : ℕ)-3*f^(1 : ℕ)*h^(2 : ℕ)+237*f^(2 : ℕ)*g^(4 : ℕ)-24*f^(3 : ℕ)*g^(1 : ℕ)*h^(1 : ℕ)+1908*f^(5 : ℕ)*g^(2 : ℕ)+3888*f^(8 : ℕ)

set_option maxRecDepth 4096 in
private def original1 (f g h : ℤ) : ℤ :=
  84*g^(2 : ℕ)*h^(2 : ℕ)-252*f^(1 : ℕ)*g^(6 : ℕ)-4920*f^(2 : ℕ)*g^(3 : ℕ)*h^(1 : ℕ)+1800*f^(3 : ℕ)*h^(2 : ℕ)+5304*f^(4 : ℕ)*g^(4 : ℕ)-13824*f^(5 : ℕ)*g^(1 : ℕ)*h^(1 : ℕ)+101088*f^(7 : ℕ)*g^(2 : ℕ)+279936*f^(10 : ℕ)

set_option maxRecDepth 4096 in
private def original2 (f g h : ℤ) : ℤ :=
  -735*g^(1 : ℕ)*h^(3 : ℕ)+147*g^(8 : ℕ)+1323*f^(1 : ℕ)*g^(5 : ℕ)*h^(1 : ℕ)+45990*f^(2 : ℕ)*g^(2 : ℕ)*h^(2 : ℕ)+37842*f^(3 : ℕ)*g^(6 : ℕ)-413316*f^(4 : ℕ)*g^(3 : ℕ)*h^(1 : ℕ)-277992*f^(5 : ℕ)*h^(2 : ℕ)-269568*f^(6 : ℕ)*g^(4 : ℕ)-3557520*f^(7 : ℕ)*g^(1 : ℕ)*h^(1 : ℕ)-1679616*f^(9 : ℕ)*g^(2 : ℕ)+7558272*f^(12 : ℕ)

set_option maxRecDepth 4096 in
private def original3 (f g h : ℤ) : ℤ :=
  2058*h^(4 : ℕ)-2058*g^(7 : ℕ)*h^(1 : ℕ)+14406*f^(1 : ℕ)*g^(4 : ℕ)*h^(2 : ℕ)-100548*f^(2 : ℕ)*g^(1 : ℕ)*h^(3 : ℕ)+58800*f^(2 : ℕ)*g^(8 : ℕ)-1771644*f^(3 : ℕ)*g^(5 : ℕ)*h^(1 : ℕ)-1241352*f^(4 : ℕ)*g^(2 : ℕ)*h^(2 : ℕ)+38379600*f^(5 : ℕ)*g^(6 : ℕ)+52066800*f^(6 : ℕ)*g^(3 : ℕ)*h^(1 : ℕ)+28180224*f^(7 : ℕ)*h^(2 : ℕ)+446754528*f^(8 : ℕ)*g^(4 : ℕ)+364896576*f^(9 : ℕ)*g^(1 : ℕ)*h^(1 : ℕ)+1326056832*f^(11 : ℕ)*g^(2 : ℕ)+90699264*f^(14 : ℕ)

set_option maxRecDepth 4096 in
private def original4 (f g h : ℤ) : ℤ :=
  7203*g^(6 : ℕ)*h^(2 : ℕ)-93639*f^(1 : ℕ)*g^(3 : ℕ)*h^(3 : ℕ)-7203*f^(1 : ℕ)*g^(10 : ℕ)-157437*f^(2 : ℕ)*h^(4 : ℕ)-137886*f^(2 : ℕ)*g^(7 : ℕ)*h^(1 : ℕ)+8535555*f^(3 : ℕ)*g^(4 : ℕ)*h^(2 : ℕ)+10097136*f^(4 : ℕ)*g^(1 : ℕ)*h^(3 : ℕ)-7056588*f^(4 : ℕ)*g^(8 : ℕ)-151081308*f^(5 : ℕ)*g^(5 : ℕ)*h^(1 : ℕ)-50757840*f^(6 : ℕ)*g^(2 : ℕ)*h^(2 : ℕ)-1420958700*f^(7 : ℕ)*g^(6 : ℕ)-3298077648*f^(8 : ℕ)*g^(3 : ℕ)*h^(1 : ℕ)-1156205664*f^(9 : ℕ)*h^(2 : ℕ)-14633304480*f^(10 : ℕ)*g^(4 : ℕ)-13529306880*f^(11 : ℕ)*g^(1 : ℕ)*h^(1 : ℕ)-38713469184*f^(13 : ℕ)*g^(2 : ℕ)+408146688*f^(16 : ℕ)

set_option maxRecDepth 4096 in
private def original5 (f g h : ℤ) : ℤ :=
  14*h^(3 : ℕ)+98*g^(7 : ℕ)-270*f^(1 : ℕ)*g^(4 : ℕ)*h^(1 : ℕ)+1284*f^(2 : ℕ)*g^(1 : ℕ)*h^(2 : ℕ)-28916*f^(3 : ℕ)*g^(5 : ℕ)-36936*f^(4 : ℕ)*g^(2 : ℕ)*h^(1 : ℕ)-310608*f^(6 : ℕ)*g^(3 : ℕ)-163296*f^(7 : ℕ)*h^(1 : ℕ)-793152*f^(9 : ℕ)*g^(1 : ℕ)

set_option maxRecDepth 4096 in
private def original6 (f g h : ℤ) : ℤ :=
  -1764*g^(6 : ℕ)*h^(1 : ℕ)-4032*f^(1 : ℕ)*g^(3 : ℕ)*h^(2 : ℕ)-15120*f^(2 : ℕ)*h^(3 : ℕ)+103824*f^(2 : ℕ)*g^(7 : ℕ)+368208*f^(3 : ℕ)*g^(4 : ℕ)*h^(1 : ℕ)+173664*f^(4 : ℕ)*g^(1 : ℕ)*h^(2 : ℕ)+5180544*f^(5 : ℕ)*g^(5 : ℕ)+5380992*f^(6 : ℕ)*g^(2 : ℕ)*h^(1 : ℕ)+40217472*f^(8 : ℕ)*g^(3 : ℕ)+11757312*f^(9 : ℕ)*h^(1 : ℕ)+80621568*f^(11 : ℕ)*g^(1 : ℕ)

set_option maxRecDepth 4096 in
private def original7 (f g h : ℤ) : ℤ :=
  12348*g^(5 : ℕ)*h^(2 : ℕ)+31752*f^(1 : ℕ)*g^(2 : ℕ)*h^(3 : ℕ)-21168*f^(1 : ℕ)*g^(9 : ℕ)-945504*f^(2 : ℕ)*g^(6 : ℕ)*h^(1 : ℕ)-928368*f^(3 : ℕ)*g^(3 : ℕ)*h^(2 : ℕ)+2109240*f^(4 : ℕ)*h^(3 : ℕ)+5469912*f^(4 : ℕ)*g^(7 : ℕ)-57733560*f^(5 : ℕ)*g^(4 : ℕ)*h^(1 : ℕ)-36146736*f^(6 : ℕ)*g^(1 : ℕ)*h^(2 : ℕ)+105633072*f^(7 : ℕ)*g^(5 : ℕ)-223039008*f^(8 : ℕ)*g^(2 : ℕ)*h^(1 : ℕ)+1091330496*f^(10 : ℕ)*g^(3 : ℕ)+581986944*f^(11 : ℕ)*h^(1 : ℕ)+3673320192*f^(13 : ℕ)*g^(1 : ℕ)

set_option maxRecDepth 4096 in
private def original8 (f g h : ℤ) : ℤ :=
  -24010*g^(4 : ℕ)*h^(3 : ℕ)+4802*g^(11 : ℕ)-104958*f^(1 : ℕ)*g^(1 : ℕ)*h^(4 : ℕ)-24696*f^(1 : ℕ)*g^(8 : ℕ)*h^(1 : ℕ)+2743314*f^(2 : ℕ)*g^(5 : ℕ)*h^(2 : ℕ)+7461720*f^(3 : ℕ)*g^(2 : ℕ)*h^(3 : ℕ)+4448416*f^(3 : ℕ)*g^(9 : ℕ)-102241440*f^(4 : ℕ)*g^(6 : ℕ)*h^(1 : ℕ)-151874352*f^(5 : ℕ)*g^(3 : ℕ)*h^(2 : ℕ)-69074208*f^(6 : ℕ)*h^(3 : ℕ)+2138743656*f^(6 : ℕ)*g^(7 : ℕ)+1808479872*f^(7 : ℕ)*g^(4 : ℕ)*h^(1 : ℕ)-51298272*f^(8 : ℕ)*g^(1 : ℕ)*h^(2 : ℕ)+24402837600*f^(9 : ℕ)*g^(5 : ℕ)+13902181632*f^(10 : ℕ)*g^(2 : ℕ)*h^(1 : ℕ)+76527504000*f^(12 : ℕ)*g^(3 : ℕ)+5714053632*f^(13 : ℕ)*h^(1 : ℕ)+35372712960*f^(15 : ℕ)*g^(1 : ℕ)

set_option maxRecDepth 4096 in
private def original9 (f g h : ℤ) : ℤ :=
  882*g^(4 : ℕ)*h^(2 : ℕ)-8757*f^(1 : ℕ)*g^(1 : ℕ)*h^(3 : ℕ)-26901*f^(1 : ℕ)*g^(8 : ℕ)+148545*f^(2 : ℕ)*g^(5 : ℕ)*h^(1 : ℕ)+257850*f^(3 : ℕ)*g^(2 : ℕ)*h^(2 : ℕ)-2181546*f^(4 : ℕ)*g^(6 : ℕ)+389772*f^(5 : ℕ)*g^(3 : ℕ)*h^(1 : ℕ)+1143072*f^(6 : ℕ)*h^(2 : ℕ)-18831528*f^(7 : ℕ)*g^(4 : ℕ)-734832*f^(8 : ℕ)*g^(1 : ℕ)*h^(1 : ℕ)-42200352*f^(10 : ℕ)*g^(2 : ℕ)

set_option maxRecDepth 4096 in
private def original10 (f g h : ℤ) : ℤ :=
  -16464*g^(3 : ℕ)*h^(3 : ℕ)-4116*g^(10 : ℕ)+55566*f^(1 : ℕ)*h^(4 : ℕ)+420714*f^(1 : ℕ)*g^(7 : ℕ)*h^(1 : ℕ)+90090*f^(2 : ℕ)*g^(4 : ℕ)*h^(2 : ℕ)-1807596*f^(3 : ℕ)*g^(1 : ℕ)*h^(3 : ℕ)-16494072*f^(3 : ℕ)*g^(8 : ℕ)+3601260*f^(4 : ℕ)*g^(5 : ℕ)*h^(1 : ℕ)-1086696*f^(5 : ℕ)*g^(2 : ℕ)*h^(2 : ℕ)-161694144*f^(6 : ℕ)*g^(6 : ℕ)-43774992*f^(7 : ℕ)*g^(3 : ℕ)*h^(1 : ℕ)-30862944*f^(8 : ℕ)*h^(2 : ℕ)-614739456*f^(9 : ℕ)*g^(4 : ℕ)-396809280*f^(10 : ℕ)*g^(1 : ℕ)*h^(1 : ℕ)-1148857344*f^(12 : ℕ)*g^(2 : ℕ)

set_option maxRecDepth 4096 in
private def original11 (f g h : ℤ) : ℤ :=
  64827*g^(2 : ℕ)*h^(4 : ℕ)+21609*g^(9 : ℕ)*h^(1 : ℕ)-1515717*f^(1 : ℕ)*g^(6 : ℕ)*h^(2 : ℕ)-7199766*f^(2 : ℕ)*g^(3 : ℕ)*h^(3 : ℕ)-435708*f^(2 : ℕ)*g^(10 : ℕ)-4834242*f^(3 : ℕ)*h^(4 : ℕ)+117290124*f^(3 : ℕ)*g^(7 : ℕ)*h^(1 : ℕ)+295970598*f^(4 : ℕ)*g^(4 : ℕ)*h^(2 : ℕ)+184340772*f^(5 : ℕ)*g^(1 : ℕ)*h^(3 : ℕ)-2024763048*f^(5 : ℕ)*g^(8 : ℕ)-2375184060*f^(6 : ℕ)*g^(5 : ℕ)*h^(1 : ℕ)+298114344*f^(7 : ℕ)*g^(2 : ℕ)*h^(2 : ℕ)-28436318784*f^(8 : ℕ)*g^(6 : ℕ)-27610682544*f^(9 : ℕ)*g^(3 : ℕ)*h^(1 : ℕ)-5462741088*f^(10 : ℕ)*h^(2 : ℕ)-125792320896*f^(11 : ℕ)*g^(4 : ℕ)-61346714688*f^(12 : ℕ)*g^(1 : ℕ)*h^(1 : ℕ)-170333217792*f^(14 : ℕ)*g^(2 : ℕ)

set_option maxRecDepth 4096 in
private def original12 (f g h : ℤ) : ℤ :=
  10290*g^(1 : ℕ)*h^(4 : ℕ)+6174*g^(8 : ℕ)*h^(1 : ℕ)-297822*f^(1 : ℕ)*g^(5 : ℕ)*h^(2 : ℕ)-265608*f^(2 : ℕ)*g^(2 : ℕ)*h^(3 : ℕ)+2082108*f^(2 : ℕ)*g^(9 : ℕ)+3735072*f^(3 : ℕ)*g^(6 : ℕ)*h^(1 : ℕ)+278640*f^(4 : ℕ)*g^(3 : ℕ)*h^(2 : ℕ)-2667168*f^(5 : ℕ)*h^(3 : ℕ)-1405512*f^(5 : ℕ)*g^(7 : ℕ)+26034048*f^(6 : ℕ)*g^(4 : ℕ)*h^(1 : ℕ)+3429216*f^(7 : ℕ)*g^(1 : ℕ)*h^(2 : ℕ)-131220000*f^(8 : ℕ)*g^(5 : ℕ)+52907904*f^(9 : ℕ)*g^(2 : ℕ)*h^(1 : ℕ)-355238784*f^(11 : ℕ)*g^(3 : ℕ)

set_option maxRecDepth 4096 in
private def original13 (f g h : ℤ) : ℤ :=
  -86436*h^(5 : ℕ)-57624*g^(7 : ℕ)*h^(2 : ℕ)+3072594*f^(1 : ℕ)*g^(4 : ℕ)*h^(3 : ℕ)+627690*f^(1 : ℕ)*g^(11 : ℕ)+5649210*f^(2 : ℕ)*g^(1 : ℕ)*h^(4 : ℕ)-27230280*f^(2 : ℕ)*g^(8 : ℕ)*h^(1 : ℕ)-164057670*f^(3 : ℕ)*g^(5 : ℕ)*h^(2 : ℕ)-102862872*f^(4 : ℕ)*g^(2 : ℕ)*h^(3 : ℕ)+1131184656*f^(4 : ℕ)*g^(9 : ℕ)+1691346096*f^(5 : ℕ)*g^(6 : ℕ)*h^(1 : ℕ)-177631056*f^(6 : ℕ)*g^(3 : ℕ)*h^(2 : ℕ)-48009024*f^(7 : ℕ)*h^(3 : ℕ)+17450842824*f^(7 : ℕ)*g^(7 : ℕ)+18799731936*f^(8 : ℕ)*g^(4 : ℕ)*h^(1 : ℕ)+3734416224*f^(9 : ℕ)*g^(1 : ℕ)*h^(2 : ℕ)+87753427488*f^(10 : ℕ)*g^(5 : ℕ)+47987468928*f^(11 : ℕ)*g^(2 : ℕ)*h^(1 : ℕ)+143599609728*f^(13 : ℕ)*g^(3 : ℕ)

set_option maxRecDepth 4096 in
private def original14 (f g h : ℤ) : ℤ :=
  -45619*g^(5 : ℕ)*h^(3 : ℕ)-38416*g^(12 : ℕ)-308700*f^(1 : ℕ)*g^(2 : ℕ)*h^(4 : ℕ)+787185*f^(1 : ℕ)*g^(9 : ℕ)*h^(1 : ℕ)+11936841*f^(2 : ℕ)*g^(6 : ℕ)*h^(2 : ℕ)+9183321*f^(3 : ℕ)*g^(3 : ℕ)*h^(3 : ℕ)-103115453*f^(3 : ℕ)*g^(10 : ℕ)+2917215*f^(4 : ℕ)*h^(4 : ℕ)-156890502*f^(4 : ℕ)*g^(7 : ℕ)*h^(1 : ℕ)-48814569*f^(5 : ℕ)*g^(4 : ℕ)*h^(2 : ℕ)-39007332*f^(6 : ℕ)*g^(1 : ℕ)*h^(3 : ℕ)-1130381352*f^(6 : ℕ)*g^(8 : ℕ)-735887592*f^(7 : ℕ)*g^(5 : ℕ)*h^(1 : ℕ)-249475464*f^(8 : ℕ)*g^(2 : ℕ)*h^(2 : ℕ)-62312004*f^(9 : ℕ)*g^(6 : ℕ)+5751530064*f^(10 : ℕ)*g^(3 : ℕ)*h^(1 : ℕ)+2268426384*f^(11 : ℕ)*h^(2 : ℕ)+31364624304*f^(12 : ℕ)*g^(4 : ℕ)+27221116608*f^(13 : ℕ)*g^(1 : ℕ)*h^(1 : ℕ)+81663349824*f^(15 : ℕ)*g^(2 : ℕ)

def original (f g h : ℤ) : Quartic ℤ :=
  ![original0 f g h, original1 f g h, original2 f g h, original3 f g h, original4 f g h, original5 f g h, original6 f g h, original7 f g h, original8 f g h, original9 f g h, original10 f g h, original11 f g h, original12 f g h, original13 f g h, original14 f g h]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem scaled_source (f g h : ℤ) : scaledBy (source f g h) (original f g h) (221184^4) := by
  intro i
  fin_cases i <;> simp [source,original,original0, original1, original2, original3, original4,
    original5, original6, original7, original8, original9, original10, original11, original12,
    original13, original14,Kron.r004,Kron.r013,Kron.r022,Kron.r031,Kron.r040,
    Kron.r103,Kron.r112,Kron.r121,Kron.r130,Kron.r202,
    Kron.r211,Kron.r220,Kron.r301,Kron.r310,Kron.r400] <;> ring


end FctCubeSeven.HK.PrimeFilter

namespace FctCubeSeven.HK
open Matrix Pivot PrimeFilter Octic Octic.Pull

theorem Candidate.integral_source {a b c : ℤ} (s : Candidate a b c) :
    ∃ B : Mat3 ℤ, B.det^2 = 49 * relation s.f s.g s.h ∧
      ∀ x : V3 ℤ, evalQ (original s.f s.g s.h) x =
        evalQ (redCoeff s.t c s.p s.q) (B.adjugate *ᵥ x) := by
  obtain ⟨B,hB⟩ := s.gradient
  obtain ⟨hd,he⟩ := s.lattice_recovery B hB
  refine ⟨B,hd,fun x => ?_⟩
  apply mul_left_cancel₀ (show (221184:ℤ)^4 ≠ 0 by decide)
  rw [coeffDiv_sound _ _ _ (scaled_source _ _ _),source_eval,eval_redCoeff]
  exact (he x).symm

end FctCubeSeven.HK

/-!
For powers of two up to eight, an odd linear coordinate is its own
inverse. Normalize that coordinate to one and enumerate only the
remaining two coordinates. The value and derivative constraints
are homogeneous and their modulus may be a smaller power of two.
-/
namespace FctCubeSeven.HK.PrimeFilter
open Matrix Pivot

def pickA (i : Fin 3) : Fin 3 := if i=0 then 1 else 0
def pickB (i : Fin 3) : Fin 3 := if i=2 then 1 else 2

def unitSec {R : Type} [CommRing R] (i : Fin 3) (l : V3 R) (a b : R) : V3 R :=
  if i=0 then ![1-l 1*a-l 2*b,a,b]
  else if i=1 then ![a,1-l 0*a-l 2*b,b]
  else ![a,b,1-l 0*a-l 1*b]

theorem unitSec_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (i : Fin 3) (l : V3 R) (a b : R) :
    φ ∘ unitSec i l a b = unitSec i (φ ∘ l) (φ a) (φ b) := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [unitSec]

theorem unitSec_inv {R : Type} [CommRing R] (i : Fin 3) (l x : V3 R)
    (hl : l i=1) (hx : l ⬝ᵥ x=1) :
    unitSec i l (x (pickA i)) (x (pickB i)) = x := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [unitSec,pickA,pickB]
  all_goals
    first
    | change l (0:Fin 3) = 1 at hl
    | change l (1:Fin 3) = 1 at hl
    | change l (2:Fin 3) = 1 at hl
    simp only [dotProduct,Fin.sum_univ_three,hl,one_mul] at hx
    linear_combination -hx

private theorem odd_square (m : ℤ) (h : ¬ (2:ℤ) ∣ m) :
    (2:ℤ)^3 ∣ m^2-1 := by
  let n := m/2
  have h0 : m % 2 ≠ 0 := fun he => h (Int.dvd_of_emod_eq_zero he)
  have he : m=2*n+1 := by dsimp [n]; omega
  have hp : (2:ℤ) ∣ n*(n+1) := by
    by_cases hn : (2:ℤ) ∣ n
    · exact hn.mul_right _
    · have hn' : n % 2 ≠ 0 := fun he => hn (Int.dvd_of_emod_eq_zero he)
      have ht : (2:ℤ) ∣ n+1 := by omega
      exact ht.mul_left _
  obtain ⟨q,hq⟩ := hp
  refine ⟨q,?_⟩
  rw [he]
  linear_combination 4*hq

abbrev unitConditions (k r s : ℕ) (i : Fin 3)
    (W : Quartic ℤ) (l : V3 ℤ) : Prop :=
  ∀ a b : Fin (2^k),
    let z := unitSec i l (a.val:ℤ) (b.val:ℤ)
    (r=0 ∨ (2:ℤ)^r ∣ evalQ W z) →
    (s=0 ∨ ∀ j : Fin 3, (2:ℤ)^s ∣ grad W z j) →
    False

set_option maxHeartbeats 1200000 in
theorem unit_screen (k r s : ℕ) (i : Fin 3) (hk : k ≤ 3) (hr : r ≤ k) (hs : s ≤ k)
    (W : Quartic ℤ) (l : V3 ℤ) (hl : l i=1) (h : unitConditions k r s i W l) :
    ∀ x : V3 ℤ, (2:ℤ)^r ∣ evalQ W x →
      (∀ j : Fin 3, (2:ℤ)^s ∣ grad W x j) → (2:ℤ) ∣ l ⬝ᵥ x := by
  intro x hx hy
  by_contra hn
  let n := l ⬝ᵥ x
  let z : V3 ℤ := n • x
  have hz : l ⬝ᵥ z = n^2 := by
    dsimp only [z]
    rw [dotProduct_smul,smul_eq_mul,pow_two]
  have h8 := (pow_dvd_pow (2:ℤ) hk).trans (odd_square n hn)
  have hh : (((2:ℕ)^k):ℤ) ∣ n^2-1 := by exact_mod_cast h8
  have h1 : (n:ZMod ((2:ℕ)^k))^2=1 := by
    apply sub_eq_zero.mp
    simpa only [Int.cast_sub,Int.cast_pow,Int.cast_one] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2^k)).mpr hh
  let φ := Int.castRingHom (ZMod ((2:ℕ)^k))
  have : NeZero ((2:ℕ)^k) := ⟨pow_ne_zero _ (by decide)⟩
  let a : Fin (2^k) := ⟨(φ (z (pickA i))).val,ZMod.val_lt _⟩
  let b : Fin (2^k) := ⟨(φ (z (pickB i))).val,ZMod.val_lt _⟩
  let u := unitSec i l (a.val:ℤ) (b.val:ℤ)
  have ha : φ (a.val:ℤ) = φ (z (pickA i)) := by
    change ((↑a.val:ℤ):ZMod ((2:ℕ)^k)) = φ (z (pickA i))
    rw [Int.cast_natCast]
    exact ZMod.natCast_zmod_val _
  have hb : φ (b.val:ℤ) = φ (z (pickB i)) := by
    change ((↑b.val:ℤ):ZMod ((2:ℕ)^k)) = φ (z (pickB i))
    rw [Int.cast_natCast]
    exact ZMod.natCast_zmod_val _
  have hv : φ ∘ u = φ ∘ z := by
    rw [show u = unitSec i l (a.val:ℤ) (b.val:ℤ) from rfl,unitSec_map,ha,hb]
    refine unitSec_inv i (φ ∘ l) (φ ∘ z) ?_ ?_
    · change φ (l i)=1
      rw [hl,map_one]
    · rw [← RingHom.map_dotProduct,hz]
      rw [map_pow]
      exact h1
  have lower (m : ℕ) (hm : m ≤ k) :
      Int.castRingHom (ZMod ((2:ℕ)^m)) ∘ u = Int.castRingHom (ZMod ((2:ℕ)^m)) ∘ z := by
    let ψ := ZMod.castHom (pow_dvd_pow (2:ℕ) hm) (ZMod ((2:ℕ)^m))
    funext j
    have he := congrArg ψ (congrFun hv j)
    change ψ ((u j:ℤ):ZMod ((2:ℕ)^k)) = ψ ((z j:ℤ):ZMod ((2:ℕ)^k)) at he
    exact show ((u j:ℤ):ZMod ((2:ℕ)^m)) = ((z j:ℤ):ZMod ((2:ℕ)^m)) from
      by simpa only [map_intCast] using he
  have h4 : (2:ℤ)^r ∣ evalQ W u := by
    have hZ : (2:ℤ)^r ∣ evalQ W z := by
      dsimp only [z]
      rw [eval_scale]
      exact hx.mul_left _
    have hZ' : (((2:ℕ)^r):ℤ) ∣ evalQ W z := by exact_mod_cast hZ
    have hh' : (((2:ℕ)^r):ℤ) ∣ evalQ W u := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2^r)).mp
      change Int.castRingHom (ZMod ((2:ℕ)^r)) (evalQ W u) = 0
      rw [eval_map,lower r hr,← eval_map]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2^r)).mpr hZ'
    exact_mod_cast hh'
  have h5 (j : Fin 3) : (2:ℤ)^s ∣ grad W u j := by
    have hZ : (2:ℤ)^s ∣ grad W z j := by
      dsimp only [z]
      rw [grad_scale]
      exact (hy j).mul_left _
    have hZ' : (((2:ℕ)^s):ℤ) ∣ grad W z j := by exact_mod_cast hZ
    have hh' : (((2:ℕ)^s):ℤ) ∣ grad W u j := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2^s)).mp
      change Int.castRingHom (ZMod ((2:ℕ)^s)) (grad W u j) = 0
      rw [grad_map,lower s hs,← grad_map]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2^s)).mpr hZ'
    exact_mod_cast hh'
  exact h a b (Or.inr h4) (Or.inr h5)

end FctCubeSeven.HK.PrimeFilter

/-!
The lattice certificate is a deterministic succession of index-p
saturations. The final contradiction is either an integral value,
a derivative parity, or additivity modulo two of a nonzero quartic.
-/
namespace FctCubeSeven.HK.PrimeFilter
open Matrix Pivot Octic Octic.Pull

inductive Screen where
  | grid (k : ℕ)
  | fourth (c : ℤ)
  | cube (j k : Fin 3) (i : Fin 15) (c : ℤ)

structure CutStep where
  v : ℕ
  e : ℕ
  i : Fin 3
  row : V3 ℤ
  screen : Screen

inductive Fault where
  | value (x : V3 ℤ)
  | gradient (x : V3 ℤ) (j : Fin 3)
  | additive (x : V3 ℤ)

def normValue (v e : ℕ) : ℕ := 4*v-e

def normGrad (p v e : ℕ) : ℕ := 3*v+(if p=2 then 1 else 0)-e

def screenOK (p v e : ℕ) (W : Quartic ℤ) (l : V3 ℤ) (i : Fin 3) : Screen → Bool
  | .grid k =>
    if k=1 then decide (charts p (normValue v e) (normGrad p v e) W l)
    else if p=2 ∧ k≤3 then
      decide (l i=1 ∧ unitConditions k (min k (normValue v e)) (min k (normGrad p v e)) i W l)
    else
      let r := min k (normValue v e)
      let s := min k (normGrad p v e)
      decide (0 < k ∧ ∀ a b c : Fin (p^k),
        ¬ (p:ℤ) ∣ l ⬝ᵥ gridVec ![a,b,c] →
        (r=0 ∨ (p:ℤ)^r ∣ evalQ W (gridVec ![a,b,c])) →
        (s=0 ∨ ∀ j : Fin 3, (p:ℤ)^s ∣ grad W (gridVec ![a,b,c]) j) →
        False)
  | .fourth c =>
    decide (0 < normValue v e ∧ (c:ZMod p) ≠ 0 ∧
      ∀ i : Fin 15, (W i:ZMod p) = fourthCoeff (c:ZMod p) (fun j => (l j:ZMod p)) i)
  | .cube j k i c =>
    decide (0 < normGrad p v e ∧ (c:ZMod p) ≠ 0 ∧
      (∀ n : Fin 3, l n = basisV k n) ∧
      (∀ n : Fin 3, exponents i n-(if j=n then 1 else 0) = if n=k then 3 else 0) ∧
      ∀ u : Fin 15, (W u:ZMod p) * (exponents u j:ZMod p) = if i=u then (c:ZMod p) else 0)

theorem screen_sound (p v e : ℕ) (W : Quartic ℤ) (l : V3 ℤ) (i : Fin 3) (s : Screen)
    (hp : p.Prime) (h : screenOK p v e W l i s = true) (x : V3 ℤ)
    (h4 : (p:ℤ)^(normValue v e) ∣ evalQ W x)
    (h3 : ∀ j : Fin 3, (p:ℤ)^(normGrad p v e) ∣ grad W x j) :
    (p:ℤ) ∣ l ⬝ᵥ x := by
  cases s with
  | grid k =>
    by_cases he : k=1
    · have hh : decide (charts p (normValue v e) (normGrad p v e) W l) = true := by
        simpa only [screenOK,ite_eq_left he] using h
      exact charts_sound p _ _ hp W l (of_decide_eq_true hh) x h4 h3
    · by_cases hsmall : p=2 ∧ k≤3
      · obtain ⟨rfl,hkk⟩ := hsmall
        have hc : decide (l i=1 ∧ unitConditions k (min k (normValue v e))
            (min k (normGrad 2 v e)) i W l) = true := by
          rw [screenOK,ite_eq_right he,ite_eq_left (show 2=2 ∧ k≤3 from ⟨rfl,hkk⟩)] at h
          exact h
        obtain ⟨h0,h1⟩ := of_decide_eq_true hc
        exact unit_screen k _ _ i hkk (min_le_left _ _) (min_le_left _ _) W l h0 h1 x
          ((pow_dvd_pow _ (min_le_right _ _)).trans h4)
          (fun j => (pow_dvd_pow _ (min_le_right _ _)).trans (h3 j))
      · simp only [screenOK,ite_eq_right he,ite_eq_right hsmall] at h
        obtain ⟨hk,hgrid⟩ := of_decide_eq_true h
        refine grid_restrict W l p k _ _ hp.pos hk (min_le_left _ _) (min_le_left _ _) ?_ x
          ((pow_dvd_pow _ (min_le_right _ _)).trans h4)
          (fun j => (pow_dvd_pow _ (min_le_right _ _)).trans (h3 j))
        intro b hb hg
        by_contra hf
        have hvec : (![b 0,b 1,b 2] : V3 (Fin (p^k))) = b := by
          ext i
          fin_cases i <;> rfl
        have ht := hgrid (b 0) (b 1) (b 2)
        rw [hvec] at ht
        exact ht hf (Or.inr hb) (Or.inr hg)
  | fourth c =>
    obtain ⟨hn,hc,hf⟩ := of_decide_eq_true h
    exact fourth_forces W l p hp c hc (funext hf) x (by
      simpa only [pow_one] using (pow_dvd_pow (p:ℤ) hn).trans h4)
  | cube j k i c =>
    obtain ⟨hn,hc,hl,he,hc'⟩ := of_decide_eq_true h
    rw [funext hl,basisV,single_one_dotProduct]
    exact cube_forces W p hp j k i c hc he hc' x (by
      simpa only [pow_one] using (pow_dvd_pow (p:ℤ) hn).trans (h3 j))

abbrev mixedEven (Q : Quartic ℤ) : Prop :=
  ∀ i : Fin 15, i ≠ 0 → i ≠ 4 → i ≠ 14 → (2:ℤ) ∣ Q i

theorem additive_mod_two (Q : Quartic ℤ) (h : mixedEven Q) (x y : V3 ℤ) :
    (2:ℤ) ∣ evalQ Q (x+y)-evalQ Q x-evalQ Q y := by
  simp only [evalQ,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  by_cases h0 : i = 0
  · subst i
    refine ⟨Q 0*(2*x 2^3*y 2+3*x 2^2*y 2^2+2*x 2*y 2^3),?_⟩
    simp [exponents,Pi.add_apply]
    ring
  by_cases h4 : i = 4
  · subst i
    refine ⟨Q 4*(2*x 1^3*y 1+3*x 1^2*y 1^2+2*x 1*y 1^3),?_⟩
    simp [exponents,Pi.add_apply]
    ring
  by_cases h14 : i = 14
  · subst i
    refine ⟨Q 14*(2*x 0^3*y 0+3*x 0^2*y 0^2+2*x 0*y 0^3),?_⟩
    simp [exponents,Pi.add_apply]
    ring
  obtain ⟨w,hw⟩ := h i h0 h4 h14
  rw [hw]
  refine ⟨w*(((x+y) 0^exponents i 0)*((x+y) 1^exponents i 1)*((x+y) 2^exponents i 2) -
    x 0^exponents i 0*x 1^exponents i 1*x 2^exponents i 2 -
    y 0^exponents i 0*y 1^exponents i 1*y 2^exponents i 2),?_⟩
  ring

private theorem red_all_even (t c p q : ℤ) (hc : (2:ℤ) ∣ c) (x : V3 ℤ) :
    (2:ℤ) ∣ evalQ (redCoeff t c p q) x := by
  rw [eval_redCoeff]
  obtain ⟨u,hu⟩ := hc
  rw [hu]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  simp [red,show (2:ZMod 2) = 0 by decide,show (6:ZMod 2) = 0 by decide,
    show (36:ZMod 2) = 0 by decide,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_pow]

theorem no_additive (t c p q : ℤ) (Q : Quartic ℤ) (B : Mat3 ℤ)
    (hd : ¬(2:ℤ) ∣ B.det) (hm : mixedEven Q)
    (hQ : ∀ x, evalQ Q x = evalQ (redCoeff t c p q) (B.adjugate *ᵥ x)) :
    ∀ x, (2:ℤ) ∣ evalQ Q x := by
  have hB (x : V3 ℤ) : evalQ Q (B *ᵥ x) = B.det^4 * evalQ (redCoeff t c p q) x := by
    rw [hQ,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,eval_scale]
  let u := basisV 0
  let v := basisV 1
  have hh := additive_mod_two Q hm (B *ᵥ u) (B *ᵥ v)
  rw [← mulVec_add,hB,hB,hB,← mul_sub,← mul_sub] at hh
  have hc : (2:ℤ) ∣ c := by
    let z := evalQ (redCoeff t c p q) (u+v)-evalQ (redCoeff t c p q) u-evalQ (redCoeff t c p q) v
    have h0 : ¬ ((B.det:ℤ):ZMod 2) = 0 :=
      mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd
    have h1 : ((B.det:ℤ):ZMod 2)^4 * (z:ZMod 2) = 0 := by
      have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (B.det^4*z) 2).mpr hh
      simpa only [Int.cast_mul,Int.cast_pow] using h2
    have h2 : (2:ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ h0))
    have e : z = 3*c-6*t := by
      simp [z,eval_redCoeff,red,u,v,basisV]; ring
    rw [e] at h2
    omega
  intro x
  rw [hQ]
  exact red_all_even t c p q hc _

set_option maxHeartbeats 1200000 in
private theorem transform_axis (Q : Quartic ℤ) (k : Fin 3) (p : ℤ) :
    transform Q k (rowOf k p (basisV k)) = fun j => Q j * p^exponents j k := by
  funext j
  fin_cases k <;> fin_cases j <;>
    simp [transform,rowOf,basisV,exponents]

def image (p : ℕ) (step : CutStep) (Q : Quartic ℤ) : Quartic ℤ :=
  if step.row = basisV step.i then fun j => Q j * (p:ℤ)^exponents j step.i
  else transform Q step.i (rowOf step.i p step.row)

private theorem image_transform (p : ℕ) (step : CutStep) (Q : Quartic ℤ) :
    image p step Q = transform Q step.i (rowOf step.i p step.row) := by
  unfold image
  split
  · rename_i hr
    rw [hr]
    exact (transform_axis Q step.i p).symm
  · rfl

def stepOK (p : ℕ) (Q : Quartic ℤ) (d : ℤ) (step : CutStep) : Bool :=
  let W := coeffDiv Q ((p:ℤ)^step.e)
  decide ((p:ℤ)^step.v ∣ d ∧ step.row step.i = 1 ∧
    scaledBy Q W ((p:ℤ)^step.e)) && screenOK p step.v step.e W step.row step.i step.screen

def faultOK (p : ℕ) (T : Quartic ℤ) (d : ℤ) : Fault → Bool
  | .value x => decide (¬ (p:ℤ)^4 ∣ evalQ T x)
  | .gradient x j => decide (¬ (2*(p:ℤ)^4) ∣ grad T x j)
  | .additive x =>
    let U := coeffDiv T ((p:ℤ)^4)
    decide (p=2 ∧ (p:ℤ)*(d/(p:ℤ))=d ∧ ¬ (2:ℤ) ∣ d/(p:ℤ)) &&
      decide (scaledBy T U ((p:ℤ)^4)) &&
      decide (mixedEven U ∧ ¬ (2:ℤ) ∣ evalQ U x)

def walk (p : ℕ) (endCheck : Fault) : Quartic ℤ → ℤ → List CutStep → Bool
  | _, _, [] => false
  | Q, d, s :: ss =>
    let T := image p s Q
    stepOK p Q d s &&
      if ss.isEmpty then faultOK p T d endCheck
      else
        let U := coeffDiv T ((p:ℤ)^4)
        decide ((p:ℤ)*(d/(p:ℤ))=d ∧ scaledBy T U ((p:ℤ)^4)) &&
          walk p endCheck U (d/(p:ℤ)) ss

private theorem det_sign (x d : ℤ) (h : x^2=d^2) : x=d ∨ x= -d := by
  have he : (x-d)*(x+d)=0 := by linear_combination h
  exact (mul_eq_zero.mp he).imp (fun z => by omega) (fun z => by omega)

private theorem new_det (p d b D : ℤ) (hp : p ≠ 0) (hb : b^2=d^2) (he : b=p*D)
    (hd : p*(d/p)=d) : D^2=(d/p)^2 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hp)
  rw [← mul_pow,← he,← mul_pow,hd,hb]

private theorem one_step (p : ℕ) (hp : p.Prime) (R Q : Quartic ℤ) (B : Mat3 ℤ)
    (d : ℤ) (s : CutStep) (hr : evenGradient R) (hd : B.det^2=d^2)
    (hs : stepOK p Q d s = true)
    (hQ : ∀ x, evalQ Q x = evalQ R (B.adjugate *ᵥ x)) :
    ∃ D : Mat3 ℤ, B.det = (p:ℤ)*D.det ∧
      ∀ x, evalQ (image p s Q) x = (p:ℤ)^4 * evalQ R (D.adjugate *ᵥ x) := by
  obtain ⟨h0,hc⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨hp0,hp1,hscale⟩ := of_decide_eq_true h0
  have hh : (p:ℤ)^s.v ∣ B.det := by
    rcases det_sign B.det d hd with h|h
    · rwa [h]
    · rw [h,dvd_neg]
      exact hp0
  obtain ⟨D,_,hDt,he⟩ := certified_step R Q (coeffDiv Q ((p:ℤ)^s.e)) B p s.e s.v s.i s.row hp1
    hp.pos hh hr hQ (coeffDiv_sound _ _ _ hscale)
    (screen_sound p s.v s.e _ _ _ _ hp hc)
  refine ⟨D,hDt,fun x => ?_⟩
  rw [image_transform]
  exact (eval_transform _ _ _ _ _).trans (he x)

set_option maxHeartbeats 2400000 in
theorem walk_sound (t c P q : ℤ) (p : ℕ) (hp : p.Prime) (endCheck : Fault)
    (ss : List CutStep) (Q : Quartic ℤ) (d : ℤ) (B : Mat3 ℤ) (hd : B.det^2=d^2)
    (hQ : ∀ x, evalQ Q x = evalQ (redCoeff t c P q) (B.adjugate *ᵥ x))
    (hw : walk p endCheck Q d ss = true) : False := by
  have hp0 : (p:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  induction ss generalizing Q d B with
  | nil => simp [walk] at hw
  | cons s ss ih =>
    let T := image p s Q
    let U := coeffDiv T ((p:ℤ)^4)
    have hW : (stepOK p Q d s && (if ss.isEmpty then faultOK p T d endCheck
      else decide ((p:ℤ)*(d/(p:ℤ))=d ∧ scaledBy T U ((p:ℤ)^4)) &&
        walk p endCheck U (d/(p:ℤ)) ss)) = true := hw
    obtain ⟨hs,ht⟩ := Bool.and_eq_true_iff.mp hW
    obtain ⟨D,hdet,hT⟩ := one_step p hp _ Q B d s (red_even t c P q) hd hs hQ
    have hU (h : scaledBy T U ((p:ℤ)^4)) (x : V3 ℤ) :
        evalQ U x = evalQ (redCoeff t c P q) (D.adjugate *ᵥ x) := by
      apply mul_left_cancel₀ (pow_ne_zero 4 hp0)
      exact (coeffDiv_sound _ _ _ h x).trans (hT x)
    cases ss with
    | nil =>
      have hF : faultOK p T d endCheck = true := ht
      cases endCheck with
      | value x =>
        exact (of_decide_eq_true hF) ⟨_,hT x⟩
      | gradient x j =>
        exact (of_decide_eq_true hF) (even_scaled_grad _ _ D _ (red_even t c P q) hT x j)
      | additive x =>
        have hh : (decide (p=2 ∧ (p:ℤ)*(d/(p:ℤ))=d ∧ ¬ (2:ℤ) ∣ d/(p:ℤ)) &&
          decide (scaledBy T U ((p:ℤ)^4)) && decide (mixedEven U ∧ ¬(2:ℤ) ∣ evalQ U x)) = true := hF
        obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hh
        obtain ⟨h3,h4⟩ := Bool.and_eq_true_iff.mp h1
        obtain ⟨_,h5,h6⟩ := of_decide_eq_true h3
        obtain ⟨h7,h8⟩ := of_decide_eq_true h2
        have hdd : ¬ (2:ℤ) ∣ D.det := by
          rcases det_sign D.det _ (new_det _ _ _ _ hp0 hd hdet h5) with h|h
          · simpa only [h] using h6
          · simpa only [h,dvd_neg] using h6
        exact h8 (no_additive t c P q U D hdd h7 (hU (of_decide_eq_true h4)) x)
    | cons a r =>
      have hh : (decide ((p:ℤ)*(d/(p:ℤ))=d ∧ scaledBy T U ((p:ℤ)^4)) &&
        walk p endCheck U (d/(p:ℤ)) (a::r)) = true := ht
      obtain ⟨hb,hn⟩ := Bool.and_eq_true_iff.mp hh
      obtain ⟨hc,he⟩ := of_decide_eq_true hb
      exact ih U (d/(p:ℤ)) D (new_det _ _ _ _ hp0 hd hdet hc) (hU he) hn

end FctCubeSeven.HK.PrimeFilter

/-!
A finite coefficient certificate replacing a prime chart.
If a linear combination of the three derivatives is a cube
of the required linear form, any admissible point is on that form.
-/
namespace FctCubeSeven.HK.PrimeFilter
open Matrix Pivot

abbrev Cubic (R : Type) := Fin 10 → R

def cubicEval {R : Type} [CommRing R] (Q : Cubic R) (x : V3 R) : R :=
  Q 0*x 2^3+Q 1*x 1*x 2^2+Q 2*x 1^2*x 2+Q 3*x 1^3+
  Q 4*x 0*x 2^2+Q 5*x 0*x 1*x 2+Q 6*x 0*x 1^2+
  Q 7*x 0^2*x 2+Q 8*x 0^2*x 1+Q 9*x 0^3

def cubicLine {R : Type} [CommRing R] (l : V3 R) : Cubic R :=
  ![l 2^3,3*l 1*l 2^2,3*l 1^2*l 2,l 1^3,
    3*l 0*l 2^2,6*l 0*l 1*l 2,3*l 0*l 1^2,3*l 0^2*l 2,3*l 0^2*l 1,l 0^3]

def cubicGradient {R : Type} [CommRing R] (Q : Quartic R) (a : V3 R) : Cubic R :=
  a 0 • (![Q 5,Q 6,Q 7,Q 8,2*Q 9,2*Q 10,2*Q 11,3*Q 12,3*Q 13,4*Q 14] : Cubic R) +
  a 1 • (![Q 1,2*Q 2,3*Q 3,4*Q 4,Q 6,2*Q 7,3*Q 8,Q 10,2*Q 11,Q 13] : Cubic R) +
  a 2 • (![4*Q 0,3*Q 1,2*Q 2,Q 3,3*Q 5,2*Q 6,Q 7,2*Q 9,Q 10,Q 12] : Cubic R)

theorem cubicLine_eval {R : Type} [CommRing R] (l x : V3 R) :
    cubicEval (cubicLine l) x = (l ⬝ᵥ x)^3 := by
  simp [cubicEval,cubicLine,dotProduct,Fin.sum_univ_three]
  ring

set_option maxHeartbeats 2000000 in
theorem cubicGradient_eval {R : Type} [CommRing R] (Q : Quartic R) (a x : V3 R) :
    cubicEval (cubicGradient Q a) x =
      a 0*grad Q x 0+a 1*grad Q x 1+a 2*grad Q x 2 := by
  simp [cubicEval,cubicGradient,grad,exponents,Fin.sum_univ_succ,Pi.add_apply,
    smul_eq_mul]
  ring

abbrev linearCube (p s : ℕ) (W : Quartic ℤ) (l a : V3 ℤ) : Prop :=
  let φ := Int.castRingHom (ZMod p)
  0 < s ∧ ∀ i : Fin 10, cubicGradient (φ ∘ W) (φ ∘ a) i = cubicLine (φ ∘ l) i

theorem linearCube_charts (p r s : ℕ) (hp : p.Prime) (W : Quartic ℤ) (l a : V3 ℤ)
    (h : linearCube p s W l a) : charts p r s W l := by
  have : Fact p.Prime := ⟨hp⟩
  let φ := Int.castRingHom (ZMod p)
  have test (z : V3 (ZMod p)) (h0 : s=0 ∨ ∀ j : Fin 3, grad (φ ∘ W) z j = 0) :
      (φ ∘ l) ⬝ᵥ z = 0 := by
    have hz := h0.resolve_left (Nat.ne_of_gt h.1)
    have he := congrArg (fun Q : Cubic (ZMod p) => cubicEval Q z) (funext h.2)
    rw [cubicLine_eval,cubicGradient_eval] at he
    change (φ ∘ a) 0*grad (φ ∘ W) z 0+(φ ∘ a) 1*grad (φ ∘ W) z 1+
      (φ ∘ a) 2*grad (φ ∘ W) z 2 = ((φ ∘ l) ⬝ᵥ z)^3 at he
    rw [hz 0,hz 1,hz 2] at he
    simp only [mul_zero,add_zero] at he
    exact eq_zero_of_pow_eq_zero he.symm
  exact ⟨fun a b _ hz => test _ hz,fun a _ hz => test _ hz,fun _ hz => test _ hz⟩

theorem stepOK_of_linearCube (p : ℕ) (hp : p.Prime) (Q : Quartic ℤ) (d : ℤ)
    (v e : ℕ) (i : Fin 3) (l a : V3 ℤ)
    (hd : (p:ℤ)^v ∣ d) (hi : l i=1)
    (hscale : scaledBy Q (coeffDiv Q ((p:ℤ)^e)) ((p:ℤ)^e))
    (hc : linearCube p (normGrad p v e) (coeffDiv Q ((p:ℤ)^e)) l a) :
    stepOK p Q d ⟨v,e,i,l,.grid 1⟩ = true := by
  have h0 := linearCube_charts p (normValue v e) (normGrad p v e) hp _ l a hc
  unfold stepOK
  have hp0 : decide ((p:ℤ)^v ∣ d ∧ l i=1 ∧
      scaledBy Q (coeffDiv Q ((p:ℤ)^e)) ((p:ℤ)^e)) = true := decide_eq_true ⟨hd,hi,hscale⟩
  have hp1 := decide_eq_true h0
  change (decide ((p:ℤ)^v ∣ d ∧ l i=1 ∧ scaledBy Q (coeffDiv Q ((p:ℤ)^e)) ((p:ℤ)^e)) &&
    decide (charts p (normValue v e) (normGrad p v e) (coeffDiv Q ((p:ℤ)^e)) l)) = true
  exact Bool.and_eq_true_iff.mpr ⟨hp0,hp1⟩

set_option maxHeartbeats 2000000 in
private theorem checked_link (p : ℕ) (terminal : Fault) (Q U : Quartic ℤ)
    (d : ℤ) (s : CutStep) (ss : List CutStep)
    (hp : p ≠ 0) (hn : ss ≠ [])
    (hs : stepOK p Q d s = true) (hd : (p:ℤ)*(d/(p:ℤ))=d)
    (hQ : scaledBy (image p s Q) U ((p:ℤ)^4))
    (ht : walk p terminal U (d/(p:ℤ)) ss = true) :
    walk p terminal Q d (s::ss) = true := by
  have hp' : ((p:ℤ)^4) ≠ 0 := pow_ne_zero _ (Int.natCast_ne_zero.mpr hp)
  have he : coeffDiv (image p s Q) ((p:ℤ)^4) = U := by
    funext i
    change image p s Q i / ((p:ℤ)^4) = U i
    rw [← hQ i,Int.mul_ediv_cancel_left _ hp']
  cases ss with
  | nil => exact (hn rfl).elim
  | cons t ts =>
      change (stepOK p Q d s &&
        (decide ((p:ℤ)*(d/(p:ℤ))=d ∧
          scaledBy (image p s Q) (coeffDiv (image p s Q) ((p:ℤ)^4)) ((p:ℤ)^4)) &&
        walk p terminal (coeffDiv (image p s Q) ((p:ℤ)^4)) (d/(p:ℤ)) (t::ts))) = true
      rw [he]
      exact Bool.and_eq_true_iff.mpr ⟨hs,Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hd,hQ⟩,ht⟩⟩


def primeGrid : Screen → Bool
  | .grid k => k==1
  | _ => false

private theorem primeGrid_sound (s : Screen) (h : primeGrid s = true) :
    s = .grid 1 := by
  cases s with
  | grid k =>
    have he : (k == 1)=true := h
    rw [eq_of_beq he]
  | fourth c => cases h
  | cube j k i c => cases h

def directionalStep (p : ℕ) (Q : Quartic ℤ) (d : ℤ) (s : CutStep) : Option (V3 ℤ) → Bool
  | none => stepOK p Q d s
  | some a =>
      let W := coeffDiv Q ((p:ℤ)^s.e)
      primeGrid s.screen && decide ((p:ℤ)^s.v ∣ d ∧ s.row s.i=1 ∧
        scaledBy Q W ((p:ℤ)^s.e) ∧ linearCube p (normGrad p s.v s.e) W s.row a)

theorem directionalStep_sound (p : ℕ) (hp : p.Prime) (Q : Quartic ℤ) (d : ℤ)
    (s : CutStep) (o : Option (V3 ℤ))
    (h : directionalStep p Q d s o = true) : stepOK p Q d s = true := by
  cases o with
  | none => exact h
  | some a =>
    rcases s with ⟨v,e,i,l,g⟩
    have he : (primeGrid g && decide ((p:ℤ)^v ∣ d ∧ l i=1 ∧
        scaledBy Q (coeffDiv Q ((p:ℤ)^e)) ((p:ℤ)^e) ∧
        linearCube p (normGrad p v e) (coeffDiv Q ((p:ℤ)^e)) l a))=true := h
    obtain ⟨hg,ht⟩ := Bool.and_eq_true_iff.mp he
    obtain ⟨hd,hi,hS,hC⟩ := of_decide_eq_true ht
    rw [primeGrid_sound g hg]
    exact stepOK_of_linearCube p hp Q d v e i l a hd hi hS hC

structure ReplayStep where
  cut : CutStep
  next : Quartic ℤ
  dir : Option (V3 ℤ)

def linearReplay (p : ℕ) (terminal : Fault) :
    Quartic ℤ → ℤ → List ReplayStep → Bool
  | _, _, [] => false
  | Q,d,s::ss =>
      let T := image p s.cut Q
      directionalStep p Q d s.cut s.dir &&
        if ss.isEmpty then faultOK p T d terminal
        else decide ((p:ℤ)*(d/(p:ℤ))=d ∧ scaledBy T s.next ((p:ℤ)^4)) &&
          linearReplay p terminal s.next (d/(p:ℤ)) ss

set_option maxHeartbeats 2400000 in
theorem linearReplay_sound (p : ℕ) (hp : p.Prime) (terminal : Fault)
    (ss : List ReplayStep) (Q : Quartic ℤ) (d : ℤ)
    (h : linearReplay p terminal Q d ss = true) :
    walk p terminal Q d (ss.map ReplayStep.cut) = true := by
  induction ss generalizing Q d with
  | nil => simp [linearReplay] at h
  | cons s ss ih =>
    cases ss with
    | nil =>
      have he : (directionalStep p Q d s.cut s.dir &&
        faultOK p (image p s.cut Q) d terminal) = true := h
      obtain ⟨hs,ht⟩ := Bool.and_eq_true_iff.mp he
      exact Bool.and_eq_true_iff.mpr ⟨directionalStep_sound p hp Q d s.cut s.dir hs,ht⟩
    | cons a r =>
      have he : (directionalStep p Q d s.cut s.dir &&
        (decide ((p:ℤ)*(d/(p:ℤ))=d ∧ scaledBy (image p s.cut Q) s.next ((p:ℤ)^4)) &&
        linearReplay p terminal s.next (d/(p:ℤ)) (a::r))) = true := h
      obtain ⟨hs,he'⟩ := Bool.and_eq_true_iff.mp he
      obtain ⟨hh,hn⟩ := Bool.and_eq_true_iff.mp he'
      obtain ⟨hd,hD⟩ := of_decide_eq_true hh
      exact checked_link p terminal Q s.next d s.cut ((a::r).map ReplayStep.cut) hp.ne_zero
        (by simp) (directionalStep_sound p hp Q d s.cut s.dir hs) hd hD (ih s.next (d/(p:ℤ)) hn)

end FctCubeSeven.HK.PrimeFilter
