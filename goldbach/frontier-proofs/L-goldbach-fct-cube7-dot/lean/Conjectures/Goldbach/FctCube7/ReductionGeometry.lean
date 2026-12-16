import Conjectures.Goldbach.FctCube7.OcticJacobian
import Conjectures.Goldbach.FctCube7.OcticAction
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.CharZero.Infinite
import Conjectures.Goldbach.FctCube7.OcticReflection
import Mathlib.Algebra.Field.ZMod
import Conjectures.Goldbach.FctCube7.OcticMatching
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Data.Rat.Cast.Lemmas
import Conjectures.Goldbach.FctCube7.OcticTensor
import Mathlib.Data.Fintype.Option
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Conjectures.Goldbach.FctCube7.ReductionField
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Conjectures.Goldbach.FctCube7.OcticPull
import Conjectures.Goldbach.FctCube7.Points
import Conjectures.Goldbach.FctCube7.OcticPolar
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Source: the Klein covariants in Poonen, Schaefer and Stoll,
section 7. A formal directional derivative along an affine line
proves the chain rule simultaneously for every compatible matrix. -/

namespace FctCubeSeven.Octic.Flex

open Matrix Polynomial

variable {k : Type} [Field k]

private noncomputable def affineLine (v w : Fin 3 → k) (i : Fin 3) : k[X] :=
  C (v i)+X*C (w i)

private theorem eval_line (v w : Fin 3 → k) (i : Fin 3) (t : k) :
    (affineLine v w i).eval t = (v+t • w) i := by
  simp only [affineLine,eval_add,eval_mul,eval_C,eval_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

private theorem line_zero (v w : Fin 3 → k) (i : Fin 3) :
    (affineLine v w i).eval 0 = v i := by rw [eval_line,zero_smul,add_zero]

private theorem line_slope (v w : Fin 3 → k) (i : Fin 3) :
    derivative (affineLine v w i) = C (w i) := by
  simp [affineLine]

private noncomputable def poly4 (v w : Fin 3 → k) : k[X] :=
  let x := affineLine v w 0
  let y := affineLine v w 1
  let z := affineLine v w 2
  x^3*y + y^3*z + z^3*x

private theorem eval_poly4 (v w : Fin 3 → k) (t : k) :
    (poly4 v w).eval t = klein ((v+t • w) 0) ((v+t • w) 1) ((v+t • w) 2) := by
  simp [poly4,klein,eval_line]

set_option maxHeartbeats 1500000 in
private theorem slope4 (v w : Fin 3 → k) (l : k) :
    (jacobian l (v 0) (v 1) (v 2) *ᵥ w) 0 = l^5 * (derivative (poly4 v w)).eval 0 := by
  simp only [mulVec,vec3_dotProduct]
  simp [jacobian]
  simp only [poly4,derivative_add,derivative_mul,derivative_pow,line_slope,
    eval_add,eval_mul,eval_pow,eval_C,line_zero,grad4]
  norm_num
  ring

private noncomputable def poly6 (v w : Fin 3 → k) : k[X] :=
  let x := affineLine v w 0
  let y := affineLine v w 1
  let z := affineLine v w 2
  x^5*z + y^5*x + z^5*y - 5*x^2*y^2*z^2

private theorem eval_poly6 (v w : Fin 3 → k) (t : k) :
    (poly6 v w).eval t = phi6 ((v+t • w) 0) ((v+t • w) 1) ((v+t • w) 2) := by
  simp [poly6,phi6,eval_line]

set_option maxHeartbeats 1500000 in
private theorem slope6 (v w : Fin 3 → k) (l : k) :
    (jacobian l (v 0) (v 1) (v 2) *ᵥ w) 1 = l^4 * (derivative (poly6 v w)).eval 0 := by
  simp only [mulVec,vec3_dotProduct]
  simp [jacobian]
  simp only [poly6,derivative_add,derivative_sub,derivative_mul,derivative_pow,line_slope,derivative_ofNat,
    eval_add,eval_sub,eval_mul,eval_pow,eval_C,line_zero,eval_zero,eval_ofNat,grad6]
  norm_num
  ring

private noncomputable def poly14 (v w : Fin 3 → k) : k[X] :=
  let x := affineLine v w 0
  let y := affineLine v w 1
  let z := affineLine v w 2
  x^14 - 34*x^11*y^2*z - 250*x^9*y*z^4 + 375*x^8*y^4*z^2 +
  18*x^7*y^7 + 18*x^7*z^7 - 126*x^6*y^3*z^5 - 126*x^5*y^6*z^3 -
  250*x^4*y^9*z + 375*x^4*y^2*z^8 - 126*x^3*y^5*z^6 +
  375*x^2*y^8*z^4 - 34*x^2*y*z^11 - 34*x*y^11*z^2 -
  250*x*y^4*z^9 + y^14 + 18*y^7*z^7 + z^14

private theorem eval_poly14 (v w : Fin 3 → k) (t : k) :
    (poly14 v w).eval t = phi14 ((v+t • w) 0) ((v+t • w) 1) ((v+t • w) 2) := by
  simp [poly14,phi14,eval_line]

set_option maxHeartbeats 5000000 in
private theorem slope14 (v w : Fin 3 → k) (l : k) :
    (jacobian l (v 0) (v 1) (v 2) *ᵥ w) 2 = (derivative (poly14 v w)).eval 0 := by
  simp only [mulVec,vec3_dotProduct]
  simp [jacobian]
  simp only [poly14,derivative_add,derivative_sub,derivative_mul,derivative_pow,line_slope,derivative_ofNat,
    eval_add,eval_sub,eval_mul,eval_pow,eval_C,line_zero,eval_zero,eval_ofNat,grad14]
  norm_num
  ring

theorem directional_polys (v w : Fin 3 → k) :
    ∃ p q r : k[X],
      (∀ t : k, p.eval t = klein ((v+t • w) 0) ((v+t • w) 1) ((v+t • w) 2)) ∧
      (∀ t : k, q.eval t = phi6 ((v+t • w) 0) ((v+t • w) 1) ((v+t • w) 2)) ∧
      (∀ t : k, r.eval t = phi14 ((v+t • w) 0) ((v+t • w) 1) ((v+t • w) 2)) ∧
      (jacobian 1 (v 0) (v 1) (v 2) *ᵥ w) 0 = (derivative p).eval 0 ∧
      (jacobian 1 (v 0) (v 1) (v 2) *ᵥ w) 1 = (derivative q).eval 0 ∧
      (jacobian 1 (v 0) (v 1) (v 2) *ᵥ w) 2 = (derivative r).eval 0 := by
  exact ⟨poly4 v w,poly6 v w,poly14 v w,eval_poly4 v w,eval_poly6 v w,eval_poly14 v w,
    by simpa only [one_pow, one_mul] using slope4 v w 1,
    by simpa only [one_pow, one_mul] using slope6 v w 1, slope14 v w 1⟩

variable [CharZero k]

theorem frame_companion {ζ : k} {M : Matrix (Fin 3) (Fin 3) k} {τ : Idx → Idx}
    (hM : CompanionCompatible ζ M τ) (v w : Fin 3 → k) :
    frame (M *ᵥ v) *ᵥ (M *ᵥ w) = frame v *ᵥ w := by
  have hw : weight ((M *ᵥ v) 0) ((M *ᵥ v) 1) ((M *ᵥ v) 2) = weight (v 0) (v 1) (v 2) := by
    unfold weight
    rw [hM.fourteen,hM.six]
  have he4 : poly4 (M *ᵥ v) (M *ᵥ w) = poly4 v w := by
    apply Polynomial.funext
    intro t
    rw [eval_poly4,eval_poly4,←mulVec_smul,←mulVec_add,hM.quartic]
  have he6 : poly6 (M *ᵥ v) (M *ᵥ w) = poly6 v w := by
    apply Polynomial.funext
    intro t
    rw [eval_poly6,eval_poly6,←mulVec_smul,←mulVec_add,hM.six]
  have he14 : poly14 (M *ᵥ v) (M *ᵥ w) = poly14 v w := by
    apply Polynomial.funext
    intro t
    rw [eval_poly14,eval_poly14,←mulVec_smul,←mulVec_add,hM.fourteen]
  unfold frame
  rw [hw]
  funext i
  fin_cases i
  · exact (slope4 _ _ _).trans (by rw [he4]; exact (slope4 _ _ _).symm)
  · exact (slope6 _ _ _).trans (by rw [he6]; exact (slope6 _ _ _).symm)
  · exact (slope14 _ _ _).trans (by rw [he14]; exact (slope14 _ _ _).symm)

end FctCubeSeven.Octic.Flex

/-!
The geometric orbit cover, now expressed by invertible linear
changes of coordinates preserving all three covariants. This is
the label transport used in descent on the Klein quartic, after
Poonen, Schaefer and Stoll, sections 4 through 7.
-/

namespace FctCubeSeven.Octic.Flex
open Matrix

variable {k : Type} [Field k]

inductive TriangleAction : (Idx → Idx) → Prop where
  | trans (a : ZMod 7) : TriangleAction (shift a)
  | cycle : TriangleAction twice
  | invert : TriangleAction reverseIndex
  | comp {σ τ : Idx → Idx} : TriangleAction σ → TriangleAction τ → TriangleAction (σ ∘ τ)

def Carries (ζ : k) (v w : Fin 3 → k) : Prop :=
  ∃ (M : Matrix (Fin 3) (Fin 3) k) (τ : Idx → Idx),
    TriangleAction τ ∧ CompanionCompatible ζ M τ ∧ ∀ i, atLabel ζ w i = atLabel ζ v (τ i)

theorem CompanionCompatible.carries {ζ : k} {M : Matrix (Fin 3) (Fin 3) k} {τ : Idx → Idx}
    (h : CompanionCompatible ζ M τ) (g : TriangleAction τ) (v : Fin 3 → k) : Carries ζ v (M *ᵥ v) :=
  ⟨M,τ,g,h,h.perm v⟩

theorem Carries.trans {ζ : k} {v w u : Fin 3 → k}
    (h : Carries ζ v w) (g : Carries ζ w u) : Carries ζ v u := by
  obtain ⟨M,σ,gm,hm,he⟩ := h
  obtain ⟨N,τ,gn,hn,hf⟩ := g
  exact ⟨_,_,gm.comp gn,hm.comp hn,fun i => (hf i).trans (he _)⟩

theorem Carries.scale {ζ : k} {v w : Fin 3 → k}
    (h : Carries ζ v w) (a : k) (ha : a ≠ 0) : Carries ζ v (a • w) := by
  obtain ⟨M,σ,gm,hm,he⟩ := h
  exact ⟨M,σ,gm,hm,fun i => (label_scale_all ζ a w i ha).trans (he i)⟩

private theorem carries_diagonal (ζ : k) (hζ : IsPrimitiveRoot ζ 7)
    (x y z l : k) (hl : l^7=1) :
    Carries ζ ![x,y,z] ![l*x,l^4*y,l^2*z] := by
  obtain ⟨n,hn,rfl⟩ := hζ.eq_pow_of_pow_eq_one hl
  have h := (compatible_shift ζ hζ (n : ZMod 7)).carries (.trans _) ![x,y,z]
  rw [diagonal_vec,ZMod.val_natCast,Nat.mod_eq_of_lt hn] at h
  exact h

private theorem carries_small (ζ : k) (hζ : IsPrimitiveRoot ζ 7)
    (x y z u v w : k) (h : SmallOrbit x y z u v w) :
    Carries ζ ![x,y,z] ![u,v,w] := by
  have hc (a b c : k) : Carries ζ ![a,b,c] ![b,c,a] := by
    have he := (compatible_twice ζ hζ).carries .cycle ![a,b,c]
    rw [cycle_vec] at he
    exact he
  have hd (a b c : k) (hd : DiagonalOrbit a b c u v w) :
      Carries ζ ![a,b,c] ![u,v,w] := by
    obtain ⟨l,r,hl,hr,hu,hv,hw⟩ := hd
    have e : ![u,v,w] = r • ![l*a,l^4*b,l^2*c] := by
      rw [hu,hv,hw]
      funext i
      fin_cases i <;> rfl
    rw [e]
    exact (carries_diagonal ζ hζ a b c l hl).scale r hr
  rcases h with h|h|h
  · exact hd _ _ _ h
  · exact (hc x y z).trans (hd _ _ _ h)
  · exact (hc x y z).trans ((hc y z x).trans (hd _ _ _ h))

variable [CharZero k]

private theorem carries_raw (ζ : k) (hζ : IsPrimitiveRoot ζ 7) (x y z : k) :
    let t := ζ+ζ^6
    Carries ζ ![x,y,z] ![row t x y z,row t z x y,row t y z x] := by
  let t := ζ+ζ^6
  have ht := row_parameter ζ hζ.pow_eq_one (hζ.ne_one (by decide))
  have hd : d t ≠ 0 := d_ne _ ht
  have hr := ((compatible_reverse ζ hζ).carries .invert ![x,y,z]).scale (d t) hd
  change Carries ζ _ (d t • (reflectionM t *ᵥ _)) at hr
  rw [reflectionM,smul_mulVec,smul_smul,mul_inv_cancel₀ hd,one_smul,raw_vec] at hr
  exact hr

theorem fiber_generated (ζ : k) (hζ : IsPrimitiveRoot ζ 7) (v w : Fin 3 → k) (j : k)
    (hf : klein (v 0) (v 1) (v 2) = 0) (hh : phi6 (v 0) (v 1) (v 2) ≠ 0)
    (hj : phi14 (v 0) (v 1) (v 2) ^ 3 = j * phi6 (v 0) (v 1) (v 2) ^ 7)
    (hf' : klein (w 0) (w 1) (w 2) = 0) (hh' : phi6 (w 0) (w 1) (w 2) ≠ 0)
    (hj' : phi14 (w 0) (w 1) (w 2) ^ 3 = j * phi6 (w 0) (w 1) (w 2) ^ 7)
    (hj0 : j ≠ 0) (hj1 : j ≠ 1728) :
    Carries ζ v w := by
  have he (p : Fin 3 → k) : ![p 0,p 1,p 2] = p := by funext i; fin_cases i <;> rfl
  rw [← he v,← he w]
  rcases fiber_cover ζ _ _ _ _ _ _ _ hζ hf hf' hh hh' hj hj' hj0 hj1 with h | ⟨l,hl,h⟩
  · exact carries_small ζ hζ _ _ _ _ _ _ h
  exact (carries_diagonal ζ hζ _ _ _ l hl).trans
    ((carries_raw ζ hζ _ _ _).trans (carries_small ζ hζ _ _ _ _ _ _ h))

theorem fiber_compatible (ζ : k) (hζ : IsPrimitiveRoot ζ 7) (v w : Fin 3 → k) (j : k)
    (hf : klein (v 0) (v 1) (v 2) = 0) (hh : phi6 (v 0) (v 1) (v 2) ≠ 0)
    (hj : phi14 (v 0) (v 1) (v 2) ^ 3 = j * phi6 (v 0) (v 1) (v 2) ^ 7)
    (hf' : klein (w 0) (w 1) (w 2) = 0) (hh' : phi6 (w 0) (w 1) (w 2) ≠ 0)
    (hj' : phi14 (w 0) (w 1) (w 2) ^ 3 = j * phi6 (w 0) (w 1) (w 2) ^ 7)
    (hj0 : j ≠ 0) (hj1 : j ≠ 1728) :
    ∃ (M : Matrix (Fin 3) (Fin 3) k) (τ : Idx → Idx),
      CompanionCompatible ζ M τ ∧ ∀ i, atLabel ζ w i = atLabel ζ v (τ i) := by
  obtain ⟨M,τ,_,hM,hτ⟩ := fiber_generated ζ hζ v w j hf hh hj hf' hh' hj' hj0 hj1
  exact ⟨M,τ,hM,hτ⟩

end FctCubeSeven.Octic.Flex

/-!
Explicit realization of the special projective group on the eight
flex triangles used by Poonen, Schaefer and Stoll. The two cases
are the affine subgroup and the complementary Bruhat cell.
-/

namespace FctCubeSeven.Octic.Flex

def mobius (a b c d : ZMod 7) : Idx → Idx
  | none => if c=0 then none else some (a*c⁻¹)
  | some i => if c*i+d=0 then none else some ((a*i+b)*(c*i+d)⁻¹)

def IsPSL (σ : Idx → Idx) : Prop :=
  ∃ a b c d : ZMod 7, a*d-b*c=1 ∧ σ=mobius a b c d

def dilation (s : ZMod 7) : Idx → Idx := Option.map (· * s)

private theorem affine (a b d : ZMod 7) (h : a*d=1) :
    mobius a b 0 d = shift (b*a) ∘ dilation (a^2) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hd : d ≠ 0 := by
    intro e
    rw [e,mul_zero] at h
    exact zero_ne_one h
  have hi : d⁻¹=a := by
    apply mul_right_cancel₀ hd
    rw [inv_mul_cancel₀ hd,h]
  funext i
  cases i with
  | none => simp [mobius,shift,dilation]
  | some i =>
    simp [mobius,hd,shift,dilation,hi]
    ring

private theorem fifth_inv (i : ZMod 7) (hi : i ≠ 0) : i^5 = i⁻¹ := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply mul_right_cancel₀ hi
  rw [inv_mul_cancel₀ hi,←pow_succ]
  exact (by decide +kernel : ∀ j : ZMod 7, j ≠ 0 → j^6 = 1) i hi

private theorem open_cell (a b c d : ZMod 7) (h : a*d-b*c=1) (hc : c ≠ 0) :
    mobius a b c d = shift (a*c⁻¹) ∘ dilation ((2*c⁻¹)^2) ∘ reverseIndex ∘ shift (d*c⁻¹) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  funext i
  cases i with
  | none => simp [mobius,hc,shift,dilation,reverseIndex]
  | some i =>
    have he : (i+d*c⁻¹)*c = c*i+d := by rw [add_mul,mul_assoc,inv_mul_cancel₀ hc]; ring
    by_cases hz : c*i+d=0
    · have hz' := (mul_eq_zero.mp (he.trans hz)).resolve_right hc
      simp [mobius,shift,dilation,reverseIndex,hz,hz']
    have hn : i+d*c⁻¹ ≠ 0 := by
      intro e
      rw [e,zero_mul] at he
      exact hz he.symm
    simp only [mobius,ite_eq_right hz,Function.comp_apply,shift,dilation,Option.map_some,
      reverseIndex,ite_eq_right hn,Option.some.injEq,fifth_inv _ hn]
    apply mul_right_cancel₀ hc
    apply mul_right_cancel₀ hz
    calc
      _ = (a*i+b)*c := by
        rw [mul_right_comm _ c,mul_assoc (a*i+b),inv_mul_cancel₀ hz,mul_one]
      _ = a*(c*i+d)-1 := by linear_combination -h
      _ = 5*2^2*((i+d*c⁻¹)⁻¹*(i+d*c⁻¹))*(c⁻¹*c)^2 + a*(c*i+d)*(c⁻¹*c) := by
        rw [inv_mul_cancel₀ hn,inv_mul_cancel₀ hc,show (5:ZMod 7)*2^2 = -1 by decide]
        ring
      _ = _ := by
        linear_combination 5*(i+d*c⁻¹)⁻¹*(2*c⁻¹)^2*c*he

variable {k : Type} [Field k]

theorem compatible_square (ζ : k) (hζ : IsPrimitiveRoot ζ 7) (s : ZMod 7) (hs : s ≠ 0) :
    ∃ M : Matrix (Fin 3) (Fin 3) k, CompanionCompatible ζ M (dilation (s^2)) := by
  have h : s^2=1 ∨ s^2=2 ∨ s^2=4 :=
    (by decide : ∀ t : ZMod 7, t ≠ 0 → t^2=1 ∨ t^2=2 ∨ t^2=4) s hs
  have ht := compatible_twice ζ hζ
  rcases h with e|e|e
  · rw [e,show dilation 1 = id by funext i; cases i <;> simp [dilation]]
    exact ⟨_,compatible_id ζ⟩
  · rw [e]
    exact ⟨_,ht⟩
  · have he : dilation 4 = twice ∘ twice := by
      funext i
      cases i with
      | none => rfl
      | some i =>
        change some (i*4) = some (i*2*2)
        congr 1
        ring
    rw [e,he]
    exact ⟨_,ht.comp ht⟩

variable [CharZero k]

theorem compatible_psl (ζ : k) (hζ : IsPrimitiveRoot ζ 7) (σ : Idx → Idx) (hσ : IsPSL σ) :
    ∃ M : Matrix (Fin 3) (Fin 3) k, CompanionCompatible ζ M σ := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨a,b,c,d,h,rfl⟩ := hσ
  by_cases hc : c=0
  · subst c
    rw [mul_zero,sub_zero] at h
    have ha : a ≠ 0 := by
      intro e
      rw [e,zero_mul] at h
      exact zero_ne_one h
    rw [affine _ _ _ h]
    obtain ⟨M,hM⟩ := compatible_square ζ hζ a ha
    exact ⟨_,(compatible_shift ζ hζ _).comp hM⟩
  rw [open_cell _ _ _ _ h hc]
  obtain ⟨M,hM⟩ := compatible_square ζ hζ (2*c⁻¹) (mul_ne_zero (by decide) (inv_ne_zero hc))
  exact ⟨_,(compatible_shift ζ hζ _).comp
    (hM.comp ((compatible_reverse ζ hζ).comp (compatible_shift ζ hζ _)))⟩

end FctCubeSeven.Octic.Flex

/- Source: projective descent on Klein twists, Poonen, Schaefer
and Stoll, sections 5 and 7. No canonical basis of torsion or
choice of a Galois cocycle is needed. The same ordered action
on the degree eight roots makes the cotangent coordinates
projectively rational on the nose. -/

namespace FctCubeSeven.Octic.Flex

open Matrix

variable {k : Type} [Field k]

theorem scale4 (a x y z : k) :
    klein (a*x) (a*y) (a*z) = a^4 * klein x y z := by unfold klein; ring

theorem scale6 (a x y z : k) :
    phi6 (a*x) (a*y) (a*z) = a^6 * phi6 x y z := by unfold phi6; ring

theorem scale14 (a x y z : k) :
    phi14 (a*x) (a*y) (a*z) = a^14 * phi14 x y z := by unfold phi14; ring

theorem Above.scale {v : Fin 3 → k} {j : k} (hv : Above v j) {a : k} (ha : a ≠ 0) :
    Above (a • v) j where
  quartic := by
    simp only [Pi.smul_apply,smul_eq_mul,scale4,hv.quartic,mul_zero]
  six := by
    simp only [Pi.smul_apply,smul_eq_mul,scale6]
    exact mul_ne_zero (pow_ne_zero _ ha) hv.six
  ratio := by
    simp only [Pi.smul_apply,smul_eq_mul,scale14,scale6,mul_pow,hv.ratio]
    ring
  nonzero := hv.nonzero
  regular := hv.regular

private theorem weight_scale (a x y z : k) (ha : a ≠ 0) :
    weight (a*x) (a*y) (a*z) = a^2*weight x y z := by
  unfold weight
  rw [scale14,scale6,mul_pow,show a^14=(a^6)^2*a^2 by ring,mul_assoc,
    mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ ha)),mul_div_assoc]

set_option maxHeartbeats 2200000 in
theorem frame_scale (a : k) (ha : a ≠ 0) (v : Fin 3 → k) :
    frame (a • v) = a^13 • frame v := by
  have g4 (x y z : k) : grad4 (a*x) (a*y) (a*z) = a^3*grad4 x y z := by
    unfold grad4
    ring
  have g6 (x y z : k) : grad6 (a*x) (a*y) (a*z) = a^5*grad6 x y z := by
    unfold grad6
    ring
  have g14 (x y z : k) : grad14 (a*x) (a*y) (a*z) = a^13*grad14 x y z := by
    unfold grad14
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frame,jacobian,weight_scale _ _ _ _ ha,g4,g6,g14] <;> ring

variable [CharZero k]

set_option maxHeartbeats 3500000 in
theorem frame_map (σ : k ≃ₐ[ℚ] k) (v w : Fin 3 → k) :
    σ ∘ (frame v *ᵥ w) = frame (σ ∘ v) *ᵥ (σ ∘ w) := by
  funext i
  simp only [mulVec,vec3_dotProduct,Function.comp_apply]
  fin_cases i <;>
    simp [frame,jacobian,weight,phi14,phi6,grad4,grad6,grad14,map_ofNat]

theorem common_action {v w : Fin 3 → k} {ζ j j' : k} (hζ : IsPrimitiveRoot ζ 7)
    (hv : Above v j) (hw : Above w j') (hm : Matching ζ v w)
    (σ : k ≃ₐ[ℚ] k) (hj : σ j=j) :
    ∃ (M : Matrix (Fin 3) (Fin 3) k) (τ : Idx → Idx) (a b : k),
      CompanionCompatible ζ M τ ∧ a ≠ 0 ∧ b ≠ 0 ∧
      σ ∘ v = a • (M *ᵥ v) ∧ σ ∘ w = b • (M *ᵥ w) := by
  have hv' := hv.map σ
  rw [hj] at hv'
  obtain ⟨M,τ,hM,he⟩ := fiber_compatible ζ hζ v (σ ∘ v) j hv.quartic hv.six hv.ratio
    hv'.quartic hv'.six hv'.ratio hv.nonzero hv.regular
  obtain ⟨a,ha,hv₁⟩ := (hv.compatible hM).rigid hv' hζ
    (fun i => (he i).trans (hM.perm v i).symm)
  obtain ⟨b,hb,hw₁⟩ := (hw.compatible hM).rigid (hw.map σ) hζ
    (fun i => (hm.transport hζ σ τ he i).trans (hM.perm w i).symm)
  exact ⟨M,τ,a,b,hM,ha,hb,hv₁,hw₁⟩

theorem frame_projective {v w : Fin 3 → k} {ζ j j' : k} (hζ : IsPrimitiveRoot ζ 7)
    (hv : Above v j) (hw : Above w j') (hm : Matching ζ v w)
    (σ : k ≃ₐ[ℚ] k) (hj : σ j=j) :
    ∃ c : k, c ≠ 0 ∧ σ ∘ (frame v *ᵥ w) = c • (frame v *ᵥ w) := by
  obtain ⟨M,τ,a,b,hM,ha,hb,hv₁,hw₁⟩ := common_action hζ hv hw hm σ hj
  refine ⟨a^13*b,mul_ne_zero (pow_ne_zero _ ha) hb,?_⟩
  rw [frame_map,hv₁,hw₁,frame_scale _ ha,smul_mulVec,mulVec_smul,
    frame_companion hM,smul_smul]

variable [IsGalois ℚ k]

theorem rational_projective (v : Fin 3 → k) (hv : v ≠ 0)
    (h : ∀ σ : k ≃ₐ[ℚ] k, ∃ c : k, c ≠ 0 ∧ σ ∘ v = c • v) :
    ∃ r : Fin 3 → ℚ, r ≠ 0 ∧ ∃ d : k, d ≠ 0 ∧ (fun i => (r i : k)) = d • v := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! he
    exact hv (funext he)
  have hr (l : Fin 3) : ∃ q : ℚ, (q:k)=v l / v i := by
    have ht : v l / v i ∈ Set.range (algebraMap ℚ k) := by
      apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
      intro σ
      obtain ⟨c,hc,hc'⟩ := h σ
      rw [map_div₀]
      change (σ ∘ v) l / (σ ∘ v) i = _
      rw [hc',Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_div_mul_left _ _ hc]
    obtain ⟨q,hq⟩ := ht
    exact ⟨q,by simpa using hq⟩
  choose r hr using hr
  refine ⟨r,?_,(v i)⁻¹,inv_ne_zero hi,?_⟩
  · intro he
    have hu := hr i
    rw [he,Pi.zero_apply,Rat.cast_zero,div_self hi] at hu
    exact zero_ne_one hu
  · funext l
    rw [hr,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem Matching.rational_twist {v w : Fin 3 → k} {ζ j j' : k} (hm : Matching ζ v w)
    (hζ : IsPrimitiveRoot ζ 7) (hv : Above v j) (hw : Above w j')
    (hj : ∀ σ : k ≃ₐ[ℚ] k, σ j=j) :
    ∃ r : Fin 3 → ℚ, r ≠ 0 ∧
      Above ((frame v)⁻¹ *ᵥ (fun i => (r i : k))) j' := by
  have hd := det_frame v j hv.quartic hv.six hv.ratio hv.nonzero hv.regular
  have hn : frame v *ᵥ w ≠ 0 := by
    intro he
    exact hw.ne_zero (mulVec_injective_of_det_ne_zero hd (by rw [he,mulVec_zero]))
  obtain ⟨r,hr,d,hd',he⟩ := rational_projective _ hn
    (fun σ => frame_projective hζ hv hw hm σ (hj σ))
  refine ⟨r,hr,?_⟩
  rw [he,mulVec_smul,mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]
  exact hw.scale hd'

end FctCubeSeven.Octic.Flex

/-!
Pullback of the explicit Klein j-function under an invertible matrix.
The scalar condition is the degree three invariant of Poonen,
Schaefer and Stoll, section 7. All powers of the determinant are
specified, so a proposed matrix can be checked without any claim
about the classification of the twists.
-/
namespace FctCubeSeven.Octic.Pull
open Matrix

variable {k : Type} [Field k] [CharZero k]

def Compatible (i : Fin 10) (N : M k) (d : k) :=
  ∀ v : V ℚ, ((fi i v : ℚ) : k) = d * F (N *ᵥ incl v)

theorem transform_di {i : Fin 10} {N : M k} {d : k} (h : Compatible i N d) (x : V ℚ) :
    base (di i x) = mat N (D (N *ᵥ incl x)) d := by
  have hi : (di i x).IsSymm := symm _ _ _ _ _ _
  apply ext_m (hi.map (algebraMap ℚ k)) (self_adjoint N _ _ (symm _ _ _ _ _ _))
  intro v
  change form (base (di i x) : M k) (incl v) = form (mat N (D (N *ᵥ incl x)) d) (incl v)
  rw [← cast_form, di_formula,form_mat,D_formula]
  push_cast
  unfold Compatible at h
  rw [h,h,h,h,incl_add,incl_sub,mulVec_add,mulVec_sub]
  ring

theorem transform_mix {i : Fin 10} {N : M k} {d : k} (h : Compatible i N d) (x v : V ℚ) :
    base (mix (di i) x v) = mat N (mix D (N *ᵥ incl x) (N *ᵥ incl v)) d := by
  unfold mix
  rw [base_sub,base_sub,transform_di h,transform_di h,transform_di h,
    incl_add,mulVec_add,mat_sub,mat_sub]

theorem transform_gi {i : Fin 10} {N : M k} {d : k} (h : Compatible i N d) (x : V ℚ) :
    incl (gi i x) = (d^3*N.det^2) • (Nᵀ *ᵥ G (N *ᵥ incl x)) := by
  apply ext_v
  intro v
  apply mul_left_cancel₀ (by norm_num : (-54:k) ≠ 0)
  have he := congrArg (fun q : ℚ => (q : k)) (gi_formula i x v)
  push_cast at he
  rw [cast_dot,cast_mixed,transform_di h,transform_mix h,mixed_mat,← G_formula] at he
  rw [he,dotProduct_smul,smul_eq_mul,dotProduct_transpose_mulVec,dotProduct_comm]
  ring

theorem transform_six {i : Fin 10} {N : M k} {d : k} (h : Compatible i N d) (x : V ℚ) :
    ((twistJet i (x 0) (x 1) (x 2)).psi6 : k) =
    d^3*N.det^2 * H (N *ᵥ incl x) := by
  rw [← jet_six,cast_six]
  change six (base (di i x) : M k) = _
  rw [transform_di h,six_mat,six_D]

theorem transform_fourteen {i : Fin 10} {N : M k} {d : k} (h : Compatible i N d) (x : V ℚ) :
    ((twistJet i (x 0) (x 1) (x 2)).psi14 : k) =
    d^8*N.det^6 * J (N *ᵥ incl x) := by
  rw [← jet_fourteen,cast_fourteen]
  change fourteen (base (di i x) : M k) (incl (gi i x)) = _
  rw [transform_di h,
    transform_gi h,fourteen_mat,fourteen_D]

theorem twist (i : Fin 10) (N : M k) (d : k) (hn : N.det ≠ 0) (hd : d ≠ 0)
    (h : Compatible i N d) (hi : (psi0 i : k) = d^3*N.det^4) (x : V ℚ) :
    (TwistJ i (x 0) (x 1) (x 2) : k) = J (N *ᵥ incl x)^3/H (N *ᵥ incl x)^7 := by
  dsimp only [TwistJ]
  push_cast
  rw [transform_six h x,transform_fourteen h x,hi,mul_pow _ (J _),mul_pow _ (H _),
    show d^3*N.det^4*((d^3*N.det^2)^7*H (N *ᵥ incl x)^7) =
      (d^8*N.det^6)^3*H (N *ᵥ incl x)^7 by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hd)
    (pow_ne_zero _ hn)))

end FctCubeSeven.Octic.Pull

/-!
The geometric projective group and the arithmetic determinant.
This uses the eight actual roots attached to any unramified
Klein point, rather than assuming a mod seven representation.
Reference: Poonen, Schaefer and Stoll, sections 4 and 7.
-/

namespace FctCubeSeven.Octic.Flex

def xp : Idx → ZMod 7
  | none => 1
  | some i => i

def yp : Idx → ZMod 7
  | none => 0
  | some _ => 1

def Acts (σ : Idx → Idx) (a b c d : ZMod 7) : Prop :=
  ∀ i, ∃ t : ZMod 7, t ≠ 0 ∧ a*xp i+b*yp i=t*xp (σ i) ∧ c*xp i+d*yp i=t*yp (σ i)

theorem Acts.comp {σ τ : Idx → Idx} {a b c d e f g h : ZMod 7}
    (u : Acts σ a b c d) (v : Acts τ e f g h) :
    Acts (σ ∘ τ) (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro i
  obtain ⟨r,hr,hr₁,hr₂⟩ := u (τ i)
  obtain ⟨s,hs,hs₁,hs₂⟩ := v i
  refine ⟨s*r,mul_ne_zero hs hr,?_,?_⟩ <;> rw [Function.comp_apply]
  · linear_combination a*hs₁+b*hs₂+s*hr₁
  · linear_combination c*hs₁+d*hs₂+s*hr₂

theorem Acts.eq {σ : Idx → Idx} {a b c d : ZMod 7}
    (h : Acts σ a b c d) : σ = mobius a b c d := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  funext i
  obtain ⟨t,ht,hx,hy⟩ := h i
  have he : mobius a b c d i = if c*xp i+d*yp i=0 then none
      else some ((a*xp i+b*yp i)*(c*xp i+d*yp i)⁻¹) := by
    cases i <;> simp [mobius,xp,yp]
  rw [he,hx,hy]
  cases σ i with
  | none => simp [yp]
  | some j =>
    simp only [xp,yp,mul_one,ite_eq_right ht,Option.some.injEq]
    rw [mul_comm t j,mul_assoc,mul_inv_cancel₀ ht,mul_one]

theorem generated (σ : Idx → Idx) (h : TriangleAction σ) :
    ∃ a b c d : ZMod 7, a*d-b*c=1 ∧ Acts σ a b c d := by
  induction h with
  | trans r =>
    refine ⟨1,r,0,1,by ring,?_⟩
    intro i
    refine ⟨1,by decide,?_⟩
    cases i <;> simp [xp,yp,shift]
  | cycle =>
    refine ⟨3,0,0,5,by decide,?_⟩
    unfold Acts
    decide +kernel
  | invert =>
    refine ⟨0,3,2,0,by decide,?_⟩
    unfold Acts
    decide +kernel
  | comp _ _ hu hv =>
    obtain ⟨a,b,c,d,hd,hu⟩ := hu
    obtain ⟨e,f,g,h,hh,hv⟩ := hv
    refine ⟨_,_,_,_,?_,hu.comp hv⟩
    linear_combination (e*h-f*g)*hd+hh

theorem TriangleAction.isPSL {σ : Idx → Idx} (h : TriangleAction σ) : IsPSL σ := by
  obtain ⟨a,b,c,d,hd,hu⟩ := generated σ h
  exact ⟨a,b,c,d,hd,hu.eq⟩

theorem cyclotomic_adjust (σ : Idx → Idx) (h : TriangleAction σ) (r : ZMod 7) (hr : r ≠ 0) :
    ∃ a b c d : ZMod 7, a*d-b*c=r ∧ Acts (σ ∘ dilation r) a b c d := by
  obtain ⟨a,b,c,d,hd,hu⟩ := generated σ h
  have hv : Acts (dilation r) r 0 0 1 := by
    intro i
    cases i with
    | none => exact ⟨r,hr,by simp [xp,yp,dilation]⟩
    | some i => exact ⟨1,by decide,by simp [xp,yp,dilation,mul_comm]⟩
  refine ⟨_,_,_,_,?_,hu.comp hv⟩
  linear_combination r*hd

variable {k : Type} [Field k]

theorem cyclotomic_power (ζ : k) (hζ : IsPrimitiveRoot ζ 7) (g : k ≃+* k) :
    ∃ r : ZMod 7, r ≠ 0 ∧ g ζ = ζ^r.val := by
  obtain ⟨n,hn,he⟩ := hζ.eq_pow_of_pow_eq_one (ξ := g ζ)
    (by rw [←map_pow,hζ.pow_eq_one,map_one])
  have hh : g ζ = ζ^(n : ZMod 7).val := by
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt hn,he]
  refine ⟨n,?_,hh⟩
  intro e
  rw [e,ZMod.val_zero,pow_zero] at hh
  exact hζ.ne_one (by decide) (g.injective (hh.trans (map_one g).symm))

theorem labels_map (ζ : k) (hζ : IsPrimitiveRoot ζ 7) (g : k ≃+* k) (v : Fin 3 → k)
    (r : ZMod 7) (hr : g ζ = ζ^r.val) (i : Idx) :
    g (atLabel ζ v i) = atLabel ζ (g ∘ v) (dilation r i) := by
  cases i with
  | none =>
    simp only [atLabel,dilation,Option.map_none,triangleValue,phi6,Function.comp_apply,
      map_mul,map_pow,map_add,map_sub,map_div₀,map_ofNat]
  | some i =>
    simp only [atLabel,dilation,Option.map_some,companionValue,label,cubic,phi6,
      Function.comp_apply,map_mul,map_pow,map_add,map_sub,map_neg,map_div₀,map_ofNat,hr,
      ZMod.val_mul,pow_residue ζ hζ,Nat.mul_comm i.val r.val,pow_mul]

variable [CharZero k]

theorem galois_projective (ζ : k) (hζ : IsPrimitiveRoot ζ 7) (v : Fin 3 → k) (j : k)
    (hf : klein (v 0) (v 1) (v 2) = 0) (hh : phi6 (v 0) (v 1) (v 2) ≠ 0)
    (hj : phi14 (v 0) (v 1) (v 2) ^ 3 = j * phi6 (v 0) (v 1) (v 2) ^ 7)
    (hj0 : j ≠ 0) (hj1 : j ≠ 1728) (g : k ≃+* k) (hgj : g j=j) :
    ∃ r a b c d : ZMod 7, r ≠ 0 ∧ g ζ = ζ^r.val ∧ a*d-b*c=r ∧ Acts (mobius a b c d) a b c d ∧
      ∀ i, g (atLabel ζ v i) = atLabel ζ v (mobius a b c d i) := by
  obtain ⟨r,hr,he⟩ := cyclotomic_power ζ hζ g
  have hf' : klein (g (v 0)) (g (v 1)) (g (v 2)) = 0 := by
    simpa only [klein,map_mul,map_pow,map_add,map_zero] using congrArg g hf
  have hh' : phi6 (g (v 0)) (g (v 1)) (g (v 2)) ≠ 0 := by
    simpa only [phi6,map_mul,map_pow,map_add,map_sub,map_ofNat] using
      (map_ne_zero_iff g g.injective).mpr hh
  have hj' : phi14 (g (v 0)) (g (v 1)) (g (v 2)) ^ 3 =
      j * phi6 (g (v 0)) (g (v 1)) (g (v 2)) ^ 7 := by
    simpa only [phi14,phi6,map_mul,map_pow,map_add,map_sub,map_ofNat,hgj] using congrArg g hj
  obtain ⟨M,σ,hσ,_,hv⟩ := fiber_generated ζ hζ v (g ∘ v) j hf hh hj hf' hh' hj' hj0 hj1
  obtain ⟨a,b,c,d,hd,hu⟩ := cyclotomic_adjust σ hσ r hr
  refine ⟨r,a,b,c,d,hr,he,hd,by rw [← hu.eq]; exact hu,fun i => ?_⟩
  rw [labels_map ζ hζ g v r he,hv,← hu.eq,Function.comp_apply]

end FctCubeSeven.Octic.Flex

/-!
Finite reference frames via all embeddings of the common root field.
For the label matching step of Poonen, Schaefer and Stoll, this
avoids any irreducibility condition on the degree eight cover.
The finite set here is not identified with the published small list.
-/
namespace FctCubeSeven.Octic.Flex

open Polynomial
open scoped Classical

abbrev Triple := Fin 3 → Ambient

def Arises (v : Triple) : Prop :=
  ∃ a b c : ℤ, Signed a b c ∧ Above v (algebraMap ℚ Ambient (invj b c))

theorem above_signed {a b c : ℤ} (h : Signed a b c) :
    ∃ v : Triple, Above v (algebraMap ℚ Ambient (invj b c)) := by
  obtain ⟨y,z,hf,hh,hj⟩ := fibre_nonempty h
  obtain ⟨h0,h1,_⟩ := invj_facts h
  refine ⟨![1,y,z],hf,hh,hj,(map_ne_zero_iff _ (algebraMap ℚ Ambient).injective).mpr h0,?_⟩
  rwa [← map_ofNat (algebraMap ℚ Ambient) 1728, ne_eq,
    (algebraMap ℚ Ambient).injective.eq_iff]

private theorem label_aeval {ζ : Ambient} (hζ : IsPrimitiveRoot ζ 7)
    {v : Triple} {j : ℚ} (hv : Above v (algebraMap ℚ Ambient j)) (i : Idx) :
    aeval (atLabel ζ v i) (poly j) = 0 := by
  apply param_iff.mpr
  cases i with
  | none =>
    change IsParam _ (triangleValue (v 0) (v 1) (v 2))
    exact param_of_point _ _ _ _ _ hv.quartic hv.six hv.ratio (div_mul_cancel₀ _ hv.six)
  | some i =>
    change IsParam _ (companionValue (ζ^i.val) (v 0) (v 1) (v 2))
    exact companions _ _ _ _ hv.quartic hv.six hv.ratio _ (pow_seven ζ hζ.pow_eq_one i.val)

private theorem compact_scenes {X : Type} [Finite X] (scene : {v : Triple // Arises v} → X)
    (M : Triple → Triple → Prop)
    (hm : ∀ u v : {v : Triple // Arises v}, scene u = scene v → M u.val v.val) :
    ∃ T : Set Triple, T.Finite ∧ (∀ p ∈ T, Arises p) ∧
      ∀ v : Triple, Arises v → ∃ p ∈ T, M p v ∧ M v p := by
  have hrep (m : Set.range scene) : ∃ u, scene u = m.val := m.property
  choose pick hp using hrep
  let target (m : Set.range scene) : Triple := (pick m).val
  refine ⟨Set.range target, Set.finite_range target, ?_, ?_⟩
  · rintro _ ⟨m,rfl⟩
    exact (pick m).property
  intro v hv
  let w : {v : Triple // Arises v} := ⟨v,hv⟩
  let m : Set.range scene := ⟨scene w, w,rfl⟩
  have he : scene (pick m) = scene w := hp m
  exact ⟨target m,⟨m,rfl⟩,hm _ _ he,hm _ _ he.symm⟩

theorem finite_references {ζ : Ambient} (hζ : IsPrimitiveRoot ζ 7) :
    ∃ T : Set Triple, T.Finite ∧ (∀ p ∈ T, Arises p) ∧
      ∀ v : Triple, Arises v → ∃ p ∈ T, Matching ζ p v ∧ Matching ζ v p := by
  obtain ⟨L,hL,hall⟩ := common_field
  have hmem (v : {v : Triple // Arises v}) (i : Idx) : atLabel ζ v.val i ∈ L := by
    obtain ⟨a,b,c,h,hv⟩ := v.property
    exact hall a b c h _ (label_aeval hζ hv i)
  let value (v : {v : Triple // Arises v}) (i : Idx) : L :=
    ⟨atLabel ζ v.val i,hmem v i⟩
  let scene (v : {v : Triple // Arises v}) : (L →ₐ[ℚ] Ambient) → Idx → Idx → Prop :=
    fun ψ i l => ψ (value v i) = atLabel ζ v.val l
  refine compact_scenes scene (Matching ζ) ?_
  intro u v he σ i l h
  let ψ := σ.toAlgHom.comp L.val
  have ha : scene u ψ i l := h
  have hb : scene v ψ i l := Eq.mp (congrFun (congrFun (congrFun he ψ) i) l) ha
  exact hb

open Matrix

theorem finite_descent :
    ∃ T : Set Triple, T.Finite ∧ (∀ p ∈ T, Arises p) ∧
      ∀ a b c : ℤ, Signed a b c → ∃ p ∈ T, ∃ r : Fin 3 → ℚ, r ≠ 0 ∧
        Above ((frame p)⁻¹ *ᵥ (fun i => (r i : Ambient))) (algebraMap ℚ Ambient (invj b c)) := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ambient 7
  obtain ⟨T,hT,href,hmatch⟩ := finite_references hζ
  refine ⟨T,hT,href,?_⟩
  intro a b c h
  obtain ⟨v,hv⟩ := above_signed h
  obtain ⟨p,hp,hm,_⟩ := hmatch v ⟨a,b,c,h,hv⟩
  obtain ⟨a',b',c',_,hp'⟩ := href p hp
  exact ⟨p,hp,hm.rational_twist hζ hp' hv (fun σ => σ.commutes _)⟩

end FctCubeSeven.Octic.Flex

/-!
An equivariant bijection of two eight element root sets with
a common unipotent generator is necessarily projective. This
identifies the ambiguity remaining in matching octic root fields
for the Klein twists of Poonen, Schaefer and Stoll.
-/

namespace FctCubeSeven.Octic.Flex

def PGL (σ : Idx → Idx) : Prop :=
  ∃ a b c d : ZMod 7, a*d-b*c ≠ 0 ∧ Acts σ a b c d

theorem PGL.comp {σ τ : Idx → Idx} (u : PGL σ) (v : PGL τ) : PGL (σ ∘ τ) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨a,b,c,d,hd,h⟩ := u
  obtain ⟨e,f,g,l,hl,h'⟩ := v
  refine ⟨_,_,_,_,?_,h.comp h'⟩
  convert mul_ne_zero hd hl using 1
  ring

theorem TriangleAction.pgl {σ : Idx → Idx} (h : TriangleAction σ) : PGL σ := by
  obtain ⟨a,b,c,d,hd,hu⟩ := generated _ h
  exact ⟨a,b,c,d,by rw [hd]; decide,hu⟩

def toInfinity : Idx → Idx → Idx
  | none => shift 0
  | some x => reverseIndex ∘ shift (-x)

def fromInfinity : Idx → Idx → Idx
  | none => shift 0
  | some x => shift x ∘ reverseIndex

theorem infinity_data (i : Idx) :
    PGL (toInfinity i) ∧ PGL (fromInfinity i) ∧
    toInfinity i i = none ∧ fromInfinity i none = i ∧
    Function.LeftInverse (toInfinity i) (fromInfinity i) ∧
    Function.LeftInverse (fromInfinity i) (toInfinity i) := by
  have hr : PGL reverseIndex := TriangleAction.invert.pgl
  have hs (x : ZMod 7) : PGL (shift x) := (TriangleAction.trans x).pgl
  have hi : ∀ j : Idx, reverseIndex (reverseIndex j) = j := by decide +kernel
  have h (x : ZMod 7) (j : Idx) : shift x (shift (-x) j) = j := by cases j <;> simp [shift]
  cases i with
  | none =>
    refine ⟨hs _,hs _,rfl,rfl,fun j => ?_,fun j => ?_⟩ <;> cases j <;> simp [toInfinity,fromInfinity,shift]
  | some x =>
    refine ⟨hr.comp (hs _),(hs _).comp hr,?_,?_,fun j => ?_,fun j => ?_⟩
    · simp [toInfinity,shift,reverseIndex]
    · simp [fromInfinity,shift,reverseIndex]
    · have h' (j : Idx) : shift (-x) (shift x j) = j := by simpa using h (-x) j
      simp only [toInfinity,fromInfinity,Function.comp_apply,h',hi]
    · simp only [toInfinity,fromInfinity,Function.comp_apply,hi,h]

private theorem translation {σ : Idx → Idx} (h : PGL σ)
    (h₀ : σ none=none) (h₁ : ∀ i, σ i=i → i=none) :
    ∃ a : ZMod 7, a ≠ 0 ∧ σ=shift a := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨a,b,c,d,hd,hs⟩ := h
  obtain ⟨r,hr,hx,hy⟩ := hs none
  have hc : c=0 := by simpa [h₀,xp,yp] using hy
  subst c
  rw [mul_zero,sub_zero] at hd
  have hn : d ≠ 0 := right_ne_zero_of_mul hd
  have ha (x : ZMod 7) : σ (some x) = some ((a*d⁻¹)*x + b*d⁻¹) := by
    rw [hs.eq]
    simp [mobius,hn]
    ring
  have hu : a*d⁻¹=1 := by
    by_contra he
    let y := b*d⁻¹*(1-a*d⁻¹)⁻¹
    have h' : y*(1-a*d⁻¹)=b*d⁻¹ := by
      unfold y
      rw [mul_assoc,inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm he)),mul_one]
    have hf : σ (some y)=some y := by
      rw [ha]
      congr 1
      linear_combination -h'
    exact Option.some_ne_none y (h₁ _ hf)
  refine ⟨b*d⁻¹,?_,?_⟩
  · intro e
    exact Option.some_ne_none 0 (h₁ (some 0) (by rw [ha,e,mul_zero,zero_add]))
  · funext i
    cases i with
    | none => exact h₀
    | some x => rw [ha,hu,one_mul]; rfl

private theorem affine_intertwiner {f : Idx → Idx} (hf : Function.Injective f)
    (hu : f none=none) (a b : ZMod 7) (ha : a≠0) (hb : b≠0)
    (he : ∀ i, f (shift a i) = shift b (f i)) : PGL f := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨c,hc⟩ : ∃ c, f (some 0) = some c := by
    cases h : f (some 0) with
    | none => exact (Option.some_ne_none 0 (hf (h.trans hu.symm))).elim
    | some c => exact ⟨c,rfl⟩
  have ht (n : ℕ) : f (some ((n:ZMod 7)*a)) = some (c+(n:ZMod 7)*b) := by
    induction n with
    | zero => simpa using hc
    | succ n ih =>
      simpa only [Nat.cast_succ,add_mul,one_mul,← add_assoc] using
        (show f (some ((n:ZMod 7)*a+a)) = some (c+(n:ZMod 7)*b+b) from
          (he (some ((n:ZMod 7)*a))).trans (by rw [ih]; rfl))
  refine ⟨a⁻¹*b,c,0,1,?_,?_⟩
  · rw [mul_one,mul_zero,sub_zero]
    exact mul_ne_zero (inv_ne_zero ha) hb
  intro i
  cases i with
  | none => exact ⟨a⁻¹*b,mul_ne_zero (inv_ne_zero ha) hb,by simp [hu,xp,yp]⟩
  | some x =>
    refine ⟨1,by decide,?_⟩
    have h := ht (x*a⁻¹).val
    rw [ZMod.natCast_zmod_val,mul_assoc,inv_mul_cancel₀ ha,mul_one] at h
    rw [h]
    simp [xp,yp]
    ring

private theorem normalized {σ : Idx → Idx} (h : PGL σ) (i : Idx)
    (hf : σ i=i) (hu : ∀ j, σ j=j → j=i) :
    ∃ a : ZMod 7, a ≠ 0 ∧ toInfinity i ∘ σ ∘ fromInfinity i = shift a := by
  obtain ⟨ht,hr,h₁,h₂,h₃,h₄⟩ := infinity_data i
  apply translation (ht.comp (h.comp hr))
  · simp only [Function.comp_apply,h₂,hf,h₁]
  · intro j hj
    have hw : fromInfinity i j=i := by
      apply hu
      have e := congrArg (fromInfinity i) hj
      simpa only [Function.comp_apply,h₄ _] using e
    rw [← h₃ j,hw,h₁]

theorem projective_of_unique_fixed {σ τ f : Idx → Idx} (hs : PGL σ) (ht : PGL τ)
    (hf : Function.Bijective f) (he : ∀ j, f (σ j) = τ (f j))
    (i : Idx) (hi : σ i=i) (hu : ∀ j, σ j=j → j=i) : PGL f := by
  have hi' : τ (f i)=f i := (he i).symm.trans (congrArg f hi)
  have hu' (j : Idx) (h : τ j=j) : j=f i := by
    obtain ⟨l,rfl⟩ := hf.surjective j
    rw [hu l (hf.injective ((he l).trans h))]
  obtain ⟨a,ha,ea⟩ := normalized hs i hi hu
  obtain ⟨b,hb,eb⟩ := normalized ht (f i) hi' hu'
  obtain ⟨p,_,_,ei,u,v⟩ := infinity_data i
  obtain ⟨_,q,ej,_,_,t⟩ := infinity_data (f i)
  have h : PGL (toInfinity (f i) ∘ f ∘ fromInfinity i) := by
    refine affine_intertwiner (t.injective.comp (hf.injective.comp u.injective)) ?_ a b ha hb ?_
    · simp only [Function.comp_apply,ei,ej]
    · intro k
      rw [← ea,← eb]
      simp only [Function.comp_apply,v _,t _,he]
  have e : fromInfinity (f i) ∘ (toInfinity (f i) ∘ f ∘ fromInfinity i) ∘ toInfinity i = f := by
    funext j
    simp only [Function.comp_apply,v _,t _]
  rw [← e]
  exact q.comp (h.comp p)

end FctCubeSeven.Octic.Flex

/-!
Passage from an unlabelled equivariant bijection of the two
degree eight root sets to the two possible labelled twists.
The common seven cycle is expressed by a unique fixed root.
This is the projective ambiguity in Poonen, Schaefer and Stoll,
sections 4 through 7.
-/

namespace FctCubeSeven.Octic.Flex
open Matrix

theorem Acts.scale {σ : Idx → Idx} {a b c d : ZMod 7} (h : Acts σ a b c d)
    (r : ZMod 7) (hr : r ≠ 0) : Acts σ (r*a) (r*b) (r*c) (r*d) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro i
  obtain ⟨t,ht,hx,hy⟩ := h i
  refine ⟨r*t,mul_ne_zero hr ht,?_,?_⟩
  · linear_combination r*hx
  · linear_combination r*hy

theorem PGL.sign {σ : Idx → Idx} (h : PGL σ) :
    IsPSL σ ∨ IsPSL (σ ∘ dilation (-1)) := by
  obtain ⟨a,b,c,d,hd,hu⟩ := h
  obtain ⟨t,ht,hsgn⟩ :=
    (by decide +kernel : ∀ x : ZMod 7, x ≠ 0 →
      ∃ t : ZMod 7, t ≠ 0 ∧ (t^2*x=1 ∨ -(t^2*x)=1)) (a*d-b*c) hd
  have hs := hu.scale t ht
  rcases hsgn with he|he
  · refine Or.inl ⟨_,_,_,_,?_,hs.eq⟩
    linear_combination he
  have hn : Acts (dilation (-1)) (-1) 0 0 1 := by
    unfold Acts
    decide +kernel
  refine Or.inr ⟨_,_,_,_,?_,(hs.comp hn).eq⟩
  linear_combination he

theorem twice_neg (i : Idx) : dilation (-1) (dilation (-1) i) = i := by
  cases i with
  | none => rfl
  | some j => simp [dilation]

variable {k : Type} [Field k] [CharZero k]

theorem Above.label_inj {v : Fin 3 → k} {j : k} (hv : Above v j)
    {ζ : k} (hζ : IsPrimitiveRoot ζ 7) : Function.Injective (atLabel ζ v) := by
  intro i l he
  have hn := companion_ne_triangle _ _ _ _ hv.quartic hv.six hv.ratio hv.nonzero hv.regular
  have hi := companion_inj _ _ _ _ hv.quartic hv.six hv.ratio hv.nonzero hv.regular
  cases i with
  | none =>
    cases l with
    | none => rfl
    | some l => exact (hn _ (pow_seven _ hζ.pow_eq_one l.val) he.symm).elim
  | some i =>
    cases l with
    | none => exact (hn _ (pow_seven _ hζ.pow_eq_one i.val) he).elim
    | some l =>
      have h := hi _ _ (pow_seven _ hζ.pow_eq_one i.val) (pow_seven _ hζ.pow_eq_one l.val) he
      exact congrArg some (ZMod.val_injective 7 (hζ.pow_inj i.val_lt l.val_lt h))

theorem Above.projective {v : Fin 3 → k} {j : ℚ} (hv : Above v (algebraMap ℚ k j))
    {ζ : k} (hζ : IsPrimitiveRoot ζ 7) (g : k ≃ₐ[ℚ] k) :
    ∃ σ : Idx → Idx, PGL σ ∧ ∀ i, g (atLabel ζ v i) = atLabel ζ v (σ i) := by
  obtain ⟨r,a,b,c,d,hr,_,hd,ha,he⟩ := galois_projective ζ hζ v _ hv.quartic hv.six hv.ratio
    hv.nonzero hv.regular g.toRingEquiv (g.commutes j)
  exact ⟨_,⟨a,b,c,d,hd.symm ▸ hr,ha⟩,he⟩

def Equivariant (ζ : k) (v w : Fin 3 → k) (f : Idx → Idx) : Prop :=
  ∀ (g : k ≃ₐ[ℚ] k) (i l : Idx), g (atLabel ζ v i) = atLabel ζ v l →
    g (atLabel ζ w (f i)) = atLabel ζ w (f l)

def SingleFix (ζ : k) (v : Fin 3 → k) : Prop :=
  ∃ (g : k ≃ₐ[ℚ] k) (i : Idx), g (atLabel ζ v i) = atLabel ζ v i ∧
    ∀ l, g (atLabel ζ v l) = atLabel ζ v l → l=i

theorem Equivariant.projective {ζ : k} (hζ : IsPrimitiveRoot ζ 7)
    {v w : Fin 3 → k} {j j' : ℚ}
    (hv : Above v (algebraMap ℚ k j)) (hw : Above w (algebraMap ℚ k j'))
    {f : Idx → Idx} (hb : Function.Bijective f) (he : Equivariant ζ v w f)
    (h : SingleFix ζ v) : PGL f := by
  obtain ⟨g,i,hi,hu⟩ := h
  obtain ⟨σ,hσ,hs⟩ := hv.projective hζ g
  obtain ⟨τ,hτ,ht⟩ := hw.projective hζ g
  apply projective_of_unique_fixed hσ hτ hb _ i (hv.label_inj hζ ((hs i).symm.trans hi))
  · intro l hl
    exact hu l ((hs l).trans (congrArg _ hl))
  · intro l
    exact hw.label_inj hζ ((he g l (σ l) (hs l)).symm.trans (ht (f l)))

theorem aligned_twist {ζ : k} (hζ : IsPrimitiveRoot ζ 7)
    {v w : Fin 3 → k} {j j' : ℚ}
    (hv : Above v (algebraMap ℚ k j)) (hw : Above w (algebraMap ℚ k j'))
    {f : Idx → Idx} (hb : Function.Bijective f) (he : Equivariant ζ v w f)
    (h : SingleFix ζ v) :
    ∃ M : Matrix (Fin 3) (Fin 3) k, ∃ τ : Idx → Idx, CompanionCompatible ζ M τ ∧
      (Matching ζ v (M *ᵥ w) ∨ Equivariant ζ v (M *ᵥ w) (dilation (-1))) := by
  rcases (Equivariant.projective hζ hv hw hb he h).sign with hp|hp
  · obtain ⟨M,hM⟩ := compatible_psl ζ hζ _ hp
    refine ⟨M,f,hM,Or.inl ?_⟩
    intro g i l hl
    rw [hM.perm,hM.perm]
    exact he _ _ _ hl
  obtain ⟨M,hM⟩ := compatible_psl ζ hζ _ hp
  refine ⟨M,_,hM,Or.inr ?_⟩
  intro g i l hl
  rw [hM.perm,hM.perm,Function.comp_apply,Function.comp_apply,twice_neg,twice_neg]
  exact he _ _ _ hl

end FctCubeSeven.Octic.Flex

/-!
The actual signature of the degree eight root algebra, including
the case where the octic is reducible. The projective determinant
of complex conjugation is minus one. Its two eigenlines account
for all real roots. Reference: the odd representations and degree
eight cover of Poonen, Schaefer and Stoll, sections 4 and 6.
-/

namespace FctCubeSeven.Octic.Flex

theorem Acts.fixed {σ : Idx → Idx} {a b c d : ZMod 7} (h : Acts σ a b c d)
    (i : Idx) :
    σ i=i ↔ (a*xp i+b*yp i)*yp i=(c*xp i+d*yp i)*xp i := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨t,ht,hx,hy⟩ := h i
  rw [hx,hy,mul_assoc,mul_assoc,mul_right_inj' ht]
  cases i with
  | none => cases σ none <;> simp [xp,yp]
  | some j => cases σ (some j) <;> simp [xp,yp,eq_comm]

private theorem odd_trace {σ : Idx → Idx} {a b c d : ZMod 7} (h : Acts σ a b c d)
    (hd : a*d-b*c = -1) (hs : ∀ i, σ (σ i) = i) : a+d=0 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have he (i : Idx) := ((h.comp h).fixed i).mp (hs i)
  have h₀ := he none
  have h₁ := he (some 0)
  have h₂ := he (some 1)
  simp only [xp,yp,mul_one,mul_zero,add_zero,zero_add] at h₀ h₁ h₂
  by_contra hn
  have hc := (mul_eq_zero.mp (show c*(a+d)=0 by linear_combination -h₀)).resolve_right hn
  have hb := (mul_eq_zero.mp (show b*(a+d)=0 by linear_combination h₁)).resolve_right hn
  rw [hc,hb] at h₂
  have ha := (mul_eq_zero.mp (show (a-d)*(a+d)=0 by linear_combination h₂)).resolve_right hn
  have hem : a^2 = -1 := by
    rw [← sub_eq_zero.mp ha,hb] at hd
    linear_combination hd
  exact (by decide +kernel : ∀ x : ZMod 7, x^2 ≠ -1) a hem

private theorem odd_lines {σ : Idx → Idx} {a b c d : ZMod 7} (h : Acts σ a b c d)
    (hd : a*d-b*c = -1) (hs : ∀ i, σ (σ i) = i) :
    ∃ i l : Idx, i≠l ∧ ∀ u, σ u=u ↔ u=i ∨ u=l := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have ht := odd_trace h hd hs
  have hn : σ none=none ↔ c=0 := by simpa [xp,yp,eq_comm] using h.fixed none
  have he (x : ZMod 7) : σ (some x)=some x ↔ a*x+b=(c*x+d)*x := by
    simpa [xp,yp] using h.fixed (some x)
  by_cases hc : c=0
  · subst c
    have ha : a-d ≠ 0 := by
      intro e
      rw [← sub_eq_zero.mp e, mul_zero,sub_zero] at hd
      exact (by decide +kernel : ∀ x : ZMod 7, x*x ≠ -1) a hd
    refine ⟨none,some ((-b)*(a-d)⁻¹),by simp,fun u => ?_⟩
    cases u with
    | none => simp [hn]
    | some x =>
      rw [he]
      simp only [Option.some_ne_none, false_or,Option.some.injEq]
      rw [← div_eq_mul_inv,eq_div_iff ha]
      constructor <;> intro e <;> linear_combination e
  have eq (x : ZMod 7) : a*x+b=(c*x+d)*x ↔ (c*x-a)^2=1 := by
    constructor
    · intro e
      linear_combination -c*e+(a-c*x)*ht-hd
    · intro e
      apply mul_left_cancel₀ hc
      linear_combination -e+(a-c*x)*ht-hd
  refine ⟨some ((a+1)/c),some ((a-1)/c),?_,fun u => ?_⟩
  · intro e
    have e' := (div_left_inj₀ hc).mp (Option.some.inj e)
    exact (by decide : (2:ZMod 7) ≠ 0) (by linear_combination e')
  cases u with
  | none => simp [hn,hc]
  | some x =>
    rw [he,eq,show (1:ZMod 7)=1^2 by ring,sq_eq_sq_iff_eq_or_eq_neg]
    simp only [Option.some.injEq,eq_div_iff hc]
    exact or_congr ⟨fun e => by linear_combination e,fun e => by linear_combination e⟩
      ⟨fun e => by linear_combination e,fun e => by linear_combination e⟩

variable {k : Type} [Field k] [CharZero k]

theorem Above.index_of_param {v : Fin 3 → k} {j : k} (hv : Above v j)
    {ζ : k} (hζ : IsPrimitiveRoot ζ 7) {s : k} (hs : IsParam j s) :
    ∃ i, atLabel ζ v i=s := by
  rcases all_eight ζ _ _ _ _ hζ hv.quartic hv.six hv.ratio hv.nonzero hv.regular _ hs with h|⟨l,hl,h⟩
  · exact ⟨none,h.symm⟩
  obtain ⟨n,hn,rfl⟩ := hζ.eq_pow_of_pow_eq_one hl
  refine ⟨some (n : ZMod 7),?_⟩
  rw [atLabel,ZMod.val_natCast_of_lt hn,h]

theorem Above.param_of_index [IsAlgClosed k] {v : Fin 3 → k} {j : k} (hv : Above v j)
    {ζ : k} (hζ : IsPrimitiveRoot ζ 7) (i : Idx) : IsParam j (atLabel ζ v i) := by
  cases i with
  | none => exact param_of_point _ _ _ _ _ hv.quartic hv.six hv.ratio (div_mul_cancel₀ _ hv.six)
  | some i => exact companions _ _ _ _ hv.quartic hv.six hv.ratio _ (pow_seven ζ hζ.pow_eq_one i.val)

theorem Above.involution_roots [IsAlgClosed k] {v : Fin 3 → k} {j : k} (hv : Above v j)
    {ζ : k} (hζ : IsPrimitiveRoot ζ 7) (g : k ≃+* k) (hg : ∀ x, g (g x)=x)
    (hj : g j=j) (hc : g ζ=ζ^6) :
    ∃ x y : k, x ≠ y ∧ ∀ s, (IsParam j s ∧ g s=s) ↔ s=x ∨ s=y := by
  obtain ⟨r,a,b,c,d,_,hr,hd,ha,h⟩ := galois_projective ζ hζ v j hv.quartic hv.six hv.ratio
    hv.nonzero hv.regular g hj
  have er : r = -1 := ZMod.val_injective 7
    (hζ.pow_inj r.val_lt (ZMod.val_lt (-1)) (hr.symm.trans hc))
  have hs (i : Idx) : mobius a b c d (mobius a b c d i) = i := by
    apply hv.label_inj hζ
    rw [←h,←h,hg]
  obtain ⟨i,l,hil,he⟩ := odd_lines ha (hd.trans er) hs
  refine ⟨atLabel ζ v i,atLabel ζ v l,(hv.label_inj hζ).ne hil,fun s => ?_⟩
  constructor
  · rintro ⟨hp,hs'⟩
    obtain ⟨m,rfl⟩ := hv.index_of_param hζ hp
    exact (he m).mp (hv.label_inj hζ ((h m).symm.trans hs')) |>.imp
      (congrArg _) (congrArg _)
  · rintro (rfl|rfl)
    · exact ⟨hv.param_of_index hζ i,(h i).trans (congrArg _ ((he i).mpr (Or.inl rfl)))⟩
    · exact ⟨hv.param_of_index hζ l,(h l).trans (congrArg _ ((he l).mpr (Or.inr rfl)))⟩

open Polynomial
open scoped ComplexConjugate

private theorem complex_above (j : ℂ) (h₀ : j ≠ 0) (h₁ : j ≠ 1728) :
    ∃ v : Fin 3 → ℂ, Above v j := by
  let P : ℂ[X] := (X^2+13*X+49)*(X^2+5*X+1)^3-C j*X
  have hd : P.natDegree=8 := by unfold P; compute_degree!
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root P (degree_ne_of_natDegree_ne (by rw [hd]; decide))
  simp only [P,IsRoot,eval_sub,eval_pow,eval_mul,eval_add,eval_X,eval_C,eval_ofNat,eval_one,
    sub_eq_zero] at ht
  have hn : t ≠ 0 := by intro e; rw [e] at ht; norm_num at ht
  obtain ⟨x,y,z,_,f,h,_,e⟩ := parameter_lifts t j hn ht
  exact ⟨![x,y,z],f,h,e,h₀,h₁⟩

theorem exactly_two_real (j : ℝ) (h₀ : j ≠ 0) (h₁ : j ≠ 1728) :
    ∃ x y : ℝ, x ≠ y ∧ ∀ t, IsParam j t ↔ t=x ∨ t=y := by
  obtain ⟨v,hv⟩ := complex_above j (by exact_mod_cast h₀) (by exact_mod_cast h₁)
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (7 : ℕ))
  have hζ : IsPrimitiveRoot ζ 7 := Complex.isPrimitiveRoot_exp 7 (by decide)
  have hc : conj ζ = ζ^6 := by
    apply mul_right_cancel₀ (hζ.ne_zero (by decide))
    rw [Complex.conj_mul',hζ.norm'_eq_one (by decide),Complex.ofReal_one,one_pow,
      ←pow_succ,hζ.pow_eq_one]
  obtain ⟨x,y,hxy,he⟩ := hv.involution_roots hζ Complex.conjAe.toRingEquiv (fun z => star_star z)
    (Complex.conj_ofReal _) hc
  have hx := ((he x).mpr (Or.inl rfl)).2
  have hy := ((he y).mpr (Or.inr rfl)).2
  have ex : (x.re : ℂ) = x := Complex.conj_eq_iff_re.mp hx
  have ey : (y.re : ℂ) = y := Complex.conj_eq_iff_re.mp hy
  refine ⟨x.re,y.re,fun e => hxy (ex.symm.trans ((congrArg Complex.ofReal e).trans ey)),fun t => ?_⟩
  have hp : IsParam j t ↔ IsParam (j:ℂ) (t:ℂ) := by unfold IsParam; norm_cast
  rw [hp,← Complex.ofReal_inj (z := t) (w := x.re),← Complex.ofReal_inj (z := t) (w := y.re),ex,ey,
    ← he]
  exact (and_iff_left (show Complex.conjAe.toRingEquiv (t : ℂ) = t from Complex.conj_ofReal t)).symm

end FctCubeSeven.Octic.Flex

/-!
Reference equations from the nonbranch points of Table 3 in
Poonen, Schaefer and Stoll. Each integral change of coordinates
is the rescaled Jacobian frame of one such point, with the first
two rows divided by its cubic invariant and the shear removed.
These certificates identify the rational models of the frame
quartic. They do not assert exhaustiveness of the seven labels.
-/

namespace FctCubeSeven.Octic.Pull
open Matrix
variable {k : Type} [CommRing k]

def universal (j x y z : k) : k :=
  -4*(19*j-27648)*x^4+j*(j-1152)*x^3*y+j^2*(j-1728)*x^3*z-
  9*j*(j-576)*x^2*y^2-12*j^2*(j-1728)*x^2*y*z+36*j^3*(j-1728)*x^2*z^2+
  8*j*(5*j+1728)*x*y^3-144*j^2*(j-1728)*x*y^2*z-
  864*j^3*(j-1728)*x*y*z^2+j^4*(j-1728)^2*x*z^3-
  144*j^2*y^4+j^3*(j-1728)*y^3*z+3*j^4*(j-1728)*y^2*z^2

def orient (j : k) : M k := !![1,0,0;0,1,6*j;0,0,14]

def curve (i : Fin 7) : Fin 10 := ⟨i.val+3, by omega⟩

def anchor (i : Fin 7) : ℚ :=
  ![-12288000, 140608/3, 1372960580073984/235260548044817, -216, -13824, 1536, -132651/2] i

def reference (i : Fin 7) : M ℚ :=
  match i.val with
  | 0 => !![235929600000, -235929600000, 235929600000;
            -5210112000, -1007616000, 1007616000;
            -4, 13, 27]
  | 1 => !![0, 190102016, 190102016;
            0, -14342016, 11529856;
            78, -27, -15]
  | 2 => !![-84800832903129751993221120, -76320749612816776793899008, -76320749612816776793899008;
            -308917280994456315315188736, 205174983010531402299847680, 205174983010531402299847680;
            7625895641460274303082785, -7862836445276845478847387, 1569308504361043761546927]
  | 3 => !![3888, 0, 0;
            -648, 0, 1944;
            -1, 1, 1]
  | 4 => !![-1990656, -1990656, 0;
            82944, -165888, 0;
            1, 0, 2]
  | 5 => !![0, 73728, 0;
            -3072, 6144, 0;
            1, 0, -2]
  | _ => !![0, -345025251, 345025251;
            0, -7561107, -20693556;
            34, -2, -18]

def scalar (i : Fin 7) : ℚ :=
  match i.val with
  | 0 => -17332072759280392927334572889583334195200000000000000000000
  | 1 => -11975900224015920009311019797201811792723968/27
  | 2 => 53055175253885983711627596334906611495178856920364832094272404115030028144544849080291044304630615329854549421947864026071146057170944/4334523100191686738306881
  | 3 => -7996018508417728512
  | 4 => -70333722607339201875244530794496
  | 5 => -20171514644601394692096
  | _ => -9723008848698910074318582812753361851577387/8

theorem parameters (i : Fin 7) :
    anchor i ≠ 0 ∧ anchor i ≠ 1728 ∧ (reference i).det ≠ 0 ∧ scalar i ≠ 0 := by
  fin_cases i <;> norm_num [anchor,reference,det_fin_three,scalar]

set_option maxHeartbeats 6000000 in
theorem anchor_formula (i : Fin 7) (v : V ℚ) :
    universal (anchor i) ((reference i *ᵥ v) 0) ((reference i *ᵥ v) 1) ((reference i *ᵥ v) 2) =
      scalar i * Quartic (curve i) (v 0) (v 1) (v 2) := by
  have hv : v = ![v 0,v 1,v 2] := by ext j; fin_cases j <;> rfl
  rw [hv]
  fin_cases i <;> simp [anchor,reference,scalar,curve,Quartic,universal,mulVec] <;> ring

def adapter (i : Fin 7) : M ℚ := orient (anchor i) * reference i

theorem adapter_det (i : Fin 7) : (adapter i).det ≠ 0 := by
  rw [adapter,det_mul]
  refine mul_ne_zero ?_ (parameters i).2.2.1
  norm_num [orient,det_fin_three]

end FctCubeSeven.Octic.Pull

/-!
Integer Waring decompositions of twenty-four times the ten quartics
of Poonen, Schaefer and Stoll, Table 2, and the standard quartic.
The cubic contraction of these decompositions divided by 5184
is the required invariant. Index ten denotes the standard model.
-/

namespace FctCubeSeven.Octic.Pull
open Matrix

def dirs : Fin 15 → V ℤ :=
  ![![1,0,0], ![0,1,0], ![0,0,1], ![1,1,0], ![1,-1,0],
   ![1,2,0], ![0,1,1], ![0,1,-1], ![0,1,2], ![1,0,1],
   ![-1,0,1], ![2,0,1], ![1,1,1], ![1,-1,1], ![1,1,-1]]

def coeffs (i : Fin 11) : Fin 15 → ℤ :=
  match i.val with
  | 0 => ![-6, 69, 9, 36, -12, -6, 6, -2, -1, 6, -2, -1, 0, 0, 0]
  | 1 => ![15, 33, 6, 18, -6, -3, 6, -2, -1, 12, -4, -2, 0, 0, 0]
  | 2 => ![3, 30, 21, 18, -6, -3, 12, -4, -2, 6, -2, -1, 0, 0, 0]
  | 3 => ![-102, -21, 3, 12, 6, 0, 9, 1, -1, -18, -4, 7, -3, 0, -3]
  | 4 => ![3, -96, 21, -12, 16, 5, 27, 13, -4, 21, 7, -1, -6, -15, -3]
  | 5 => ![48, -12, -216, -24, 0, 0, 0, 0, 0, -18, -18, 0, 18, 0, 18]
  | 6 => ![-144, -18, -18, 30, 10, -4, 36, 12, -6, 24, 44, -2, -6, 6, 0]
  | 7 => ![84, 12, 6, -9, -11, -4, 42, -2, -4, 30, 2, -2, -6, -6, 0]
  | 8 => ![69, 48, -72, 27, -19, -5, -6, -22, 4, 24, 16, -4, -6, 6, 0]
  | 9 => ![45, -51, 204, -3, -5, -1, 42, 10, -13, 18, -2, -4, 6, 3, 3]
  | _ => ![9, 9, 9, 6, -2, -1, 6, -2, -1, 6, -2, -1, 0, 0, 0]

def cv (i : Fin 11) : ℤ :=
  ![6,6,6,-27,-24,144,-432,-216,-216,-54,1] i

def table (i : Fin 11) : Powers ℤ := ⟨coeffs i,dirs⟩

variable {k : Type} [CommRing k]

def model (i : Fin 11) (x y z : k) : k :=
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
  | 9 => x^3*y - x^3*z + 3*x^2*z^2 + 3*x*y^2*z + 3*x*y*z^2 + 3*x*z^3 - y^4 + y^3*z + 3*y^2*z^2 - 12*y*z^3 + 3*z^4
  | _ => x^3*y+y^3*z+z^3*x

def embed (p : Powers ℤ) : Powers k := ⟨fun i => p.coeff i, fun i j => p.row i j⟩

private theorem int_volume (p : Powers ℤ) (a b c : Fin 15) :
    ((volume (p.row a) (p.row b) (p.row c) : ℤ) : k) =
      volume ((embed p).row a) ((embed p).row b) ((embed p).row c) := by
  simp [expand,dotProduct,Fin.sum_univ_three,exterior,embed]

theorem cube_int (p : Powers ℤ) : ((cube p : ℤ) : k) = cube (embed p) := by
  simp only [cube,contraction,Int.cast_sum,Int.cast_mul,Int.cast_pow,int_volume]
  rfl

set_option maxHeartbeats 4600000 in
theorem quart_table (i : Fin 11) (v : V k) :
    quart (embed (table i)) v = 24*model i (v 0) (v 1) (v 2) := by
  have hv : v = ![v 0,v 1,v 2] := by ext j; fin_cases j <;> rfl
  rw [hv]
  fin_cases i <;> simp [model,quart,embed,table,coeffs,dirs,Fin.sum_univ_succ,dotProduct] <;> ring

private def add15 (f : Fin 15 → ℤ) :=
  f 0+(f 1+(f 2+(f 3+(f 4+(f 5+(f 6+(f 7+(f 8+(f 9+(f 10+
    (f 11+(f 12+(f 13+f 14)))))))))))))

private theorem add15_sum (f : Fin 15 → ℤ) : ∑ i, f i = add15 f := by
  simp [Fin.sum_univ_succ,add15]

private def literal (i : Fin 11) : ℤ :=
  add15 fun a => add15 fun b =>
    let w := exterior (dirs a) (dirs b)
    coeffs i a * coeffs i b * (24*model i (w 0) (w 1) (w 2))

private theorem literal_eq (i : Fin 11) : cube (table i) = literal i := by
  rw [cube,contraction_eval,add15_sum]
  unfold literal
  apply congrArg add15
  funext a
  rw [add15_sum]
  apply congrArg add15
  funext b
  have he : (embed (table i) : Powers ℤ) = table i := by
    simp [embed,table]
  have ht := quart_table i (exterior (dirs a) (dirs b))
  rw [he] at ht
  exact congrArg (fun r => coeffs i a * coeffs i b * r) ht

set_option maxHeartbeats 5000000 in
private theorem literal_check : ∀ i : Fin 11, literal i = 5184 * cv i := by
  decide +kernel

theorem certified_cube (i : Fin 11) : cube (embed (table i) : Powers k) = 5184*(cv i:k) := by
  rw [← cube_int,literal_eq,literal_check]
  push_cast
  rfl

section
variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
theorem cv_psi (i : Fin 10) : (cv i.castSucc : K) = (psi0 i : K) := by
  fin_cases i <;> norm_num [cv,psi0]

theorem model_twist (i : Fin 10) (v : V ℚ) :
    model i.castSucc (v 0 : K) (v 1) (v 2) = ((fi i v : ℚ) : K) := by
  fin_cases i <;> simp [model,fi,Quartic]

theorem invariant {i : Fin 10} {N : M K} {d : K} (h : Compatible i N d) :
    (psi0 i : K) = d^3*N.det^4 := by
  have hq (v : V ℚ) : quart (embed (table i.castSucc)) (incl v) =
      quart (rescale N d (embed (table 10))) (incl v) := by
    rw [quart_rescale,quart_table,quart_table]
    change 24 * model i.castSucc (v 0 : K) (v 1) (v 2) = d * (24 * F (N *ᵥ incl v))
    rw [model_twist, h v, mul_left_comm]
  have he := cube_rat hq
  rw [cube_rescale,certified_cube,certified_cube,cv_psi,
    show cv 10 = 1 from rfl,Int.cast_one] at he
  exact mul_left_cancel₀ (by norm_num : (5184:K) ≠ 0)
    (by rw [he]; ring)

theorem twist_of_model (i : Fin 10) (N : M K) (d : K) (hn : N.det ≠ 0) (hd : d ≠ 0)
    (h : Compatible i N d) (x : V ℚ) :
    (TwistJ i (x 0) (x 1) (x 2) : K) = J (N *ᵥ incl x)^3/H (N *ᵥ incl x)^7 :=
  twist i N d hn hd h (invariant h) x

end
end FctCubeSeven.Octic.Pull

/-!
Finite verification of the universal Jacobian frame equation for
the Klein quartic, as in Poonen, Schaefer and Stoll, section 7.
The main polynomial is quartic homogeneous in the last three
variables and of degree at most 49 in the cyclic quotient parameter.
A sampled polynomial identity is used only after proving degree
bounds for every variable and transferring the integer evaluations
along the coefficient homomorphism.
-/
namespace FctCubeSeven.Octic.Pull.Certificate
open Polynomial

variable {R S : Type} [CommRing R] [CommRing S]

def aa (r : R) := (r^2+r+1)*(r^6+235*r^5+1430*r^4+1695*r^3+270*r^2-229*r+1)
def bb (r : R) := r^3-5*r^2-8*r-1
def ee (r : R) := r*(r+1)

def m1 (r x y z : R) :=
  (1-2*r)*x-(r+3)*y+(3*r+2)*z

def m2 (r x y z : R) :=
  r*(5*r^2-5*r-11)*x-(11*r^2+17*r+1)*y+(r+1)*(r^2-15*r-5)*z

def m3 (r x y z : R) :=
  r*(r+1)*(r^6+144*r^5+702*r^4+806*r^3+494*r^2+156*r-13)*x+
  r*(13*r^6+234*r^5+481*r^4+650*r^3+507*r^2+40*r-78)*y+
  (r+1)*(78*r^6+508*r^5+863*r^4+582*r^3-3*r^2-138*r+1)*z

def cert (a b e x y z : R) :=
  a^4*y^3*z-15*a^3*b*y^2*z^2-144*a^2*b^6*e*y^4+72*a^2*b^2*y*z^3+
  1728*a*b^7*e*y^3*z-108*a*b^3*z^4-5184*b^8*e*y^2*z^2+
  x^4*(-76*a^3*b^5*e^2+110592*b^12*e^3)+
  x^3*(a^5*e*y-5*a^4*b*e*z-1152*a^2*b^7*e^2*y+5184*a*b^8*e^2*z)+
  x^2*(-9*a^4*b^2*e*y^2+96*a^3*b^3*e*y*z-216*a^2*b^4*e*z^2+
    5184*a*b^9*e^2*y^2-41472*b^10*e^2*y*z)+
  x*(40*a^3*b^4*e*y^3+a^3*z^3-864*a^2*b^5*e*y^2*z+
    5184*a*b^6*e*y*z^2+13824*b^11*e^2*y^3-12096*b^7*e*z^3)

def cmp (r x y z : R) :=
  cert (aa r) (bb r) (ee r) (m1 r x y z) (m2 r x y z) (m3 r x y z) +
  (aa r^3-1728*ee r*bb r^7)^2*(r*x^3*y+y^3*z-(r+1)*z^3*x)

theorem cmp_map (f : R →+* S) (r x y z : R) :
    f (cmp r x y z) = cmp (f r) (f x) (f y) (f z) := by
  simp only [cmp,cert,m1,m2,m3,aa,bb,ee,map_add,map_sub,map_neg,
    map_mul,map_pow,map_ofNat,map_one]

private theorem cert_scale (a b e x y z c : R) :
    cert a b e (c*x) (c*y) (c*z) = c^4*cert a b e x y z := by
  unfold cert
  ring

private theorem cmp_scale (r x y z c : R) :
    cmp r (c*x) (c*y) (c*z) = c^4*cmp r x y z := by
  have h1 : m1 r (c*x) (c*y) (c*z) = c*m1 r x y z := by unfold m1; ring
  have h2 : m2 r (c*x) (c*y) (c*z) = c*m2 r x y z := by unfold m2; ring
  have h3 : m3 r (c*x) (c*y) (c*z) = c*m3 r x y z := by unfold m3; ring
  unfold cmp
  rw [h1,h2,h3,cert_scale]
  ring

set_option maxHeartbeats 7000000 in
private theorem degree_r (x y z : R) :
    (cmp X (C x) (C y) (C z)).natDegree ≤ 49 := by
  unfold cmp cert m1 m2 m3 aa bb ee
  compute_degree!

set_option maxHeartbeats 7000000 in
private theorem degree_x (r y z : R) :
    (cmp (C r) X (C y) (C z)).natDegree ≤ 4 := by
  unfold cmp cert m1 m2 m3 aa bb ee
  compute_degree!

set_option maxHeartbeats 7000000 in
private theorem degree_y (r x z : R) :
    (cmp (C r) (C x) X (C z)).natDegree ≤ 4 := by
  unfold cmp cert m1 m2 m3 aa bb ee
  compute_degree!

set_option maxHeartbeats 7000000 in
private theorem degree_z (r x y : R) :
    (cmp (C r) (C x) (C y) X).natDegree ≤ 4 := by
  unfold cmp cert m1 m2 m3 aa bb ee
  compute_degree!

set_option maxHeartbeats 6000000 in
private theorem samples :
    ∀ i : Fin 50, ∀ u v : Fin 5, cmp (i.val:ℤ) u.val v.val 1 = 0 := by
  decide +kernel

variable {k : Type} [Field k] [CharZero k]

omit [CharZero k] in
private theorem cmp_eval (r x y z : k[X]) (t : k) :
    (cmp r x y z).eval t = cmp (r.eval t) (x.eval t) (y.eval t) (z.eval t) :=
  cmp_map (evalRingHom t) _ _ _ _

private theorem interpolate {n : ℕ} (p : k[X]) (h : p.natDegree ≤ n) (x : k)
    (he : ∀ i : Fin (n+1), p.eval (i.val:k) = 0) : p.eval x = 0 := by
  have hi : Function.Injective (fun i : Fin (n+1) => (i.val:k)) := by
    intro a b hab
    exact Fin.ext (Nat.cast_injective hab)
  rw [eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hi he
    (by rw [Fintype.card_fin]; omega),eval_zero]

private theorem sample_r (r : k) (u v : Fin 5) : cmp r (u.val:k) v.val 1 = 0 := by
  have he := interpolate _ (degree_r (u.val:k) v.val 1) r
  simp only [cmp_eval,eval_C,eval_X] at he
  apply he
  intro i
  have h := congrArg (Int.castRingHom k) (samples i u v)
  rw [cmp_map,map_zero,map_one,map_natCast,map_natCast,map_natCast] at h
  exact h

private theorem chart_x (r x : k) (v : Fin 5) : cmp r x (v.val:k) 1 = 0 := by
  have he := interpolate _ (degree_x r (v.val:k) 1) x
  simp only [cmp_eval,eval_C,eval_X] at he
  exact he (fun i => sample_r r i v)

private theorem chart (r x y : k) : cmp r x y 1 = 0 := by
  have he := interpolate _ (degree_y r x 1) y
  simp only [cmp_eval,eval_C,eval_X] at he
  exact he (fun i => chart_x r x i)

private theorem off_line (r x y z : k) (hz : z ≠ 0) : cmp r x y z = 0 := by
  have he := cmp_scale r (x/z) (y/z) 1 z
  rwa [mul_div_cancel₀ _ hz, mul_div_cancel₀ _ hz, mul_one, chart, mul_zero] at he

theorem cmp_zero (r x y z : k) : cmp r x y z = 0 := by
  let f (i : Fin 5) := (i.val:k)+1
  have hi : Function.Injective f := by
    intro a b hab
    exact Fin.ext (Nat.cast_injective (add_right_cancel hab))
  have he : ∀ i, (cmp (C r) (C x) (C y) X).eval (f i) = 0 := by
    intro i
    rw [cmp_eval,eval_C,eval_C,eval_C,eval_X]
    exact off_line _ _ _ _ (by
      unfold f
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  have hp := eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi he
    ((degree_z r x y).trans_lt (by decide))
  have hv := congrArg (evalRingHom z) hp
  rw [cmp_map,map_zero] at hv
  simpa only [coe_evalRingHom,eval_C,eval_X] using hv

end FctCubeSeven.Octic.Pull.Certificate

/-!
An explicit chart for the canonical Klein frame. In the coordinates
of Poonen, Schaefer and Stoll, sections 3 and 7, write the point
as (ru,r,u³), where u⁷ = −r²(r+1). Reducing the three differentiated
rows in this chart gives the integral certificate polynomials.
Eliminating the denominator gives the universal frame quartic.
-/
namespace FctCubeSeven.Octic.Pull
open Matrix FctCubeSeven.Octic.Flex Certificate
variable {k : Type} [Field k] [CharZero k]

private def point (r u : k) : V k := ![r*u,r,u^3]
private def coords (r u x y z : k) : V k := ![r*u*x,r*y,u^3*z]

omit [CharZero k] in
private theorem F_coords (r u x y z : k) (he : u^7 = -(r^2*(r+1))) :
    F (coords r u x y z) = r^3*u^3 * (r*x^3*y+y^3*z-(r+1)*z^3*x) := by
  simp [F,coords,klein]
  linear_combination r*u^3*z^3*x*he

omit [CharZero k] in
private theorem H_point (r u : k) (he : u^7 = -(r^2*(r+1))) :
    H (point r u) = -r^5*u*bb r := by
  simp [H,point,phi6,bb]
  linear_combination (r*u^8+u*(r^5-6*r^4-r^3))*he

omit [CharZero k] in
private theorem row1 (r u x y z : k) (he : u^7 = -(r^2*(r+1))) :
    (r*u*x)*grad4 (r*u) r (u^3)+(r*y)*grad4 r (u^3) (r*u)+
      (u^3*z)*grad4 (u^3) (r*u) r = -r^3*u^3*m1 r x y z := by
  unfold grad4 m1
  linear_combination (r*u^3*x+3*r*u^3*z)*he

omit [CharZero k] in
private theorem row2 (r u x y z : k) (he : u^7 = -(r^2*(r+1))) :
    (r*u*x)*grad6 (r*u) r (u^3)+(r*y)*grad6 r (u^3) (r*u)+
      (u^3*z)*grad6 (u^3) (r*u) r = -r^5*u*m2 r x y z := by
  unfold grad6 m2
  linear_combination (u*(5*r^5-10*r^4)*x+(r*u^8+u*(-11*r^4-r^3))*y+
    (5*r*u^8+u*(r^5-15*r^4-5*r^3))*z)*he

set_option maxHeartbeats 3500000 in
omit [CharZero k] in
private theorem row3 (r u x y z : k) (he : u^7 = -(r^2*(r+1))) :
    (r*u*x)*grad14 (r*u) r (u^3)+(r*y)*grad14 r (u^3) (r*u)+
      (u^3*z)*grad14 (u^3) (r*u) r = 14*r^12*m3 r x y z := by
  unfold grad14 m3
  linear_combination
    (x*(-14*r^17-2016*r^16-9828*r^15-11284*r^14-6916*r^13-2184*r^12+182*r^11-
      68*r^3*u^28+u^21*(126*r^7+1568*r^6-182*r^5)+
      u^14*(-2376*r^10-2450*r^9-1764*r^8+182*r^7)+
      u^7*(14*r^14+2002*r^13+7826*r^12+3584*r^11+2332*r^10-182*r^9))+
    y*(-182*r^16-3094*r^15-3640*r^14-5460*r^13-1638*r^12+1092*r^11-
      34*r^3*u^28+u^21*(784*r^6-966*r^5)+u^14*(-250*r^10-1162*r^9-448*r^8+1092*r^7)+
      u^7*(182*r^13+2912*r^12+854*r^11+2356*r^10-1092*r^9))+
    z*(-1092*r^16-7112*r^15-12082*r^14-8148*r^13+42*r^12+1932*r^11-14*r^10+
      14*u^35+u^28*(-388*r^3-14*r^2)+u^21*(126*r^7+3388*r^6-1848*r^5+14*r^4)+
      u^14*(-1126*r^10-4144*r^9-2296*r^8+1960*r^7-14*r^6)+
      u^7*(1092*r^13+6020*r^12+6062*r^11+1836*r^10-1946*r^9+14*r^8)))*he

omit [CharZero k] in
private theorem Euler (x y z : k) :
    x*grad14 x y z + y*grad14 y z x + z*grad14 z x y = 14*phi14 x y z := by
  unfold grad14 phi14
  ring

private theorem J_point (r u : k) (he : u^7 = -(r^2*(r+1))) :
    J (point r u) = r^12 * aa r := by
  have h := row3 r u 1 1 1 he
  rw [mul_one,mul_one,mul_one,Euler] at h
  apply mul_left_cancel₀ (by norm_num : (14:k) ≠ 0)
  change 14*phi14 (r*u) r (u^3) = _
  rw [h]
  unfold m3 aa
  ring

private structure Clear (j r u : k) : Prop where
  hr : r ≠ 0
  hu : u ≠ 0
  he : u^7 = -(r^2*(r+1))
  ha : aa r ≠ 0
  hb : bb r ≠ 0
  hc : ee r ≠ 0
  hj : j = aa r^3 / (ee r*bb r^7)
  hd : aa r^3 - 1728*ee r*bb r^7 ≠ 0

private theorem clear_chart (j r u : k) (hr : r ≠ 0) (hu : u ≠ 0)
    (he : u^7 = -(r^2*(r+1))) (hP : Above (point r u) j) : Clear j r u := by
  have hH : H (point r u) ≠ 0 := hP.six
  have hJ : J (point r u)^3 = j*H (point r u)^7 := hP.ratio
  have hm := mul_ne_zero hP.nonzero (pow_ne_zero 7 hH)
  have hb : bb r ≠ 0 := by
    intro hz
    exact hH (by rw [H_point _ _ he,hz,mul_zero])
  have ha : aa r ≠ 0 := by
    intro hz
    rw [J_point _ _ he,hz,mul_zero,zero_pow (by decide : 3 ≠ 0)] at hJ
    exact hm hJ.symm
  have hc : ee r ≠ 0 := by
    intro hz
    exact (pow_ne_zero 7 hu) (by rw [he,show r^2*(r+1)=r*ee r by unfold ee;ring,
      hz,mul_zero,neg_zero])
  have h7 : (-r^5*u*bb r)^7 = r^36 * (ee r * bb r^7) := by
    rw [mul_pow,mul_pow,he]
    unfold ee
    ring
  rw [J_point _ _ he,H_point _ _ he,h7] at hJ
  have hh : j*(ee r * bb r^7)=aa r^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 36 hr)
    linear_combination -hJ
  refine ⟨hr,hu,he,ha,hb,hc,(eq_div_iff (mul_ne_zero hc (pow_ne_zero _ hb))).mpr hh,?_⟩
  rw [← hh, mul_assoc (1728:k), ← sub_mul]
  exact mul_ne_zero (sub_ne_zero.mpr hP.regular) (mul_ne_zero hc (pow_ne_zero _ hb))

private def x1 (r x y z : k) := aa r^4/(ee r*bb r^10)*m1 r x y z
private def x2 (r x y z : k) := aa r^3/(ee r*bb r^8)*m2 r x y z
private def x3 (r x y z : k) := m3 r x y z / aa r

private theorem weight_components {j r u : k} (hc : Clear j r u) :
    weight (r*u) r (u^3)^5 * (-r^3*u^3) =
        J (point r u)*(aa r^4/(ee r*bb r^10)) ∧
    weight (r*u) r (u^3)^4 * (-r^5*u) =
        J (point r u)*(aa r^3/(ee r*bb r^8)) := by
  obtain ⟨hr,hu,he,_,hb,hd,_,_⟩ := hc
  have h7 : u^7 = -(r*ee r) := by rw [he]; unfold ee; ring
  have hw : weight (r*u) r (u^3) = r^2*aa r/(u^2*bb r^2) := by
    change J (point r u)/H (point r u)^2 = _
    rw [J_point _ _ he,H_point _ _ he]
    field_simp
  rw [hw,J_point _ _ he]
  constructor
  · calc
      _ = -r^13*aa r^5/(u^7*bb r^10) := by field_simp
      _ = _ := by rw [h7]; field_simp
  · calc
      _ = -r^13*aa r^4/(u^7*bb r^8) := by field_simp
      _ = _ := by rw [h7]; field_simp

private theorem frame_coords {j r u : k} (hc : Clear j r u) (x y z : k) :
    frame (point r u) *ᵥ coords r u x y z = J (point r u) •
      ![x1 r x y z,x2 r x y z,14*x3 r x y z] := by
  have ha := hc.ha
  obtain ⟨h1,h2⟩ := weight_components hc
  ext i
  fin_cases i <;> simp only [mulVec,vec3_dotProduct] <;>
    simp [frame,point,coords,jacobian]
  · change _ = J (point r u) * x1 r x y z
    unfold x1
    rw [← mul_assoc (J (point r u)),← h1]
    linear_combination (weight (r*u) r (u^3))^5 * row1 r u x y z hc.he
  · change _ = J (point r u) * x2 r x y z
    unfold x2
    rw [← mul_assoc (J (point r u)),← h2]
    linear_combination (weight (r*u) r (u^3))^4 * row2 r u x y z hc.he
  · change _ = J (point r u) * (14*x3 r x y z)
    rw [J_point _ _ hc.he]
    unfold x3
    rw [show r^12*aa r*(14*(m3 r x y z/aa r))=14*r^12*m3 r x y z by field_simp]
    linear_combination row3 r u x y z hc.he

private def strip (j : k) (v : V k) :=
  universal j (v 0) (v 1-6*j*(v 2/14)) (v 2/14)

omit [CharZero k] in
private theorem strip_scale (j c : k) (v : V k) :
    strip j (c • v) = c^4 * strip j v := by
  simp only [strip,Pi.smul_apply,smul_eq_mul]
  rw [mul_div_assoc c (v 2) (14:k),
    show c*v 1-6*j*(c*(v 2/14))=c*(v 1-6*j*(v 2/14)) by ring]
  unfold universal
  ring

private theorem strip_triangle (j x y z : k) :
    strip j ![x,y+6*j*z,14*z] = universal j x y z := by
  change universal j x (y+6*j*z-6*j*(14*z/14)) (14*z/14) = _
  rw [mul_div_cancel_left₀ _ (by norm_num : (14:k) ≠ 0),add_sub_cancel_right]

set_option maxHeartbeats 2600000 in
private theorem clear_universal (a b e x y z : k) (ha : a ≠ 0) (hb : b ≠ 0) (he : e ≠ 0) :
    strip (a^3/(e*b^7)) ![a^4/(e*b^10)*x,a^3/(e*b^8)*y,14*(z/a)] =
      a^16/(e^7*b^52)*cert a b e x y z := by
  change universal (a^3/(e*b^7)) (a^4/(e*b^10)*x)
    (a^3/(e*b^8)*y-6*(a^3/(e*b^7))*(14*(z/a)/14)) (14*(z/a)/14) = _
  rw [mul_div_cancel_left₀ _ (by norm_num : (14:k) ≠ 0)]
  unfold universal cert
  field_simp
  ring

private def factor (r u : k) :=
  J (point r u)^4 * (aa r^16/(ee r^7*bb r^52)) *
    (-(aa r^3-1728*ee r*bb r^7)^2) / (r^3*u^3)

private theorem factor_ne {j r u : k} (hc : Clear j r u) : factor r u ≠ 0 := by
  have hJ : J (point r u) ≠ 0 := by
    rw [J_point _ _ hc.he]
    exact mul_ne_zero (pow_ne_zero _ hc.hr) hc.ha
  unfold factor
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hJ)
    (div_ne_zero (pow_ne_zero _ hc.ha) (mul_ne_zero (pow_ne_zero _ hc.hc) (pow_ne_zero _ hc.hb))))
    (neg_ne_zero.mpr (pow_ne_zero _ hc.hd))) (mul_ne_zero (pow_ne_zero _ hc.hr) (pow_ne_zero _ hc.hu))

private theorem eval_coords {j r u : k} (hc : Clear j r u) (x y z : k) :
    strip j (frame (point r u) *ᵥ coords r u x y z) =
      factor r u * F (coords r u x y z) := by
  have hm := cmp_zero r x y z
  unfold Certificate.cmp at hm
  rw [frame_coords hc,strip_scale,hc.hj]
  unfold x1 x2 x3 factor
  rw [clear_universal _ _ _ _ _ _ hc.ha hc.hb hc.hc,eq_neg_of_add_eq_zero_left hm,
    F_coords _ _ _ _ _ hc.he, ← mul_assoc _ (r^3*u^3), div_mul_cancel₀ _
      (mul_ne_zero (pow_ne_zero _ hc.hr) (pow_ne_zero _ hc.hu))]
  ring

private theorem eval_all {j r u : k} (hc : Clear j r u) (v : V k) :
    strip j (frame (point r u) *ᵥ v) = factor r u * F v := by
  have h := eval_coords hc (v 0/(r*u)) (v 1/r) (v 2/u^3)
  have he : coords r u (v 0/(r*u)) (v 1/r) (v 2/u^3) = v := by
    unfold coords
    rw [mul_div_cancel₀ _ (mul_ne_zero hc.hr hc.hu),mul_div_cancel₀ _ hc.hr,
      mul_div_cancel₀ _ (pow_ne_zero _ hc.hu)]
    ext i
    fin_cases i <;> rfl
  rwa [he] at h

theorem normalized_eval (j r u : k) (hr : r ≠ 0) (hu : u ≠ 0)
    (he : u^7 = -(r^2*(r+1))) (hP : Above ![r*u,r,u^3] j) :
    ∃ d : k, d ≠ 0 ∧ ∀ x y z : k, universal j x y z =
      d * F ((frame ![r*u,r,u^3])⁻¹ *ᵥ ![x,y+6*j*z,14*z]) := by
  have hc := clear_chart j r u hr hu he hP
  have hd := det_frame (point r u) j hP.quartic hP.six hP.ratio hP.nonzero hP.regular
  refine ⟨factor r u,factor_ne hc,?_⟩
  intro x y z
  have h := eval_all hc ((frame (point r u))⁻¹ *ᵥ ![x,y+6*j*z,14*z])
  rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mulVec,
    strip_triangle] at h
  exact h

end FctCubeSeven.Octic.Pull

/-!
Poonen, Schaefer and Stoll, Tables 2 and 3. The nonbranch anchors
are transported through the frame and the rational coordinate
matrices. No inference of completeness from a table of examples.
-/

namespace FctCubeSeven.Octic.Pull
open Matrix FctCubeSeven.Octic.Flex

variable {k : Type} [Field k] [CharZero k]

private theorem normalized_form (P : V k) (j : k) (hP : Above P j) :
    ∃ r u s : k, r ≠ 0 ∧ u ≠ 0 ∧ s ≠ 0 ∧
      u^7 = -(r^2*(r+1)) ∧ ![r*u,r,u^3] = s • P := by
  have hn := no_zero _ _ _ hP.quartic hP.six
  have hx := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have hy := right_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have hz := right_ne_zero_of_mul hn
  let u := P 0 / P 1
  let r := P 0^3 / (P 1^2*P 2)
  let s := r / P 1
  have hr : r ≠ 0 := div_ne_zero (pow_ne_zero _ hx) (mul_ne_zero (pow_ne_zero _ hy) hz)
  have hu : u ≠ 0 := div_ne_zero hx hy
  have hs : s ≠ 0 := div_ne_zero hr hy
  have he : ![r*u,r,u^3] = s • P := by
    ext i
    fin_cases i <;> simp [s,u,r] <;> field_simp
  have ha := (hP.scale hs).quartic
  rw [← he] at ha
  change klein (r*u) r (u^3) = 0 at ha
  unfold klein at ha
  refine ⟨r,u,s,hr,hu,hs,?_,he⟩
  apply mul_left_cancel₀ (mul_ne_zero hr (pow_ne_zero 3 hu))
  linear_combination ha

private theorem inv_frame_scale (P : V k) (j : k) (hP : Above P j) (s : k) (hs : s ≠ 0) :
    (frame (s • P))⁻¹ = (s^13)⁻¹ • (frame P)⁻¹ := by
  have hd := det_frame P j hP.quartic hP.six hP.ratio hP.nonzero hP.regular
  rw [frame_scale s hs]
  apply inv_eq_left_inv
  rw [smul_mul,mul_smul_comm,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ hs),one_smul,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)]

theorem universal_eval (j : k) (P : V k) (hP : Above P j) :
    ∃ d : k, d ≠ 0 ∧ ∀ x y z : k,
      universal j x y z = d * F ((frame P)⁻¹ *ᵥ ![x,y+6*j*z,14*z]) := by
  obtain ⟨r,u,s,hr,hu,hs,he,hv⟩ := normalized_form P j hP
  have hq := hP.scale hs
  rw [← hv] at hq
  obtain ⟨d,hd,h⟩ := normalized_eval j r u hr hu he hq
  refine ⟨d*((s^13)⁻¹)^4,mul_ne_zero hd (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hs))),?_⟩
  intro x y z
  rw [h,hv,inv_frame_scale P j hP s hs,smul_mulVec,mul_assoc d]
  have hscale (c : k) (v : V k) : F (c • v) = c^4 * F v :=
    scale4 c (v 0) (v 1) (v 2)
  rw [hscale]

private theorem adapter_cast (i : Fin 7) (v : V ℚ) :
    (base (adapter i) *ᵥ incl v : V k) =
      ![((reference i *ᵥ v) 0 : k),
        ((reference i *ᵥ v) 1 : k) + 6 * (anchor i : k) * ((reference i *ᵥ v) 2 : k),
        14 * ((reference i *ᵥ v) 2 : k)] := by
  have he : (incl (adapter i *ᵥ v) : V k) = base (adapter i) *ᵥ incl v :=
    funext ((algebraMap ℚ k).map_mulVec (adapter i) v)
  rw [←he,adapter,← mulVec_mulVec]
  generalize reference i *ᵥ v = w
  ext j
  fin_cases j <;> simp [incl,orient,mulVec] <;> rfl

private theorem adapter_nonsingular (i : Fin 7) :
    (base (adapter i) : M k).det ≠ 0 := by
  have h := (map_ne_zero_iff _ (algebraMap ℚ k).injective).mpr (adapter_det i)
  rw [RingHom.map_det] at h
  exact h

private theorem universal_cast (j x y z : ℚ) :
    ((universal j x y z : ℚ) : k) = universal (j:k) (x:k) (y:k) (z:k) := by
  change algebraMap ℚ k (universal j x y z) = _
  simp [universal]

theorem adapter_compatible (i : Fin 7) (P : V k) (d : k)
    (hu : ∀ x y z : k, universal (anchor i : k) x y z =
      d * F ((frame P)⁻¹ *ᵥ ![x,y+6*(anchor i:k)*z,14*z])) :
    Compatible (curve i) ((frame P)⁻¹ * base (adapter i)) (d / (scalar i : k)) := by
  intro v
  have ha : (scalar i : k) ≠ 0 := Rat.cast_ne_zero.mpr (parameters i).2.2.2
  have he := congrArg (algebraMap ℚ k) (anchor_formula i v)
  rw [map_mul] at he
  change ((universal (anchor i) ((reference i *ᵥ v) 0) ((reference i *ᵥ v) 1)
    ((reference i *ᵥ v) 2) : ℚ) : k) = (scalar i : k) * (fi (curve i) v : k) at he
  rw [universal_cast,hu] at he
  rw [←mulVec_mulVec, adapter_cast,div_mul_eq_mul_div,eq_div_iff ha,mul_comm]
  exact he.symm

theorem from_adapter (i : Fin 7) (P : V k) (hP : Above P (anchor i : k))
    (d : k) (hd : d ≠ 0) (hu : ∀ x y z : k, universal (anchor i : k) x y z =
      d * F ((frame P)⁻¹ *ᵥ ![x,y+6*(anchor i:k)*z,14*z]))
    (r : V ℚ) (hr : r ≠ 0) (j : ℚ) (hj : Above ((frame P)⁻¹ *ᵥ incl r) (j:k)) :
    ∃ v : V ℚ, v ≠ 0 ∧ fi (curve i) v = 0 ∧ TwistJ (curve i) (v 0) (v 1) (v 2) = j := by
  let v := (adapter i)⁻¹ *ᵥ r
  have hev : adapter i *ᵥ v = r := by
    unfold v
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (adapter_det i)),one_mulVec]
  have hv : v ≠ 0 := by
    intro he
    apply hr
    rw [←hev,he,mulVec_zero]
  let N := (frame P)⁻¹ * base (adapter i)
  have hN : N *ᵥ incl v = (frame P)⁻¹ *ᵥ incl r := by
    have hh : (incl (adapter i *ᵥ v) : V k) = base (adapter i) *ᵥ incl v :=
      funext ((algebraMap ℚ k).map_mulVec (adapter i) v)
    rw [hev] at hh
    rw [hh,mulVec_mulVec]
  have hn : N.det ≠ 0 := by
    have hdP := det_frame P _ hP.quartic hP.six hP.ratio hP.nonzero hP.regular
    unfold N
    rw [det_mul]
    exact mul_ne_zero (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr hdP)).ne_zero
      (adapter_nonsingular i)
  have hc := adapter_compatible i P d hu
  have hm : d / (scalar i : k) ≠ 0 := div_ne_zero hd (Rat.cast_ne_zero.mpr (parameters i).2.2.2)
  refine ⟨v,hv,?_,?_⟩
  · have he := hc v
    change (fi (curve i) v : k) = _ * F (N *ᵥ incl v) at he
    rw [hN,show F ((frame P)⁻¹ *ᵥ incl r) = 0 from hj.quartic,mul_zero] at he
    exact Rat.cast_eq_zero.mp he
  apply Rat.cast_injective (α := k)
  rw [twist_of_model (curve i) N _ hn hm hc v,hN,H,div_eq_iff (pow_ne_zero _ hj.six)]
  exact hj.ratio

theorem anchor_lift [IsGalois ℚ k] (i : Fin 7) (P Q : V k) (j : ℚ)
    (ζ : k) (hζ : IsPrimitiveRoot ζ 7)
    (hP : Above P (anchor i : k)) (hQ : Above Q (j:k)) (hm : Matching ζ P Q) :
    ∃ v : V ℚ, v ≠ 0 ∧ fi (curve i) v = 0 ∧ TwistJ (curve i) (v 0) (v 1) (v 2) = j := by
  obtain ⟨r,hr,hj⟩ := hm.rational_twist hζ hP hQ (fun σ => σ.commutes _)
  obtain ⟨d,hd,hu⟩ := universal_eval _ P hP
  exact from_adapter i P hP d hd hu r hr j hj

def rationalModel (j : ℚ) (v : V ℚ) : ℚ := universal j (v 0) (v 1) (v 2)

theorem on_rational_model (P : V k) (j₀ j : ℚ) (hP : Above P (j₀ : k))
    (r : V ℚ) (hr : r ≠ 0) (hj : Above ((frame P)⁻¹ *ᵥ incl r) (j:k)) :
    ∃ v : V ℚ, v ≠ 0 ∧ rationalModel j₀ v = 0 ∧
      Above ((frame P)⁻¹ *ᵥ incl (orient j₀ *ᵥ v)) (j:k) := by
  have hd : (orient j₀).det ≠ 0 := by norm_num [orient,det_fin_three]
  let v := (orient j₀)⁻¹ *ᵥ r
  have he : orient j₀ *ᵥ v = r := by
    unfold v
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]
  have hv : v ≠ 0 := by
    intro h
    apply hr
    rw [←he,h,mulVec_zero]
  refine ⟨v,hv,?_,by rwa [he]⟩
  have hor : (incl r : V k) =
      ![(v 0 : k), (v 1 : k) + 6 * (j₀ : k) * (v 2 : k), 14 * (v 2 : k)] := by
    conv => lhs; rw [←he]
    ext i
    fin_cases i <;> simp [incl,orient,mulVec] <;> rfl
  obtain ⟨d,_,hu⟩ := universal_eval _ P hP
  apply Rat.cast_eq_zero (α := k) |>.mp
  rw [rationalModel,universal_cast,hu,←hor,
    show F ((frame P)⁻¹ *ᵥ incl r) = 0 from hj.quartic,mul_zero]

theorem finite_rational_models :
    ∃ T : Set (Triple × ℚ), T.Finite ∧
    (∀ p ∈ T, ∃ a b c : ℤ, Signed a b c ∧ p.2 = invj b c ∧ Above p.1 (p.2 : Ambient)) ∧
    ∀ a b c : ℤ, Signed a b c → ∃ p ∈ T, ∃ v : V ℚ,
      v ≠ 0 ∧ rationalModel p.2 v = 0 ∧
      Above ((frame p.1)⁻¹ *ᵥ incl (orient p.2 *ᵥ v)) (invj b c : Ambient) := by
  obtain ⟨S,hS,hA,he⟩ := finite_descent
  have href (P : S) : ∃ a b c : ℤ, Signed a b c ∧ Above P.val (invj b c : Ambient) :=
    hA P.val P.property
  choose x y z hsol hab using href
  let models (P : S) : Triple × ℚ := (P.val, invj (y P) (z P))
  let := hS.to_subtype
  refine ⟨Set.range models, Set.finite_range models, ?_, ?_⟩
  · rintro _ ⟨P,rfl⟩
    exact ⟨x P,y P,z P,hsol P,rfl,hab P⟩
  intro a b c h
  obtain ⟨P,hP,r,hr,hj⟩ := he a b c h
  let t : S := ⟨P,hP⟩
  exact ⟨models t,⟨t,rfl⟩,on_rational_model P _ (invj b c) (hab t) r hr hj⟩

end FctCubeSeven.Octic.Pull
