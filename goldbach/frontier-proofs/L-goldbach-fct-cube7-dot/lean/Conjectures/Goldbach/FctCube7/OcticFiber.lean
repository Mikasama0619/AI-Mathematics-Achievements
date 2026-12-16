import Conjectures.Goldbach.FctCube7.OcticDistinct
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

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
