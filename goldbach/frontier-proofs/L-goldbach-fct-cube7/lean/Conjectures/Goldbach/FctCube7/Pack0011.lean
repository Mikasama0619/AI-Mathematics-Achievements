import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Conjectures.Goldbach.FctCube7.Pack0008
import Conjectures.Goldbach.FctCube7.Pack0007
import Conjectures.Goldbach.FctCube7.Pack0002
import Mathlib.FieldTheory.KrullTopology
import Mathlib.Topology.LocallyConstant.Basic

section

/-!
An independent finite sieve for the second diagonal septic in
Poonen, Schaefer and Stoll, Corollary 10.1. The seven roots of 2
at the split prime 631 supply three short products annihilating the
three unit characters. The nonzero coordinates on each affine chart
are tested with exponent 90. Zero factors are retained by the test.
-/
namespace FctCubeSeven.Septic631

abbrev F := ZMod 631

def base (r : F) := (1+r)^4
def first (r : F) := 1-r
def second (r : F) := 1+r-r^4
def third (r : F) := 1-r+r^3+r^6

def coefficient (a b c : ℕ) (r : F) :=
  base r * (first r)^a * (second r)^b * (third r)^c

def Images (x y d : F) (a b c : ℕ) : Prop :=
  ∀ r : F, r^7 = 2 → ∃ g : F, x+r*y = d * coefficient a b c r * g^7

def row (x y r s t u k : F) : Prop :=
  (x+r*y)*(x+s*y) = 0 ∨ (x+t*y)*(x+u*y) = 0 ∨
    ((x+r*y)*(x+s*y))^90 = k*((x+t*y)*(x+u*y))^90

def passes (x y : F) : Prop :=
  row x y 330 400 430 430 441 ∧
  row x y 196 196 351 400 601 ∧
  row x y 196 197 430 620 427

set_option maxHeartbeats 8000000 in
private theorem affine_certificate :
    ∀ n ∈ List.range 631, ¬passes (n : F) 1 := by
  unfold passes row
  decide +kernel

private theorem excluded (x y : F) (h : passes x y) (h1 : x = 1 ∧ y = 0 ∨ y = 1) :
    False := by
  rcases h1 with ⟨rfl, rfl⟩ | rfl
  · exact (show ¬passes 1 0 by unfold passes row; decide +kernel) h
  · have e := affine_certificate x.val (List.mem_range.mpr (ZMod.val_lt x))
    rw [ZMod.natCast_zmod_val] at e
    exact e h

private theorem pair_formula (a b c : ℕ) (r s : F) :
    (coefficient a b c r * coefficient a b c s)^90 =
    (base r * base s)^90 * ((first r * first s)^90)^a *
    ((second r * second s)^90)^b * ((third r * third s)^90)^c := by
  have h : coefficient a b c r * coefficient a b c s =
      (base r*base s) * (first r*first s)^a *
      (second r*second s)^b * (third r*third s)^c := by
    unfold coefficient
    rw [mul_pow, mul_pow, mul_pow]
    ring
  rw [h, mul_pow, mul_pow, mul_pow, pow_right_comm (first r * first s) a 90,
    pow_right_comm (second r * second s) b 90, pow_right_comm (third r * third s) c 90]

private theorem pair_value {x y d r s : F} {a b c : ℕ}
    (h : Images x y d a b c) (hr : r^7 = 2) (hs : s^7 = 2)
    (hne : (x+r*y)*(x+s*y) ≠ 0) :
    ((x+r*y)*(x+s*y))^90 = (d^2)^90 * (coefficient a b c r * coefficient a b c s)^90 := by
  let : Fact (Nat.Prime 631) := ⟨by decide +kernel⟩
  obtain ⟨g, hg⟩ := h r hr
  obtain ⟨k, hk⟩ := h s hs
  have he : (x+r*y)*(x+s*y) =
      d^2 * (coefficient a b c r * coefficient a b c s) * (g*k)^7 := by
    rw [hg, hk, mul_pow]
    ring
  have h0 : g*k ≠ 0 := by
    intro e
    apply hne
    rw [he, e, zero_pow (by decide : 7 ≠ 0), mul_zero]
  have hp : ((g*k)^7)^90 = 1 := by
    rw [← pow_mul]
    exact ZMod.pow_card_sub_one_eq_one h0
  rw [he, mul_pow, hp, mul_one, mul_pow]

private theorem row_of_products {x y d : F} {a b c : ℕ}
    (h : Images x y d a b c) (r s t u k : F)
    (hc : r^7 = 2 ∧ s^7 = 2 ∧ t^7 = 2 ∧ u^7 = 2 ∧
      (base r * base s)^90 = k*(base t * base u)^90 ∧
      (first r * first s)^90 = (first t * first u)^90 ∧
      (second r * second s)^90 = (second t * second u)^90 ∧
      (third r * third s)^90 = (third t * third u)^90) : row x y r s t u k := by
  obtain ⟨hr, hs, ht, hu, h0, h1, h2, h3⟩ := hc
  by_cases hl : (x+r*y)*(x+s*y) = 0
  · exact Or.inl hl
  by_cases hh : (x+t*y)*(x+u*y) = 0
  · exact Or.inr (Or.inl hh)
  refine Or.inr (Or.inr ?_)
  rw [pair_value h hr hs hl, pair_value h ht hu hh, pair_formula, pair_formula,
    h0, h1, h2, h3]
  ring

theorem passes_of_images {x y d : F} {a b c : ℕ}
    (h : Images x y d a b c) : passes x y :=
  ⟨row_of_products h 330 400 430 430 441 (by decide +kernel),
   row_of_products h 196 196 351 400 601 (by decide +kernel),
   row_of_products h 196 197 430 620 427 (by decide +kernel)⟩

theorem images_impossible {x y d : F} {a b c : ℕ} (hxy : x ≠ 0 ∨ y ≠ 0)
    (h : Images x y d a b c) : False := by
  let : Fact (Nat.Prime 631) := ⟨by decide +kernel⟩
  have scale (k : F) : Images (k*x) (k*y) (k*d) a b c := by
    intro r hr
    obtain ⟨g, hg⟩ := h r hr
    refine ⟨g, ?_⟩
    rw [show k*x + r*(k*y) = k*(x+r*y) by ring, hg]
    ring
  by_cases hy : y = 0
  · have hx : x ≠ 0 := hxy.resolve_right (not_not.mpr hy)
    exact excluded _ _ (passes_of_images (scale x⁻¹))
      (Or.inl ⟨inv_mul_cancel₀ hx, by rw [hy, mul_zero]⟩)
  · exact excluded _ _ (passes_of_images (scale y⁻¹)) (Or.inr (inv_mul_cancel₀ hy))

theorem no_unit_images {x y : ℤ} (hxy : IsCoprime x y) (a b c : ℕ)
    (he : ∀ r : ZMod 631, r^7 = 2 → ∃ g : ZMod 631,
      (x : ZMod 631) + r*y =
      (1+r)^4 * (1-r)^a * (1+r-r^4)^b * (1-r+r^3+r^6)^c * g^7) : False := by
  let : Fact (Nat.Prime 631) := ⟨by decide +kernel⟩
  have hn : (x : F) ≠ 0 ∨ (y : F) ≠ 0 := by
    by_cases hx : (x : F) = 0
    · right
      intro hy
      have hc : IsCoprime (x : F) (y : F) := hxy.map (Int.castRingHom F)
      rw [hx,hy] at hc
      exact not_isCoprime_zero_zero hc
    · exact Or.inl hx
  refine images_impossible (a := a) (b := b) (c := c) (d := 1) hn ?_
  intro r hr
  rw [one_mul]
  exact he r hr

end FctCubeSeven.Septic631

end

section

/-!
Unit descent for the diagonal septic with coefficients 1, 2, 81.
The reduction uses the Dirichlet unit theorem in Mathlib. Three explicit
units are independent modulo seventh powers by the character table at 631.
The matrix inverse here is over the field with seven elements.
-/
namespace FctCubeSeven.Septic631

open NumberField NumberField.InfinitePlace Polynomial

variable {K : Type} [Field K] [NumberField K]

theorem septic_degree (θ : 𝓞 K) (hθ : θ^7 = 2) (pb : PowerBasis ℚ K)
    (hpb : pb.gen = (θ : K)) : Module.finrank ℚ K = 7 := by
  have hi : Irreducible (X^7 - C (2 : ℚ)) := by
    apply irreducible_X_pow_sub_C_of_prime (by decide)
    intro q hq
    have h := congrArg (padicValRat 2) hq
    have h2 : padicValRat 2 (2 : ℚ) = 1 := by
      simpa using padicValRat.self (p := 2) (by decide)
    rw [padicValRat.pow, h2] at h
    omega
  have hg : pb.gen ^ 7 = 2 := by
    rw [hpb]
    simpa only [map_pow, map_ofNat] using congrArg (algebraMap (𝓞 K) K) hθ
  have he : aeval pb.gen (X^7 - C (2 : ℚ)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hg, map_ofNat, sub_self]
  have hm := minpoly.eq_of_irreducible_of_monic hi he (monic_X_pow_sub_C _ (by decide))
  rw [pb.finrank, ← pb.natDegree_minpoly, ← hm, natDegree_X_pow_sub_C]

theorem septic_rank (θ : 𝓞 K) (hθ : θ^7 = 2) (pb : PowerBasis ℚ K)
    (hpb : pb.gen = (θ : K)) : NumberField.Units.rank K = 3 := by
  have hg : pb.gen ^ 7 = 2 := by
    rw [hpb]
    simpa only [map_pow, map_ofNat] using congrArg (algebraMap (𝓞 K) K) hθ
  have hreal : nrRealPlaces K ≤ 1 := by
    classical
    apply Fintype.card_le_one_iff.mpr
    intro v w
    let f := embedding_of_isReal v.2
    let g := embedding_of_isReal w.2
    have hgen : f pb.gen = g pb.gen := by
      apply (show Odd 7 from ⟨3, rfl⟩).pow_injective
      change f pb.gen ^ 7 = g pb.gen ^ 7
      rw [← map_pow, ← map_pow, hg, map_ofNat, map_ofNat]
    have hfg : f = g := by
      have he : f.toRatAlgHom = g.toRatAlgHom := pb.algHom_ext hgen
      exact congrArg AlgHom.toRingHom he
    apply Subtype.ext
    apply InfinitePlace.ext
    intro k
    rw [← norm_embedding_of_isReal v.2, ← norm_embedding_of_isReal w.2]
    change ‖f k‖ = ‖g k‖
    rw [hfg]
  have hd := septic_degree θ hθ pb hpb
  have hp := card_add_two_mul_card_eq_rank K
  rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

private theorem powers_cover (hd : Module.finrank ℚ K = 7) (u : (𝓞 K)ˣ) :
    ∃ j : Fin (NumberField.Units.rank K) → Fin 7, ∃ y : (𝓞 K)ˣ,
      u = (∏ i, NumberField.Units.fundSystem K i ^ (j i).val) * y^7 := by
  obtain ⟨p,hp,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  have ho : Odd (Module.finrank ℚ K) := by rw [hd]; exact ⟨3,rfl⟩
  have ht : (p.1 : (𝓞 K)ˣ)^7 = p.1 := by
    rcases NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank ho p.1 with h | h
    · rw [h, one_pow]
    · rw [h, (show Odd 7 from ⟨3,rfl⟩).neg_one_pow]
  let j : Fin (NumberField.Units.rank K) → Fin 7 :=
    fun i => ⟨(p.2 i % 7).toNat, by omega⟩
  let e := fun i => p.2 i / 7
  let f := NumberField.Units.fundSystem K
  have he (i : Fin (NumberField.Units.rank K)) :
      f i ^ (p.2 i) = f i ^ (j i).val * (f i ^ (e i))^7 := by
    have hi : p.2 i = ((j i).val : ℤ) + e i * (7 : ℕ) := by
      dsimp only [j,e]
      omega
    rw [hi, zpow_add, zpow_mul, zpow_natCast, zpow_natCast]
  refine ⟨j, (p.1 : (𝓞 K)ˣ) * ∏ i, f i ^ (e i), ?_⟩
  rw [hp, mul_pow, ht, ← Finset.prod_pow]
  change (p.1 : (𝓞 K)ˣ) * (∏ i, f i ^ (p.2 i)) =
    (∏ i, f i ^ (j i).val) * (p.1 * ∏ i, (f i ^ (e i))^7)
  simp_rw [he]
  rw [Finset.prod_mul_distrib]
  ac_rfl

private abbrev Index := Fin 7 × Fin 7 × Fin 7

private def test (v : Index) (r : F) : F :=
  ((first r)^v.1.val * (second r)^v.2.1.val * (third r)^v.2.2.val)^90

private def decode (x y z : F) : F × F × F :=
  (x^2*y^2*z^4, x^2*y^3*z, x^5*y^4)

set_option maxHeartbeats 8000000 in
private theorem character_table (v : Index) :
    decode (test v 196) (test v 197) (test v 351) =
      ((269 : F)^v.1.val, (269 : F)^v.2.1.val, (269 : F)^v.2.2.val) := by
  have h : ∀ i j k : Fin 7,
      decode (test (i,j,k) 196) (test (i,j,k) 197) (test (i,j,k) 351) =
      ((269 : F)^i.val, (269 : F)^j.val, (269 : F)^k.val) := by
    decide +kernel
  exact h v.1 v.2.1 v.2.2

private theorem separate (v w : Index)
    (h : ∀ r : F, r^7 = 2 → test v r = test w r) : v = w := by
  have hinj : ∀ i j : Fin 7, (269 : F)^i.val = (269 : F)^j.val → i = j := by
    decide +kernel
  have he := character_table v
  rw [h 196 (by decide +kernel), h 197 (by decide +kernel), h 351 (by decide +kernel),
    character_table w] at he
  simp only [Prod.mk.injEq] at he
  exact (Prod.ext (hinj _ _ he.1) (Prod.ext (hinj _ _ he.2.1) (hinj _ _ he.2.2))).symm

private theorem explicit_units {R : Type} [CommRing R] (θ : R) (hθ : θ^7 = 2) :
    ∃ A B C : Rˣ, (A : R) = 1-θ ∧ (B : R) = 1+θ-θ^4 ∧ (C : R) = 1-θ+θ^3+θ^6 := by
  have ha : (1-θ) * (-θ^6-θ^5-θ^4-θ^3-θ^2-θ-1) = 1 := by
    linear_combination hθ
  have hb : (1+θ-θ^4) * (θ^5-θ^3+θ^2+θ-1) = 1 := by
    linear_combination (1-θ^2)*hθ
  have hc : (1-θ+θ^3+θ^6) * (-θ^6+θ^4-2*θ^3+3*θ^2-3*θ+3) = 1 := by
    linear_combination (-θ^5+θ^3-3*θ^2+3*θ-1)*hθ
  exact ⟨Units.mkOfMulEqOne _ _ ha, Units.mkOfMulEqOne _ _ hb, Units.mkOfMulEqOne _ _ hc,
    rfl,rfl,rfl⟩

private theorem character_invariant {R : Type} [CommRing R] (f : R →+* F)
    (u v : Rˣ) : (f ((u * v^7 : Rˣ) : R))^90 = (f (u : R))^90 := by
  let : Fact (Nat.Prime 631) := ⟨by decide +kernel⟩
  have hn : f (v : R) ≠ 0 := (v.isUnit.map f).ne_zero
  have hp : ((f (v : R))^7)^90 = 1 := by
    rw [← pow_mul]
    exact ZMod.pow_card_sub_one_eq_one hn
  rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, mul_pow, hp, mul_one]

theorem units_mod_seven (θ : 𝓞 K) (hθ : θ^7 = 2) (pb : PowerBasis ℚ K)
    (hpb : pb.gen = (θ : K))
    (ev : ∀ r : ZMod 631, r^7 = 2 → {f : 𝓞 K →+* ZMod 631 // f θ = r}) (u : (𝓞 K)ˣ) :
    ∃ a b c : ℕ, ∃ γ : 𝓞 K,
      (u : 𝓞 K) = (1-θ)^a * (1+θ-θ^4)^b * (1-θ+θ^3+θ^6)^c * γ^7 := by
  classical
  obtain ⟨A, B, C, hA, hB, hC⟩ := explicit_units θ hθ
  let S := Fin (NumberField.Units.rank K) → Fin 7
  let rep : S → (𝓞 K)ˣ := fun j => ∏ i, NumberField.Units.fundSystem K i ^ (j i).val
  let V : Index → (𝓞 K)ˣ := fun v => A^v.1.val * B^v.2.1.val * C^v.2.2.val
  have hcover : ∀ x : (𝓞 K)ˣ, ∃ j : S, ∃ y : (𝓞 K)ˣ, x = rep j * y^7 :=
    powers_cover (septic_degree θ hθ pb hpb)
  choose j y h using hcover
  have hinj : Function.Injective (fun v => j (V v)) := by
    intro v w hj
    apply separate
    intro r hr
    obtain ⟨f,hf⟩ := ev r hr
    have hl (t : Index) :
        test t r = f ((rep (j (V t))) : 𝓞 K) ^ 90 := by
      have ht : test t r = f ((V t) : 𝓞 K) ^ 90 := by
        simp only [V, Units.val_mul, Units.val_pow_eq_pow_val, hA, hB, hC, map_mul,
          map_pow, map_sub, map_add, map_one, hf, test, first, second, third]
      exact ht.trans ((congrArg (fun z : (𝓞 K)ˣ => f (z : 𝓞 K)^90) (h (V t))).trans
        (character_invariant f _ _))
    change j (V v) = j (V w) at hj
    rw [hl v, hl w, hj]
  have hc : Fintype.card Index = Fintype.card S := by
    unfold Index S
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, septic_rank θ hθ pb hpb]
    decide
  obtain ⟨v,hv⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,hc⟩).2 (j u)
  change j (V v) = j u at hv
  let γ : (𝓞 K)ˣ := (y (V v))⁻¹ * y u
  have hu : u = V v * γ^7 := by
    have hv' := h (V v)
    rw [hv] at hv'
    calc
      u = rep (j u) * (y u)^7 := h u
      _ = V v * γ^7 := by
        dsimp only [γ]
        rw [mul_pow, inv_pow, ← mul_assoc, mul_inv_eq_iff_eq_mul.mpr hv']
  refine ⟨v.1.val, v.2.1.val, v.2.2.val, (γ : 𝓞 K), ?_⟩
  simpa only [V, Units.val_mul, Units.val_pow_eq_pow_val, hA, hB, hC] using
    congrArg (fun t : (𝓞 K)ˣ => (t : 𝓞 K)) hu

end FctCubeSeven.Septic631

end

section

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

end

section

/- Source: the geometric level seven cover in Poonen, Schaefer
and Stoll, sections 4 to 7. Galois conjugation also acts on the
chosen seventh root of unity. The label adjustment here takes
account of this action before invoking projective rigidity. -/

namespace FctCubeSeven.Octic.Flex

open Matrix

variable {k : Type} [Field k]

structure Above (v : Fin 3 → k) (j : k) : Prop where
  quartic : klein (v 0) (v 1) (v 2) = 0
  six : phi6 (v 0) (v 1) (v 2) ≠ 0
  ratio : phi14 (v 0) (v 1) (v 2) ^ 3 = j * phi6 (v 0) (v 1) (v 2) ^ 7
  nonzero : j ≠ 0
  regular : j ≠ 1728

theorem Above.ne_zero {v : Fin 3 → k} {j : k} (hv : Above v j) : v ≠ 0 := by
  intro he
  apply hv.six
  simp [he,phi6]

theorem Above.compatible {v : Fin 3 → k} {j ζ : k} {M : Matrix (Fin 3) (Fin 3) k}
    {τ : Idx → Idx} (hv : Above v j) (hM : CompanionCompatible ζ M τ) :
    Above (M *ᵥ v) j where
  quartic := (hM.quartic v).trans hv.quartic
  six := by rw [hM.six]; exact hv.six
  ratio := by rw [hM.fourteen,hM.six,hv.ratio]
  nonzero := hv.nonzero
  regular := hv.regular

variable [CharZero k]

def Matching (ζ : k) (v w : Fin 3 → k) : Prop :=
  ∀ (σ : k ≃ₐ[ℚ] k) (i l : Idx), σ (atLabel ζ v i) = atLabel ζ v l →
    σ (atLabel ζ w i) = atLabel ζ w l

theorem Above.map {v : Fin 3 → k} {j : k} (hv : Above v j) (σ : k ≃ₐ[ℚ] k) :
    Above (σ ∘ v) (σ j) where
  quartic := by simpa [klein] using congrArg σ hv.quartic
  six := by simpa [phi6,map_ofNat] using (map_ne_zero σ).mpr hv.six
  ratio := by simpa [phi14,phi6,map_ofNat] using congrArg σ hv.ratio
  nonzero := (map_ne_zero σ).mpr hv.nonzero
  regular := by
    intro h
    apply hv.regular
    exact σ.injective (by rw [map_ofNat,h])

theorem Above.rigid {v w : Fin 3 → k} {j j' ζ : k} (hv : Above v j) (hw : Above w j')
    (hζ : IsPrimitiveRoot ζ 7) (he : ∀ i, atLabel ζ w i = atLabel ζ v i) :
    ∃ d : k, d ≠ 0 ∧ w = d • v := by
  have h₁ := he (some 0)
  have h₂ := he (some 1)
  simp only [atLabel,ZMod.val_zero,pow_zero] at h₁
  simp only [atLabel,ZMod.val_one_eq_one_mod,show (1:ℕ) % 7 = 1 by decide,pow_one] at h₂
  obtain ⟨d,hd,hx,hy,hz⟩ := unique_lift _ _ _ _ _ _ _ hv.quartic hw.quartic hv.six hw.six
    hv.ratio hv.nonzero hv.regular (he none) h₁ ζ hζ.pow_eq_one (hζ.ne_one (by decide)) h₂
  refine ⟨d,hd,?_⟩
  funext i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

private theorem conjugate_label (ζ : k) (hζ : IsPrimitiveRoot ζ 7) (σ : k ≃ₐ[ℚ] k)
    (i : Idx) : ∃ l : Idx, ∀ v : Fin 3 → k, atLabel ζ (σ ∘ v) i = σ (atLabel ζ v l) := by
  cases i with
  | none =>
    refine ⟨none,fun v => ?_⟩
    simp [atLabel,triangleValue,phi6,map_ofNat]
  | some i =>
    have hp : (σ.symm (ζ^i.val))^7=1 := by
      rw [←map_pow,pow_seven ζ hζ.pow_eq_one,map_one]
    obtain ⟨n,hn,h⟩ := hζ.eq_pow_of_pow_eq_one hp
    refine ⟨some (n : ZMod 7),fun v => ?_⟩
    simp only [atLabel,ZMod.val_natCast_of_lt hn,h]
    simp [companionValue,label,cubic,phi6,map_ofNat]

theorem Matching.transport {ζ : k} {v w : Fin 3 → k} (h : Matching ζ v w)
    (hζ : IsPrimitiveRoot ζ 7) (σ : k ≃ₐ[ℚ] k) (τ : Idx → Idx)
    (he : ∀ i, atLabel ζ (σ ∘ v) i = atLabel ζ v (τ i)) :
    ∀ i, atLabel ζ (σ ∘ w) i = atLabel ζ w (τ i) := by
  intro i
  obtain ⟨l,hl⟩ := conjugate_label ζ hζ σ i
  rw [hl]
  exact h σ l (τ i) ((hl v).symm.trans (he i))

end FctCubeSeven.Octic.Flex

end

section

/- Source: Poonen, Schaefer and Stoll, section on the reducible mod seven
representation. The sign of the constant coefficient is chosen as in
the short Frey model with constant coefficient minus twice a. -/

namespace CubeSeven.XSeven

theorem frey_parameter (a b c : ℤ) (hc : c ≠ 0) (he : a ^ 2 + b ^ 3 = c ^ 7)
    (hs : StableSeven ⟨0, 0, 0, 3 * (b : ℚ), -2 * (a : ℚ)⟩) :
    ∃ t : ℚ, t ≠ 0 ∧ 1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7 =
      (t ^ 2 + 13 * t + 49) * (t ^ 2 + 5 * t + 1) ^ 3 / t := by
  have eq : (a : ℚ) ^ 2 + (b : ℚ) ^ 3 = (c : ℚ) ^ 7 := by exact_mod_cast he
  have hn : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have hΔ : disc (3 * (b : ℚ)) (-2 * (a : ℚ)) = -1728 * (c : ℚ) ^ 7 := by
    unfold disc
    linear_combination -1728 * eq
  have hd : disc (3 * (b : ℚ)) (-2 * (a : ℚ)) ≠ 0 := by
    rw [hΔ]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 7 hn)
  have hj : 1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7 * disc (3 * (b : ℚ)) (-2 * (a : ℚ)) =
      (-48 * (3 * (b : ℚ))) ^ 3 := by
    rw [hΔ]
    field_simp; ring
  exact stable_parameter ⟨0, 0, 0, 3 * (b : ℚ), -2 * (a : ℚ)⟩ rfl rfl rfl _ hd hj hs

theorem primitive_split (u v d w : ℤ) (h : IsCoprime u v) (h3 : 3 ∣ u ∨ 3 ∣ v)
    (hD : u ^ 2 + 13 * u * v + 49 * v ^ 2 = d ^ 3)
    (huv : u = 162 * w ^ 7 ∨ v = 162 * w ^ 7) :
    ∃ p q : ℤ, IsCoprime p q ∧ p * q * (p - q) = 162 * w ^ 7 := by
  obtain ⟨p, q, hpq, hv⟩ := eisenstein_lift_coprime u v d h h3 hD
  have hv2 : 2 ∣ v := by
    rw [hv]
    rcases (show 2 ∣ p ∨ 2 ∣ q ∨ 2 ∣ p - q by omega) with h2 | h2 | h2
    · exact (h2.mul_right q).mul_right _
    · exact (h2.mul_left p).mul_right _
    · exact h2.mul_left _
  refine ⟨p, q, hpq, hv.symm.trans (huv.resolve_left ?_)⟩
  intro hu
  have hu2 : 2 ∣ u := ⟨81 * w ^ 7, by rw [hu]; ring⟩
  have hprime : Prime (2 : ℤ) := by norm_num; decide
  exact hprime.coprime_iff_not_dvd.mp (h.of_isCoprime_of_dvd_left hu2) hv2

theorem stable_split {a b c : ℤ} (h : FctCubeSeven.Signed a b c)
    (hs : StableSeven ⟨0, 0, 0, 3 * (b : ℚ), -2 * (a : ℚ)⟩) :
    6 ∣ c ∧ FctCubeSeven.SepticSolutions := by
  obtain ⟨ha, hb, hc, _, _, hbc, he⟩ := h
  have ha₀ : a ≠ 0 := by omega
  have hb₀ : b ≠ 0 := by omega
  have hc₀ : c ≠ 0 := by omega
  have hbc' : IsCoprime b c := Int.isCoprime_iff_gcd_eq_one.mpr hbc
  obtain ⟨t, ht, hj⟩ := frey_parameter a b c hc₀ he hs
  refine ⟨parameter_six a b c ha₀ hc₀ he t ht hj, ?_⟩
  obtain ⟨u, v, d, w, huv, h3, hD, hw, hsplit⟩ :=
    normalized_parameter a b c ha₀ hb₀ hc₀ hbc' he t ht hj
  obtain ⟨p, q, hpq, hp⟩ := primitive_split u v d w huv h3 hD hsplit
  have hn : p * q * (p - q) ≠ 0 := by
    rw [hp]
    exact mul_ne_zero (by decide) (pow_ne_zero _ hw)
  exact FctCubeSeven.diagonal_septics hpq hn hp

end CubeSeven.XSeven

end

section

/- The use of dense Frobenius elements follows Poonen, Schaefer and Stoll,
section 6. The local constancy argument uses the actual two coordinates
of each of the geometric torsion points and their Krull stabilizers. -/

namespace FctCubeSeven.SevenAction

open WeierstrassCurve WeierstrassCurve.Affine CubeSeven.XSeven Filter Matrix
open scoped Topology Classical

private theorem coordinate_near (g : Gal) (x : Kbar) :
    ∀ᶠ h : Gal in 𝓝 g, h x = g x := by
  have h₁ := (stabilizer_isOpen_of_isIntegral (K := ℚ) x).preimage
    (continuous_const_mul g⁻¹)
  have h₂ : ∀ᶠ h : Gal in 𝓝 g, g⁻¹ * h ∈ MulAction.stabilizer Gal x :=
    h₁.mem_nhds (by simp)
  apply h₂.mono
  intro h hh
  change (g⁻¹ * h) • x = x at hh
  rw [mul_smul, inv_smul_eq_iff] at hh
  exact hh

theorem locally_constant_point (W : WeierstrassCurve ℚ) (P : (EC W).Point) :
    IsLocallyConstant (fun g : Gal => Point.map (W' := W.toAffine) g.toAlgHom P) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  cases P with
  | zero => exact Eventually.of_forall fun _ => rfl
  | some x y h =>
    apply ((coordinate_near g x).and (coordinate_near g y)).mono
    intro k hk
    rw [Point.map_some, Point.map_some, Point.some.injEq]
    exact hk

variable {W W' : WeierstrassCurve ℚ} {ρ σ : Gal →* OddTrace.Mat (ZMod 7)}

theorem Realizes.locally_constant (hr : Realizes W ρ) : IsLocallyConstant ρ := by
  obtain ⟨e, he⟩ := hr
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have hp : ∀ᶠ k : Gal in 𝓝 g, ∀ v : V, ρ k *ᵥ v = ρ g *ᵥ v := by
    apply eventually_all.mpr
    intro v
    apply ((locally_constant_point W (e v).val).eventually_eq g).mono
    intro k hk
    apply e.injective
    apply Subtype.ext
    rw [he,he]
    exact hk
  exact hp.mono fun _ h => Matrix.ext_iff_mulVec.mpr h

theorem Realizes.continuous {Y : Type*} [TopologicalSpace Y]
    (hr : Realizes W ρ) (f : OddTrace.Mat (ZMod 7) → Y) : Continuous (f ∘ ρ) :=
  (hr.locally_constant.comp f).continuous

theorem discrepancy_open (hr : Realizes W ρ) (hs : Realizes W' σ) :
    IsOpen {g : Gal | (ρ g).trace ≠ (σ g).trace} := by
  exact (hr.locally_constant.prodMk hs.locally_constant)
    {p | p.1.trace ≠ p.2.trace}

theorem trace_of_dense (hr : Realizes W ρ) (hs : Realizes W' σ)
    {D : Set Gal} (hd : Dense D)
    (he : ∀ g ∈ D, (ρ g).trace = (σ g).trace) :
    ∀ g : Gal, (ρ g).trace = (σ g).trace := by
  intro g
  by_contra hn
  obtain ⟨k, hk, hk'⟩ := hd.inter_open_nonempty _ (discrepancy_open hr hs) ⟨g, hn⟩
  exact hk (he k hk')

end FctCubeSeven.SevenAction

end

section

/- Source: the second diagonal septic arising from the reducible branch
   in Poonen, Schaefer, Stoll, Corollary 10.1. The proof uses pure septic
   descent and the split prime 631, not the cited rational point theorem. -/

namespace FctCubeSeven.Septic631

open NumberField

set_option maxHeartbeats 1200000 in
theorem no_second_septic {x y z : ℤ}
    (hxy : IsCoprime x y) (hxz : IsCoprime x z) (hyz : IsCoprime y z)
    (he : x ^ 7 + 2 * y ^ 7 + 81 * z ^ 7 = 0) : False := by
  apply with_septic_field
  intro K instK instN θ hθ P hP hd
  let : IsPrincipalIdealRing (𝓞 K) :=
    septic_pid θ hθ P hP hd (norm_cert θ hθ P hP hd)
  obtain ⟨u, δ, hδ⟩ := factor_septic θ hθ hxy hxz hyz he
  obtain ⟨a, b, c, γ, hγ⟩ := units_mod_seven θ hθ P hP (septic_eval θ hθ P hP hd) u
  rw [hγ] at hδ
  apply no_unit_images hxy a b c
  intro r hr
  obtain ⟨f, hf⟩ := septic_eval θ hθ P hP hd r hr
  refine ⟨f γ * f δ, ?_⟩
  have h := congrArg f hδ
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_intCast, hf] at h
  rw [h, mul_pow]
  ring

end FctCubeSeven.Septic631

end
