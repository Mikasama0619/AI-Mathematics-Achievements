import Conjectures.Goldbach.FctCube7.Septic631
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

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
