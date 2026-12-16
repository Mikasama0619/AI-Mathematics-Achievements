import Conjectures.Goldbach.FctCube7.C5Field
import Conjectures.Goldbach.FctCube7.C5Two
import Mathlib.Algebra.Polynomial.SpecificDegree
import Conjectures.Goldbach.FctCube7.C5Bound
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Conjectures.Goldbach.FctCube7.C5Trial
import Mathlib.Tactic.FinCases
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Conjectures.Goldbach.FctCube7.C5Check
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.Height.EllipticCurve
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Conjectures.Goldbach.FctCube7.C5PrimeTable
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.Data.Rat.Lemmas

/- Source: dyadic specialization of the octic in section 11 of
Poonen, Schaefer and Stoll. The direct index test only uses the
norm of the quadratic lifting the repeated residual factor. -/

noncomputable section
namespace FctCubeSeven.C5.Octic
open Polynomial NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem quadratic_resultant :
    resultant (poly ℚ) (X^2+X+1) 8 2 = 33348 := by
  let g : ℚ[X] := X^2+X+1
  let q : ℚ[X] := X^6+X^5-2*X^4+X^3-20*X^2+19*X+85
  have hg : g.natDegree ≤ 2 := by unfold g; compute_degree
  have hq : q.natDegree ≤ 6 := by unfold q; compute_degree
  have hc : g.coeff 2 = 1 := by unfold g; compute_degree!
  have ht : poly ℚ = C (-134)*(X - C (-(104:ℚ)/67)) + g*q := by
    have hh : C (-(134:ℚ)) * C (-(104:ℚ)/67) = 208 := by
      rw [← map_mul, show -(134:ℚ) * (-(104:ℚ)/67) = 208 by norm_num, map_ofNat]
    rw [mul_sub, hh, map_neg, map_ofNat]
    unfold g q poly
    ring
  change resultant (poly ℚ) g 8 2 = _
  rw [ht, resultant_add_mul_left _ _ _ _ _ (by omega) hg, resultant_C_mul_left,
    resultant_add_left_deg _ _ 1 2 7 (natDegree_X_sub_C_le _), hc,
    resultant_X_sub_C_left _ _ _ hg]
  norm_num [g]

theorem gamma_norm (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K)
    (hp : P.gen = (θ : K)) :
    Algebra.norm ℤ (θ^2 + θ + 1) = 33348 := by
  have h := FctCubeSeven.Octic.norm_resultant P (X ^ 2 + X + 1)
  rw [minimal θ hθ P hp, degree,
    show (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 by compute_degree!,
    quadratic_resultant] at h
  simp only [map_add, map_one, map_pow, aeval_X, hp] at h
  apply (Int.cast_injective (α := ℚ))
  rw [Algebra.coe_norm_int]
  change Algebra.norm ℚ (algebraMap (𝓞 K) K (θ^2 + θ + 1)) = _
  simp only [map_add, map_one, map_pow]
  exact_mod_cast h

private def gamma : (ZMod 2)[X] := X^2 + X + 1

private theorem gamma_prime : Prime gamma := by
  have hd : gamma.natDegree = 2 := by unfold gamma; compute_degree!
  have hm : gamma.Monic := by unfold gamma; monicity!
  apply Irreducible.prime
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three hd.ge (by omega),
    roots_eq_zero_iff_not_isRoot hm.ne_zero]
  intro x
  simp only [IsRoot, gamma, eval_pow, eval_X, eval_one, eval_add]
  exact (show ∀ z : ZMod 2, z^2 + z + 1 ≠ 0 by decide) x

private theorem gamma_four : gamma ^ 4 = poly (ZMod 2) := by
  let γ : ℤ[X] := X^2 + X + 1
  have he : γ^4 = poly ℤ + 2*(X^7+5*X^6+8*X^5+20*X^4+8*X^3-37*X^2+17*X+62) := by
    unfold γ poly
    ring
  have h := congrArg (Polynomial.map (Int.castRingHom (ZMod 2))) he
  conv_rhs at h =>
    rw [Polynomial.map_add, Polynomial.map_mul, poly_map, Polynomial.map_ofNat,
    show (2 : (ZMod 2)[X]) = 0 from by
      simpa only [map_ofNat, map_zero] using congrArg C (show (2 : ZMod 2) = 0 by decide),
      zero_mul, add_zero]
  simpa only [γ, gamma, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_one] using h

private theorem test {S : Type} [CommRing S] (φ : (ZMod 2)[X] →+* S)
    (h3 : φ gamma ^ 3 ≠ 0) (h4 : φ gamma ^ 4 = 0)
    (W : (ZMod 2)[X]) (hw : φ W = 0) (hd : W.natDegree < 8) :
    W = 0 := by
  have hb (V : (ZMod 2)[X]) (h : φ gamma ^ 3 * φ V = 0) : gamma ∣ V := by
    by_contra hh
    obtain ⟨a,b,he⟩ := gamma_prime.coprime_iff_not_dvd.mpr hh
    apply h3
    have hk := congrArg φ he
    rw [map_add, map_mul, map_mul, map_one] at hk
    linear_combination -(φ gamma)^3 * hk + φ a * h4 + φ b * h
  have aux (m : ℕ) (hm : m ≤ 4) : gamma ^ m ∣ W := by
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨r,hr⟩ := ih (by omega)
      have hu := hw
      rw [hr,map_mul,map_pow] at hu
      have hv : φ gamma ^ 3 * φ r = 0 := by
        rw [show (3:ℕ) = (3-m)+m by omega, pow_add, mul_assoc, hu, mul_zero]
      rw [hr,pow_succ]
      exact mul_dvd_mul_left _ (hb _ hv)
  by_contra hn
  have h := natDegree_le_of_dvd (aux 4 le_rfl) hn
  rw [gamma_four, degree] at h
  exact hd.not_ge h

set_option maxHeartbeats 1000000 in
private theorem divisible (θ x : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K)
    (hp : P.gen = (θ : K)) (hd : P.dim = 8) (w : ℤ[X]) (hw : w.natDegree < 8)
    (he : aeval θ w = 2*x) : C (2 : ℤ) ∣ w := by
  let I : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K)}
  let e := Ideal.Quotient.mk I
  have he2 : e 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr (dvd_refl _))
  have h3 : (e θ ^ 2 + e θ + 1) ^ 3 ≠ 0 := by
    intro h
    have hu : (2 : 𝓞 K) ∣ (θ ^ 2 + θ + 1) ^ 3 := by
      apply Ideal.mem_span_singleton.mp
      apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
      change e _ = 0
      rwa [map_pow, map_add, map_one, map_add, map_pow]
    have hnorm := map_dvd (Algebra.norm ℤ) hu
    have htwo : Algebra.norm ℤ (2 : 𝓞 K) = 256 := by
      apply Int.cast_injective (α := ℚ)
      rw [Algebra.coe_norm_int]
      change Algebra.norm ℚ (algebraMap (𝓞 K) K 2) = _
      rw [map_ofNat]
      have h := Algebra.norm_natCast (R := ℚ) (S := K) 2
      norm_num [P.finrank.trans hd] at h ⊢
      exact h
    rw [htwo, map_pow, gamma_norm θ hθ P hp] at hnorm
    exact (show ¬ (256 : ℤ) ∣ 33348 ^ 3 by decide) hnorm
  have : Nontrivial (𝓞 K ⧸ I) := ⟨⟨_, _, h3⟩⟩
  have : CharP (𝓞 K ⧸ I) 2 :=
    (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa only [map_ofNat,Nat.cast_ofNat] using he2)
  let φ := ZMod.castHom (show (2:ℕ) ∣ 2 from dvd_refl _) (𝓞 K ⧸ I)
  let ψ := eval₂RingHom φ (e θ)
  have hs (p : ℤ[X]) : ψ (p.map (Int.castRingHom (ZMod 2))) = e (aeval θ p) := by
    rw [aeval_def, hom_eval₂]
    change eval₂ φ (e θ) (p.map (Int.castRingHom (ZMod 2))) = _
    rw [eval₂_map, show φ.comp (Int.castRingHom (ZMod 2)) =
        e.comp (algebraMap ℤ (𝓞 K)) from Subsingleton.elim _ _]
  have hγ : ψ gamma = e θ ^ 2 + e θ + 1 := by
    simp only [ψ, gamma, map_add, map_pow, map_one, coe_eval₂RingHom, eval₂_X]
  have h4 : ψ gamma ^ 4 = 0 := by
    rw [← map_pow, gamma_four, ← poly_map (Int.castRingHom (ZMod 2)), hs,
      (poly_root θ).mpr hθ, map_zero]
  have hz := test ψ (by rwa [hγ]) h4 (w.map (Int.castRingHom (ZMod 2)))
    (by rw [hs, he, map_mul, he2, zero_mul]) (natDegree_map_le.trans_lt hw)
  rw [C_dvd_iff_dvd_coeff]
  intro i
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (w.coeff i) 2).mp
  change Int.castRingHom (ZMod 2) (w.coeff i) = 0
  rw [← coeff_map, hz, coeff_zero]

theorem halve (θ x : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K)
    (hp : P.gen = (θ : K)) (hd : P.dim = 8)
    (he : 2*(x : K) ∈ Algebra.adjoin ℤ ({P.gen} : Set K)) :
    (x : K) ∈ Algebra.adjoin ℤ ({P.gen} : Set K) := by
  obtain ⟨p, hp'⟩ := Algebra.adjoin_mem_exists_aeval ℤ P.gen he
  let w := p %ₘ poly ℤ
  have hdeg : w.natDegree < 8 := by
    rw [← degree ℤ]
    exact natDegree_modByMonic_lt p (monic ℤ) (fun hh => by
      have hh' := degree ℤ
      rw [hh, natDegree_one] at hh'
      contradiction)
  have hθ' : Rel P.gen := by rw [hp]; exact hθ.map (algebraMap (𝓞 K) K)
  have hw : aeval P.gen w = 2*(x : K) :=
    (aeval_modByMonic_eq_self_of_root ((poly_root P.gen).mpr hθ')).trans hp'
  have he' : aeval θ w = 2*x := by
    apply IsFractionRing.injective (𝓞 K) K
    rw [aeval_def, hom_eval₂, map_mul, map_ofNat,
      show (algebraMap (𝓞 K) K).comp (algebraMap ℤ (𝓞 K)) = algebraMap ℤ K
        from Subsingleton.elim _ _]
    rw [hp] at hw
    exact hw
  obtain ⟨q, hq⟩ := divisible θ x hθ P hp hd w hdeg he'
  rw [hq, map_mul, aeval_C, map_ofNat] at hw
  rw [← mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) hw]
  exact aeval_mem_adjoin_singleton ℤ P.gen

private theorem odd_mult (θ x : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K)
    (hp : P.gen = (θ : K)) (hd : P.dim = 8) :
    (-238921960135885047:K) * (x:K) ∈ Algebra.adjoin ℤ ({P.gen} : Set K) := by
  have hi : IsIntegral ℤ P.gen := by rw [hp]; exact θ.2
  have hh := Algebra.discr_mul_isIntegral_mem_adjoin ℚ hi (show IsIntegral ℤ (x : K) from x.2)
  rw [power_discr θ hθ P hp hd, Algebra.smul_def, map_neg, map_ofNat] at hh
  have aux (n : ℕ) (y : 𝓞 K)
      (hy : (2:K)^n * (y:K) ∈ Algebra.adjoin ℤ ({P.gen} : Set K)) :
      (y:K) ∈ Algebra.adjoin ℤ ({P.gen} : Set K) := by
    induction n with
    | zero => simpa using hy
    | succ n ih =>
      let z := (2:𝓞 K)^n*y
      have hz : (z:K) = (2:K)^n * (y:K) := by
        change algebraMap (𝓞 K) K ((2:𝓞 K)^n*y) = _
        rw [map_mul, map_pow, map_ofNat]
      apply ih
      rw [← hz]
      apply halve θ z hθ P hp hd
      rw [hz, ← mul_assoc, ← pow_succ']
      exact hy
  have hcast : (algebraMap (𝓞 K) K ((-238921960135885047:𝓞 K)*x)) =
      (-238921960135885047 : K)*(x:K) := by rw [map_mul, map_neg, map_ofNat]
  rw [← hcast]
  apply aux 12
  change (2:K)^12 * algebraMap (𝓞 K) K ((-238921960135885047:𝓞 K)*x) ∈ _
  rw [hcast, ← mul_assoc, show (2:K)^12 * (-238921960135885047:K) =
    -978624348716585152512 by norm_num]
  exact hh

private theorem t_rel : Rel Dyadic.t := by
  have h4 : (4:Dyadic.A) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg Dyadic.r (show (4:Dyadic.R) = 0 by decide)
  unfold Rel
  linear_combination Dyadic.relation + (-5*Dyadic.t^4+21*Dyadic.t^2-8*Dyadic.t-31)*h4

set_option maxHeartbeats 1300000 in
theorem dyadic_eval (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K)
    (hp : P.gen = (θ : K)) (hd : P.dim = 8) :
    ∃ f : 𝓞 K →+* Dyadic.A, f θ = Dyadic.t := by
  let r := Dyadic.t
  have hint : IsIntegral ℤ P.gen := by
    rw [hp]
    exact θ.2
  let A := Algebra.adjoin ℤ ({P.gen} : Set K)
  let B : PowerBasis ℤ A := Algebra.adjoin.powerBasis' hint
  have hB : (B.gen : K) = P.gen := by
    dsimp only [B]
    rw [Algebra.adjoin.powerBasis'_gen]
  have hm : minpoly ℤ B.gen = poly ℤ := by
    have hinj : Function.Injective (algebraMap A K) := Subtype.val_injective
    rw [← minpoly.algebraMap_eq hinj]
    change minpoly ℤ (B.gen : K) = poly ℤ
    rw [hB]
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, minimal θ hθ P hp, poly_map]
  have hroot : aeval r (minpoly ℤ B.gen) = 0 := by
    rw [hm, poly_root]
    exact t_rel
  let φ : A →ₐ[ℤ] Dyadic.A := B.lift r hroot
  have hφ : φ B.gen = r := B.lift_gen r hroot
  let M : A := -238921960135885047
  have hM : φ M = 1 := by
    dsimp only [M]
    rw [map_neg, map_ofNat]
    simpa only [map_neg,map_ofNat,map_one] using
      congrArg Dyadic.r (show (-238921960135885047:Dyadic.R) = 1 by decide)
  have hmem (x : 𝓞 K) : (M : K) * (x : K) ∈ A := by
    have hm' : (M : K) = -238921960135885047 := by
      change algebraMap A K M = _
      dsimp only [M]
      rw [map_neg,map_ofNat]
    rw [hm']
    exact odd_mult θ x hθ P hp hd
  let s : 𝓞 K → A := fun x => ⟨(M : K) * (x : K), hmem x⟩
  have hs (x : 𝓞 K) : (s x : K) = (M : K) * (x : K) := rfl
  have hs0 : s 0 = 0 := by
    apply Subtype.ext
    rw [hs]
    simp
  have hs1 : s 1 = M := by
    apply Subtype.ext
    rw [hs]
    simp
  have hsa (x y : 𝓞 K) : s (x+y) = s x + s y := by
    apply Subtype.ext
    change (s (x+y) : K) = (s x : K) + (s y : K)
    rw [hs, hs, hs]
    change (M : K) * ((x : K) + (y : K)) = _
    rw [mul_add]
  have hsm (x y : 𝓞 K) : M * s (x*y) = s x * s y := by
    apply Subtype.ext
    change (M : K) * (s (x*y) : K) = (s x : K) * (s y : K)
    rw [hs, hs, hs]
    change (M : K) * ((M : K) * ((x : K) * (y : K))) = _
    ring
  have hst : s θ = M * B.gen := by
    apply Subtype.ext
    change (s θ : K) = (M : K) * (B.gen : K)
    rw [hs, hB, hp]
  let f : 𝓞 K →+* Dyadic.A :=
    { toFun := fun x => φ (s x)
      map_zero' := by rw [hs0, map_zero]
      map_one' := by rw [hs1,hM]
      map_add' := fun x y => by rw [hsa,map_add]
      map_mul' := fun x y => by
        have h := congrArg φ (hsm x y)
        rwa [map_mul,hM,one_mul,map_mul] at h }
  refine ⟨f, ?_⟩
  change φ (s θ) = r
  rw [hst, map_mul, hM, one_mul, hφ]

end FctCubeSeven.C5.Octic
end

/- Source: Dirichlet unit bound for the octic of Poonen, Schaefer and
Stoll, Table 5. Three exact positive forms exclude the middle interval.
Away from this interval there is at most one real root on each side. -/

noncomputable section
namespace FctCubeSeven.C5.Octic
open NumberField NumberField.InfinitePlace

private theorem outside (x : ℝ) (h : Rel x) : x < -2 ∨ 1 < x := by
  by_contra! hab
  unfold Rel at h
  obtain ⟨ha,hb⟩ := hab
  rcases lt_or_ge x (-3/2) with hx0|hx0
  · let u := (-3/2)-x
    let v := x-(-2)
    have hu : 0 < u := by unfold u; linarith
    have hv : 0 ≤ v := by unfold v; linarith
    have hh : 16128*u^8*v^0+106240*u^7*v^1+290304*u^6*v^2+430080*u^5*v^3+376656*u^4*v^4+198912*u^3*v^5+62160*u^2*v^6+11004*u^1*v^7+987*u^0*v^8 = 0 := by
      unfold u v
      linear_combination -h
    exact (ne_of_gt (by positivity)) hh
  rcases lt_or_ge x (-1) with hx1|hx1
  · let u := (-1)-x
    let v := x-(-3/2)
    have hu : 0 < u := by unfold u; linarith
    have hv : 0 ≤ v := by unfold v; linarith
    have hh : 987*u^8*v^0+4788*u^7*v^1+18648*u^6*v^2+64848*u^5*v^3+141456*u^4*v^4+178752*u^3*v^5+129024*u^2*v^6+49664*u^1*v^7+7936*u^0*v^8 = 0 := by
      unfold u v
      linear_combination -h
    exact (ne_of_gt (by positivity)) hh
  let u := (1)-x
  let v := x-(-1)
  have hu : 0 ≤ u := by unfold u; linarith
  have hv : 0 ≤ v := by unfold v; linarith
  have hh : 31*u^8*v^0+464*u^7*v^1+2604*u^6*v^2+6832*u^5*v^3+9506*u^4*v^4+7728*u^3*v^5+3388*u^2*v^6+848*u^1*v^7+87*u^0*v^8 = 0 := by
    unfold u v
    linear_combination -256*h
  have hne : 0 < u ∨ 0 < v := by unfold u v; by_contra! hh; linarith
  rcases hne with hp|hp <;> exact (ne_of_gt (by positivity)) hh

private def rightSum (x : ℝ) :=
  x^8 + 10*x^7 + 42*x^6 + 98*x^5 + 119*x^4 + 42*x^3 + 28*x^2 + 76*x

private def leftSum (x : ℝ) :=
  x^7 + 14*x^6 + 84*x^5 + 280*x^4 + 539*x^3 + 504*x^2 + 28*x - 178

private theorem rightRoot {x : ℝ} (hx : Rel x) : rightSum (x-1) = 87 := by
  unfold Rel at hx
  unfold rightSum
  linear_combination hx

private theorem leftRoot {x : ℝ} (hx : Rel x) : (-2-x)*leftSum (-2-x) = 63 := by
  unfold Rel at hx
  unfold leftSum
  linear_combination hx

private theorem real_injective {x y : ℝ} (hx : Rel x) (hy : Rel y)
    (he : decide (1 < x) = decide (1 < y)) : x = y := by
  wlog hxy : x ≤ y generalizing x y
  · exact (this hy hx he.symm (le_of_not_ge hxy)).symm
  by_contra hn
  have hlt := lt_of_le_of_ne hxy hn
  rcases outside x hx with h|h
  · have hy' : y < -2 := (outside y hy).resolve_right (by
      intro h1
      rw [decide_eq_true h1,decide_eq_false (by linarith : ¬1<x)] at he
      contradiction)
    have hpos : 0 < -2-y := by linarith
    have hpos' : 0 < -2-x := by linarith
    have hf : 0 < leftSum (-2-y) := by
      by_contra! hg
      have he' := mul_nonpos_of_nonneg_of_nonpos hpos.le hg
      rw [leftRoot hy] at he'
      norm_num at he'
    have hm : leftSum (-2-y) ≤ leftSum (-2-x) := by unfold leftSum; gcongr
    have he' := mul_lt_mul_of_pos_right (show -2-y < -2-x by linarith) hf
    have hs := he'.trans_le (mul_le_mul_of_nonneg_left hm hpos'.le)
    rw [leftRoot hx,leftRoot hy] at hs
    exact lt_irrefl _ hs
  have he' : rightSum (x-1) < rightSum (y-1) := by
    have hx' : 0 < x-1 := by linarith
    have hy' : 0 < y-1 := by linarith
    unfold rightSum
    gcongr
  rw [rightRoot hx,rightRoot hy] at he'
  exact lt_irrefl _ he'

variable {K : Type} [Field K] [NumberField K]

theorem signature (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K)
    (hp : P.gen = (θ:K)) (hd : P.dim = 8) :
    nrRealPlaces K = 2 ∧ nrComplexPlaces K = 3 ∧ NumberField.Units.rank K = 4 := by
  have hgen : Rel P.gen := by rw [hp]; exact hθ.map (algebraMap (𝓞 K) K)
  have hreal : nrRealPlaces K ≤ 2 := by
    classical
    let key := fun v : {w : InfinitePlace K // w.IsReal} =>
      decide (1 < embedding_of_isReal v.2 P.gen)
    have hinj : Function.Injective key := by
      intro v w hv
      let f := embedding_of_isReal v.2
      let g := embedding_of_isReal w.2
      have hgen' : f P.gen = g P.gen := real_injective (hgen.map f) (hgen.map g) hv
      have hfg : f = g := by
        have he : f.toRatAlgHom = g.toRatAlgHom := P.algHom_ext hgen'
        exact congrArg AlgHom.toRingHom he
      apply Subtype.ext
      apply InfinitePlace.ext
      intro k
      rw [← norm_embedding_of_isReal v.2, ← norm_embedding_of_isReal w.2]
      change ‖f k‖ = ‖g k‖
      rw [hfg]
    simpa only [Fintype.card_bool] using Fintype.card_le_of_injective key hinj
  have hf := P.finrank.trans hd
  have hq := card_add_two_mul_card_eq_rank K
  obtain ⟨n, hn⟩ := field_disc θ hθ P hp hd
  have hneg : NumberField.discr K < 0 := by
    by_contra! h
    have h' := mul_nonneg h (sq_nonneg n)
    rw [← hn] at h'
    norm_num at h'
  have hne : nrComplexPlaces K ≠ 4 := by
    intro h4
    have hs := sign_discr K
    rw [Int.sign_eq_neg_one_of_neg hneg,h4] at hs
    norm_num at hs
  rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

theorem real_hom (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K)
    (hp : P.gen = (θ:K)) (hd : P.dim = 8) : Nonempty (𝓞 K →+* ℝ) := by
  classical
  have hh : 0 < nrRealPlaces K := by rw [(signature θ hθ P hp hd).1]; decide
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hh
  exact ⟨(embedding_of_isReal v.2).comp (algebraMap (𝓞 K) K)⟩

omit [NumberField K] in
private theorem torsion_sign (f : 𝓞 K →+* ℝ) (hf : Function.Injective f)
    (z : NumberField.Units.torsion K) : (z : (𝓞 K)ˣ) = 1 ∨ (z : (𝓞 K)ˣ) = -1 := by
  have h := (CommGroup.mem_torsion _).mp z.2
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have hz : f ((z:(𝓞 K)ˣ):𝓞 K)^n = 1 := by
    rw [←map_pow,←Units.val_pow_eq_pow_val,he,Units.val_one,map_one]
  have ha : |f ((z:(𝓞 K)ˣ):𝓞 K)| = 1 := by
    apply (pow_left_inj₀ (abs_nonneg _) zero_le_one hn.ne').mp
    rw [←abs_pow,hz,abs_one,one_pow]
  rcases eq_or_eq_neg_of_abs_eq ha with hh|hh
  · left
    apply Units.ext
    exact hf (by rw [hh,Units.val_one,map_one])
  · right
    apply Units.ext
    exact hf (by rw [hh,Units.val_neg,Units.val_one,map_neg,map_one])

theorem free_cover (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K)
    (hp : P.gen = (θ:K)) (hd : P.dim = 8) :
    ∃ f : Fin 16 → (𝓞 K)ˣ, ∀ u : (𝓞 K)ˣ, ∃ i : Fin 16, ∃ y : (𝓞 K)ˣ,
      u=f i*y^2 ∨ u= -f i*y^2 := by
  classical
  obtain ⟨hr,_,h4⟩ := signature θ hθ P hp hd
  have hh : 0 < nrRealPlaces K := by rw [hr]; decide
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hh
  let ρ := (embedding_of_isReal v.2).comp (algebraMap (𝓞 K) K)
  have hρ : Function.Injective ρ :=
    (embedding_of_isReal v.2).injective.comp (IsFractionRing.injective (𝓞 K) K)
  let I := Fin (NumberField.Units.rank K) → Fin 2
  let e : I ≃ Fin 16 := Fintype.equivFinOfCardEq (by
    dsimp only [I];rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,h4];rfl)
  let g := NumberField.Units.fundSystem K
  refine ⟨fun i => ∏ j, g j ^ (e.symm i j).val, ?_⟩
  intro u
  obtain ⟨p,hu,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  let a : I := fun i => ⟨(p.2 i % 2).toNat, by omega⟩
  let w := fun i => p.2 i / 2
  have he (i : Fin (NumberField.Units.rank K)) :
      g i ^ (p.2 i) = g i ^ (a i).val * (g i ^ (w i))^2 := by
    have hi : p.2 i = ((a i).val : ℤ) + w i * (2 : ℕ) := by
      dsimp only [a,w]
      omega
    rw [hi, zpow_add, zpow_mul, zpow_natCast, zpow_natCast]
  refine ⟨e a,∏ i, g i ^ w i,?_⟩
  simp only [e.symm_apply_apply,hu, ← Finset.prod_pow]
  change (p.1 : (𝓞 K)ˣ) * (∏ i, g i ^ (p.2 i)) = _ ∨
    (p.1 : (𝓞 K)ˣ) * (∏ i, g i ^ (p.2 i)) = _
  simp_rw [he]
  rw [Finset.prod_mul_distrib]
  rcases torsion_sign ρ hρ p.1 with h|h
  · left;rw [h,one_mul]
  · right;rw [h,neg_one_mul,neg_mul]

end FctCubeSeven.C5.Octic
end

/-!
Units and a uniformizer in the octic field of the fifth twist in
Poonen, Schaefer and Stoll section eleven. PARI provides candidates
only. All product certificates use the monic polynomial directly.
-/

noncomputable section
namespace FctCubeSeven.C5.Octic

open NumberField Row

variable {K : Type} [Field K] [NumberField K]

private def gen (i : Fin 4) : Row :=
  match i.val with
  | 0 => ⟨-10406,-14079,-4556,19473,21518,-16105,-7723,-102338⟩
  | 1 => ⟨-356,-494,-158,677,745,-558,-268,-3548⟩
  | 2 => ⟨-33,-41,-15,58,64,-48,-23,-305⟩
  | _ => ⟨-103,-134,-41,180,199,-150,-72,-951⟩

private def inverse (i : Fin 4) : Row :=
  match i.val with
  | 0 => ⟨443534,577391,174508,-780413,-860990,647241,310801,4107186⟩
  | 1 => ⟨92,121,37,-175,-193,146,70,924⟩
  | 2 => ⟨-19,-22,-5,30,33,-25,-12,-160⟩
  | _ => ⟨-1944,-2697,-869,3707,4080,-3055,-1467,-19426⟩

private def atTwo : Row := ⟨106,136,40,-183,-202,152,73,964⟩
private def piTwoSquare : Row := ⟨2451,3196,968,-4322,-4768,3584,1721,22744⟩
private def fourth : Row := ⟨887068,1154782,349016,-1560826,-1721980,1294482,621602,8214372⟩

theorem actual_mul (θ : 𝓞 K) (hθ : Rel θ) {a b c : Row}
    (h : exactEq (prod (scaled a) (scaled b)) (prod (scalar 19949) (scaled c))=true) :
    actual θ hθ a*actual θ hθ b=actual θ hθ c := by
  have he := congrArg (value θ) (matched h)
  rw [value_prod hθ,value_prod hθ,value_scalar,Int.cast_ofNat,
    scale_eq θ hθ,scale_eq θ hθ,scale_eq θ hθ] at he
  apply mul_left_cancel₀ (by norm_num : (19949:𝓞 K)^2 ≠ 0)
  linear_combination he

private theorem actual_integer (θ : 𝓞 K) (hθ : Rel θ) (n : ℤ) :
    actual θ hθ (scalar n)=n := by simp [actual,scalar]

private theorem norm_one (θ : 𝓞 K) (hθ : Rel θ) (i : Fin 4) :
    actual θ hθ (gen i)*actual θ hθ (inverse i)=1 := by
  have h := actual_mul θ hθ (a:=gen i) (b:=inverse i) (c:=scalar 1)
    (by fin_cases i <;> decide +kernel)
  simpa only [actual_integer,Int.cast_one] using h

def unitMarker (θ : 𝓞 K) (hθ : Rel θ) (i : Fin 4) : (𝓞 K)ˣ :=
  ⟨actual θ hθ (gen i),actual θ hθ (inverse i),norm_one θ hθ i,by rw [mul_comm,norm_one]⟩

def piTwo (θ : 𝓞 K) (hθ : Rel θ) : 𝓞 K := actual θ hθ atTwo

theorem pi_unit (θ : 𝓞 K) (hθ : Rel θ) :
    piTwo θ hθ ^ 4 * (unitMarker θ hθ 0 : 𝓞 K) = 2 := by
  change actual θ hθ atTwo ^ 4 * actual θ hθ (gen 0) = 2
  have h := actual_mul θ hθ (a:=atTwo) (b:=atTwo) (c:=piTwoSquare) (by decide +kernel)
  have k := actual_mul θ hθ (a:=piTwoSquare) (b:=piTwoSquare) (c:=fourth) (by decide +kernel)
  have m := actual_mul θ hθ (a:=fourth) (b:=gen 0) (c:=scalar 2) (by decide +kernel)
  rw [show actual θ hθ atTwo ^4=(actual θ hθ atTwo*actual θ hθ atTwo)*(actual θ hθ atTwo*actual θ hθ atTwo) by ring,h,k,m,actual_integer,Int.cast_ofNat]

theorem two_pi (θ : 𝓞 K) (hθ : Rel θ) :
    Associated (2 : 𝓞 K) ((piTwo θ hθ)^4) := by
  exact Associated.symm ⟨unitMarker θ hθ 0,pi_unit θ hθ⟩

end FctCubeSeven.C5.Octic

/-!
A certificate for the sixteen unit classes modulo signs and squares
in the octic for the fifth curve in Poonen, Schaefer and Stoll.
The dyadic images are separated from two additional local values.
-/
noncomputable section
namespace FctCubeSeven.C5.Octic

open NumberField
open FctCubeSeven.C5.Dyadic

variable {K : Type} [Field K] [NumberField K]

private def code (w : Row) : V := (w.a,w.b,w.c,w.d,w.e,w.f,w.g,w.h)

private theorem packed (w : Row) : Row.value t w = pack (code w) := by
  simp only [Row.value,pack,r,code,map_intCast]

private def rows (i : Fin 4) : Row :=
  match i.val with
  | 0 => ⟨-10406,-14079,-4556,19473,21518,-16105,-7723,-102338⟩
  | 1 => ⟨-356,-494,-158,677,745,-558,-268,-3548⟩
  | 2 => ⟨-33,-41,-15,58,64,-48,-23,-305⟩
  | _ => ⟨-103,-134,-41,180,199,-150,-72,-951⟩

private def encoded (i : Fin 4) := code (Row.scaled (rows i))

theorem map_row {θ : 𝓞 K} (hθ : Rel θ) (f : 𝓞 K →+* A)
    (hf : f θ=t) (w : Row) : f (Row.actual θ hθ w)=pack (code (Row.scaled w)) := by
  have hh : (19949 : A)=1 := by
    simpa only [map_ofNat,map_one] using congrArg r (show (19949 : R)=1 by decide +kernel)
  have he := congrArg f (Row.scale_eq θ hθ w)
  rw [Row.value_map,hf,packed,map_mul,map_ofNat,hh,one_mul] at he
  exact he.symm

private theorem images {θ : 𝓞 K} (hθ : Rel θ) (f : 𝓞 K →+* A)
    (hf : f θ=t) (i : Fin 4) : f (unitMarker θ hθ i : 𝓞 K)=pack (encoded i) := by
  have h : (unitMarker θ hθ i : 𝓞 K)=Row.actual θ hθ (rows i) := by
    fin_cases i <;> rfl
  rw [h,map_row hθ f hf]
  rfl

def sameVec (a b : V) : Bool := a == b

theorem same_eq {a b : V} (h : sameVec a b=true) : a=b := eq_of_beq h

private def delta : V := (1,0,0,0,1,0,1,0)
private def root : V := (1,1,0,1,0,1,0,0)

theorem negative_square : IsSquare (-1:A) := by
  refine ⟨pack root,?_⟩
  rw [←pack_mul,show mul root root=(-1,0,0,0,0,0,0,0) by apply same_eq;decide +kernel]
  simp [pack]

private theorem correction : pack (encoded 0)*(pack delta)^2=pack u0 := by
  rw [sq,←pack_mul,←pack_mul]
  exact congrArg pack (by apply same_eq;decide +kernel)

private def takeIf {M : Type} [One M] (b : Bool) (x : M) := if b then x else 1

private theorem omit_bit (u : V) (b : Bool) :
    pack (included u b) = takeIf b (pack u) := by
  cases b <;> simp [included,takeIf,pack]

abbrev Mask := Bool × Bool × Bool × Bool

def word {M : Type} [Monoid M] (f : Fin 4 → M) (a : Mask) :=
  takeIf a.1 (f 0)*takeIf a.2.1 (f 1)*takeIf a.2.2.1 (f 2)*takeIf a.2.2.2 (f 3)

omit [NumberField K] in
private theorem mapped_bit (f : 𝓞 K →+* A) (b : Bool) (u : (𝓞 K)ˣ) :
    f (takeIf (M:=(𝓞 K)ˣ) b u : 𝓞 K)=takeIf b (f (u:𝓞 K)) := by
  cases b <;> simp [takeIf]

private theorem mapped_word {θ : 𝓞 K} (hθ : Rel θ) (f : 𝓞 K →+* A)
    (hf : f θ=t) (a : Mask) :
    f (word (M:=(𝓞 K)ˣ) (unitMarker θ hθ) a : 𝓞 K)*(takeIf a.1 (pack delta))^2 =
      pack (included u0 a.1)*pack (included u1 a.2.1)*
      pack (included u2 a.2.2.1)*pack (included u3 a.2.2.2) := by
  have h : takeIf a.1 (pack (encoded 0))*(takeIf a.1 (pack delta))^2=takeIf a.1 (pack u0) := by
    cases a.1
    · simp [takeIf]
    · exact correction
  unfold word
  simp only [Units.val_mul,map_mul,mapped_bit,images hθ f hf,omit_bit]
  rw [show encoded 1=u1 by apply same_eq;decide +kernel,show encoded 2=u2 by apply same_eq;decide +kernel,
    show encoded 3=u3 by apply same_eq;decide +kernel,←h]
  ac_rfl

theorem separate {θ : 𝓞 K} (hθ : Rel θ) (f : 𝓞 K →+* A)
    (hf : f θ=t) (a : Mask) (b c : Bool)
    (h : IsSquare (f (word (M:=(𝓞 K)ˣ) (unitMarker θ hθ) a : 𝓞 K)*
      pack (included u4 b)*pack (included u5 c))) :
    a=(false,false,false,false) ∧ b=false ∧ c=false := by
  have hh := h.mul (IsSquare.sq (takeIf a.1 (pack delta)))
  have hs := independent a.1 a.2.1 a.2.2.1 a.2.2.2 b c
  rw [← mapped_word hθ f hf a] at hs
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hs (by convert hh using 1; ac_rfl)
  exact ⟨by simp [Prod.ext_iff,h0,h1,h2,h3],h4,h5⟩

section
variable {M : Type} [CommGroup M]

private theorem change_bit (a b : Bool) (x : M) :
    ∃ z : M, takeIf (a != b) x=takeIf a x*takeIf b x*z^2 := by
  cases a <;> cases b
  · exact ⟨1,by simp [takeIf]⟩
  · exact ⟨1,by simp [takeIf]⟩
  · exact ⟨1,by simp [takeIf]⟩
  · exact ⟨x⁻¹,by simp [takeIf,←sq,inv_pow]⟩

private def change (a b : Mask) : Mask :=
  (a.1 != b.1,a.2.1 != b.2.1,a.2.2.1 != b.2.2.1,a.2.2.2 != b.2.2.2)

private theorem change_word (f : Fin 4 → M) (a b : Mask) :
    ∃ z : M, word f (change a b)=word f a*word f b*z^2 := by
  obtain ⟨z0,h0⟩ := change_bit a.1 b.1 (f 0)
  obtain ⟨z1,h1⟩ := change_bit a.2.1 b.2.1 (f 1)
  obtain ⟨z2,h2⟩ := change_bit a.2.2.1 b.2.2.1 (f 2)
  obtain ⟨z3,h3⟩ := change_bit a.2.2.2 b.2.2.2 (f 3)
  refine ⟨z0*z1*z2*z3,?_⟩
  dsimp only [word,change]
  rw [h0,h1,h2,h3,mul_pow,mul_pow,mul_pow]
  ac_rfl

variable [HasDistribNeg M]

private theorem signed {a b c x y : M}
    (ha : a=c*x^2 ∨ a= -c*x^2) (hb : b=c*y^2 ∨ b= -c*y^2) :
    ∃ z : M, a*b=z^2 ∨ a*b= -(z^2) := by
  refine ⟨c*x*y,?_⟩
  rw [mul_pow,mul_pow,sq c]
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    (try simp only [neg_mul,mul_neg,neg_neg]) <;> first | left; ac_rfl | right; congr 1; ac_rfl

private theorem signed_back {a b : M} (h : ∃ z : M, a*b=z^2 ∨ a*b= -(z^2)) :
    ∃ z : M, a=b*z^2 ∨ a= -b*z^2 := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z/b,?_⟩
  have he : b*(z/b)^2*b=z^2 := by
    rw [div_eq_mul_inv,mul_pow,inv_pow]
    calc
      _ = z^2*(b^2*(b^2)⁻¹) := by rw [sq b]; ac_rfl
      _ = _ := by rw [mul_inv_cancel,mul_one]
  rcases hz with hz|hz
  · exact Or.inl (mul_right_cancel (hz.trans he.symm))
  · right
    apply mul_right_cancel (b:=b)
    rw [neg_mul,neg_mul,he,hz]

end

private theorem distinct {θ : 𝓞 K} (hθ : Rel θ) (f : 𝓞 K →+* A)
    (hf : f θ=t) {a b : Mask}
    (h : ∃ z : (𝓞 K)ˣ, word (unitMarker θ hθ) a*word (unitMarker θ hθ) b=z^2 ∨
      word (unitMarker θ hθ) a*word (unitMarker θ hθ) b= -(z^2)) : a=b := by
  obtain ⟨z,hz⟩ := h
  have hs : IsSquare (f (word (M:=(𝓞 K)ˣ) (unitMarker θ hθ) (change a b) : 𝓞 K)) := by
    obtain ⟨x,hx⟩ := change_word (unitMarker θ hθ) a b
    rw [hx]
    rcases hz with hz|hz
    · rw [hz,Units.val_mul,map_mul,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,map_pow,map_pow]
      exact (IsSquare.sq _).mul (IsSquare.sq _)
    · rw [hz,Units.val_mul,map_mul,Units.val_neg,Units.val_pow_eq_pow_val,
        Units.val_pow_eq_pow_val,map_neg,map_pow,map_pow,←neg_one_mul]
      exact (negative_square.mul (IsSquare.sq _)).mul (IsSquare.sq _)
  have hi := separate hθ f hf (change a b) false false (by simpa [omit_bit,takeIf] using hs)
  simpa [Prod.ext_iff,change] using hi.1

theorem enumerate_units {θ : 𝓞 K} (hθ : Rel θ) (f : 𝓞 K →+* A)
    (hf : f θ=t) (cov : ∃ u : Fin 16 → (𝓞 K)ˣ, ∀ v : (𝓞 K)ˣ,
      ∃ i : Fin 16, ∃ y : (𝓞 K)ˣ, v=u i*y^2 ∨ v= -u i*y^2)
    (v : (𝓞 K)ˣ) : ∃ a : Mask, ∃ z : (𝓞 K)ˣ,
    v=word (unitMarker θ hθ) a*z^2 ∨ v= -word (unitMarker θ hθ) a*z^2 := by
  obtain ⟨u,hu⟩ := cov
  choose τ y hy using (fun a : Mask => hu (word (unitMarker θ hθ) a))
  have ht : Function.Injective τ := by
    intro a b he
    have ha := hy a
    rw [he] at ha
    exact distinct hθ f hf (signed ha (hy b))
  have hs := ((Fintype.bijective_iff_injective_and_card τ).mpr
    ⟨ht,by simp [Mask,Fintype.card_prod]⟩).2
  obtain ⟨i,z,hz⟩ := hu v
  obtain ⟨a,rfl⟩ := hs i
  exact ⟨a,signed_back (signed hz (hy a))⟩

end FctCubeSeven.C5.Octic

/-!
Two genuine dyadic points and the normalized values of the octic
cubic on C5 in section eleven of Poonen, Schaefer and Stoll.
The coefficient vector comes from solving the six equations
of tangency at a flex triangle. The base point is the second
coordinate point. All identities below are integral.
-/
noncomputable section
namespace FctCubeSeven.C5.Octic

open NumberField
open FctCubeSeven.C5.Dyadic

variable {K S : Type} [Field K] [NumberField K] [CommRing S]

def coefficients (n : ℕ) : Row :=
  match n with
  | 1 => ⟨-1773,-2466,-789,3378,3718,-2784,-1337,-17703⟩
  | 2 => ⟨958,1333,432,-1834,-2019,1512,726,9614⟩
  | 3 => ⟨5130,7125,2280,-9762,-10745,8046,3864,51162⟩
  | 4 => ⟨18,0,0,0,0,0,0,0⟩
  | 5 => ⟨-6494,-9005,-2880,12338,13581,-10170,-4884,-64666⟩
  | 6 => ⟨4411,6145,1965,-8416,-9263,6936,3331,44105⟩
  | 7 => ⟨-1122,-1566,-504,2148,2364,-1770,-850,-11256⟩
  | _ => Row.scalar 0

def cubicValue (a : ℕ → S) (x y z : S) :=
  a 1*(x^2*(y+z)+3*x*z^2)+a 2*(x*y*(y+z))+a 3*(x*z*(y+z))+
  a 4*y^3+a 5*y^2*z+a 6*y*z^2+a 7*z^3

def cubic (θ : 𝓞 K) (hθ : Rel θ) (ι : 𝓞 K →+* S) :=
  cubicValue (fun n => ι (Row.actual θ hθ (coefficients n)))

theorem cubic_base (θ : 𝓞 K) (hθ : Rel θ) (ι : 𝓞 K →+* S) :
    cubic θ hθ ι 0 1 0=18 := by
  simp [cubic,cubicValue,coefficients,Row.actual,map_ofNat]

private def curveResidue (s : Bool) : Row :=
  if s then ⟨1461,1944,639,-2700,-2987,2234,1071,14199⟩
  else ⟨12481,17212,5568,-23698,-26090,19532,9378,124199⟩

private def center (s : Bool) : Row :=
  if s then ⟨370,394,66,-496,-554,420,202,2642⟩
  else ⟨-34672,-48106,-15504,66052,72706,-54444,-26144,-346196⟩

def signBit (s : Bool) : S := if s then 1 else -1

private theorem center_mul (θ : 𝓞 K) (hθ : Rel θ) (s : Bool) :
    Row.actual θ hθ (center s)=2*piTwo θ hθ*Row.actual θ hθ (curveResidue s) := by
  let w : Row := ⟨212,272,80,-366,-404,304,146,1928⟩
  have hw : 2*piTwo θ hθ=Row.actual θ hθ w := by
    change 2*Row.actual θ hθ ⟨106,136,40,-183,-202,152,73,964⟩=_
    norm_num [Row.actual,w]
    ring
  rw [hw]
  exact (actual_mul θ hθ (by cases s <;> decide +kernel)).symm

set_option maxHeartbeats 2000000 in
private theorem center_eq (θ : 𝓞 K) (hθ : Rel θ) (s : Bool) :
    cubic θ hθ (RingHom.id (𝓞 K)) (signBit s) 1 3=Row.actual θ hθ (center s) := by
  cases s <;> norm_num [cubic,cubicValue,Row.actual,signBit,coefficients,center] <;> ring

private theorem at_three (θ : 𝓞 K) (hθ : Rel θ) (ι : 𝓞 K →+* S) (s : Bool) :
    cubic θ hθ ι (signBit s) 1 3=2*ι (piTwo θ hθ)*ι (Row.actual θ hθ (curveResidue s)) := by
  have h := congrArg ι ((center_eq θ hθ s).trans (center_mul θ hθ s))
  cases s <;> simpa only [cubic,cubicValue,RingHom.id_apply,signBit,ite_true,ite_false,
    Bool.false_eq_true,map_add,map_mul,map_pow,map_one,map_neg,map_ofNat] using h

private theorem increment (a : ℕ → S) (x w : S) :
    ∃ h : S, cubicValue a x 1 (3+16*w)=cubicValue a x 1 3+16*h := by
  let z := 3+16*w
  refine ⟨w*(a 1*x^2+a 2*x+a 3*x+a 5+(3*a 1*x+a 3*x+a 6)*(z+3)+a 7*(z^2+3*z+9)),?_⟩
  unfold cubicValue z
  ring

theorem normalized (θ : 𝓞 K) (hθ : Rel θ) (ι : 𝓞 K →+* S)
    (e : S →+* A) (hf : e (ι θ)=t) (s : Bool) (w : S) :
    ∃ c : S, cubic θ hθ ι (signBit s) 1 (3+16*w)=2*ι (piTwo θ hθ)*c ∧
      e c=pack (if s then u4 else u5) := by
  have ho : ι (piTwo θ hθ)^4*ι (unitMarker θ hθ 0 : 𝓞 K)=2 := by
    simpa only [map_pow,map_mul,map_ofNat] using congrArg ι (pi_unit θ hθ)
  obtain ⟨k,hk⟩ := increment (fun n => ι (Row.actual θ hθ (coefficients n))) (signBit s) w
  change cubic θ hθ ι (signBit s) 1 _=cubic θ hθ ι (signBit s) 1 3+16*k at hk
  let m := ι (piTwo θ hθ)^3*ι (unitMarker θ hθ 0 : 𝓞 K)*k
  refine ⟨ι (Row.actual θ hθ (curveResidue s))+4*m,?_,?_⟩
  · rw [hk,at_three]
    unfold m
    linear_combination -8*k*ho
  · have h4 : (4:A)=0 := by
      simpa only [map_ofNat,map_zero] using congrArg r (show (4:R)=0 by decide +kernel)
    rw [map_add,map_mul,map_ofNat,h4,zero_mul,add_zero]
    change (e.comp ι) (Row.actual θ hθ (curveResidue s))=_
    rw [map_row hθ _ hf]
    exact congrArg pack (by apply same_eq;cases s <;> decide +kernel)

section
open Polynomial

private theorem hensel (a b c : ℤ) (hb : ¬ (2:ℤ)∣b) (hc : (2:ℤ)∣a+b+c) :
    ∃ w : ℤ_[2], (a:ℤ_[2])*w^2+b*w+c=0 := by
  let f : Polynomial ℤ := C a*X^2+C b*X+C c
  have he : f.aeval (1:ℤ_[2])=(a:ℤ_[2])+b+c := by simp [f]
  have hd : f.derivative.aeval (1:ℤ_[2])=(2:ℤ_[2])*a+b := by
    simp [f,derivative_mul,derivative_pow,map_ofNat]
    ring
  have hm : ‖f.aeval (1:ℤ_[2])‖<‖f.derivative.aeval (1:ℤ_[2])‖^2 := by
    have ht : ‖((2*a+b:ℤ):ℤ_[2])‖=1 := by
      apply le_antisymm (PadicInt.norm_le_one _)
      exact le_of_not_gt fun h => hb ((dvd_add_right (dvd_mul_right (2:ℤ) a)).mp
        ((PadicInt.norm_int_lt_one_iff_dvd _).mp h))
    push_cast at ht
    rw [he,hd,ht,one_pow,←Int.cast_add,←Int.cast_add]
    exact (PadicInt.norm_int_lt_one_iff_dvd _).mpr hc
  obtain ⟨w,hw,_⟩ := hensels_lemma hm
  exact ⟨w,by simpa [f] using hw⟩

end

theorem local_pts (s : Bool) :
    ∃ w : ℤ_[2], Two.F (signBit s) 1 (3+16*w)=0 := by
  cases s
  · obtain ⟨w,hw⟩ := hensel (-24) 1 1 (by decide) (by decide)
    norm_num at hw
    refine ⟨w,?_⟩
    simp only [signBit,Bool.false_eq_true,ite_false,Two.F,Two.A,Two.B,Two.D]
    linear_combination 32*hw
  · obtain ⟨w,hw⟩ := hensel 32 11 1 (by decide) (by decide)
    norm_num at hw
    refine ⟨w,?_⟩
    simp only [signBit,ite_true,Two.F,Two.A,Two.B,Two.D]
    linear_combination -32*(8*w+1)*hw

end FctCubeSeven.C5.Octic

/-!
Odd support elimination in the octic descent for curve five in
Poonen, Schaefer and Stoll, section eleven. The two ramified
decompositions use explicit products in the integral lattice.
All coordinates found via PARI are verified by the kernel.
-/

noncomputable section
namespace FctCubeSeven.C5.Octic

open NumberField Row

variable {K : Type} [Field K] [NumberField K]

namespace Support

private def nn : 𝓞 K →* ℕ := Int.natAbsHom.toMonoidHom.comp (Algebra.norm ℤ)

private theorem nn_one {u : 𝓞 K} (h : nn u = 1) : IsUnit u := by
  change (Algebra.norm ℤ u).natAbs = 1 at h
  rw [← Ideal.absNorm_span_singleton, Ideal.absNorm_eq_one_iff,
    Ideal.span_singleton_eq_top] at h
  exact h

private theorem nn_cast (P : PowerBasis ℚ K) (hd : P.dim = 8) (p : ℕ) :
    nn (p : 𝓞 K) = p ^ 8 := by
  have h : Algebra.norm ℤ (p : 𝓞 K) = (p : ℤ)^8 := by
    apply (Int.cast_injective (α := ℚ))
    rw [Algebra.coe_norm_int]
    change Algebra.norm ℚ (algebraMap (𝓞 K) K (p : 𝓞 K)) = _
    rw [map_natCast, Algebra.norm_natCast, P.finrank.trans hd, Int.cast_pow,
      Int.cast_natCast]
  change (Algebra.norm ℤ (p : 𝓞 K)).natAbs = _
  rw [h, Int.natAbs_pow, Int.natAbs_natCast]

omit [NumberField K] in
private theorem nn_assoc {x y : 𝓞 K} (h : Associated x y) : nn x = nn y :=
  Nat.dvd_antisymm (map_dvd nn h.dvd) (map_dvd nn h.symm.dvd)

private theorem exact_assoc {x y : 𝓞 K} (h : x ∣ y) (hn : nn x = nn y) (hx : nn y ≠ 0) :
    Associated x y := by
  obtain ⟨z, rfl⟩ := h
  rw [map_mul] at hn
  have he : nn z = 1 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < nn x by rw [hn, ← map_mul]; omega)
    rw [mul_one, ← hn]
  obtain ⟨u, hu⟩ := nn_one he
  exact ⟨u, by rw [hu]⟩

private theorem ramified_norm (P : PowerBasis ℚ K) (hd : P.dim = 8)
    (p : ℕ) (hpr : p.Prime) {a b : 𝓞 K}
    (hx : Associated (a^7*b) (p:𝓞 K)) (hb : nn b < p^8) :
    nn (a*b) = p^2 := by
  have h := nn_assoc hx
  rw [map_mul, map_pow, nn_cast P hd] at h
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hpr).mp
    (show nn a ∣ p^8 by rw [← h]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hpr).mp
    (show nn b ∣ p^8 by rw [← h]; exact dvd_mul_left _ _)
  rw [hi, hj, ← pow_mul, ← pow_add] at h
  have he := pow_right_injective₀ hpr.pos hpr.ne_one h
  rw [hj] at hb
  have hj8 : j < 8 := (pow_lt_pow_iff_right₀ hpr.one_lt).mp hb
  rw [map_mul, hi, hj, ← pow_add, show i+j=2 by omega]

private theorem nn_small (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K)
    (hp : P.gen = (θ : K)) (hd : P.dim = 8)
    (j : ℤ) (p : ℕ) (hj : 0 < (testNorm j).natAbs ∧ (testNorm j).natAbs < p^8)
    (b : 𝓞 K) (hb : b ∣ value θ (testRow j)) : nn b < p^8 := by
  have hv := map_dvd nn hb
  change nn b ∣ (Algebra.norm ℤ (value θ (testRow j))).natAbs at hv
  rw [test_norm θ hθ P hp hd] at hv
  exact (Nat.le_of_dvd hj.1 hv).trans_lt hj.2

private def at3A : Row := ⟨-88,-113,-34,153,169,-127,-61,-806⟩
private def at3B : Row := ⟨15,24,8,-33,-36,27,13,172⟩
private def at3A2 : Row := ⟨1212,1578,478,-2134,-2355,1770,850,11232⟩
private def at3A4 : Row := ⟨220777,287380,86820,-388360,-428429,322084,154660,2043794⟩
private def at3A6 : Row := ⟨41172957,53597916,16199160,-72445212,-79925682,60083160,28851598,381270006⟩
private def at3A7 : Row := ⟨-560008742,-729016127,-220339284,985360247,1087102959,-817217109,-392422857,-5185805470⟩
private def at3D : Row := ⟨832477767,1083707742,327533394,-1464759045,-1615995888,1214809698,583343943,7708796100⟩
private def at3E : Row := ⟨-48958039,-66219091,-21431366,91597428,101221152,-75758009,-36328357,-481394808⟩
private def at3G : Row := ⟨277492589,361235914,109177798,-488253015,-538665296,404936566,194447981,2569598700⟩
private def at3L : Row := ⟨243,336,108,-462,-509,381,183,2423⟩

private theorem data3 (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K)
    (hp : P.gen = (θ : K)) (hd : P.dim = 8) :
    ∃ a b : 𝓞 K, Associated (a^7*b) (3:𝓞 K) ∧ nn (a*b) = 3^2 := by
  let a := actual θ hθ at3A
  let b := actual θ hθ at3B
  have h2 := actual_mul θ hθ (a := at3A) (b := at3A)
    (c := at3A2) (by decide +kernel)
  have h3 := actual_mul θ hθ (a := at3A2) (b := at3A2)
    (c := at3A4) (by decide +kernel)
  have h4 := actual_mul θ hθ (a := at3A4) (b := at3A2)
    (c := at3A6) (by decide +kernel)
  have h5 := actual_mul θ hθ (a := at3A6) (b := at3A)
    (c := at3A7) (by decide +kernel)
  have h6 := actual_mul θ hθ (a := at3A7) (b := at3B)
    (c := at3D) (by decide +kernel)
  have h10 := actual_mul θ hθ (a := at3D) (b := at3E)
    (c := scalar 3) (by decide +kernel)
  have h11 := actual_mul θ hθ (a := at3E) (b := at3G)
    (c := scalar 1) (by decide +kernel)
  have h12 := actual_mul θ hθ (a := at3B) (b := at3L)
    (c := testRow (-1)) (by decide +kernel)
  have hu : IsUnit (actual θ hθ at3E) := by
    refine isUnit_of_dvd_unit ⟨actual θ hθ at3G, ?_⟩ isUnit_one
    rw [h11]
    simp [scalar, actual]
  have ha : Associated (a^7*b) (3:𝓞 K) := by
    refine ⟨hu.unit, ?_⟩
    rw [hu.unit_spec]
    have he : a^7*b = actual θ hθ at3D := by
      rw [show a^7 = (a*a*(a*a))*(a*a)*a by ring]
      unfold a b
      rw [h2,h3,h4,h5,h6]
    rw [he,h10]
    simp [actual,scalar]
  refine ⟨a,b,ha,ramified_norm P hd 3 (by decide) ha ?_⟩
  apply nn_small θ hθ P hp hd (-1) 3 (by decide +kernel)
  refine ⟨actual θ hθ at3L, ?_⟩
  rw [show value θ (testRow (-1)) = actual θ hθ (testRow (-1)) by
    norm_num [testRow, value, actual]]
  exact h12.symm

private def at7A : Row := ⟨16,24,8,-33,-36,27,13,172⟩
private def at7B : Row := ⟨-67,-89,-26,121,133,-100,-48,-637⟩
private def at7A2 : Row := ⟨-597,-804,-261,1114,1232,-922,-442,-5858⟩
private def at7A4 : Row := ⟨-208315,-281760,-91190,389744,430693,-322348,-154576,-2048320⟩
private def at7A6 : Row := ⟨-61194279,-82769326,-26787633,114490412,126519537,-94692330,-45407949,-601710494⟩
private def at7A7 : Row := ⟨-1048858107,-1418650135,-459134827,1962343422,2168520310,-1623008158,-778283430,-10313201065⟩
private def at7D : Row := ⟨-2227316,-3012597,-975002,4167163,4604992,-3446562,-1652735,-21900746⟩
private def at7E : Row := ⟨4609,6028,1831,-8159,-9000,6764,3248,42928⟩
private def at7G : Row := ⟨-318188,-430371,-139286,595309,657856,-492366,-236105,-3128678⟩
private def at7L : Row := ⟨628,852,277,-1180,-1304,976,468,6202⟩

private theorem data7 (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K)
    (hp : P.gen = (θ : K)) (hd : P.dim = 8) :
    ∃ a b : 𝓞 K, Associated (a^7*b) (7:𝓞 K) ∧ nn (a*b) = 7^2 := by
  let a := actual θ hθ at7A
  let b := actual θ hθ at7B
  have h2 := actual_mul θ hθ (a := at7A) (b := at7A)
    (c := at7A2) (by decide +kernel)
  have h3 := actual_mul θ hθ (a := at7A2) (b := at7A2)
    (c := at7A4) (by decide +kernel)
  have h4 := actual_mul θ hθ (a := at7A4) (b := at7A2)
    (c := at7A6) (by decide +kernel)
  have h5 := actual_mul θ hθ (a := at7A6) (b := at7A)
    (c := at7A7) (by decide +kernel)
  have h6 := actual_mul θ hθ (a := at7A7) (b := at7B)
    (c := at7D) (by decide +kernel)
  have h10 := actual_mul θ hθ (a := at7D) (b := at7E)
    (c := scalar 7) (by decide +kernel)
  have h11 := actual_mul θ hθ (a := at7E) (b := at7G)
    (c := scalar 1) (by decide +kernel)
  have h12 := actual_mul θ hθ (a := at7B) (b := at7L)
    (c := testRow 2) (by decide +kernel)
  have hu : IsUnit (actual θ hθ at7E) := by
    refine isUnit_of_dvd_unit ⟨actual θ hθ at7G, ?_⟩ isUnit_one
    rw [h11]
    simp [scalar, actual]
  have ha : Associated (a^7*b) (7:𝓞 K) := by
    refine ⟨hu.unit, ?_⟩
    rw [hu.unit_spec]
    have he : a^7*b = actual θ hθ at7D := by
      rw [show a^7 = (a*a*(a*a))*(a*a)*a by ring]
      unfold a b
      rw [h2,h3,h4,h5,h6]
    rw [he,h10]
    simp [actual,scalar]
  refine ⟨a,b,ha,ramified_norm P hd 7 (by decide) ha ?_⟩
  apply nn_small θ hθ P hp hd 2 7 (by decide +kernel)
  refine ⟨actual θ hθ at7L, ?_⟩
  rw [show value θ (testRow 2) = actual θ hθ (testRow 2) by
    norm_num [testRow, value, actual]]
  exact h12.symm

private theorem supported {R : Type} [CommMonoidWithZero R] [Nontrivial R]
    [UniqueFactorizationMonoid R] {d m : R} (hs : Squarefree d)
    (hp : ∀ p : R, Prime p → p ∣ d → p ∣ m) : d ∣ m := by
  induction d using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hs.ne_zero rfl).elim
  | h₂ u hu => exact hu.dvd
  | h₃ x p _ hq ih =>
    obtain ⟨hc, -, hx⟩ := squarefree_mul_iff.mp hs
    exact hc.mul_dvd (hp p hq (dvd_mul_right p x))
      (ih hx fun z hz hzx => hp z hz (dvd_mul_of_dvd_right hzx p))

private theorem square_part {R : Type} [CommMonoidWithZero R] [Nontrivial R]
    [UniqueFactorizationMonoid R] {α m : R} (hα : α ≠ 0)
    (hv : ∀ p : R, Prime p → ¬ p ∣ m → Even (multiplicity p α)) :
    ∃ y d : R, y^2*d=α ∧ Squarefree d ∧ d ∣ m := by
  obtain ⟨y, d, rfl, hs⟩ := exists_sq_mul_squarefree α
  refine ⟨y,d,rfl,hs,supported hs ?_⟩
  intro p hp hd
  by_contra hm
  have hi := hv p hp hm
  have he : multiplicity p d = 1 := by
    apply multiplicity_eq_of_dvd_of_not_dvd (by simpa using hd : p^1 ∣ d)
    rw [show 1+1 = (2:ℕ) by decide, sq]
    exact fun h => hp.not_isUnit (hs p h)
  rw [multiplicity_mul hp (.of_prime_left hp hα), multiplicity_pow hp, he] at hi
  obtain ⟨z,hz⟩ := hi
  omega

private theorem norm_choices {x y z : ℕ} (hx : x ∣ 2^2) (hy : y ∣ 3^2) (hz : z ∣ 7^2)
    (h : IsSquare (x*(y*z))) :
    (x=1 ∨ x=4) ∧ (y=1 ∨ y=9) ∧ (z=1 ∨ z=49) := by
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hx
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hy
  obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7)).mp hz
  have tab : ∀ i j k : Fin 3, let n := 2^i.val*(3^j.val*7^k.val);
      (Nat.sqrt n)^2=n → (2^i.val=1 ∨ 2^i.val=4) ∧
      (3^j.val=1 ∨ 3^j.val=9) ∧ (7^k.val=1 ∨ 7^k.val=49) := by decide +kernel
  apply tab ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ ⟨k, Nat.lt_succ_of_le hk⟩
  obtain ⟨u,hu⟩ := h.exists_sq
  change Nat.sqrt (2^i*(3^j*7^k)) ^ 2 = _
  rw [hu,Nat.sqrt_eq']

private theorem odd_choice (p : ℕ) (hp : 0 < p) {a b x : 𝓞 K}
    (hx : Associated (a^7*b) (p:𝓞 K)) (hn : nn (a*b) = p^2)
    (h : x ∣ a*b) (he : nn x = 1 ∨ nn x = p^2) :
    ∃ d : ℕ, ∃ z : 𝓞 K, (d=1 ∨ d=p) ∧ Associated (z^2) ((d:𝓞 K)*x) := by
  rcases he with h1|h1
  · exact ⟨1,1,Or.inl rfl, by simpa using (associated_one_iff_isUnit.mpr (nn_one h1)).symm⟩
  have h2 := exact_assoc h (h1.trans hn.symm) (by rw [hn]; positivity)
  refine ⟨p,a^4*b,Or.inr rfl,?_⟩
  rw [show (a^4*b)^2 = a^7*b*(a*b) by ring]
  exact hx.mul_mul h2.symm

omit [NumberField K] in
private theorem odd_dvd (p : ℕ) {a b : 𝓞 K} (h : Associated (a^7*b) (p:𝓞 K)) :
    (p:𝓞 K) ∣ (a*b)^7 := by
  rw [mul_pow]
  exact h.symm.dvd.trans (mul_dvd_mul (dvd_refl _) (dvd_pow_self _ (by decide)))

private theorem norm_pi (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K) (hd : P.dim=8) :
    nn (piTwo θ hθ) = 4 := by
  apply (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (4:ℕ)≠0)).mp
  have h := nn_assoc (two_pi θ hθ).symm
  rw [map_pow,show (2:𝓞 K) = ((2 : ℕ) : 𝓞 K) by norm_num, nn_cast P hd] at h
  exact h.trans (by decide)

end Support

open Support

set_option maxHeartbeats 1500000 in
theorem square_classes (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K)
    (hp : P.gen = (θ:K)) (hd : P.dim = 8) [IsPrincipalIdealRing (𝓞 K)]
    (α : 𝓞 K) (hα : α ≠ 0) (hn : IsSquare (Algebra.norm ℤ α).natAbs)
    (hv : ∀ p : 𝓞 K, Prime p → ¬ p ∣ (42 : 𝓞 K) → Even (multiplicity p α)) :
    ∃ d : ℕ, ∃ y : 𝓞 K, ∃ u : (𝓞 K)ˣ, ∃ e : Fin 2,
      (d:𝓞 K)*α = y^2 * (u : 𝓞 K) * (piTwo θ hθ)^e.val ∧
      (d=1 ∨ d=3 ∨ d=7 ∨ d=21) := by
  obtain ⟨a,b,h3,n3⟩ := data3 θ hθ P hp hd
  obtain ⟨c,d,h7,n7⟩ := data7 θ hθ P hp hd
  have n2 := norm_pi θ hθ P hd
  obtain ⟨y,m,rfl,hs,hm⟩ := square_part hα hv
  have hh : (42:𝓞 K) ∣ (piTwo θ hθ*(a*b*(c*d)))^7 := by
    rw [mul_pow,mul_pow (a*b),show (42:𝓞 K)=2*(((3:ℕ):𝓞 K)*((7:ℕ):𝓞 K)) by norm_num]
    exact mul_dvd_mul ((two_pi θ hθ).dvd.trans (pow_dvd_pow _ (by decide)))
      (mul_dvd_mul (odd_dvd 3 h3) (odd_dvd 7 h7))
  have hm' := hs.isRadical 7 _ (hm.trans hh)
  obtain ⟨x,w,hx,hw,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hm'
  obtain ⟨j,k,hj,hk,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hw
  change IsSquare (nn (y^2*(x*(j*k)))) at hn
  rw [map_mul,map_pow,mul_comm] at hn
  have hy := left_ne_zero_of_mul hα
  have hnz : nn (y^2) ≠ 0 := Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hy)
  rw [map_pow] at hnz
  have hn' := IsSquare.of_mul_right hnz hn ((isSquare_iff_exists_sq _).2 ⟨_,rfl⟩)
  rw [map_mul,map_mul] at hn'
  obtain ⟨fx,fj,fk⟩ := norm_choices ((map_dvd nn hx).trans (dvd_of_eq n2))
    ((map_dvd nn hj).trans (dvd_of_eq n3)) ((map_dvd nn hk).trans (dvd_of_eq n7)) hn'
  obtain ⟨e,he⟩ : ∃ e : Fin 2, Associated ((piTwo θ hθ)^e.val) x := by
    rcases fx with fx|fx
    · exact ⟨0,by simpa using (associated_one_iff_isUnit.mpr (nn_one fx)).symm⟩
    · exact ⟨1,by simpa using (exact_assoc hx (fx.trans n2.symm) (by rw [n2]; decide)).symm⟩
  obtain ⟨l,z,hl,hz⟩ := odd_choice 3 (by decide) h3 n3 hj fj
  obtain ⟨r,t,hr,ht⟩ := odd_choice 7 (by decide) h7 n7 hk fk
  obtain ⟨u,hu⟩ := (he.mul_mul (hz.mul_mul ht)).mul_left (y^2)
  refine ⟨l*r,y*z*t,u,e,?_,?_⟩
  · rw [Nat.cast_mul]
    linear_combination -hu
  · rcases hl with rfl|rfl <;> rcases hr with rfl|rfl <;> decide

end FctCubeSeven.C5.Octic

/-!
The single dyadic place of the octic of Poonen, Schaefer and Stoll.
We realize the integral completion by base change. The norm of the
specified uniformizer is four, and the defining octic has no roots
over the residue field of cardinality two. Thus every maximal ideal
is generated by that uniformizer. Krull intersection gives the
valuation factorization even before the domain property is known.
-/

noncomputable section
namespace FctCubeSeven.C5.Octic

open NumberField IsLocalRing
open scoped TensorProduct

namespace Completion

variable {K : Type} [Field K] [NumberField K]

private theorem abs_norm (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K) (hd : P.dim = 8) :
    Ideal.absNorm (Ideal.span {piTwo θ hθ}) = 4 := by
  have hh : (Ideal.span {piTwo θ hθ}) ^ 4 = Ideal.span {(2:𝓞 K)} := by
    rw [Ideal.span_singleton_pow]
    exact Ideal.span_singleton_eq_span_singleton.mpr (two_pi θ hθ).symm
  have h := congrArg Ideal.absNorm hh
  rw [map_pow] at h
  apply (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (4:ℕ)≠0)).mp
  have ha : Algebra.norm ℤ (2:𝓞 K) = 256 := by
    apply Int.cast_injective (α:=ℚ)
    rw [Algebra.coe_norm_int]
    change Algebra.norm ℚ (algebraMap (𝓞 K) K 2) = _
    rw [map_ofNat]
    have ht := Algebra.norm_natCast (R:=ℚ) (S:=K) 2
    norm_num [P.finrank.trans hd] at ht ⊢
    exact ht
  rw [h,Ideal.absNorm_span_singleton,ha]
  decide

private theorem unique (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K) (hd : P.dim = 8)
    (J : Ideal (𝓞 K)) (hJ : J.IsPrime) (h2 : (2:𝓞 K) ∈ J) :
    J = Ideal.span {piTwo θ hθ} := by
  classical
  have hj : J ≠ ⊥ := by rintro rfl; norm_num at h2
  have hp : piTwo θ hθ ∈ J := hJ.mem_of_pow_mem 4
    (Ideal.mem_of_dvd J (two_pi θ hθ).dvd h2)
  have hle := (Ideal.span_singleton_le_iff_mem _).mpr hp
  have h4 := abs_norm θ hθ P hd
  have hn := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [h4] at hn
  have h1 : J.absNorm ≠ 1 := fun he => hJ.ne_top (Ideal.absNorm_eq_one_iff.mp he)
  have hden : J.absNorm ≠ 2 := by
    intro he
    have hmax := hJ.isMaximal hj
    let _ := Ideal.Quotient.field J
    have hfin := Ring.HasFiniteQuotients.finiteQuotient hj
    let _ := Fintype.ofFinite (𝓞 K ⧸ J)
    rw [Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card] at he
    let g := Ideal.Quotient.mk J
    have hz : (2:𝓞 K ⧸ J) = 0 := by
      rw [← map_ofNat g]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr h2
    have hb := FiniteField.pow_card (g θ)
    rw [he] at hb
    have hx := hθ.map g
    unfold Rel at hx
    apply one_ne_zero (α:=𝓞 K ⧸ J)
    have hm : g θ*(g θ - 1) = 0 := by linear_combination hb
    rcases mul_eq_zero.mp hm with h|h
    · rw [h] at hx
      linear_combination hx + 62 * hz
    · rw [sub_eq_zero.mp h] at hx
      linear_combination hx + 44 * hz
  have hnr : J.absNorm = 4 := by
    obtain ⟨j,hj',he⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2) (m := 2)).mp hn
    interval_cases j
    · exact (h1 he).elim
    · exact (hden he).elim
    · exact he
  obtain ⟨L,hL⟩ := Ideal.dvd_iff_le.mpr hle
  rw [hL,map_mul,hnr] at h4
  have : L = ⊤ := Ideal.absNorm_eq_one_iff.mp (by omega)
  rw [hL,this,Ideal.mul_top]

private theorem two_mem {S : Type} [CommRing S] [Algebra ℤ_[2] S] [Module.Finite ℤ_[2] S]
    (J : Ideal S) [J.IsMaximal] : (2:S) ∈ J := by
  have hmax : (J.under ℤ_[2]).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal J
  have hx : (2:ℤ_[2]) ∈ J.under ℤ_[2] := by
    rw [IsLocalRing.eq_maximalIdeal hmax, PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span (by simp)
  change algebraMap ℤ_[2] S 2 ∈ J at hx
  rwa [map_ofNat] at hx

private theorem rigid (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K) (hd : P.dim = 8)
    {S : Type} [CommRing S] [Algebra ℤ_[2] S] [Module.Finite ℤ_[2] S]
    (i : 𝓞 K →+* S) (hred : ∀ x : S, ∃ a : 𝓞 K, (2:S) ∣ x - i a)
    (J : Ideal S) [hJ : J.IsMaximal] :
    J = Ideal.span {i (piTwo θ hθ)} := by
  have he := two_mem J
  have hp : (2:𝓞 K) ∈ J.comap i := by
    change i 2 ∈ J
    rwa [map_ofNat]
  have hu := unique θ hθ P hd _ (hJ.isPrime.comap i) hp
  have hdv : i (piTwo θ hθ) ∣ (2:S) := by
    have h := map_dvd i ((dvd_pow_self _ (by decide : (4:ℕ) ≠ 0)).trans
      (two_pi θ hθ).symm.dvd)
    rwa [map_ofNat] at h
  apply le_antisymm
  · intro x hx
    obtain ⟨a,ha⟩ := hred x
    have hr := Ideal.mem_of_dvd J ha he
    have hy : a ∈ J.comap i := by
      change i a ∈ J
      simpa using J.sub_mem hx hr
    rw [hu,Ideal.mem_span_singleton] at hy
    rw [Ideal.mem_span_singleton]
    exact (dvd_sub_left (map_dvd i hy)).mp (hdv.trans ha)
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    change piTwo θ hθ ∈ J.comap i
    rw [hu,Ideal.mem_span_singleton]

private theorem factor {S : Type} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    (π : S) (he : maximalIdeal S = Ideal.span {π}) {x : S} (hx : x ≠ 0) :
    ∃ n : ℕ, Associated (π^n) x := by
  have hf : FiniteMultiplicity π x := by
    by_contra hf
    apply hx
    have h : x ∈ ⨅ n : ℕ, (maximalIdeal S)^n := by
      refine Ideal.mem_iInf.mpr fun n => ?_
      rw [he,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      exact FiniteMultiplicity.not_iff_forall.mp hf n
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal S).ne_top,
      Ideal.mem_bot] at h
    exact h
  let n := multiplicity π x
  obtain ⟨z,hz⟩ := pow_multiplicity_dvd π x
  have hu : IsUnit z := by
    rw [← IsLocalRing.notMem_maximalIdeal,he,Ideal.mem_span_singleton]
    intro hd
    apply hf.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
    rw [pow_succ]
    exact (mul_dvd_mul (dvd_refl (π ^ multiplicity π x)) hd).trans (dvd_of_eq hz.symm)
  exact ⟨n,hu.unit,by rw [hu.unit_spec]; exact hz.symm⟩

set_option maxHeartbeats 1000000 in
private theorem localize (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K) (hd : P.dim = 8)
    {S : Type} [CommRing S] [Algebra ℤ_[2] S] [Module.Finite ℤ_[2] S]
    (i : 𝓞 K →+* S) (hi : Function.Injective i)
    (hred : ∀ x : S, ∃ a : 𝓞 K, (2:S) ∣ x - i a)
    {R : Prop} (k : ∀ [IsDomain S] [IsDiscreteValuationRing S], Prime (i (piTwo θ hθ)) → R) :
    R := by
  have hchar : CharZero S := charZero_of_injective_ringHom hi
  have hno := IsNoetherianRing.of_finite ℤ_[2] S
  let π := i (piTwo θ hθ)
  have hrigid (J : Ideal S) (hJ : J.IsMaximal) : J = Ideal.span {π} :=
    rigid θ hθ P hd i hred J
  have hloc : IsLocalRing S := by
    obtain ⟨J,hJ⟩ := Ideal.exists_maximal S
    exact IsLocalRing.of_unique_max_ideal
      ⟨J,hJ,fun I hI => (hrigid I hI).trans (hrigid J hJ).symm⟩
  have he : maximalIdeal S = Ideal.span {π} := hrigid _ inferInstance
  have hdv : π ∣ (2:S) := Ideal.mem_span_singleton.mp (he ▸ two_mem (maximalIdeal S))
  have hn (n : ℕ) : π^n ≠ 0 := by
    intro h
    have h₀ := pow_dvd_pow_of_dvd hdv n
    rw [h,zero_dvd_iff] at h₀
    exact (show (2:S)^n ≠ 0 by
      exact_mod_cast (by positivity : (2:ℕ)^n ≠ 0)) h₀
  have hnz : NoZeroDivisors S := by
    constructor
    intro x y h
    by_contra! hxy
    obtain ⟨m,hm⟩ := factor π he hxy.1
    obtain ⟨n,hn'⟩ := factor π he hxy.2
    exact hn (m+n) (by rw [pow_add]; exact (hm.mul_mul hn').eq_zero_iff.mpr h)
  have hdom := NoZeroDivisors.to_isDomain S
  have hprime : Prime π := by
    have hne : π ≠ 0 := by simpa using hn 1
    rw [← Ideal.span_singleton_prime hne, ← he]
    infer_instance
  have hdvr : IsDiscreteValuationRing S :=
    IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
      ⟨π,hprime.irreducible,fun hx => factor π he hx⟩
  exact k hprime

abbrev Base (K : Type) [Field K] [NumberField K] := ℤ_[2] ⊗[ℤ] (𝓞 K)

private def embed : 𝓞 K →+* Base K :=
  (Algebra.TensorProduct.includeRight : 𝓞 K →ₐ[ℤ] Base K).toRingHom

private theorem inj : Function.Injective (embed (K:=K)) :=
  Algebra.TensorProduct.includeRight_injective (algebraMap ℤ ℤ_[2]).injective_int

private theorem reduction (x : Base K) : ∃ a : 𝓞 K, (2:Base K) ∣ x - embed a := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    refine ⟨a+b,?_⟩
    rw [map_add,add_sub_add_comm]
    exact dvd_add ha hb
  | tmul x y =>
    let n := PadicInt.zmodRepr x
    have hx : (2:ℤ_[2]) ∣ x - (n:ℤ_[2]) := by
      apply Ideal.mem_span_singleton.mp
      have h := (PadicInt.zmodRepr_spec x).2
      rw [PadicInt.maximalIdeal_eq_span_p] at h
      simpa only [Nat.cast_ofNat] using h
    refine ⟨(n:𝓞 K)*y,?_⟩
    have h := map_dvd (algebraMap ℤ_[2] (Base K)) hx
    rw [map_sub,map_natCast,map_ofNat] at h
    have he : x ⊗ₜ[ℤ] y = algebraMap ℤ_[2] (Base K) x * embed y := by
      change x ⊗ₜ[ℤ] y = (x ⊗ₜ[ℤ] (1:𝓞 K)) * ((1:ℤ_[2]) ⊗ₜ[ℤ] y)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [he,map_mul,map_natCast,← sub_mul]
    exact dvd_mul_of_dvd_left h _

/-- Scalar generation is retained for the power basis over the dyadic field. -/
def Spans {S : Type} [CommRing S] [Algebra ℤ_[2] S] (i : 𝓞 K →+* S) : Prop :=
  ∀ A : Subalgebra ℤ_[2] S, (∀ x : 𝓞 K, i x ∈ A) → ∀ z : S, z ∈ A

private theorem spans : Spans (embed (K:=K)) := by
  intro A h z
  induction z using TensorProduct.inductionOn with
  | add _ _ hu hv => exact A.add_mem hu hv
  | tmul x y =>
    have he : x ⊗ₜ[ℤ] y = algebraMap ℤ_[2] (Base K) x * embed y := by
      change x ⊗ₜ[ℤ] y = (x ⊗ₜ[ℤ] (1:𝓞 K)) * ((1:ℤ_[2]) ⊗ₜ[ℤ] y)
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    rw [he]
    exact A.mul_mem (A.algebraMap_mem _) (h y)

end Completion

open Completion

set_option maxHeartbeats 1500000 in
theorem with_dvr_span {K : Type} [Field K] [NumberField K] (θ : 𝓞 K) (hθ : Rel θ)
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8) {R : Prop}
    (k : ∀ {S : Type} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
      [Algebra ℤ_[2] S] [Module.Finite ℤ_[2] S] [Module.Free ℤ_[2] S],
      ∀ (i : 𝓞 K →+* S) (f : S →+* Dyadic.A), Function.Injective i →
        f (i θ)=Dyadic.t → Prime (i (piTwo θ hθ)) → Module.finrank ℤ_[2] S=8 → Spans i → R) : R := by
  obtain ⟨f,hf⟩ := dyadic_eval θ hθ P hp hd
  let g : ℤ_[2] →+* Dyadic.A := Dyadic.r.comp (PadicInt.toZModPow 2)
  let F : Base K →ₐ[ℤ] Dyadic.A :=
    Algebra.TensorProduct.lift g.toIntAlgHom f.toIntAlgHom (fun _ _ => Commute.all _ _)
  have ht : F.toRingHom (embed θ) = Dyadic.t := by
    change F ((1:ℤ_[2]) ⊗ₜ[ℤ] θ) = _
    rw [show F ((1:ℤ_[2]) ⊗ₜ[ℤ] θ) = g 1 * f θ from
      rfl, map_one,one_mul,hf]
  have he : Module.finrank ℤ_[2] (Base K) = 8 := by
    exact (Module.finrank_baseChange (R:=ℤ_[2]) (S:=ℤ) (M':=𝓞 K)).trans
      ((RingOfIntegers.rank K).trans (P.finrank.trans hd))
  apply localize θ hθ P hd embed inj reduction
  intro hdom hdvr hprime
  exact k embed F.toRingHom inj ht hprime he spans

set_option maxHeartbeats 1500000 in
theorem with_dvr {K : Type} [Field K] [NumberField K] (θ : 𝓞 K) (hθ : Rel θ)
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8) {R : Prop}
    (k : ∀ {S : Type} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
      [Algebra ℤ_[2] S] [Module.Finite ℤ_[2] S] [Module.Free ℤ_[2] S],
      ∀ (i : 𝓞 K →+* S) (f : S →+* Dyadic.A), Function.Injective i →
        f (i θ)=Dyadic.t → Prime (i (piTwo θ hθ)) → Module.finrank ℤ_[2] S=8 → R) : R := by
  apply with_dvr_span θ hθ P hp hd
  intro S _ _ _ _ _ _ i f hi hf hπ h8 _
  exact k i f hi hf hπ h8

end FctCubeSeven.C5.Octic
end

/-!
The eight embeddings of the flex-triangle labels are all obtained
from one dyadic field. We keep track of the generator, not just
the extension degree, so restriction of embeddings is transparent.
-/

noncomputable section
namespace FctCubeSeven.C5.Octic

open NumberField Completion

private theorem generator {K S F : Type} [Field K] [NumberField K] [CommRing S]
    [IsDomain S] [Algebra ℤ_[2] S] [Field F] [Algebra ℚ_[2] F]
    [Algebra S F] [IsFractionRing S F] [Algebra ℤ_[2] F] [IsScalarTower ℤ_[2] S F]
    [IsScalarTower ℤ_[2] ℚ_[2] F]
    (θ : 𝓞 K) (P : PowerBasis ℚ K) (hp : P.gen = (θ:K))
    (i : 𝓞 K →+* S) (j : K →+* F) (hgen : Spans i)
    (hj : ∀ x : 𝓞 K, j (x:K) = algebraMap S F (i x)) :
    IntermediateField.adjoin ℚ_[2] ({j (θ:K)} : Set F) = ⊤ := by
  let A := IntermediateField.adjoin ℚ_[2] ({j (θ:K)} : Set F)
  have hjA (x : K) : j x ∈ A := by
    have hx : x ∈ Algebra.adjoin ℚ ({P.gen} : Set K) := by
      rw [P.adjoin_gen_eq_top]
      simp
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      rw [hx,hp]
      exact IntermediateField.mem_adjoin_simple_self _ _
    | algebraMap q =>
      change j (q : K) ∈ A
      rw [map_ratCast]
      exact SubfieldClass.ratCast_mem A q
    | add x y _ _ hx hy =>
      rw [map_add]
      exact A.add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact A.mul_mem hx hy
  let B := (A.toSubalgebra.restrictScalars ℤ_[2]).comap
    (IsScalarTower.toAlgHom ℤ_[2] S F)
  have hB (z : S) : algebraMap S F z ∈ A := by
    refine hgen B ?_ z
    intro x
    change algebraMap S F (i x) ∈ A
    rw [← hj]
    exact hjA _
  apply top_unique
  intro z _
  obtain ⟨u,v,-,rfl⟩ := IsFractionRing.div_surjective S z
  exact A.div_mem (hB u) (hB v)

set_option maxHeartbeats 1500000 in
theorem with_dvr_field {K : Type} [Field K] [NumberField K] (θ : 𝓞 K) (hθ : Rel θ)
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8) {R : Prop}
    (k : ∀ {S F : Type} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
      [Algebra ℤ_[2] S] [Module.Finite ℤ_[2] S] [Module.Free ℤ_[2] S]
      [Field F] [Algebra ℚ_[2] F] [Algebra S F] [IsFractionRing S F]
      [Algebra ℤ_[2] F] [IsScalarTower ℤ_[2] S F] [IsScalarTower ℤ_[2] ℚ_[2] F]
      [FiniteDimensional ℚ_[2] F],
      ∀ (i : 𝓞 K →+* S) (f : S →+* Dyadic.A) (j : K →+* F) (B : PowerBasis ℚ_[2] F),
      Function.Injective i → f (i θ)=Dyadic.t → Prime (i (piTwo θ hθ)) →
      Module.finrank ℤ_[2] S=8 → (∀ x : 𝓞 K, j (x:K) = algebraMap S F (i x)) →
      B.gen=j (θ:K) → B.dim=8 → R) : R := by
  apply with_dvr_span θ hθ P hp hd
  intro S _ _ _ _ _ _ i f hi hf hπ h8 hgen
  let F := FractionRing S
  have h : Function.Injective (algebraMap ℤ_[2] F) :=
    FaithfulSMul.algebraMap_injective ℤ_[2] F
  let _ : Algebra ℚ_[2] F := (IsFractionRing.lift h : ℚ_[2] →+* F).toAlgebra
  have hsc : IsScalarTower ℤ_[2] ℚ_[2] F :=
    IsScalarTower.of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap h x).symm
  have hdF : Module.finrank ℚ_[2] F = 8 :=
    (IsFractionRing.finrank_eq ℤ_[2] ℚ_[2] S F).trans h8
  have hfin : FiniteDimensional ℚ_[2] F :=
    Module.finite_of_finrank_pos (by rw [hdF]; decide)
  have hji : Function.Injective ((algebraMap S F).comp i) :=
    (IsFractionRing.injective S F).comp hi
  let j : K →+* F := IsFractionRing.lift hji
  have hj (x : 𝓞 K) : j (x:K) = algebraMap S F (i x) :=
    IsFractionRing.lift_algebraMap hji x
  have htop := generator θ P hp i j hgen hj
  let B : PowerBasis ℚ_[2] F :=
    PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral _) htop
  have hb : B.gen = j (θ:K) := PowerBasis.ofAdjoinSimpleEqTop_gen _ _
  exact k i f j B hi hf hπ h8 hj hb (B.finrank.symm.trans hdF)

/-- No two scalar embeddings identify different dyadic labels. -/
theorem restrict_bijective {K F L : Type} [Field K] [NumberField K] [Field F] [Field L]
    [Algebra ℚ_[2] F] [Algebra ℚ_[2] L] [CharZero L] [IsAlgClosed L]
    (θ : 𝓞 K) (P : PowerBasis ℚ K) (_hp : P.gen=(θ:K)) (hd : P.dim=8)
    (j : K →+* F) (B : PowerBasis ℚ_[2] F) (hb : B.gen=j (θ:K)) (he : B.dim=8) :
    Function.Bijective (fun σ : F →ₐ[ℚ_[2]] L => (σ.toRingHom.comp j).toRatAlgHom) := by
  classical
  let _ : Fintype (F →ₐ[ℚ_[2]] L) := PowerBasis.AlgHom.fintype B
  let _ : Fintype (K →ₐ[ℚ] L) := PowerBasis.AlgHom.fintype P
  have hfin : FiniteDimensional ℚ_[2] F := B.basis.finiteDimensional_of_finite
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,?_⟩
  · intro σ τ h
    apply B.algHom_ext
    rw [hb]
    exact DFunLike.congr_fun h (θ:K)
  · rw [Fintype.card_eq_nat_card,Fintype.card_eq_nat_card,
      AlgHom.natCard_of_powerBasis B (Algebra.IsSeparable.isSeparable _ _) (IsAlgClosed.splits _),
      AlgHom.natCard_of_powerBasis P (Algebra.IsSeparable.isSeparable _ _) (IsAlgClosed.splits _),
      hd,he]

end FctCubeSeven.C5.Octic
end

/-!
Finite generation for an image in a finite product of elliptic curves,
as needed in the fifth twist sieve in Poonen, Schaefer and Stoll.
The transparent descent here uses Mathlib's elliptic parallelogram
estimate coordinate by coordinate and the Northcott property.
-/

namespace FctCubeSeven.C5

open WeierstrassCurve WeierstrassCurve.Affine

theorem elliptic_fg {K α G : Type} [Field K] [NumberField K] [DecidableEq K]
    [Finite α] [AddCommGroup G] (E : Affine K) [E.IsElliptic]
    (ι : G →+ (α → E.Point)) (hι : Function.Injective ι)
    (hg : Finite (G ⧸ (nsmulAddMonoidHom (α:=G) 2).range)) : AddGroup.FG G := by
  classical
  let _ := Fintype.ofFinite α
  let H := fun x : G => ∑ i : α, (ι x i).naiveHeight
  have h0 (P : E.Point) : 0 ≤ P.naiveHeight := Height.logHeight_nonneg _
  have h1 (x : G) : 0 ≤ H x := Finset.sum_nonneg fun _ _ => h0 _
  have hn : Northcott H := by
    constructor
    intro B
    have hh := Set.Finite.pi' (t := fun _ : α => {P : E.Point | P.naiveHeight ≤ B})
      (fun _ => finite_naiveHeight_le E B)
    apply (hh.preimage hι.injOn).subset
    intro x hx
    change ∀ i : α, (ι x i).naiveHeight ≤ B
    intro i
    exact (Finset.single_le_sum (f := fun j : α => (ι x j).naiveHeight)
      (fun _ _ => h0 _) (Finset.mem_univ i)).trans hx
  obtain ⟨C,hC⟩ := approx_parallelogram_law E
  have h2 : (nsmulAddMonoidHom (α:=G) 2).range.FiniteIndex :=
    AddSubgroup.finiteIndex_iff_finite_quotient.mpr hg
  apply AddCommGroup.fg_of_descent' (C := ∑ _i : α, C) h2 h1
  intro x y
  unfold H
  simp only [map_add,map_sub,Pi.add_apply,Pi.sub_apply,
    ← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => hC _ _)

end FctCubeSeven.C5

/-!
The fifth octic at two. Passing from local square classes to
residues modulo four requires stripping both the scalar and all
powers of the prime. The proof below does so inside the valuation
ring and does not approximate either of the square roots.
-/

noncomputable section
namespace FctCubeSeven.C5.Octic

open NumberField IsDiscreteValuationRing
open FctCubeSeven.C5.Dyadic

variable {S F : Type} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field F] [Algebra S F] [IsFractionRing S F]

private theorem residue_criterion (π u : S) (hπ : Prime π) (hu : IsUnit u)
    (n : ℕ) (h : IsSquare (algebraMap S F (u*π^n))) :
    Even n ∧ IsSquare u := by
  obtain ⟨w,hw⟩ := (isSquare_iff_exists_sq _).mp h
  obtain ⟨z,rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R:=S) (show 0<2 by decide) (show IsIntegral S (w^2) by
      rw [←hw];exact isIntegral_algebraMap)
  rw [←map_pow] at hw
  have hz := IsFractionRing.injective S F hw
  have hn : z≠0 := by
    intro h0
    have h1 := mul_ne_zero hu.ne_zero (pow_ne_zero n hπ.ne_zero)
    rw [h0,zero_pow two_ne_zero] at hz
    exact h1 hz
  obtain ⟨m,v,rfl⟩ := eq_unit_mul_pow_irreducible hn hπ.irreducible
  obtain ⟨a,rfl⟩ := hu
  rw [mul_pow,←pow_mul] at hz
  have hh : (a:S)*π^n = ((v^2:Sˣ):S)*π^(m*2) := by
    simpa only [Units.val_pow_eq_pow_val] using hz
  have he := unit_mul_pow_congr_pow hπ.irreducible hπ.irreducible a (v^2) _ _ hh
  have hi := unit_mul_pow_congr_unit hπ.irreducible a (v^2) _ _ hh
  exact ⟨⟨m,by omega⟩,(isSquare_iff_exists_sq _).mpr ⟨(v:S),by rw [hi,Units.val_pow_eq_pow_val]⟩⟩

private theorem four_zero : (4:A)=0 := by
  simpa only [map_ofNat,map_zero] using congrArg r (show (4:R)=0 by decide +kernel)

private theorem scalar_sign (e : ℤ_[2] →+* A) (u : ℤ_[2]ˣ) :
    e (u:ℤ_[2])=1 ∨ e (u:ℤ_[2])= -1 := by
  let m : ℤ_[2] →+* ZMod (2^2) := PadicInt.toZModPow 2
  have hm : ∀ a : (ZMod (2^2))ˣ, (a : ZMod (2^2))=1 ∨
      (a : ZMod (2^2))= -1 := by decide +kernel
  have hh {a b : ℤ_[2]} (h : m a=m b) : e a=e b := by
    have hd : a-b ∈ RingHom.ker m := by rw [RingHom.mem_ker,map_sub,h,sub_self]
    rw [show RingHom.ker m=Ideal.span {((2:ℕ):ℤ_[2])^2} from PadicInt.ker_toZModPow 2,
      Ideal.mem_span_singleton] at hd
    have hc := map_dvd e hd
    rw [map_sub,map_pow,map_natCast,Nat.cast_ofNat,show (2:A)^2=4 by norm_num,four_zero,
      zero_dvd_iff] at hc
    exact sub_eq_zero.mp hc
  rcases hm (Units.map m u) with h|h
  · left
    rw [←map_one e]
    apply hh
    rw [map_one]
    exact h
  · right
    rw [←map_one e,←map_neg]
    apply hh
    rw [map_neg,map_one]
    exact h

variable [Algebra ℤ_[2] S] [Algebra ℤ_[2] F] [Algebra ℚ_[2] F]
    [IsScalarTower ℤ_[2] S F] [IsScalarTower ℤ_[2] ℚ_[2] F]

def ScalarSquare (x : F) : Prop :=
  ∃ q : ℚ_[2], q≠0 ∧ IsSquare (x*algebraMap ℚ_[2] F q)

omit [IsDomain S] [IsDiscreteValuationRing S] [IsFractionRing S F] in
private theorem strip_scalar (u : S) (h : ScalarSquare (algebraMap S F u)) :
    ∃ a : ℤ_[2]ˣ, ∃ n : ℕ,
      IsSquare (algebraMap S F (u*algebraMap ℤ_[2] S (a:ℤ_[2]) * 2^n)) := by
  obtain ⟨q,hq,h⟩ := h
  obtain ⟨s,t,ht,rfl⟩ := IsFractionRing.div_surjective ℤ_[2] q
  have hs : s≠0 := by intro hs;rw [hs,map_zero,zero_div] at hq;exact hq rfl
  have ht' := mem_nonZeroDivisors_iff_ne_zero.mp ht
  have ht'' := (map_ne_zero_iff _ (IsFractionRing.injective ℤ_[2] ℚ_[2])).mpr ht'
  let a := PadicInt.unitCoeff (mul_ne_zero hs ht')
  have hu : (a:ℤ_[2])*2^(s*t).valuation=s*t := by
    simpa only [Nat.cast_ofNat] using (PadicInt.unitCoeff_spec (mul_ne_zero hs ht')).symm
  refine ⟨a,(s*t).valuation,?_⟩
  have h' := h.mul (IsSquare.sq (algebraMap ℚ_[2] F (algebraMap ℤ_[2] ℚ_[2] t)))
  have hc : algebraMap ℤ_[2] ℚ_[2] s/algebraMap ℤ_[2] ℚ_[2] t*
      algebraMap ℤ_[2] ℚ_[2] t ^2=algebraMap ℤ_[2] ℚ_[2] (s*t) := by
    rw [map_mul,sq,←mul_assoc,div_mul_cancel₀ _ ht'']
  rw [mul_assoc,←map_pow,←map_mul,hc,←IsScalarTower.algebraMap_apply] at h'
  rw [mul_assoc,←show algebraMap ℤ_[2] S 2=2 by exact map_ofNat _ _,←map_pow,←map_mul,
    hu,map_mul,←IsScalarTower.algebraMap_apply]
  exact h'

private theorem marked (e : S →+* A) {π u g : S} (hπ : Prime π) (hu : IsUnit u)
    (hg : IsUnit g) (h2 : π^4*g=2) (m : ℕ)
    (h : ScalarSquare (algebraMap S F (u*π^m))) :
    Even m ∧ ∃ b : Bool, IsSquare (e u*(if b then e g else 1)) := by
  obtain ⟨a,n,h⟩ := strip_scalar _ h
  let w := algebraMap ℤ_[2] S (a:ℤ_[2])
  have hw : IsUnit w := a.isUnit.map _
  have heq : u*π^m*w*2^n = u*g^n*w*π^(m+4*n) := by
    rw [←h2,mul_pow,pow_add,pow_mul]
    ring
  rw [heq] at h
  obtain ⟨hm,hs⟩ := residue_criterion π _ hπ ((hu.mul (hg.pow n)).mul hw) _ h
  have hm' : Even m := by
    obtain ⟨k,hk⟩ := hm
    exact ⟨m/2,by omega⟩
  let b : Bool := decide (n % 2=1)
  let c : S := if b then g else 1
  have hc : g^n=c*(g^(n/2))^2 := by
    rcases Nat.mod_two_eq_zero_or_one n with h|h
    · have hb : b=false := by simp [b,h]
      simp only [c,hb,Bool.false_eq_true,ite_false,one_mul,←pow_mul]
      congr 1;omega
    · have hb : b=true := by simp [b,h]
      simp only [c,hb,ite_true,←pow_mul,←pow_succ']
      congr 1;omega
  rw [hc,show u*(c*(g^(n/2))^2)*w=u*c*w*(g^(n/2))^2 by ring] at hs
  have hj := IsSquare.of_mul_right (pow_ne_zero _ (pow_ne_zero _ hg.ne_zero))
    hs (IsSquare.sq _)
  have hk := hj.map e
  have hw' : e w=1 ∨ e w= -1 := scalar_sign (e.comp (algebraMap ℤ_[2] S)) a
  rw [map_mul,map_mul] at hk
  have hr : IsSquare (e u*e c) := by
    rcases hw' with h'|h'
    · rwa [h',mul_one] at hk
    · rw [h'] at hk
      simpa only [mul_assoc,neg_mul_neg,one_mul,mul_one] using hk.mul negative_square
  refine ⟨hm',b,?_⟩
  simpa only [c,apply_ite e,map_one] using hr

omit [Algebra ℤ_[2] S] in
private theorem res_units (e : S →+* A) {π u g : S} (hπ : Prime π)
    (hg : IsUnit g) (h2 : π^4*g=2) (hu : IsUnit (e u)) : IsUnit u := by
  have : Nontrivial A := by
    refine ⟨pack (1,0,0,0,0,0,0,0),pack (0,0,0,0,0,0,0,0),?_⟩
    intro h
    have hc : (1:R)=(0:R) := congrArg (fun v : V => v.1) (pack_bijective.injective h)
    exact (by decide +kernel : (1:R)≠(0:R)) hc
  have hn : u≠0 := by
    intro h
    rw [h,map_zero] at hu
    exact hu.ne_zero rfl
  obtain ⟨n,v,rfl⟩ := eq_unit_mul_pow_irreducible hn hπ.irreducible
  cases n with
  | zero => simp
  | succ n =>
    have hh : IsUnit (e π) := isUnit_of_dvd_unit
      (map_dvd e (dvd_mul_of_dvd_right (dvd_pow_self π (Nat.succ_ne_zero n)) _)) hu
    have hx : IsUnit (e (π^4*g)^2) := by
      rw [map_mul,map_pow]
      exact ((hh.pow _).mul (hg.map e)).pow _
    rw [h2,map_ofNat,show (2:A)^2=4 by norm_num,four_zero] at hx
    exact (hx.ne_zero rfl).elim

private theorem inv_four : IsUnit (pack u4) := by
  refine IsUnit.of_mul_eq_one (pack (2,2,3,1,2,1,0,1)) ?_
  rw [←pack_mul,show mul u4 (2,2,3,1,2,1,0,1)=(1,0,0,0,0,0,0,0)
    by apply same_eq;decide +kernel]
  simp [pack]

private theorem inv_five : IsUnit (pack u5) := by
  refine IsUnit.of_mul_eq_one (pack (1,0,2,3,3,1,0,1)) ?_
  rw [←pack_mul,show mul u5 (1,0,2,3,3,1,0,1)=(1,0,0,0,0,0,0,0)
    by apply same_eq;decide +kernel]
  simp [pack]

variable {K : Type} [Field K] [NumberField K]
  {θ : 𝓞 K} (hθ : Rel θ) (i : 𝓞 K →+* S) (e : S →+* A)

abbrev Bits := Bool × Bool × Bool

def tailUnit (a : Bits) : (𝓞 K)ˣ := word (unitMarker θ hθ) (false,a)

theorem word_split (b : Bool) (a : Bits) :
    word (unitMarker θ hθ) (b,a) =
      (if b then unitMarker θ hθ 0 else 1)*tailUnit hθ a := by
  let U := unitMarker θ hθ
  let u := if a.1 then U 1 else 1
  let v := if a.2.1 then U 2 else 1
  let w := if a.2.2 then U 3 else 1
  let z := if b then U 0 else 1
  change z*u*v*w=z*(1*u*v*w)
  rw [one_mul];ac_rfl

omit [IsDomain S] [IsDiscreteValuationRing S] [Algebra ℤ_[2] S] in
private theorem residues {x : S} {u : V} (hx : e x=pack u) (c : Bool) :
    e (if c then x else 1)=pack (included u c) := by
  cases c <;> simp [included,hx,pack]

theorem dyadic_independent (ht : e (i θ)=t) (hp : Prime (i (piTwo θ hθ)))
    (u v : S) (hu : e u=pack u4) (hv : e v=pack u5)
    (a : Bits) (b c : Bool) (m : ℕ)
    (h : ScalarSquare (algebraMap S F
      (i (tailUnit hθ a : 𝓞 K)*(if b then u else 1)*(if c then v else 1)*
        i (piTwo θ hθ)^m))) :
    Even m ∧ a=(false,false,false) ∧ b=false ∧ c=false := by
  have h0 : IsUnit (i (unitMarker θ hθ 0 : 𝓞 K)) := (unitMarker θ hθ 0).isUnit.map i
  have h2 : i (piTwo θ hθ)^4*i (unitMarker θ hθ 0 : 𝓞 K)=2 := by
    simpa only [map_pow,map_mul,map_ofNat] using congrArg i (pi_unit θ hθ)
  have hu' := res_units e (u:=u) hp h0 h2 (by rw [hu];exact inv_four)
  have hv' := res_units e (u:=v) hp h0 h2 (by rw [hv];exact inv_five)
  have hb : IsUnit (if b then u else 1) := by split <;> first | exact hu' | exact isUnit_one
  have hc : IsUnit (if c then v else 1) := by split <;> first | exact hv' | exact isUnit_one
  have ha := (tailUnit hθ a).isUnit.map i
  obtain ⟨hm,d,hq⟩ := marked e hp ((ha.mul hb).mul hc) h0 h2 m h
  rw [map_mul,map_mul,residues e hv,residues e hu] at hq
  have he : (e.comp i) (word (M:=(𝓞 K)ˣ) (unitMarker θ hθ) (d,a) : 𝓞 K) =
      (if d then e (i (unitMarker θ hθ 0 : 𝓞 K)) else 1)*e (i (tailUnit hθ a : 𝓞 K)) := by
    rw [word_split]
    cases d <;> simp [RingHom.comp_apply]
  have hs := separate hθ (e.comp i) ht (d,a) b c (by
    rw [he]
    convert hq using 1
    ac_rfl)
  exact ⟨hm,(Prod.mk.inj hs.1).2,hs.2⟩

theorem local_separation (ht : e (i θ)=t) (hp : Prime (i (piTwo θ hθ))) :
    ∃ w z : ℤ_[2], ∃ u v : S,
      Two.F 1 1 (3+16*w)=0 ∧ Two.F (-1) 1 (3+16*z)=0 ∧
      cubic θ hθ i 1 1 (3+16*algebraMap ℤ_[2] S w)=2*i (piTwo θ hθ)*u ∧
      cubic θ hθ i (-1) 1 (3+16*algebraMap ℤ_[2] S z)=2*i (piTwo θ hθ)*v ∧
      ∀ (a : Bits) (b c : Bool) (m : ℕ),
      ScalarSquare (algebraMap S F
        (i (tailUnit hθ a : 𝓞 K)*(if b then u else 1)*(if c then v else 1)*
          i (piTwo θ hθ)^m)) →
        Even m ∧ a=(false,false,false) ∧ b=false ∧ c=false := by
  obtain ⟨w,hw⟩ := local_pts true
  obtain ⟨z,hz⟩ := local_pts false
  obtain ⟨u,hu,hu'⟩ := normalized θ hθ i e ht true (algebraMap ℤ_[2] S w)
  obtain ⟨v,hv,hv'⟩ := normalized θ hθ i e ht false (algebraMap ℤ_[2] S z)
  exact ⟨w,z,u,v,hw,hz,hu,hv,dyadic_independent hθ i e ht hp u v hu' hv'⟩

end FctCubeSeven.C5.Octic

/-!
The global square classes of the octic labels from section 11 of
Poonen, Schaefer and Stoll. The support test is a place-by-place
statement in the fraction field. It is unchanged on clearing the
denominator by a square. The distinguished free unit is discarded
only because its class is the class of the rational scalar two.
-/
namespace FctCubeSeven.C5.Octic
open NumberField IsDedekindDomain
variable {K : Type} [Field K] [NumberField K]

private theorem even_of_exp {n : ℕ}
    (h : IsSquare (WithZero.exp (-(n:ℤ)))) : Even n := by
  obtain ⟨z,hz⟩ := h
  have hn : z ≠ 0 := by intro he;rw [he,zero_mul] at hz;exact WithZero.exp_ne_zero hz
  have hl := congrArg WithZero.log hz
  rw [WithZero.log_exp,WithZero.log_mul hn hn] at hl
  exact ⟨(-WithZero.log z).toNat,by omega⟩

theorem even_support {α : 𝓞 K} (hα : α ≠ 0)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), (42 : 𝓞 K) ∉ w.asIdeal →
      IsSquare (w.valuation K (α:K)))
    (p : 𝓞 K) (hp : Prime p) (h : ¬p ∣ (42 : 𝓞 K)) : Even (multiplicity p α) := by
  let w : HeightOneSpectrum (𝓞 K) :=
    ⟨Ideal.span {p},(Ideal.span_singleton_prime hp.ne_zero).mpr hp,by simpa using hp.ne_zero⟩
  have hw := hv w (fun h' => h (Ideal.mem_span_singleton.mp h'))
  change IsSquare (w.valuation K (algebraMap (𝓞 K) K α)) at hw
  rw [w.valuation_of_algebraMap,w.intValuation_eq_exp_neg_multiplicity hα,
    show w.asIdeal = Ideal.span {p} by rfl, Ideal.multiplicity_span_eq_multiplicity] at hw
  exact even_of_exp hw

private theorem clear_support (x : K) (hx : x ≠ 0) (hn : IsSquare (Algebra.norm ℚ x))
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), (42 : 𝓞 K) ∉ w.asIdeal →
      IsSquare (w.valuation K x)) :
    ∃ (α : 𝓞 K) (b : K), α ≠ 0 ∧ b ≠ 0 ∧ (α:K) = x*b^2 ∧
      IsSquare (Algebra.norm ℤ α).natAbs ∧
      ∀ p : 𝓞 K, Prime p → ¬p ∣ (42 : 𝓞 K) → Even (multiplicity p α) := by
  obtain ⟨a,b,-,hab⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hb' : (b:K) ≠ 0 := (div_ne_zero_iff.mp (ne_of_eq_of_ne hab hx)).2
  have he : ((a*b:𝓞 K):K) = x*(b:K)^2 := by
    rw [← hab]
    change (a:K)*(b:K)=(a:K)/(b:K)*(b:K)^2
    field_simp
  have ha : a*b ≠ 0 := by
    intro h
    rw [h] at he
    exact (mul_ne_zero hx (pow_ne_zero 2 hb')) he.symm
  refine ⟨a*b,b,ha,hb',he,?_,even_support ha ?_⟩
  · have h : IsSquare ((Algebra.norm ℤ (a*b):ℤ):ℚ) := by
      rw [Algebra.coe_norm_int,he,map_mul,map_pow]
      exact hn.mul (IsSquare.sq _)
    obtain ⟨z,hz⟩ := Rat.isSquare_intCast_iff.mp h
    exact ⟨z.natAbs,by rw [hz,Int.natAbs_mul]⟩
  · intro w hw
    rw [he,map_mul,map_pow]
    exact (hv w hw).mul (IsSquare.sq _)

private theorem unit_zero (θ : 𝓞 K) (hθ : Rel θ) (b : Bool) :
    ∃ (q : ℚ) (z : K),
      (((if b then unitMarker θ hθ 0 else 1 : (𝓞 K)ˣ) : 𝓞 K):K)=(q:K)*z^2 := by
  cases b with
  | false => exact ⟨1,1,by simp⟩
  | true =>
    have ht := congrArg (algebraMap (𝓞 K) K) (pi_unit θ hθ)
    rw [map_mul,map_pow,map_ofNat] at ht
    have hp := left_ne_zero_of_mul (ht.trans_ne (by norm_num))
    refine ⟨2,((piTwo θ hθ:K)^2)⁻¹,?_⟩
    change algebraMap (𝓞 K) K (unitMarker θ hθ 0:𝓞 K) =
      ((2:ℚ):K) * ((algebraMap (𝓞 K) K (piTwo θ hθ))^2)⁻¹^2
    rw [Rat.cast_ofNat,inv_pow,← pow_mul,show 2*2=4 by decide,← ht]
    rw [mul_comm ((algebraMap (𝓞 K) K (piTwo θ hθ))^4),mul_inv_cancel_right₀ hp]

private theorem units_reduced (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K)
    (hp : P.gen = (θ:K)) (hd : P.dim = 8) (u : (𝓞 K)ˣ) :
    ∃ (a : Bits) (q : ℚ) (z : K), ((u:𝓞 K):K)=(q:K)*z^2*((tailUnit hθ a:𝓞 K):K) := by
  obtain ⟨f,hf⟩ := dyadic_eval θ hθ P hp hd
  obtain ⟨⟨b,a⟩,y,hy⟩ := enumerate_units hθ f hf (free_cover θ hθ P hp hd) u
  rw [word_split] at hy
  obtain ⟨q,z,hz⟩ := unit_zero θ hθ b
  change algebraMap (𝓞 K) K _=(q:K)*z^2 at hz
  rcases hy with hy|hy
  · refine ⟨a,q,z*((y:𝓞 K):K),?_⟩
    rw [hy,Units.val_mul,Units.val_mul,Units.val_pow_eq_pow_val]
    change algebraMap (𝓞 K) K _ = _
    rw [map_mul,map_mul,map_pow]
    rw [hz]
    change (q:K)*z^2*((tailUnit hθ a:𝓞 K):K)*((y:𝓞 K):K)^2 = _
    ring
  · refine ⟨a,-q,z*((y:𝓞 K):K),?_⟩
    rw [hy,Units.val_mul,Units.val_neg,Units.val_mul,Units.val_pow_eq_pow_val]
    change algebraMap (𝓞 K) K _ = _
    rw [map_mul,map_neg,map_mul,map_pow,Rat.cast_neg]
    rw [hz]
    change -((q:K)*z^2*((tailUnit hθ a:𝓞 K):K))*((y:𝓞 K):K)^2 = _
    ring

theorem global_classes (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K)
    (hp : P.gen = (θ:K)) (hd : P.dim = 8)
    (x : K) (hx : x ≠ 0) (hn : IsSquare (Algebra.norm ℚ x))
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), (42 : 𝓞 K) ∉ w.asIdeal →
      IsSquare (w.valuation K x)) :
    ∃ (a : Bits) (m : Fin 2) (q : ℚ) (y : K),
      x=(q:K)*y^2*((tailUnit hθ a:𝓞 K):K)*(piTwo θ hθ:K)^m.val := by
  have hpid := is_pid θ hθ P hp hd
  obtain ⟨α,b,hα,hb,he,hN,hv'⟩ := clear_support x hx hn hv
  obtain ⟨d,w,u,m,hu,hd'⟩ := square_classes θ hθ P hp hd α hα hN hv'
  obtain ⟨a,q,z,hz⟩ := units_reduced θ hθ P hp hd u
  have hd₀ : (d:K) ≠ 0 := by rcases hd' with rfl|rfl|rfl|rfl <;> norm_num
  have hc := congrArg (algebraMap (𝓞 K) K) hu
  rw [map_mul,map_natCast,map_mul,map_mul,map_pow,map_pow] at hc
  change (d:K)*(α:K) = (w:K)^2*((u:𝓞 K):K)*(piTwo θ hθ:K)^m.val at hc
  rw [hz,he] at hc
  refine ⟨a,m,q/d,(w:K)*z/b,?_⟩
  rw [Rat.cast_div,Rat.cast_natCast]
  field_simp
  linear_combination hc

end FctCubeSeven.C5.Octic
