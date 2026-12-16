import Conjectures.Goldbach.FctCube7.OcticNorm
import Conjectures.Goldbach.FctCube7.OcticLattice
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.ComputeDegree

/- Source: the octic from Poonen, Schaefer and Stoll, section 11.
Its irreducibility is forced jointly at three and five. The power
discriminant calculation uses fraction free Euclidean steps. -/

noncomputable section
namespace FctCubeSeven.C5.Octic
open NumberField Polynomial Module

def Rel {R : Type} [CommRing R] (x : R) : Prop :=
  x^8 + 2*x^7 - 21*x^4 + 84*x^2 - 30*x - 123 = 0

def poly (R : Type) [CommRing R] : R[X] :=
  X^8 + 2*X^7 - 21*X^4 + 84*X^2 - 30*X - 123

theorem degree (R : Type) [CommRing R] [Nontrivial R] : (poly R).natDegree = 8 := by
  unfold poly
  compute_degree!

theorem monic (R : Type) [CommRing R] [Nontrivial R] : (poly R).Monic := by
  unfold poly
  monicity!

theorem poly_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    (poly R).map f = poly S := by
  simp only [poly, Polynomial.map_X, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_ofNat]

theorem Rel.map {R S : Type} [CommRing R] [CommRing S] {x : R}
    (hx : Rel x) (f : R →+* S) : Rel (f x) := by
  unfold Rel at hx
  simpa only [map_add, map_pow, map_mul, map_sub, map_ofNat, map_zero, Rel] using congrArg f hx

theorem poly_root {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (x : S) :
    aeval x (poly R) = 0 ↔ Rel x := by
  simp only [Rel, poly, map_add, map_pow, map_mul, map_sub, map_ofNat, aeval_X]

private theorem five : ∀ x : ZMod 5, x^8 + 2*x^7 - 21*x^4 + 84*x^2 - 30*x - 123 ≠ 0 := by
  decide

set_option maxHeartbeats 1200000 in
private theorem part {f g : ℤ[X]} (hf : f.Monic) (h : f * g = poly ℤ)
    (h0 : ¬(3 : ℤ) ∣ f.eval 0) : f.natDegree = 0 := by
  let m := Int.castRingHom (ZMod 3)
  have hc : IsCoprime (f.map m) (X ^ 7) := by
    apply IsCoprime.pow_right
    apply IsCoprime.symm
    apply (prime_X.coprime_iff_not_dvd).mpr
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_zero_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr h0
  have hd : f.map m ∣ X ^ 7 * (X + 2) := by
    refine ⟨g.map m, ?_⟩
    rw [← Polynomial.map_mul, h, poly_map, poly]
    rw [show (21 : (ZMod 3)[X]) = 0 by
          simpa only [map_ofNat, map_zero] using congrArg C (show (21 : ZMod 3) = 0 by decide),
        show (84 : (ZMod 3)[X]) = 0 by
          simpa only [map_ofNat, map_zero] using congrArg C (show (84 : ZMod 3) = 0 by decide),
        show (30 : (ZMod 3)[X]) = 0 by
          simpa only [map_ofNat, map_zero] using congrArg C (show (30 : ZMod 3) = 0 by decide),
        show (123 : (ZMod 3)[X]) = 0 by
          simpa only [map_ofNat, map_zero] using congrArg C (show (123 : ZMod 3) = 0 by decide)]
    ring
  have he : (X + 2 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
  have hb := natDegree_le_of_dvd (hc.dvd_of_dvd_mul_left hd)
    (show (X + 2 : (ZMod 3)[X]) ≠ 0 from fun h1 => by rw [h1, natDegree_zero] at he; contradiction)
  rw [hf.natDegree_map, he] at hb
  by_contra hn
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let m5 := Int.castRingHom (ZMod 5)
  have hd5 : (f.map m5).natDegree = 1 := by rw [hf.natDegree_map]; omega
  obtain ⟨a, ha⟩ := exists_root_of_natDegree_eq_one hd5
  have ht : (poly (ZMod 5)).eval a = 0 := by
    rw [← poly_map m5, ← h, Polynomial.map_mul, eval_mul, ha.eq_zero, zero_mul]
  simp only [poly, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat] at ht
  exact five a ht

theorem irreducible : Irreducible (poly ℚ) := by
  rw [← poly_map (Int.castRingHom ℚ),
    ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast (monic ℤ).isPrimitive,
    (monic ℤ).irreducible_iff_natDegree]
  refine ⟨fun h => ?_, fun f g hf hg h => ?_⟩
  · have he := degree ℤ
    rw [h, natDegree_one] at he
    contradiction
  by_cases hu : (3 : ℤ) ∣ f.eval 0
  · right
    apply part hg ((mul_comm _ _).trans h)
    intro hv
    have hd := mul_dvd_mul hu hv
    rw [← eval_mul,h] at hd
    norm_num [poly] at hd
  exact .inl (part hf h hu)

private theorem with_generator {R : Prop} {K : Type} [Field K] [NumberField K]
    (P : PowerBasis ℚ K) (he : Rel P.gen) (hd : P.dim = 8)
    (h : ∀ θ : 𝓞 K, Rel θ → ∀ P : PowerBasis ℚ K, P.gen = (θ : K) → P.dim = 8 → R) :
    R := by
  let θ : 𝓞 K := ⟨P.gen, ⟨poly ℤ, monic ℤ, (poly_root P.gen).mpr he⟩⟩
  have ht : Rel θ := by
    unfold Rel
    apply IsFractionRing.injective (𝓞 K) K
    simp only [map_pow, map_mul, map_add, map_sub, map_zero, map_ofNat]
    exact he
  exact h θ ht P rfl hd

set_option maxHeartbeats 600000 in
theorem with_field {R : Prop}
    (h : ∀ {K : Type} [Field K] [NumberField K], ∀ θ : 𝓞 K, Rel θ →
      ∀ P : PowerBasis ℚ K, P.gen = (θ : K) → P.dim = 8 → R) : R := by
  let f := poly ℚ
  have hf : Fact (Irreducible f) := ⟨irreducible⟩
  let P := AdjoinRoot.powerBasis hf.out.ne_zero
  have he : Rel P.gen := by
    have hh := AdjoinRoot.eval₂_root f
    unfold f poly at hh
    simp only [eval₂_add, eval₂_mul, eval₂_X, eval₂_pow, eval₂_sub, eval₂_ofNat] at hh
    exact hh
  exact with_generator (K := AdjoinRoot f) P he (degree ℚ) h

variable {K : Type} [Field K] [NumberField K]

theorem minimal (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) : minpoly ℚ P.gen = poly ℚ := by
  symm
  apply minpoly.eq_of_irreducible_of_monic irreducible _ (monic ℚ)
  rw [poly_root, hP]
  exact hθ.map (algebraMap (𝓞 K) K)

theorem shifted_norm (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 8) (r : ℚ) :
    Algebra.norm ℚ ((θ : K) - algebraMap ℚ K r) =
      r ^ 8 + 2*r ^ 7 - 21*r ^ 4 + 84*r ^ 2 - 30*r - 123 := by
  have hm := minimal θ hθ P hP
  rw [← charpoly_leftMulMatrix P] at hm
  have he := congrArg (Polynomial.eval r) hm
  rw [Matrix.eval_charpoly] at he
  have hc : Algebra.leftMulMatrix P.basis (algebraMap ℚ K r) = Matrix.scalar _ r :=
    (Algebra.leftMulMatrix P.basis).commutes r
  rw [← hP, Algebra.norm_eq_matrix_det P.basis, map_sub, hc, ← neg_sub,
    Matrix.det_neg, he, Fintype.card_fin, hd]
  simp only [poly, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
  ring

private theorem euclid (f g h q : ℚ[X]) (a b d : ℚ) (m : ℕ)
    (ha : a ≠ 0) (hdeg : g.natDegree ≤ m + 1) (hh : h.natDegree ≤ m)
    (hc : g.coeff (m+1) = d) (hq : q.natDegree ≤ 1)
    (he : C a * f = C b * h + g * q) :
    resultant f g (m+2) (m+1) = (b^(m+1)/a^(m+1)) *
      ((-1)^((m+1)*2)*d^2*((-1)^(m*(m+1))*resultant g h (m+1) m)) := by
  apply mul_left_cancel₀ (pow_ne_zero (m+1) ha)
  rw [← resultant_C_mul_left, he, resultant_add_mul_left _ _ _ _ _ (by omega) hdeg,
    resultant_C_mul_left, resultant_add_left_deg _ _ m _ 2 hh, hc, resultant_comm,
    ← mul_assoc (a ^ (m + 1)), mul_div_cancel₀ _ (pow_ne_zero _ ha)]

private def e7 : ℚ[X] := 8*X^7+14*X^6-84*X^3+168*X-30
private def e6 : ℚ[X] := -X^6-24*X^4+6*X^3+144*X^2-72*X-279
private def e5 : ℚ[X] := -2*X^5-3*X^4+12*X^3+15*X^2-32*X-41
private def e4 : ℚ[X] := -129*X^4+30*X^3+685*X^2-302*X-1239
private def e3 : ℚ[X] := 398*X^3+889*X^2-3244*X-5352
private def e2 : ℚ[X] := -92273*X^2+47668*X+260364
private def e1 : ℚ[X] := -27869756*X-40552717
private def e0 : ℚ[X] := -1

set_option maxHeartbeats 2500000 in
private theorem resultant_disc : resultant (poly ℚ) e7 8 7 = -978624348716585152512 := by
  rw [euclid (poly ℚ) e7 e6 (8*X+2) 64 28 (8) 6 (by norm_num)
    (by unfold e7; compute_degree!) (by unfold e6; compute_degree!)
    (by unfold e7; compute_degree!) (by compute_degree!) (by
      simp only [poly, e7, e6, map_ofNat]
      ring)]
  rw [euclid e7 e6 e5 (-8*X-14) 1 96 (-1) 5 (by norm_num)
    (by unfold e6; compute_degree!) (by unfold e5; compute_degree!)
    (by unfold e6; compute_degree!) (by compute_degree!) (by
      simp only [e7, e6, e5, map_ofNat, map_one]
      ring)]
  rw [euclid e6 e5 e4 (2*X-3) 4 1 (-2) 4 (by norm_num)
    (by unfold e5; compute_degree!) (by unfold e4; compute_degree!)
    (by unfold e5; compute_degree!) (by compute_degree!) (by
      simp only [e6, e5, e4, map_ofNat, map_one]
      ring)]
  rw [euclid e5 e4 e3 (258*X+447) 16641 24 (-129) 3 (by norm_num)
    (by unfold e4; compute_degree!) (by unfold e3; compute_degree!)
    (by unfold e4; compute_degree!) (by compute_degree!) (by
      simp only [e5, e4, e3, map_ofNat]
      ring)]
  rw [euclid e4 e3 e2 (126621-51342*X) 158404 1849 (398) 2 (by norm_num)
    (by unfold e3; compute_degree!) (by unfold e2; compute_degree!)
    (by unfold e3; compute_degree!) (by compute_degree!) (by
      simp only [e4, e3, e2, map_ofNat]
      ring)]
  rw [euclid e3 e2 e1 (-36724654*X-101002561) 8514306529 475212 (-92273) 1 (by norm_num)
    (by unfold e2; compute_degree!) (by unfold e1; compute_degree!)
    (by unfold e2; compute_degree!) (by compute_degree!) (by
      simp only [e3, e2, e1, map_ofNat]
      ring)]
  rw [euclid e2 e1 e0 (2571625995388*X-5070416384749) 776723299499536 3388375571992121929 (-27869756) 0 (by norm_num)
    (by unfold e1; compute_degree!) (by unfold e0; compute_degree!)
    (by unfold e1; compute_degree!) (by compute_degree!) (by
      simp only [e2, e1, e0, map_ofNat]
      ring)]
  rw [show e0 = C (-1) by simp [e0], resultant_C_right]
  norm_num

set_option maxHeartbeats 1200000 in
theorem power_discr (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 8) :
    Algebra.discr ℚ P.basis = -978624348716585152512 := by
  have hder : (poly ℚ).derivative = e7 := by
    unfold poly e7
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_pow,
      derivative_ofNat, derivative_X]
    norm_num
    simp only [map_ofNat]
    ring
  rw [Algebra.discr_powerBasis_eq_norm ℚ P, FctCubeSeven.Octic.norm_resultant,
    minimal θ hθ P hP, P.finrank.trans hd, degree, hder,
    show e7.natDegree = 7 by unfold e7; compute_degree!, resultant_disc]
  norm_num

end FctCubeSeven.C5.Octic
end
