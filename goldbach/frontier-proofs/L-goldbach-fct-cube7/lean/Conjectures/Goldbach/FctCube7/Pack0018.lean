import Conjectures.Goldbach.FctCube7.OcticNorm
import Conjectures.Goldbach.FctCube7.Pack0005
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.ComputeDegree

section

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

end

section

/- Source: reduction of the octic in Poonen, Schaefer and Stoll,
section 11. A monic polynomial in the generator divided by 19949
is integral by completing one square, so no integral basis assumption
is needed for the discriminant and Minkowski bounds. -/

noncomputable section
namespace FctCubeSeven.C5.Octic
open NumberField Polynomial Module

def lift7 {R : Type} [CommRing R] (x : R) : R :=
  x^7 - 1506*x^6 - 3138*x^5 + 4191*x^4 + 3784*x^3 - 858*x^2 - 2737*x - 2077

private theorem square {R : Type} [CommRing R] (x : R) (h : Rel x) :
    (lift7 x - 19949*272)^2 =
      19949^2 * (40*x^6 + 84*x^5 - 107*x^4 - 100*x^3 + 4*x^2 + 76*x + 74062) := by
  unfold Rel at h
  unfold lift7
  linear_combination (x^6 - 3014*x^5 + 2267788*x^4 + 4924462*x^3 - 12617583*x^2 -
    12529968*x + 69078319)*h

variable {K : Type} [Field K] [NumberField K]

private theorem integral (θ : 𝓞 K) (hθ : Rel θ) :
    IsIntegral ℤ (lift7 (θ:K) / 19949) := by
  let y := (40*θ^6 + 84*θ^5 - 107*θ^4 - 100*θ^3 + 4*θ^2 + 76*θ + 74062)
  have he : (lift7 (θ:K) / 19949 - 272)^2 = (y:K) := by
    change _ = algebraMap (𝓞 K) K y
    dsimp only [y]
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat]
    have h := square (θ:K) (hθ.map (algebraMap (𝓞 K) K))
    field_simp
    linear_combination h
  have hy : IsIntegral ℤ ((lift7 (θ:K) / 19949 - 272)^2) := he.symm ▸ y.2
  have ha : IsIntegral ℤ (272:K) :=
    isIntegral_natCast (R := ℤ) (B := K) 272
  simpa only [sub_add_cancel] using (hy.of_pow (by decide : (0:ℕ)<2)).add ha

def basisSeven (θ : 𝓞 K) (hθ : Rel θ) : 𝓞 K :=
  ⟨lift7 (θ:K) / 19949, integral θ hθ⟩

theorem basisSeven_eq (θ : 𝓞 K) (hθ : Rel θ) :
    19949 * basisSeven θ hθ = lift7 θ := by
  apply IsFractionRing.injective (𝓞 K) K
  rw [map_mul,map_ofNat]
  change 19949 * (lift7 (θ:K) / 19949) = _
  rw [mul_div_cancel₀ _ (by norm_num : (19949:K) ≠ 0)]
  simp only [lift7,map_pow,map_sub,map_add,map_mul,map_ofNat]

set_option maxHeartbeats 1600000 in
theorem field_disc (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K)
    (hp : P.gen = (θ:K)) (hd : P.dim = 8) :
    ∃ n : ℤ, -2459086221312 = NumberField.discr K * n^2 := by
  let F := fun i : Fin 8 => if i = 7 then lift7 (X:ℚ[X]) else X ^ i.val
  let m := fun i : Fin 8 => if i = 7 then (19949:ℤ) else 1
  have hF (i : Fin 8) : (F i).Monic := by
    dsimp only [F]
    split
    · unfold lift7; monicity!
    · exact monic_X_pow _
  have hdeg (i : Fin 8) : (F i).natDegree = i.val := by
    dsimp only [F]
    split
    · subst i
      change (lift7 (X:ℚ[X])).natDegree = 7
      unfold lift7
      compute_degree!
    · rw [natDegree_X_pow]
  have hm (i : Fin 8) : m i ≠ 0 := by dsimp only [m]; split <;> norm_num
  have hi (i : Fin 8) : IsIntegral ℤ (aeval (((1:ℤ):K)*P.gen) (F i) / (m i:K)) := by
    dsimp only [F,m]
    rw [Int.cast_one,one_mul,hp]
    by_cases e : i = 7
    · simp only [ite_eq_left e, lift7, map_pow, map_sub, map_add, map_mul, map_ofNat,
        aeval_X,Int.cast_ofNat]
      exact integral θ hθ
    · simp only [ite_eq_right e, map_pow, aeval_X, Int.cast_one, div_one]
      exact (show IsIntegral ℤ (θ:K) from θ.2).pow _
  obtain ⟨n,hn⟩ := FctCubeSeven.Octic.triangular_discr P hd 1 F m hF hdeg hm hi
  have hprod : ∏ i : Fin 8, m i = 19949 := by simp [m]
  rw [power_discr θ hθ P hp hd, hprod, Int.cast_one, Int.cast_ofNat, one_pow, one_mul] at hn
  refine ⟨n,?_⟩
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_neg, Int.cast_ofNat, Int.cast_mul, Int.cast_pow]
  linear_combination hn / 397962601

open NumberField.InfinitePlace Real

set_option maxHeartbeats 1600000 in
theorem minkowski_lt (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 8) :
    (4 / π) ^ nrComplexPlaces K * ((Nat.factorial (finrank ℚ K) : ℝ) /
      (finrank ℚ K) ^ (finrank ℚ K) * √|NumberField.discr K|) < 7779 := by
  have hf : finrank ℚ K = 8 := P.finrank.trans hd
  obtain ⟨n,hn⟩ := field_disc θ hθ P hP hd
  have hneg : NumberField.discr K < 0 := by
    by_contra! h
    have h' := mul_nonneg h (sq_nonneg n)
    rw [← hn] at h'
    norm_num at h'
  have hr : nrComplexPlaces K ≤ 3 := by
    have hh := card_add_two_mul_card_eq_rank K
    by_contra! h
    have h4 : nrComplexPlaces K = 4 := by omega
    have hs := sign_discr K
    rw [Int.sign_eq_neg_one_of_neg hneg, h4] at hs
    norm_num at hs
  have hD : |NumberField.discr K| ≤ 2459086221312 := by
    have hu := Int.natAbs_le_of_dvd_ne_zero (show NumberField.discr K ∣ -2459086221312 from ⟨_, hn⟩) (by decide)
    rw [Int.abs_eq_natAbs]
    omega
  have hs : √|NumberField.discr K| ≤ (1568148 : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    have hh : (↑|NumberField.discr K| : ℝ) ≤ 2459086221312 := by exact_mod_cast hD
    rw [Int.cast_abs] at hh
    norm_num
    linarith
  have hp : (4 / π) ^ nrComplexPlaces K ≤ ((4 : ℝ) / 3.141592) ^ 3 := by
    calc
      _ ≤ (4 / π) ^ 3 := pow_le_pow_right₀ ((one_le_div Real.pi_pos).mpr Real.pi_lt_four.le) hr
      _ ≤ _ := by gcongr; exact Real.pi_gt_d6.le
  rw [hf]
  calc
    _ ≤ ((4 : ℝ) / 3.141592) ^ 3 * ((Nat.factorial 8 : ℝ) / (8 : ℝ) ^ 8 * 1568148) := by
      simp only [Nat.cast_ofNat]
      exact mul_le_mul hp (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)
        (by positivity)
    _ < _ := by norm_num [Nat.factorial]

end FctCubeSeven.C5.Octic
end

end

section

/- Exact arithmetic for the octic in Poonen, Schaefer and Stoll, section
11. Horner products are reduced by the defining polynomial at every step.
The finite checks use the same operations over integers and residue fields. -/

namespace FctCubeSeven.C5.Octic
structure Row where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ

namespace Row
def value {R : Type} [CommRing R] (t : R) (u : Row) : R :=
  (u.a:R) + (u.b:R)*t^1 + (u.c:R)*t^2 + (u.d:R)*t^3 + (u.e:R)*t^4 + (u.f:R)*t^5 + (u.g:R)*t^6 + (u.h:R)*t^7

def scalar (n : ℤ) : Row := ⟨n,0,0,0,0,0,0,0⟩
def point : Row := ⟨0,1,0,0,0,0,0,0⟩

def step (d : ℤ) (a b : Row) : Row :=
  ⟨d*a.a+123*b.h, d*a.b+b.a+30*b.h, d*a.c+b.b-84*b.h,
    d*a.d+b.c, d*a.e+b.d+21*b.h, d*a.f+b.e, d*a.g+b.f, d*a.h+b.g-2*b.h⟩

def prod (a b : Row) : Row :=
  step b.a a (step b.b a (step b.c a (step b.d a
    (step b.e a (step b.f a (step b.g a (step b.h a (scalar 0))))))))

def sub (a b : Row) : Row :=
  ⟨a.a-b.a, a.b-b.b, a.c-b.c, a.d-b.d, a.e-b.e, a.f-b.f, a.g-b.g, a.h-b.h⟩

def rem (a : Row) (p : ℕ) : Row :=
  ⟨a.a % p, a.b % p, a.c % p, a.d % p, a.e % p, a.f % p, a.g % p, a.h % p⟩

def quotient (a : Row) (p : ℕ) : Row :=
  ⟨a.a / p, a.b / p, a.c / p, a.d / p, a.e / p, a.f / p, a.g / p, a.h / p⟩

def exactEq (a b : Row) : Bool :=
  a.a == b.a && a.b == b.b && a.c == b.c && a.d == b.d && a.e == b.e && a.f == b.f && a.g == b.g && a.h == b.h

theorem matched {a b : Row} (h : a.exactEq b = true) : a = b := by
  cases a
  cases b
  simp only [exactEq, Bool.and_eq_true, beq_iff_eq] at h
  simp_all

theorem value_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (t : R) (u : Row) :
    f (value t u) = value (f t) u := by
  simp only [value,map_add,map_mul,map_intCast,map_pow]

variable {R : Type} [CommRing R] {t : R}

theorem value_scalar (t : R) (n : ℤ) : value t (scalar n) = (n:R) := by
  simp [value,scalar]

theorem value_point (t : R) : value t point = t := by
  simp [value,point]

theorem value_step (ht : Rel t) (d : ℤ) (a b : Row) :
    value t (step d a b) = (d:R)*value t a+t*value t b := by
  simp only [step,value,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  unfold Rel at ht
  linear_combination -(b.h:R)*ht

theorem value_prod (ht : Rel t) (a b : Row) :
    value t (prod a b) = value t a * value t b := by
  unfold prod
  simp only [value_step ht,value_scalar,Int.cast_zero]
  dsimp only [value]
  ring

theorem value_sub (t : R) (a b : Row) :
    value t (sub a b) = value t a - value t b := by
  simp only [sub,value,Int.cast_sub]
  ring

theorem value_rem (t : R) (p : ℕ) [CharP R p] (a : Row) :
    value t (rem a p) = value t a := by
  simp only [rem,value,← CharP.intCast_eq_intCast_mod R p]

theorem value_quot (t : R) (p : ℕ) (a : Row) :
    value t a = value t (rem a p) + p * value t (quotient a p) := by
  have he (b : ℤ) : ((b % p : ℤ):R) + (p:R)*((b / p:ℤ):R) = (b:R) := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast] using
      congrArg (fun z : ℤ => (z:R)) (Int.emod_add_mul_ediv b p)
  dsimp only [rem,value,quotient]
  linear_combination -t^0*he a.a + -t^1*he a.b + -t^2*he a.c + -t^3*he a.d + -t^4*he a.e + -t^5*he a.f + -t^6*he a.g + -t^7*he a.h

def digits (p n : ℕ) : Row :=
  let a := n / p
  let b := a / p
  let c := b / p
  let d := c / p
  let e := d / p
  let f := e / p
  let g := f / p
  ⟨n % p,a % p,b % p,c % p,d % p,e % p,f % p,g % p⟩

def powering (p : ℕ) : ℕ → ℕ → Row
  | 0, _ => scalar 1
  | n+1, q =>
    let w := powering p n (q/2)
    let z := prod w w
    if q % 2 = 0 then rem z p else rem (step 0 point z) p

theorem value_powering (p : ℕ) [CharP R p] (ht : Rel t) (n q : ℕ) (hq : q < 2^n) :
    value t (powering p n q) = t^q := by
  induction n generalizing q with
  | zero =>
    have h : q = 0 := by rw [pow_zero] at hq; omega
    rw [powering,value_scalar,h,Int.cast_one,pow_zero]
  | succ n ih =>
    rw [pow_succ] at hq
    have hh := ih (q/2) (by omega)
    rw [powering]
    split
    · rename_i h
      rw [value_rem,value_prod ht,hh,← pow_add,show q/2 + q/2=q by omega]
    · rename_i h
      rw [value_rem,value_step ht,Int.cast_zero,zero_mul,zero_add,value_prod ht,hh,
        ← pow_add,← pow_succ',show q/2 + q/2 + 1=q by omega]

end Row
end FctCubeSeven.C5.Octic

end
