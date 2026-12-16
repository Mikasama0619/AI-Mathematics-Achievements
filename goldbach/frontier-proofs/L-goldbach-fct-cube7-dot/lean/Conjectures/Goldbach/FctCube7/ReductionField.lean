import Conjectures.Goldbach.FctCube7.OcticSlope
import Conjectures.Goldbach.FctCube7.NoStable
import Conjectures.Goldbach.FctCube7.OcticLattice
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Conjectures.Goldbach.FctCube7.OcticNorm
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Conjectures.Goldbach.FctCube7.OcticDistinct

/- Source: the projective parameters in Poonen, Schaefer and Stoll,
   sections 5 and 6. The rational-root exclusion is the explicit
   Eisenstein and diagonal descent, not a converse assumption about
   the mod seven Galois action. -/

namespace FctCubeSeven.Octic
open Polynomial CubeSeven.XSeven

theorem eval_poly (j t : ℚ) :
    (poly j).eval t = (t ^ 2 + 13 * t + 49) * (t ^ 2 + 5 * t + 1) ^ 3 - j * t := by
  simp only [poly, num, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_one, eval_add, eval_mul,
    eval_pow, eval_X, eval_ofNat, eval_one, eval_monomial, pow_one, neg_mul, sub_eq_add_neg]

theorem no_root {a b c : ℤ} (h : Signed a b c) (t : ℚ) :
    ¬(poly (1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7)).IsRoot t := by
  intro ht
  rw [IsRoot, eval_poly] at ht
  have ht0 : t ≠ 0 := by
    rintro rfl
    norm_num at ht
  have hj : 1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7 =
      (t ^ 2 + 13 * t + 49) * (t ^ 2 + 5 * t + 1) ^ 3 / t :=
    (eq_div_iff ht0).mpr (sub_eq_zero.mp ht).symm
  obtain ⟨ha, hb, hc, _, _, hbc, he⟩ := h
  have hbc' : IsCoprime b c := Int.isCoprime_iff_gcd_eq_one.mpr hbc
  obtain ⟨u, v, d, w, huv, h3, hD, hw, hsplit⟩ :=
    normalized_parameter a b c (by omega) (by omega) (by omega) hbc' he t ht0 hj
  obtain ⟨x, y, hxy, hp⟩ := primitive_split u v d w huv h3 hD hsplit
  have hn : x * y * (x - y) ≠ 0 := by
    rw [hp]
    exact mul_ne_zero (by decide) (pow_ne_zero _ hw)
  exact no_septic (diagonal_septics hxy hn hp)

private theorem pole {a b c : ℤ} (h : Signed a b c) (p : ℕ) [hp : Fact p.Prime]
    (hd : (p : ℤ) ∣ c) (hv : 0 < padicValRat p 1728 ∧ padicValRat p 1728 < 7) :
    Irreducible (poly (1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7)) := by
  have hb := h.2.1
  have hc := h.2.2.1
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hbc : IsCoprime b c := Int.isCoprime_iff_gcd_eq_one.mpr h.2.2.2.2.2.1
  have hpb : ¬(p : ℤ) ∣ b := fun hd' => hp'.not_isUnit (hbc.isUnit_of_dvd' hd' hd)
  have hpc : padicValInt p c ≠ 0 := fun he =>
    ((padicValInt.eq_zero_iff.mp he).resolve_left hp.out.ne_one).elim (by omega) (· hd)
  have hn : 1728 * (b : ℚ) ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hb0)
  have he : padicValRat p (1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7) =
      padicValRat p 1728 - 7 * (padicValInt p c : ℤ) := by
    rw [padicValRat.div hn (pow_ne_zero _ hc0),
      padicValRat.mul (by norm_num : (1728 : ℚ) ≠ 0) (pow_ne_zero _ hb0),
      padicValRat.pow, padicValRat.pow, padicValRat.of_int, padicValRat.of_int,
      padicValInt.eq_zero_of_not_dvd hpb]
    norm_num
  exact irreducible p (div_ne_zero hn (pow_ne_zero _ hc0)) (by omega) (by omega) (no_root h)

theorem frey_octic {a b c : ℤ} (h : Signed a b c) (hc : 2 ∣ c ∨ 3 ∣ c) :
    Irreducible (poly (1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7)) := by
  have ht (p : ℕ) [Fact p.Prime] : padicValRat p 1728 =
      6 * padicValRat p 2 + 3 * padicValRat p 3 := by
    rw [show (1728 : ℚ) = 2 ^ 6 * 3 ^ 3 by norm_num,
      padicValRat.mul (by norm_num : (2 : ℚ) ^ 6 ≠ 0) (by norm_num : (3 : ℚ) ^ 3 ≠ 0),
      padicValRat.pow, padicValRat.pow]
    norm_num
  rcases hc with h2 | h3
  · apply pole h 2 (by exact_mod_cast h2)
    have hs : padicValRat 2 (2 : ℚ) = 1 := by
      simpa using padicValRat.self (p := 2) (by decide)
    have hn : padicValRat 2 (3 : ℚ) = 0 := by
      simpa using (padicValRat.of_nat (p := 2) (n := 3)).trans
        (by rw [multiplicity_primes (by decide : 2 ≠ 3), Nat.cast_zero])
    norm_num [ht 2, hs, hn]
  · apply pole h 3 (by exact_mod_cast h3)
    have hs : padicValRat 3 (3 : ℚ) = 1 := by
      simpa using padicValRat.self (p := 3) (by decide)
    have hn : padicValRat 3 (2 : ℚ) = 0 := by
      simpa using (padicValRat.of_nat (p := 3) (n := 2)).trans
        (by rw [multiplicity_primes (by decide : 3 ≠ 2), Nat.cast_zero])
    norm_num [ht 3, hs, hn]

end FctCubeSeven.Octic

/- Source: X₀(7) in Poonen, Schaefer and Stoll, sections 5 and 6.
The change of variables by a seventh root takes place in an algebraic
closure only for the integrality check. The final lattice remains in
the original octic field. -/

namespace FctCubeSeven.Octic

open Polynomial

private theorem integral_root {L : Type} [Field L] [CharZero L] (u v : L) (d : ℤ)
    (hv : IsIntegral ℤ v)
    (he : (u^2 + 13*v*u + 49*v^2)*(u^2 + 5*v*u + v^2)^3 = d*u) :
    IsIntegral ℤ u := by
  let R := integralClosure ℤ L
  let w : R := ⟨v,hv⟩
  let p : R[X] := (X^2 + C (13*w)*X + C (49*w^2))*(X^2 + C (5*w)*X + C (w^2))^3 - C (d:R)*X
  apply isIntegral_trans (A := R) u
  refine ⟨p,by unfold p; monicity!,?_⟩
  rw [← aeval_def]
  have hw : algebraMap R L w = v := rfl
  simp only [p,map_sub,map_mul,map_add,map_pow,aeval_X,aeval_C,map_ofNat,map_intCast,hw,
    he,sub_self]

variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 1600000 in
theorem octic_seventh (x : K) (c b m : ℤ) (hm : m ≠ 0)
    (hc : m ∣ c^7) (hb : m ∣ (12*b)^3)
    (he : (x^2+13*c*x+49*(c:K)^2)*(x^2+5*c*x+(c:K)^2)^3=(12*(b:K))^3*x) :
    IsIntegral ℤ (x^7 / (m:K)) := by
  let L := AlgebraicClosure K
  let j := algebraMap K L
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (m:L) (by decide : 0 < 7)
  have hmL : (m:L) ≠ 0 := by exact_mod_cast hm
  have ht₀ : t ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : (7:ℕ) ≠ 0)] at ht
    exact hmL ht.symm
  obtain ⟨e,he'⟩ := hc
  have hv : IsIntegral ℤ ((c:L) / t) := by
    apply IsIntegral.of_pow (by decide : 0 < 7)
    have h' : (c:L)^7 = (m:L)*e := by exact_mod_cast he'
    rw [div_pow,h',ht,mul_div_cancel_left₀ _ hmL]
    exact isIntegral_intCast _
  obtain ⟨d,hd⟩ := hb
  have h' : (12*(b:L))^3 = t^7*(d:L) := by
    rw [ht]
    exact_mod_cast hd
  have hE := congrArg j he
  simp only [map_mul,map_pow,map_add,map_intCast,map_ofNat,h'] at hE
  have hu : IsIntegral ℤ (j x/t) := by
    apply integral_root _ _ d hv
    field_simp
    linear_combination hE
  apply (isIntegral_algebraMap_iff (B := L)).mp
  change IsIntegral ℤ (j (x^7/(m:K)))
  rw [map_div₀,map_pow,map_intCast,← ht,← div_pow]
  exact hu.pow 7

theorem octic_fraction {x : K} {m : ℤ} (hm : m ≠ 0)
    (hi : IsIntegral ℤ (x^7 / (m:K))) (i : ℕ) (n : ℤ) (hn : n^7 ∣ m^i) :
    IsIntegral ℤ (x^i / (n:K)) := by
  apply IsIntegral.of_pow (by decide : 0 < 7)
  have hn₀ : n ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : (7:ℕ) ≠ 0),zero_dvd_iff] at hn
    exact pow_ne_zero i hm hn
  obtain ⟨d,hd⟩ := hn
  have h₁ : (n:K) ≠ 0 := by exact_mod_cast hn₀
  have h₂ : (m:K) ≠ 0 := by exact_mod_cast hm
  have hd' : (m:K)^i = (n:K)^7 * d := by exact_mod_cast hd
  have eq : (x^i/(n:K))^7 = (x^7/(m:K))^i * d := by
    rw [div_pow,div_pow,← pow_mul,← pow_mul,mul_comm i 7]
    field_simp
    rw [hd']
    ring
  rw [eq]
  exact (hi.pow i).mul (isIntegral_intCast _)

theorem wild_lattice (P : PowerBasis ℚ K) (hd : P.dim = 8)
    (c : ℤ) (p q : ℕ) (hp : 0 < p)
    (hi : IsIntegral ℤ (((c:K)*P.gen)^7 / (p:K)^q)) :
    ∃ n : ℤ, (c:ℚ)^56 * Algebra.discr ℚ P.basis =
      (p:ℚ)^(2 * ∑ i : Fin 8, (q*i.val)/7) * (NumberField.discr K : ℚ) * (n:ℚ)^2 := by
  let m := fun i : Fin 8 => (p:ℤ) ^ ((q*i.val)/7)
  let F := fun i : Fin 8 => (X:ℚ[X]) ^ i.val
  have hp' : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have hm (i : Fin 8) : m i ≠ 0 := pow_ne_zero _ hp'
  have h : IsIntegral ℤ (((c:K)*P.gen)^7 / (↑((p:ℤ)^q):K)) := by
    rw [Int.cast_pow,Int.cast_natCast]
    exact hi
  have hI (i : Fin 8) :
      IsIntegral ℤ (aeval ((c:K)*P.gen) (F i) / (m i:K)) := by
    rw [show F i = X ^ i.val from rfl,map_pow,aeval_X]
    apply octic_fraction (pow_ne_zero q hp') h
    unfold m
    rw [← pow_mul,← pow_mul]
    exact pow_dvd_pow _ (Nat.div_mul_le_self _ _)
  obtain ⟨n,hn⟩ := triangular_discr P hd c F m (fun _ => monic_X_pow _)
    (fun _ => natDegree_X_pow _) hm hI
  refine ⟨n,?_⟩
  unfold m at hn
  rw [Finset.prod_pow_eq_pow_sum,Int.cast_pow,Int.cast_natCast,← pow_mul,mul_comm _ 2] at hn
  exact hn

end FctCubeSeven.Octic

/- Source: the branch equations over j = 0 and j = 1728 for X₀(7)
   in Poonen, Schaefer and Stoll. To remove spurious discriminant
   factors we build two explicit integral lattices, one for each
   of these branch values. -/

noncomputable section
namespace FctCubeSeven.Octic
open Polynomial

def quad (c : ℤ) : ℚ[X] := X ^ 2 + C (13 * (c : ℚ)) * X + C (49 * (c : ℚ) ^ 2)

def other (c : ℤ) : ℚ[X] := X ^ 2 + C (5 * (c : ℚ)) * X + C ((c : ℚ) ^ 2)

def quart (c : ℤ) : ℚ[X] := X ^ 4 + C (14 * (c : ℚ)) * X ^ 3 +
  C (63 * (c : ℚ) ^ 2) * X ^ 2 + C (70 * (c : ℚ) ^ 3) * X - C (7 * (c : ℚ) ^ 4)

variable {K : Type} [Field K] [NumberField K]

theorem octic_equation (P : PowerBasis ℚ K) {b c : ℤ} (hc : c ≠ 0)
    (hm : minpoly ℚ P.gen = poly (1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7)) :
    let x := (c : K) * P.gen
    (x ^ 2 + 13 * (c : K) * x + 49 * (c : K) ^ 2) *
      (x ^ 2 + 5 * (c : K) * x + (c : K) ^ 2) ^ 3 = (12 * (b : K)) ^ 3 * x := by
  let j : ℚ := 1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7
  have h : aeval P.gen (poly j) = 0 := hm ▸ minpoly.aeval ℚ P.gen
  rw [poly_eq] at h
  simp only [B, D, map_add, map_pow, map_mul, map_ofNat, map_one, aeval_X, aeval_C, map_neg] at h
  have hj : algebraMap ℚ K j * (c : K) ^ 7 = (12 * (b : K)) ^ 3 := by
    have h0 : (c : K) ≠ 0 := by exact_mod_cast hc
    unfold j
    rw [map_div₀, map_mul, map_ofNat, map_pow, map_pow,
      map_intCast, map_intCast, div_mul_cancel₀ _ (pow_ne_zero _ h0)]
    ring
  dsimp only
  linear_combination (c : K) ^ 8 * h + (c : K) * P.gen * hj

omit [NumberField K] in
theorem octic_integral {x : K} {b c : ℤ}
    (he : (x ^ 2 + 13 * (c : K) * x + 49 * (c : K) ^ 2) *
      (x ^ 2 + 5 * (c : K) * x + (c : K) ^ 2) ^ 3 = (12 * (b : K)) ^ 3 * x) :
    IsIntegral ℤ x := by
  refine ⟨(X ^ 2 + C (13 * c) * X + C (49 * c ^ 2)) *
    (X ^ 2 + C (5 * c) * X + C (c ^ 2)) ^ 3 - C ((12 * b) ^ 3) * X, ?_, ?_⟩
  · monicity!
  · rw [← aeval_def]
    simp only [map_sub, map_add, map_pow, map_mul, map_ofNat, aeval_X, aeval_C,
      show algebraMap ℤ K c = (c : K) from rfl, show algebraMap ℤ K b = (b : K) from rfl,
      sub_eq_zero]
    exact he

section
variable {L : Type} [Field L] [CharZero L]

theorem int_quart (x : L) {a b c : ℤ} (ha : a ≠ 0) (heq : a ^ 2 + b ^ 3 = c ^ 7)
    (he : (x ^ 2 + 13 * (c : L) * x + 49 * (c : L) ^ 2) *
      (x ^ 2 + 5 * (c : L) * x + (c : L) ^ 2) ^ 3 = (12 * (b : L)) ^ 3 * x) :
    IsIntegral ℤ (aeval x (quart c) / (↑(24 * a) : L)) := by
  have hx := octic_integral he
  have h0 : (↑(24 * a) : L) ≠ 0 := by exact_mod_cast mul_ne_zero (by decide : (24 : ℤ) ≠ 0) ha
  have heq' : (a : L) ^ 2 + (b : L) ^ 3 = (c : L) ^ 7 := by exact_mod_cast heq
  apply IsIntegral.of_pow (n := 2) (by decide)
  have hq : aeval x (quart c) ^ 2 =
      -3 * x * (↑(24 * a) : L) ^ 2 := by
    simp only [quart, map_sub, map_add, map_mul, map_pow, aeval_X, map_intCast,
      map_ofNat, Int.cast_mul, Int.cast_ofNat]
    linear_combination he + 1728 * x * heq'
  rw [div_pow, hq, mul_div_cancel_right₀ _ (pow_ne_zero _ h0)]
  have h3 : IsIntegral ℤ (3 : L) := isIntegral_natCast 3
  exact h3.neg.mul hx

theorem int_pair (x : L) {b c : ℤ} (hb : b ≠ 0)
    (he : (x ^ 2 + 13 * (c : L) * x + 49 * (c : L) ^ 2) *
      (x ^ 2 + 5 * (c : L) * x + (c : L) ^ 2) ^ 3 = (12 * (b : L)) ^ 3 * x) :
    IsIntegral ℤ (aeval x (quad c * other c) / (↑(12 * b) : L)) ∧
    IsIntegral ℤ (aeval x (quad c * other c ^ 2) / (((12 * b) ^ 2 : ℤ) : L)) := by
  have hx := octic_integral he
  have hd : IsIntegral ℤ (x ^ 2 + 13 * (c : L) * x + 49 * (c : L) ^ 2) := by
    have h13 : IsIntegral ℤ (13 : L) := isIntegral_natCast 13
    have h49 : IsIntegral ℤ (49 : L) := isIntegral_natCast 49
    have hc : IsIntegral ℤ (c : L) := isIntegral_intCast c
    exact ((hx.pow 2).add ((h13.mul hc).mul hx)).add (h49.mul (hc.pow 2))
  have h0 : 12 * (b : L) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hb)
  simp only [quad, other, map_add, map_mul, map_pow, aeval_X, map_intCast,
    map_ofNat, Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
  generalize x ^ 2 + 13 * (c : L) * x + 49 * (c : L) ^ 2 = d at he hd ⊢
  generalize x ^ 2 + 5 * (c : L) * x + (c : L) ^ 2 = u at he ⊢
  constructor
  · apply IsIntegral.of_pow (n := 3) (by decide)
    rw [show (d * u / (12 * (b : L))) ^ 3 = d ^ 2 * x by
      rw [div_pow, div_eq_iff (pow_ne_zero _ h0)]
      linear_combination d ^ 2 * he]
    exact (hd.pow 2).mul hx
  · apply IsIntegral.of_pow (n := 3) (by decide)
    rw [show (d * u ^ 2 / (12 * (b : L)) ^ 2) ^ 3 = d * x ^ 2 by
      rw [div_pow, div_eq_iff (pow_ne_zero _ (pow_ne_zero _ h0))]
      have hsq := congrArg (fun z : L => z ^ 2) he
      linear_combination d * hsq]
    exact hd.mul (hx.pow 2)

end

set_option maxHeartbeats 1200000 in
private theorem integral_lattice (P : PowerBasis ℚ K) (hd : P.dim = 8) (c : ℤ)
    (F G : ℚ[X]) (d e : ℤ) (hF : F.Monic) (hG : G.Monic)
    (h4 : F.natDegree = 4) (h6 : G.natDegree = 6) (hd0 : d ≠ 0) (he0 : e ≠ 0)
    (hx : IsIntegral ℤ ((c : K) * P.gen))
    (hi : IsIntegral ℤ (aeval ((c : K) * P.gen) F / (d : K)))
    (hj : IsIntegral ℤ (aeval ((c : K) * P.gen) G / (e : K))) :
    ∃ n : ℤ, (c : ℚ) ^ 56 * Algebra.discr ℚ P.basis =
      ((d : ℚ) ^ 2 * (e : ℚ) ^ 2) ^ 2 * (NumberField.discr K : ℚ) * (n : ℚ) ^ 2 := by
  let f := fun i : Fin 8 => if i.val < 4 then (X : ℚ[X]) ^ i.val else
    if i.val < 6 then F * X ^ (i.val - 4) else G * X ^ (i.val - 6)
  let m := fun i : Fin 8 => if i.val < 4 then (1 : ℤ) else if i.val < 6 then d else e
  have hf (i) : (f i).Monic := by
    unfold f
    split
    · exact monic_X_pow _
    split
    · exact hF.mul (monic_X_pow _)
    · exact hG.mul (monic_X_pow _)
  have hdeg (i) : (f i).natDegree = i.val := by
    unfold f
    split
    · rw [natDegree_X_pow]
    split
    · rw [hF.natDegree_mul (monic_X_pow _), h4, natDegree_X_pow]
      omega
    · rw [hG.natDegree_mul (monic_X_pow _), h6, natDegree_X_pow]
      omega
  have hm (i) : m i ≠ 0 := by unfold m; split_ifs <;> simp [hd0, he0]
  have hint (i) : IsIntegral ℤ (aeval ((c : K) * P.gen) (f i) / (m i : K)) := by
    unfold f m
    split_ifs
    · rw [Int.cast_one, div_one, aeval_X_pow]
      exact hx.pow _
    · rw [map_mul, aeval_X_pow, mul_div_right_comm]
      exact hi.mul (hx.pow _)
    · rw [map_mul, aeval_X_pow, mul_div_right_comm]
      exact hj.mul (hx.pow _)
  obtain ⟨n, hn⟩ := triangular_discr P hd c f m hf hdeg hm hint
  have hprod : ∏ i, m i = d ^ 2 * e ^ 2 := by
    simp [Fin.prod_univ_succ, m]
    ring
  rw [hprod, Int.cast_mul, Int.cast_pow, Int.cast_pow] at hn
  exact ⟨n, hn⟩

set_option maxHeartbeats 1200000 in
theorem two_lattices (P : PowerBasis ℚ K) {a b c : ℤ} (h : Signed a b c)
    (hm : minpoly ℚ P.gen = poly (1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7)) :
    (∃ n : ℤ, (c : ℚ) ^ 56 * Algebra.discr ℚ P.basis =
      (24 * (a : ℚ)) ^ 8 * (NumberField.discr K : ℚ) * (n : ℚ) ^ 2) ∧
    ∃ n : ℤ, (c : ℚ) ^ 56 * Algebra.discr ℚ P.basis =
      (12 * (b : ℚ)) ^ 12 * (NumberField.discr K : ℚ) * (n : ℚ) ^ 2 := by
  obtain ⟨ha, hb, hc, _, _, _, heq⟩ := h
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hd : P.dim = 8 := by rw [← P.natDegree_minpoly, hm, degree_eight]
  have he := octic_equation P (by omega) hm
  have hx := octic_integral he
  have h24 : 24 * a ≠ 0 := mul_ne_zero (by decide) ha0
  have h12 : 12 * b ≠ 0 := mul_ne_zero (by decide) hb0
  constructor
  · have hA : (quart c).Monic := by unfold quart; monicity!
    have h4 : (quart c).natDegree = 4 := by unfold quart; compute_degree!
    have hi := int_quart _ ha0 heq he
    obtain ⟨n, hn⟩ := integral_lattice P hd c (quart c) (quart c * X ^ 2) (24 * a) (24 * a)
      hA (hA.mul (monic_X_pow 2)) h4 (by rw [hA.natDegree_mul (monic_X_pow _), h4, natDegree_X_pow])
      h24 h24 hx hi (by rw [map_mul, aeval_X_pow, mul_div_right_comm]; exact hi.mul (hx.pow 2))
    refine ⟨n, ?_⟩
    rw [hn, Int.cast_mul, Int.cast_ofNat]
    ring
  · have hD : (quad c).Monic := by unfold quad; monicity!
    have hB : (other c).Monic := by unfold other; monicity!
    have h2 : (quad c).natDegree = 2 := by unfold quad; compute_degree!
    have h2' : (other c).natDegree = 2 := by unfold other; compute_degree!
    obtain ⟨hi, hj⟩ := int_pair _ hb0 he
    obtain ⟨n, hn⟩ := integral_lattice P hd c (quad c * other c)
      (quad c * other c ^ 2) (12 * b) ((12 * b) ^ 2) (hD.mul hB) (hD.mul (hB.pow _))
      (by rw [hD.natDegree_mul hB, h2, h2'])
      (by rw [hD.natDegree_mul (hB.pow _), h2, natDegree_pow, h2'])
      h12 (pow_ne_zero _ h12) hx hi hj
    refine ⟨n, ?_⟩
    rw [hn, Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
    ring

end FctCubeSeven.Octic
end

/- Source: Poonen, Schaefer and Stoll, section 6. This is a direct
   octic-field discriminant bound. No theorem on modularity or on
   level lowering is used. -/

namespace FctCubeSeven.Octic
open Polynomial NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem scaled_formula (P : PowerBasis ℚ K) {a b c : ℤ} (h : Signed a b c)
    (hm : minpoly ℚ P.gen = poly (1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7)) :
    ((c : ℚ) ^ 56 * Algebra.discr ℚ P.basis) ^ 2 =
      (7 ^ 7 * 1728 ^ 8 * (a : ℚ) ^ 8 * (b : ℚ) ^ 12) ^ 2 := by
  have hc := h.2.2.1
  have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  have he : (a : ℚ) ^ 2 + (b : ℚ) ^ 3 = (c : ℚ) ^ 7 := by exact_mod_cast h.2.2.2.2.2.2
  have hj : 1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7 - 1728 =
      -1728 * (a : ℚ) ^ 2 / (c : ℚ) ^ 7 := by
    field_simp
    linear_combination he
  rw [mul_pow, power_discriminant P hm, hj]
  field_simp

private theorem cancel_index {s : ℚ} {m d n t : ℤ} (hm : m ≠ 0)
    (hs : s = (m : ℚ) * (d : ℚ) * (n : ℚ) ^ 2)
    (ht : s ^ 2 = ((m : ℚ) * (t : ℚ)) ^ 2) : d ∣ t := by
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  rw [hs, mul_assoc, mul_pow, mul_pow (m : ℚ)] at ht
  have he := mul_left_cancel₀ (pow_ne_zero 2 hm0) ht
  have hz : (d * n ^ 2) ^ 2 = t ^ 2 := by exact_mod_cast he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with h | h
  · exact ⟨n ^ 2, h.symm⟩
  · exact dvd_neg.mp ⟨n ^ 2, h.symm⟩

private theorem merge {d C x y : ℤ} (hcp : IsCoprime x y)
    (hx : d ∣ C * x) (hy : d ∣ C * y) : d ∣ C := by
  obtain ⟨r, s, he⟩ := hcp
  have h : C = C * x * r + C * y * s := by linear_combination -C * he
  rw [h]
  exact dvd_add (hx.mul_right r) (hy.mul_right s)

theorem field_bound (P : PowerBasis ℚ K) {a b c : ℤ} (h : Signed a b c)
    (hm : minpoly ℚ P.gen = poly (1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7)) :
    NumberField.discr K ∣ 2 ^ 24 * 3 ^ 16 * 7 ^ 7 := by
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := two_lattices P h hm
  have ha := h.1
  have hb := h.2.1
  have hcp : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr h.2.2.2.1
  have hA : (24 * a) ^ 8 ≠ 0 := pow_ne_zero _ (mul_ne_zero (by decide) (by omega))
  have hB : (12 * b) ^ 12 ≠ 0 := pow_ne_zero _ (mul_ne_zero (by decide) (by omega))
  apply merge (show IsCoprime (a ^ 8) (b ^ 12) from hcp.pow_left.pow_right)
  · have hh : NumberField.discr K ∣ 2 ^ 24 * 3 ^ 12 * 7 ^ 7 * a ^ 8 := by
      apply cancel_index (s := (c : ℚ) ^ 56 * Algebra.discr ℚ P.basis) (n := s) hB
      · push_cast
        exact hs
      · rw [scaled_formula P h hm]
        push_cast
        ring
    exact hh.trans ⟨3 ^ 4, by ring⟩
  · apply cancel_index (s := (c : ℚ) ^ 56 * Algebra.discr ℚ P.basis) (n := r) hA
    · push_cast
      exact hr
    · rw [scaled_formula P h hm]
      push_cast
      ring

theorem unramified (P : PowerBasis ℚ K) {a b c : ℤ} (h : Signed a b c)
    (hm : minpoly ℚ P.gen = poly (1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7))
    (p : ℤ) (hp : Prime p) (hs : ¬p ∣ 42) :
    Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {p}) := by
  apply (NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) hp).mp
  intro hd
  have hd' := hd.trans (field_bound P h hm)
  apply hs
  rcases hp.dvd_or_dvd hd' with h23 | h7
  · rcases hp.dvd_or_dvd h23 with h2 | h3
    · exact (hp.dvd_of_dvd_pow h2).trans (by decide)
    · exact (hp.dvd_of_dvd_pow h3).trans (by decide)
  · exact (hp.dvd_of_dvd_pow h7).trans (by decide)

theorem bound_at_two (P : PowerBasis ℚ K) {a b c : ℤ} (h : Signed a b c)
    (hm : minpoly ℚ P.gen = poly (1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7))
    (h2 : 2 ∣ c) : NumberField.discr K ∣ 2 ^ 6 * 3 ^ 16 * 7 ^ 7 := by
  have hc := h.2.2.1
  have he := octic_equation P (by omega) hm
  have hd : P.dim = 8 := by rw [← P.natDegree_minpoly, hm, degree_eight]
  have h2c : (2 : ℤ) ^ 6 ∣ c ^ 7 :=
    (pow_dvd_pow _ (by decide : 6 ≤ 7)).trans (pow_dvd_pow_of_dvd h2 _)
  have h2b : (2 : ℤ) ^ 6 ∣ (12 * b) ^ 3 := by
    rw [mul_pow]
    exact (show (2 : ℤ) ^ 6 ∣ 12 ^ 3 by decide).mul_right _
  have hi := octic_seventh _ c b _ (by decide) h2c h2b he
  rw [Int.cast_pow, Int.cast_ofNat] at hi
  obtain ⟨n, hn⟩ := wild_lattice P hd c 2 6 (by decide) (by simpa only [Nat.cast_ofNat] using hi)
  rw [show 2 * ∑ i : Fin 8, (6 * i.val) / 7 = 42 by decide, Nat.cast_ofNat] at hn
  have hcp : IsCoprime (2 : ℤ) 3 := Int.isCoprime_iff_gcd_eq_one.mpr (by decide)
  have ha : IsCoprime (2 : ℤ) a :=
    (Int.isCoprime_iff_gcd_eq_one.mpr h.2.2.2.2.1).symm.of_isCoprime_of_dvd_left h2
  have hb : IsCoprime (2 : ℤ) b :=
    (Int.isCoprime_iff_gcd_eq_one.mpr h.2.2.2.2.2.1).symm.of_isCoprime_of_dvd_left h2
  have hp : IsCoprime ((2 : ℤ) ^ 18) (3 ^ 8 * a ^ 8 * b ^ 12) :=
    ((hcp.pow_right.mul_right ha.pow_right).mul_right hb.pow_right).pow_left
  apply merge hp
  · exact (field_bound P h hm).trans ⟨1, by ring⟩
  · apply cancel_index (m := (2 : ℤ) ^ 42) (s := (c : ℚ) ^ 56 * Algebra.discr ℚ P.basis)
      (n := n) (by decide)
    · push_cast
      exact hn
    · rw [scaled_formula P h hm]
      push_cast
      ring

theorem bound_at_three (P : PowerBasis ℚ K) {a b c : ℤ} (h : Signed a b c)
    (hm : minpoly ℚ P.gen = poly (1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7))
    (h3 : 3 ∣ c) : NumberField.discr K ∣ 2 ^ 24 * 3 ^ 6 * 7 ^ 7 := by
  have hc := h.2.2.1
  have he := octic_equation P (by omega) hm
  have hd : P.dim = 8 := by rw [← P.natDegree_minpoly, hm, degree_eight]
  have h3c : (3 : ℤ) ^ 3 ∣ c ^ 7 :=
    (pow_dvd_pow _ (by decide : 3 ≤ 7)).trans (pow_dvd_pow_of_dvd h3 _)
  have h3b : (3 : ℤ) ^ 3 ∣ (12 * b) ^ 3 := by
    rw [mul_pow]
    exact (show (3 : ℤ) ^ 3 ∣ 12 ^ 3 by decide).mul_right _
  have hi := octic_seventh _ c b _ (by decide) h3c h3b he
  rw [Int.cast_pow, Int.cast_ofNat] at hi
  obtain ⟨n, hn⟩ := wild_lattice P hd c 3 3 (by decide) (by simpa only [Nat.cast_ofNat] using hi)
  rw [show 2 * ∑ i : Fin 8, (3 * i.val) / 7 = 18 by decide, Nat.cast_ofNat] at hn
  have hcp : IsCoprime (3 : ℤ) 2 := Int.isCoprime_iff_gcd_eq_one.mpr (by decide)
  have ha : IsCoprime (3 : ℤ) a :=
    (Int.isCoprime_iff_gcd_eq_one.mpr h.2.2.2.2.1).symm.of_isCoprime_of_dvd_left h3
  have hb : IsCoprime (3 : ℤ) b :=
    (Int.isCoprime_iff_gcd_eq_one.mpr h.2.2.2.2.2.1).symm.of_isCoprime_of_dvd_left h3
  have hp : IsCoprime ((3 : ℤ) ^ 10) (2 ^ 24 * a ^ 8 * b ^ 12) :=
    ((hcp.pow_right.mul_right ha.pow_right).mul_right hb.pow_right).pow_left
  apply merge hp
  · exact (field_bound P h hm).trans ⟨1, by ring⟩
  · apply cancel_index (m := (3 : ℤ) ^ 18) (s := (c : ℚ) ^ 56 * Algebra.discr ℚ P.basis)
      (n := n) (by decide)
    · push_cast
      exact hn
    · rw [scaled_formula P h hm]
      push_cast
      ring

theorem bound_at_six (P : PowerBasis ℚ K) {a b c : ℤ} (h : Signed a b c)
    (hm : minpoly ℚ P.gen = poly (1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7))
    (h6 : 6 ∣ c) : NumberField.discr K ∣ 2 ^ 6 * 3 ^ 6 * 7 ^ 7 := by
  have hcp : IsCoprime (2 : ℤ) 3 := Int.isCoprime_iff_gcd_eq_one.mpr (by decide)
  apply merge (show IsCoprime ((2 : ℤ) ^ 18) (3 ^ 10) from hcp.pow_left.pow_right)
  · exact (bound_at_three P h hm (by omega)).trans ⟨1, by ring⟩
  · exact (bound_at_two P h hm (by omega)).trans ⟨1, by ring⟩

theorem with_octic_field {a b c : ℤ} (h : Signed a b c) (hc : 2 ∣ c ∨ 3 ∣ c)
    {R : Prop} (k : ∀ {L : Type} [Field L] [NumberField L], ∀ P : PowerBasis ℚ L,
      minpoly ℚ P.gen = poly (1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7) →
      P.dim = 8 → NumberField.discr L ∣ 2 ^ 24 * 3 ^ 16 * 7 ^ 7 →
      (∀ p : ℤ, Prime p → ¬p ∣ 42 → Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {p})) → R) :
    R := by
  let f := poly (1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7)
  have hf : Fact (Irreducible f) := ⟨frey_octic h hc⟩
  let P := AdjoinRoot.powerBasis hf.out.ne_zero
  have hm : minpoly ℚ P.gen = f :=
    AdjoinRoot.minpoly_powerBasis_gen_of_monic (monic _) hf.out.ne_zero
  have hd : P.dim = 8 := degree_eight _
  exact k P hm hd (field_bound P h hm) (unramified P h hm)

end FctCubeSeven.Octic

/- Source: the X₀(7) branch values as in Poonen, Schaefer and Stoll.
   The second resultant retains the sign of the discriminant, giving
   a rational square class also when the polynomial has several factors. -/

namespace FctCubeSeven.Octic
open Polynomial NumberField

private theorem quartic_resultant (j : ℚ) :
    (poly j).resultant A 8 4 = -7 * (j - 1728) ^ 4 := by
  have hA : A.natDegree = 4 := by unfold A; compute_degree!
  have hM : A.Monic := by unfold A; monicity!
  have h4 : A.coeff 4 = 1 := hA ▸ hM.coeff_natDegree
  have h0 : A.coeff 0 = -7 := by rw [coeff_zero_eq_eval_zero]; simp [A]
  have h8 : A.natDegree + 4 ≤ 8 := by omega
  have hX : (X : ℚ[X]).resultant A 1 4 = -7 := by
    have hx := resultant_X_pow_left A 1 4 hA.le
    rw [show (X : ℚ[X]) ^ 1 = X from pow_one _, h0, pow_one] at hx
    exact hx
  have he : poly j = C (-(j - 1728)) * X + A * A := by
    rw [map_neg, ← sq, square_identity]
    ring
  rw [he, resultant_add_mul_left _ _ _ _ _ h8 hA.le, resultant_C_mul_left,
    resultant_add_left_deg _ _ 1 4 7 (by simp), h4, hX]
  ring

theorem resultant_derivative (j : ℚ) :
    (poly j).resultant (poly j).derivative 8 7 = -(7 ^ 7 * j ^ 4 * (j - 1728) ^ 4) := by
  have hd := (degree_eight j).le
  have hA : A.natDegree = 4 := by unfold A; compute_degree!
  have hB : B.natDegree = 2 := by unfold B; compute_degree!
  have hM : B.Monic := by unfold B; monicity!
  have h0 : (poly j).coeff 0 = 49 := by
    rw [coeff_zero_eq_eval_zero, eval_poly]
    norm_num
  have hX : (poly j).resultant X 8 1 = 49 := by
    have hx := resultant_X_pow_right (poly j) 8 1 hd
    rw [show (X : ℚ[X]) ^ 1 = X from pow_one _, h0] at hx
    norm_num at hx
    exact hx
  have h1 : (poly j).resultant (B * B) 8 4 = (j ^ 2) * (j ^ 2) := by
    have he := resultant_mul_right (poly j) B B 8 hd
    rw [hB, quadratic_resultant] at he
    exact he
  have h2 : (poly j).resultant (B * B * A) 8 8 =
      j ^ 2 * j ^ 2 * (-7 * (j - 1728) ^ 4) := by
    have he := resultant_mul_right (poly j) (B * B) A 8 hd
    rw [hM.natDegree_mul hM, hB, hA, quartic_resultant] at he
    exact he.trans (congrArg (fun r : ℚ => r * (-7 * (j - 1728) ^ 4)) h1)
  have hd' : (poly j).derivative.natDegree = 7 := by
    rw [natDegree_derivative, degree_eight]
  have he := resultant_mul_right (poly j) X (poly j).derivative 8 hd
  have he' : X * (poly j).derivative =
      C 7 * (B * B * A) + poly j * 1 := by
    rw [derivative_identity, map_ofNat]
    ring
  rw [natDegree_X, hd', he', hX, show 1 + 7 = (8 : ℕ) from rfl,
    resultant_add_mul_right _ _ _ _ _ (by simp) hd, resultant_C_mul_right, h2] at he
  linear_combination -he / 49

variable {K : Type} [Field K] [NumberField K]

theorem power_sign (P : PowerBasis ℚ K) {j : ℚ}
    (hm : minpoly ℚ P.gen = poly j) :
    Algebra.discr ℚ P.basis = -(7 ^ 7 * j ^ 4 * (j - 1728) ^ 4) := by
  have hd : P.dim = 8 := by rw [← P.natDegree_minpoly, hm, degree_eight]
  have hf := P.finrank.trans hd
  rw [Algebra.discr_powerBasis_eq_norm ℚ P, hf, hm, norm_resultant, hm,
    natDegree_derivative, degree_eight]
  norm_num [resultant_derivative]

private theorem squareclass_int (d : ℤ) (m r : ℚ) (hm : m ≠ 0)
    (he : m ^ 2 * (d : ℚ) = -7 * r ^ 2) : ∃ u : ℤ, d = -7 * u ^ 2 := by
  have hs : IsSquare (-7 * d) := by
    apply Rat.isSquare_intCast_iff.mp
    rw [Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
    refine ⟨7 * r / m, ?_⟩
    field_simp
    linear_combination -he
  obtain ⟨w, hw⟩ := hs.exists_sq
  have hp : Prime (7 : ℤ) := by norm_num
  have h7 : (7 : ℤ) ∣ w := by
    apply hp.dvd_of_dvd_pow (n := 2)
    rw [← hw]
    exact (dvd_neg.mpr (dvd_refl _)).mul_right _
  obtain ⟨u, rfl⟩ := h7
  refine ⟨u, ?_⟩
  apply mul_left_cancel₀ (by decide : (-7 : ℤ) ≠ 0)
  rw [hw]
  ring

theorem discr_squareclass (P : PowerBasis ℚ K) {a b c : ℤ} (h : Signed a b c)
    (hm : minpoly ℚ P.gen = poly (1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7)) :
    ∃ u : ℤ, NumberField.discr K = -7 * u ^ 2 := by
  let j := 1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7
  obtain ⟨r, hr⟩ := (two_lattices P h hm).1
  let m := (24 * (a : ℚ)) ^ 4 * r
  have he : m ^ 2 * (NumberField.discr K : ℚ) =
      (c : ℚ) ^ 56 * Algebra.discr ℚ P.basis := by
    rw [hr]
    unfold m
    ring
  have hc := h.2.2.1
  have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  have hne : m ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0), zero_mul] at he
    exact mul_ne_zero (pow_ne_zero _ hc0) (Algebra.discr_not_zero_of_basis ℚ P.basis) he.symm
  apply squareclass_int _ m ((c : ℚ) ^ 28 * 7 ^ 3 * j ^ 2 * (j - 1728) ^ 2) hne
  rw [he, power_sign P hm]
  unfold j
  ring

end FctCubeSeven.Octic

/-!
An effective form of the Hermite step for degree eight. The single
large real place furnished by the convex body is retained when
bounding the Mahler measure. This avoids raising the Minkowski
bound to the eighth power. Adapted from the Hermite theorem and
convex body arguments of Xavier Roblot in Mathlib, Apache 2.0.
-/
namespace FctCubeSeven.Octic

open Polynomial Module NumberField NumberField.InfinitePlace
open MeasureTheory MeasureTheory.Measure ZSpan NumberField.mixedEmbedding
  ENNReal NNReal
open scoped Classical IntermediateField

variable {K : Type} [Field K] [NumberField K]

theorem real_place_octic (hr : Module.finrank ℚ K = 8) (hn : discr K < 0) :
    ∃ w : InfinitePlace K, IsReal w := by
  have hs := sign_discr K
  rw [Int.sign_eq_neg_one_of_neg hn] at hs
  have hp : nrRealPlaces K ≠ 0 := by
    intro hz
    have h := card_add_two_mul_card_eq_rank K
    have h4 : nrComplexPlaces K = 4 := by omega
    rw [h4] at hs
    norm_num at hs
  obtain ⟨w,hw⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hp)
  exact ⟨w,hw⟩

theorem octic_volume {N : ℕ} (hd : |discr K| ≤ (N : ℤ) ^ 2) :
    minkowskiBound K ↑1 < (convexBodyLTFactor K) * ((N : ℝ≥0) + 1) := by
  have hsq : NNReal.sqrt ‖discr K‖₊ ≤ (N : ℝ≥0) := by
    rw [← NNReal.sqrt_sq (N : ℝ≥0)]
    gcongr
    rwa [← NNReal.coe_le_coe, coe_nnNorm, Int.norm_eq_abs, ← Int.cast_abs,
        NNReal.coe_pow, NNReal.coe_natCast, ← Int.cast_natCast, ← Int.cast_pow, Int.cast_le]
  have hb : (2 : ℝ≥0) ^ nrRealPlaces K * 2 ^ nrComplexPlaces K ≤ convexBodyLTFactor K := by
    unfold convexBodyLTFactor
    gcongr
    exact Real.two_le_pi
  have he :
      (2 : ℝ≥0)⁻¹ ^ nrComplexPlaces K * NNReal.sqrt ‖discr K‖₊ *
          2 ^ Module.finrank ℚ K =
        (2 ^ nrRealPlaces K * 2 ^ nrComplexPlaces K) * NNReal.sqrt ‖discr K‖₊ := by
    rw [← card_add_two_mul_card_eq_rank, two_mul, pow_add, pow_add, inv_pow]
    have hz : (2 : ℝ≥0) ^ nrComplexPlaces K ≠ 0 := pow_ne_zero _ two_ne_zero
    calc
      _ = ((2 : ℝ≥0) ^ nrComplexPlaces K)⁻¹ * 2 ^ nrComplexPlaces K *
            (2 ^ nrRealPlaces K * 2 ^ nrComplexPlaces K * NNReal.sqrt ‖discr K‖₊) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hz, one_mul]
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one,
    one_mul, mixedEmbedding.finrank, volume_fundamentalDomain_latticeBasis]
  have hu := (mul_le_mul' hb hsq).trans_lt (mul_lt_mul_of_pos_left
    (show (N : ℝ≥0) < N + 1 by simp) (pos_iff_ne_zero.mpr (convexBodyLTFactor_ne_zero K)))
  rw [← he] at hu
  simpa only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv two_ne_zero,
    ENNReal.coe_ofNat, ENNReal.coe_add, ENNReal.coe_one] using ENNReal.coe_lt_coe.mpr hu

theorem one_large_embedding (w₀ : InfinitePlace K) (hw₀ : IsReal w₀)
    {B : ℝ≥0} (hB : minkowskiBound K ↑1 < (convexBodyLTFactor K) * B) :
    ∃ x : 𝓞 K, ℚ⟮(x : K)⟯ = ⊤ ∧
      w₀ x < B ∧ ∀ w : InfinitePlace K, w ≠ w₀ → w x < 1 := by
  have hvol : minkowskiBound K ↑1 <
      volume (convexBodyLT K (fun w => if w = w₀ then B else 1)) := by
    rw [convexBodyLT_volume, ← Finset.prod_erase_mul _ _ (Finset.mem_univ w₀)]
    simp_rw [ite_pow, one_pow]
    rw [Finset.prod_ite_eq']
    simp_rw [Finset.notMem_erase, ite_false, mult, hw₀, ite_true, one_mul, pow_one]
    exact hB
  obtain ⟨a, hne, hle⟩ := exists_ne_zero_mem_ringOfIntegers_lt K hvol
  have hsmall (w : InfinitePlace K) (hw : w ≠ w₀) : w a < 1 := by
    simpa only [ite_eq_right hw, NNReal.coe_one] using hle w
  exact ⟨a, is_primitive_element_of_infinitePlace_lt hne hsmall (Or.inl hw₀),
    by simpa using hle w₀, hsmall⟩

theorem one_large_mahler {w₀ : InfinitePlace K} (hw₀ : IsReal w₀)
    {B : ℝ} (hb : 1 ≤ B) {x : K} (hbig : w₀ x < B)
    (hsmall : ∀ w : InfinitePlace K, w ≠ w₀ → w x < 1) :
    ((minpoly ℚ x).map (algebraMap ℚ ℂ)).mahlerMeasure ≤ B := by
  let q := (minpoly ℚ x).map (algebraMap ℚ ℂ)
  let z := w₀.embedding x
  have hm : q.Monic := (minpoly.monic (Algebra.IsSeparable.isIntegral ℚ x)).map _
  have hn : q.roots.Nodup := nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable ℚ x))
  have hr : q.roots.toFinset = Set.range (fun f : K →+* ℂ => f x) := by
    rw [Embeddings.range_eval_eq_rootSet_minpoly K ℂ x, Polynomial.rootSet_def]
  have hz : z ∈ q.roots.toFinset := by
    change z ∈ (↑q.roots.toFinset : Set ℂ)
    rw [hr]
    exact ⟨_,rfl⟩
  have hl (u : ℂ) (hu : u ∈ q.roots.toFinset.erase z) : max 1 ‖u‖ = 1 := by
    obtain ⟨hne,hu⟩ := Finset.mem_erase.mp hu
    change u ∈ (↑q.roots.toFinset : Set ℂ) at hu
    rw [hr] at hu
    obtain ⟨φ,rfl⟩ := hu
    refine max_eq_left (le_of_lt (hsmall (InfinitePlace.mk φ) ?_))
    intro he
    have he' : InfinitePlace.mk w₀.embedding = InfinitePlace.mk φ :=
      (mk_embedding w₀).trans he.symm
    rw [mk_eq_iff, ComplexEmbedding.isReal_iff.mp (isReal_iff.mp hw₀), or_self] at he'
    exact hne (congrArg (fun ψ : K →+* ℂ => ψ x) he'.symm)
  change q.mahlerMeasure ≤ B
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hm.leadingCoeff, norm_one, one_mul]
  have hp : (q.roots.map (fun a => max 1 ‖a‖)).prod =
      ∏ a ∈ q.roots.toFinset, max 1 ‖a‖ := by
    rw [Finset.prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn]
  rw [hp, ← Finset.prod_erase_mul _ _ hz, Finset.prod_eq_one hl, one_mul]
  exact max_le hb (by simpa only [z,norm_embedding_eq] using hbig.le)

theorem bounded_generator {N : ℕ} (hr : Module.finrank ℚ K = 8)
    (hn : discr K < 0) (hd : |discr K| ≤ (N : ℤ) ^ 2) :
    ∃ x : 𝓞 K, ℚ⟮(x : K)⟯ = ⊤ ∧ (minpoly ℤ (x : K)).natDegree = 8 ∧
      ∀ i, |(minpoly ℤ (x : K)).coeff i| ≤ (Nat.choose 8 i : ℤ) * (N + 1) := by
  obtain ⟨w, hw⟩ := real_place_octic hr hn
  obtain ⟨x, hp, hb, hs⟩ := one_large_embedding w hw (octic_volume hd)
  have hx := x.isIntegral_coe
  have hM := one_large_mahler hw (by simp) hb hs
  have he := hp
  rw [Field.primitive_element_iff_minpoly_natDegree_eq] at he
  have hdq : (minpoly ℚ (x : K)).natDegree = 8 := he.trans hr
  refine ⟨x, hp, ?_, fun i => ?_⟩
  · rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx,
      (minpoly.monic hx).natDegree_map] at hdq
  have hc := norm_coeff_le_choose_mul_mahlerMeasure i
    ((minpoly ℚ (x : K)).map (algebraMap ℚ ℂ))
  rw [((minpoly.monic (Algebra.IsSeparable.isIntegral ℚ (x : K))).natDegree_map _),
    hdq, coeff_map, norm_algebraMap'] at hc
  have ht := hc.trans (mul_le_mul_of_nonneg_left hM (by positivity))
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx, coeff_map, eq_intCast,
      Int.norm_cast_rat, Int.norm_eq_abs, ← Int.cast_abs, NNReal.coe_add, NNReal.coe_one,
      NNReal.coe_natCast] at ht
  exact_mod_cast ht

end FctCubeSeven.Octic

/-!
The direct Hermite approach to the level lowering step in
Poonen, Schaefer and Stoll. This is a finite list of fields,
not a finite list of rational parameters inside each field.
-/
namespace FctCubeSeven.Octic
open NumberField Polynomial
open scoped IntermediateField Classical

abbrev Ambient := AlgebraicClosure ℚ
abbrev SubfieldQ := IntermediateField ℚ Ambient

def radius (c : ℤ) : ℕ :=
  if 6 ∣ c then 196019 else if 2 ∣ c then 47632477 else 100361433

theorem radius_max (c : ℤ) : radius c ≤ 100361433 := by
  unfold radius
  split_ifs <;> decide

private theorem discr_bound {d t : ℤ} {n : ℕ} (h : d ∣ t) (hp : 0 < t)
    (hb : t ≤ (n : ℤ)^2) : |d| ≤ (n : ℤ)^2 :=
  (Int.le_of_dvd hp (show |d| ∣ t by
    rcases le_total 0 d with hd | hd
    · rwa [abs_of_nonneg hd]
    · rwa [abs_of_nonpos hd, neg_dvd])).trans hb

theorem discr_radius {L : Type} [Field L] [NumberField L]
    (P : PowerBasis ℚ L) {a b c : ℤ} (h : Signed a b c)
    (hc : 2 ∣ c ∨ 3 ∣ c)
    (hm : minpoly ℚ P.gen = poly (1728 * (b : ℚ)^3 / (c : ℚ)^7)) :
    |discr L| ≤ (radius c : ℤ)^2 := by
  unfold radius
  split_ifs with h6 h2
  · exact discr_bound (bound_at_six P h hm h6) (by decide) (by decide)
  · exact discr_bound (bound_at_two P h hm h2) (by decide) (by decide)
  · exact discr_bound (bound_at_three P h hm (hc.resolve_left h2)) (by decide) (by decide)

def Generated (L : SubfieldQ) (j : ℚ) (c : ℤ) : Prop :=
  (∃ P : PowerBasis ℚ L, minpoly ℚ P.gen = poly j ∧ P.dim = 8) ∧
    ∃ x : L, IsIntegral ℤ x ∧ ℚ⟮x⟯ = ⊤ ∧ (minpoly ℤ x).natDegree = 8 ∧
      ∀ i, |(minpoly ℤ x).coeff i| ≤ (Nat.choose 8 i : ℤ) * (radius c + 1)

theorem finite_table :
    ∃ T : Set SubfieldQ, T.Finite ∧
      ∀ a b c : ℤ, Signed a b c → 2 ∣ c ∨ 3 ∣ c →
        ∃ L ∈ T, Generated L (1728 * (b : ℚ)^3 / (c : ℚ)^7) c := by
  have hf := NumberField.finite_of_discr_bdd Ambient (100361433 ^ 2)
  refine ⟨_,hf.image Subtype.val,?_⟩
  intro a b c h hc
  apply with_octic_field h hc
  intro K _ _ P hm hd _ _
  let f : K →ₐ[ℚ] Ambient := IsAlgClosed.lift
  let L := f.fieldRange
  let Q : PowerBasis ℚ L := P.map f.equivFieldRange
  have hm' : minpoly ℚ Q.gen = poly (1728 * (b : ℚ)^3 / (c : ℚ)^7) :=
    (minpoly.algEquiv_eq f.equivFieldRange P.gen).trans hm
  have hd' : Q.dim = 8 := hd
  let hfL : FiniteDimensional ℚ L := Module.Finite.of_basis Q.basis
  let := @NumberField.mk L _ inferInstance hfL
  have hr := discr_radius Q h hc hm'
  have hn : discr L < 0 := by
    obtain ⟨v,hv⟩ := discr_squareclass Q h hm'
    apply lt_of_le_of_ne _ (discr_ne_zero L)
    rw [hv]
    exact mul_nonpos_of_nonpos_of_nonneg (by decide) (sq_nonneg _)
  obtain ⟨x,hx,hdeg,hbound⟩ := bounded_generator (Q.finrank.trans hd') hn hr
  refine ⟨L, ⟨⟨L, hfL⟩, ?_, rfl⟩, ⟨Q,hm',hd'⟩, x, x.isIntegral_coe, hx, hdeg, hbound⟩
  change |discr L| ≤ (((100361433 ^ 2 : ℕ)) : ℤ)
  rw [Nat.cast_pow]
  apply hr.trans
  gcongr
  exact radius_max c

end FctCubeSeven.Octic

/- Source: Mathlib RingTheory.Discriminant, proof of
   discr_powerBasis_eq_norm. Here the roots need not form a
   single Galois orbit. We use the entire Vandermonde determinant
   before projecting to a number field factor. -/

noncomputable section
namespace FctCubeSeven.Octic
open Polynomial Finset Matrix

variable {E : Type} [Field E]

private theorem vandermonde_product (r : Fin 8 → E) :
    (vandermonde r).det ^ 2 =
      ∏ i, ∏ k ∈ ({i} : Finset (Fin 8))ᶜ, (r i - r k) := by
  rw [det_vandermonde, ← prod_pow]
  have he (i k : Fin 8) : (r k - r i) ^ 2 = -1 * ((r i - r k) * (r k - r i)) := by ring
  simp_rw [← prod_pow, he, prod_mul_distrib, prod_const, prod_pow_eq_pow_sum]
  rw [show (∑ i : Fin 8, (Ioi i).card) = 28 by decide]
  have h28 : (-1 : E) ^ 28 = 1 := by ring
  rw [h28, one_mul]
  simpa only [prod_mul_distrib] using prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun k i => r i - r k)

private theorem root_table (f : E[X]) (hf : f.Monic) (hs : f.Splits)
    (hd : f.natDegree = 8) (hn : f.roots.Nodup) :
    ∃ r : Fin 8 → E, Function.Injective r ∧ (∀ x, x ∈ f.roots ↔ ∃ i, r i = x) ∧
      (vandermonde r).det ^ 2 = f.resultant f.derivative 8 7 := by
  classical
  let S : Finset E := ⟨f.roots, hn⟩
  have hc : Fintype.card (Fin 8) = Fintype.card S := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact hd.symm.trans hs.natDegree_eq_card_roots
  let e := Fintype.equivOfCardEq hc
  let r : Fin 8 → E := fun i => (e i).val
  have hi : Function.Injective r := Subtype.val_injective.comp e.injective
  have hh (i : Fin 8) : r i ∈ f.roots := (e i).property
  have hu (x : E) : x ∈ f.roots ↔ ∃ i, r i = x := by
    refine ⟨fun h => ⟨e.symm ⟨x, h⟩, ?_⟩, ?_⟩
    · unfold r
      rw [e.apply_symm_apply]
    · rintro ⟨i, rfl⟩
      exact hh i
  refine ⟨r, hi, hu, ?_⟩
  have hd' : f.derivative.natDegree ≤ 7 := by
    exact (natDegree_derivative_le _).trans (by omega)
  have hc' := resultant_eq_prod_eval f f.derivative 7 hd' hs
  rw [hd, hf.leadingCoeff, one_pow, one_mul, ← Finset.prod_mk _ hn] at hc'
  have he : (∏ i, f.derivative.eval (r i)) =
      ∏ x ∈ S, f.derivative.eval x := by
    refine prod_bij (fun i _ => r i) (fun i _ => hh i) (fun i _ j _ => @hi i j) ?_
      (fun i _ => rfl)
    intro x hx
    obtain ⟨i, h⟩ := (hu x).mp hx
    exact ⟨i, mem_univ _, h⟩
  rw [vandermonde_product, hc']
  apply Eq.trans _ he
  refine prod_congr rfl fun i _ => ?_
  rw [hs.eval_root_derivative hf (hh i), ← Finset.prod_mk _ (hn.erase _)]
  refine prod_bij (fun k _ => r k) ?_ (fun k _ l _ => @hi k l) ?_ (fun k _ => rfl)
  · intro k hk
    change r k ∈ f.roots.erase (r i)
    exact hn.mem_erase_iff.mpr ⟨fun h => mem_compl.mp hk (mem_singleton.mpr (hi h)), hh k⟩
  · intro x hx
    change x ∈ f.roots.erase (r i) at hx
    obtain ⟨hne, hmem⟩ := hn.mem_erase_iff.mp hx
    obtain ⟨k, hk⟩ := (hu x).mp hmem
    refine ⟨k, mem_compl.mpr ?_, hk⟩
    intro hki
    exact hne (hk.symm.trans (congrArg r (mem_singleton.mp hki)))

variable [CharZero E] [IsAlgClosed E]

theorem distinct (j : ℚ) (hj : j ≠ 0) (hk : j ≠ 1728) : (poly j).Separable := by
  apply (isUnit_resultant_iff_isCoprime (g := (poly j).derivative) (monic j)).mp
  rw [natDegree_derivative, degree_eight]
  change IsUnit ((poly j).resultant (poly j).derivative 8 7)
  rw [resultant_derivative, isUnit_iff_ne_zero]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ hj))
    (pow_ne_zero _ (sub_ne_zero.mpr hk)))

theorem roots_octic (j : ℚ) (hj : j ≠ 0) (hk : j ≠ 1728) :
    ∃ r : Fin 8 → E, Function.Injective r ∧ (∀ x, aeval x (poly j) = 0 ↔ ∃ i, r i = x) ∧
      (vandermonde r).det ^ 2 =
        algebraMap ℚ E (-(7 ^ 7 * j ^ 4 * (j - 1728) ^ 4)) := by
  let φ := algebraMap ℚ E
  let f := (poly j).map φ
  have hF : f.Monic := (monic j).map _
  have h8 : f.natDegree = 8 := ((monic j).natDegree_map _).trans (degree_eight j)
  have hn : f.roots.Nodup := nodup_roots (Polynomial.Separable.map (distinct j hj hk))
  obtain ⟨r, hi, hu, hv⟩ := root_table f hF (IsAlgClosed.splits _) h8 hn
  refine ⟨r, hi, fun x => ?_, ?_⟩
  · rw [← hu, mem_roots hF.ne_zero, IsRoot.def]
    rw [← eval_map_algebraMap (poly j) x]
  · rw [hv]
    unfold f
    rw [derivative_map, resultant_map_map, resultant_derivative]

end FctCubeSeven.Octic
end

/- Source: the degree eight cover in Poonen, Schaefer and Stoll,
sections 5 and 6. Extract every constituent field discriminant by
factoring the embedding rows. This does not presume transitivity of
the action on all eight roots. -/

namespace FctCubeSeven.Octic

open NumberField Module Matrix
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K] {E : Type} [Field E] [CharZero E] [IsAlgClosed E]

omit [IsAlgClosed E] in
private theorem rational_divisibility (d N : ℤ) (hd : d ≠ 0) (z : E)
    (hi : IsIntegral ℤ z) (he : (N:E) = (d:E)*z^2) : d ∣ N := by
  have h : IsIntegral ℤ ((N:ℚ)/(d:ℚ)) := by
    apply (isIntegral_algebraMap_iff (B := E)).mp
    rw [map_div₀,map_intCast,map_intCast,he,mul_div_cancel_left₀ _ (by exact_mod_cast hd)]
    exact hi.pow 2
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  change (n:ℚ) = (N:ℚ)/(d:ℚ) at hn
  rw [eq_div_iff (by exact_mod_cast hd),mul_comm] at hn
  exact ⟨n,by exact_mod_cast hn.symm⟩

set_option maxHeartbeats 4000000 in
theorem minor_dvd (y : Fin 8 → K) (hy : ∀ i, IsIntegral ℤ (y i))
    (M : Matrix (Fin 8) (Fin 8) E) (hM : ∀ i j, IsIntegral ℤ (M i j))
    (e : (K →ₐ[ℚ] E) ↪ Fin 8) (he : ∀ σ j, M (e σ) j = σ (y j))
    (N : ℤ) (hd : M.det ^ 2 = (N : E)) : NumberField.discr K ∣ N := by
  let I := K →ₐ[ℚ] E
  let J := {i : Fin 8 // i ∉ Set.range e}
  let f : I ⊕ J ≃ Fin 8 :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl J)).trans
      (Equiv.sumCompl (fun i => i ∈ Set.range e))
  let t : Free.ChooseBasisIndex ℤ (𝓞 K) ≃ I :=
    Fintype.equivOfCardEq ((finrank_eq_card_basis (integralBasis K)).symm.trans
      (AlgHom.card ℚ K E).symm)
  let B := (integralBasis K).reindex t
  let A : Matrix I I E := Matrix.of fun i k => i (B k)
  have hA : A.det ^ 2 = (NumberField.discr K : E) := by
    have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ E
      (integralBasis K ∘ t.symm) (Equiv.refl (K →ₐ[ℚ] E))
    rw [Algebra.discr_reindex,← coe_discr,map_intCast] at h
    have h' : Aᵀ = Algebra.embeddingsMatrixReindex ℚ E
        (integralBasis K ∘ t.symm) (Equiv.refl (K →ₐ[ℚ] E)) := by
      ext i j
      simp [A,B,Algebra.embeddingsMatrixReindex,Algebra.embeddingsMatrix,I]
    rw [← Matrix.det_transpose A,h']
    exact h.symm
  let L : Matrix (I ⊕ J) (I ⊕ J) E := Matrix.fromBlocks A 0 0 1
  let U : Matrix (I ⊕ J) (I ⊕ J) E := Matrix.of fun i j =>
    Sum.elim (fun k => algebraMap ℚ E (B.repr (y (f j)) k))
      (fun r : J => M r.val (f j)) i
  have hU : IsIntegral ℤ U.det := by
    apply IsIntegral.det
    rintro (k|r) j
    · change IsIntegral ℤ (algebraMap ℚ E (B.repr (y (f j)) k))
      apply isIntegral_algebraMap_iff.mpr
      dsimp only [B]
      rw [Basis.repr_reindex_apply]
      let v : 𝓞 K := ⟨y (f j),hy (f j)⟩
      rw [show y (f j) = algebraMap (𝓞 K) K v from rfl,integralBasis_repr_apply]
      exact isIntegral_algebraMap
    · exact hM r.val (f j)
  have hL : L.det = A.det := by
    unfold L
    rw [det_fromBlocks_zero₂₁,det_one,mul_one]
  have hLU : L * U = Matrix.reindex f.symm f.symm M := by
    ext i j
    cases i with
    | inl σ =>
      rw [Matrix.mul_apply,Fintype.sum_sum_type]
      simp only [L,U,A,Matrix.of_apply,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,Sum.elim_inl]
      change _ = M (e σ) (f j)
      rw [he]
      have hb := congrArg σ (B.sum_repr (y (f j)))
      rw [map_sum] at hb
      rw [← hb]
      simp only [Algebra.smul_def,map_mul]
      apply Finset.sum_congr rfl
      intro a _
      exact (mul_comm _ _).trans (congrArg (· * σ (B a))
        ((σ : K →ₐ[ℚ] E).commutes (B.repr (y (f j)) a)).symm)
    | inr r =>
      rw [Matrix.mul_apply,Fintype.sum_sum_type]
      simp only [L,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,
        zero_mul,Finset.sum_const_zero,zero_add,Matrix.one_apply,ite_mul,one_mul,
        Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      rfl
  refine rational_divisibility _ _ (NumberField.discr_ne_zero K) U.det hU ?_
  have hd' := congrArg Matrix.det hLU
  rw [Matrix.det_mul,hL,Matrix.det_reindex_self] at hd'
  rw [← hd,← hd',mul_pow,hA]

end FctCubeSeven.Octic

/- Source: Poonen, Schaefer and Stoll, sections 5 and 6. This step
   treats the eight points as a single finite set, but the field K
   may come from any one of the Galois orbits in that set. -/

noncomputable section
namespace FctCubeSeven.Octic
open Polynomial Matrix NumberField

def invj (b c : ℤ) : ℚ := 1728 * (b : ℚ) ^ 3 / (c : ℚ) ^ 7
def raw (a b : ℤ) : ℤ := -(7 ^ 7 * 1728 ^ 8 * a ^ 8 * b ^ 12)

theorem invj_facts {a b c : ℤ} (h : Signed a b c) :
    invj b c ≠ 0 ∧ invj b c ≠ 1728 ∧
      (c : ℚ) ^ 56 * (-(7 ^ 7 * invj b c ^ 4 * (invj b c - 1728) ^ 4)) =
        (raw a b : ℚ) := by
  obtain ⟨ha,hb,hc,_,_,_,he⟩ := h
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  have he' : (a : ℚ) ^ 2 + (b : ℚ) ^ 3 = (c : ℚ) ^ 7 := by exact_mod_cast he
  have hj : invj b c - 1728 = -1728 * (a : ℚ) ^ 2 / (c : ℚ) ^ 7 := by
    unfold invj
    field_simp
    linear_combination he'
  refine ⟨div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hb0)) (pow_ne_zero _ hc0),
    sub_ne_zero.mp ?_, ?_⟩
  · rw [hj]
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ha0)) (pow_ne_zero _ hc0)
  · rw [hj]
    unfold raw invj
    push_cast
    field_simp
    norm_num

theorem root_equation {L : Type} [Field L] [CharZero L] {b c : ℤ} (hc : c ≠ 0)
    (t : L) (ht : aeval t (poly (invj b c)) = 0) :
    let x := (c : L) * t
    (x ^ 2 + 13 * (c : L) * x + 49 * (c : L) ^ 2) *
      (x ^ 2 + 5 * (c : L) * x + (c : L) ^ 2) ^ 3 = (12 * (b : L)) ^ 3 * x := by
  rw [poly_eq] at ht
  simp only [B,D,map_add,map_pow,map_mul,map_ofNat,map_one,aeval_X,aeval_C,map_neg] at ht
  have hj : algebraMap ℚ L (invj b c) * (c : L) ^ 7 = (12 * (b : L)) ^ 3 := by
    have h0 : (c : L) ≠ 0 := by exact_mod_cast hc
    unfold invj
    rw [map_div₀, map_mul, map_ofNat, map_pow, map_pow, map_intCast, map_intCast,
      div_mul_cancel₀ _ (pow_ne_zero _ h0)]
    ring
  dsimp only
  linear_combination (c : L) ^ 8 * ht + (c : L) * t * hj

variable {E : Type} [Field E] [CharZero E]

private theorem scaled_table {a b c : ℤ} (h : Signed a b c) (r : Fin 8 → E)
    (hv : (vandermonde r).det ^ 2 =
      algebraMap ℚ E (-(7 ^ 7 * invj b c ^ 4 * (invj b c - 1728) ^ 4))) :
    (vandermonde (fun i => (c : E) * r i)).det ^ 2 = (raw a b : E) := by
  have hs : vandermonde (fun i => (c : E) * r i) =
      Matrix.of (fun i (j : Fin 8) => (c : E) ^ (j : ℕ) * (vandermonde r) i j) := by
    ext i j
    rw [Matrix.of_apply, vandermonde_apply, vandermonde_apply, mul_pow]
  have he := congrArg (algebraMap ℚ E) (invj_facts h).2.2
  rw [map_mul, map_pow, map_intCast, map_intCast] at he
  rw [hs, det_mul_row, Finset.prod_pow_eq_pow_sum, show (∑ i : Fin 8, i.val) = 28 by decide,
    mul_pow, ← pow_mul, hv]
  exact he

private theorem matrix_formula (v : Fin 8 → E)
    (F : Fin 8 → ℚ[X]) (m : Fin 8 → ℤ) (hF : ∀ i, (F i).Monic)
    (hdeg : ∀ i, (F i).natDegree = i.val) (hm : ∀ i, m i ≠ 0) :
    (↑(∏ i, m i) : E) *
      (Matrix.of (fun i j => aeval (v i) (F j) / (m j : E))).det = (vandermonde v).det := by
  let G := fun i => (F i).map (algebraMap ℚ E)
  have hg (i) : (G i).Monic := (hF _).map _
  have hd (i) : (G i).natDegree = i.val := ((hF i).natDegree_map _).trans (hdeg i)
  rw [Int.cast_prod, ← det_mul_row,
    det_eval_matrixOfPolynomials_eq_det_vandermonde v G hd hg]
  congr 1
  ext i j
  simp only [G, Matrix.of_apply, eval_map_algebraMap]
  exact mul_div_cancel₀ _ (by exact_mod_cast hm j)

variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 1800000 in
theorem lattice_minor (P : PowerBasis ℚ K) {a b c : ℤ} (h : Signed a b c)
    (ht : aeval P.gen (poly (invj b c)) = 0)
    (F : Fin 8 → ℚ[X]) (m : Fin 8 → ℤ) (hF : ∀ i, (F i).Monic)
    (hdeg : ∀ i, (F i).natDegree = i.val) (hm : ∀ i, m i ≠ 0)
    (hi : ∀ {L : Type} [Field L] [CharZero L], ∀ t : L, aeval t (poly (invj b c)) = 0 →
      ∀ i, IsIntegral ℤ (aeval ((c : L) * t) (F i) / (m i : L)))
    (N : ℤ) (hN : (∏ i, m i) ^ 2 * N = raw a b) : NumberField.discr K ∣ N := by
  classical
  let E := AlgebraicClosure ℚ
  obtain ⟨hj, hk, _⟩ := invj_facts h
  obtain ⟨r, _, hu, hv⟩ := roots_octic (E := E) (invj b c) hj hk
  have hval (σ : K →ₐ[ℚ] E) : ∃ i, r i = σ P.gen := by
    rw [← hu, aeval_algHom_apply, ht, map_zero]
  choose f hf using hval
  let e : (K →ₐ[ℚ] E) ↪ Fin 8 := ⟨f, fun σ τ he =>
    P.algHom_ext ((hf σ).symm.trans ((congrArg r he).trans (hf τ)))⟩
  let M : Matrix (Fin 8) (Fin 8) E :=
    Matrix.of fun i j => aeval ((c : E) * r i) (F j) / (m j : E)
  have hM (i j) : IsIntegral ℤ (M i j) := hi (r i) ((hu _).mpr ⟨i, rfl⟩) j
  refine minor_dvd _ (hi P.gen ht) M hM e ?_ N ?_
  · intro σ j
    change aeval ((c : E) * r (f σ)) (F j) / (m j : E) = _
    rw [hf, map_div₀, map_intCast, ← aeval_algHom_apply, map_mul, map_intCast]
  · have hm0 : (↑(∏ i, m i) : E) ≠ 0 := by
      exact_mod_cast Finset.prod_ne_zero_iff.mpr (fun i _ => hm i)
    have hprod : (↑(∏ i, m i) : E) * M.det = _ :=
      matrix_formula (fun i => (c : E) * r i) F m hF hdeg hm
    apply mul_left_cancel₀ (pow_ne_zero 2 hm0)
    rw [← mul_pow, hprod, scaled_table h r hv]
    exact_mod_cast hN.symm

end FctCubeSeven.Octic
end

/- Source: Poonen, Schaefer and Stoll, sections 5 and 6. The octic
   integral families also bound all constituent fields when the
   projective action is not transitive. -/

namespace FctCubeSeven.Octic
open Polynomial NumberField

variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 1800000 in
private theorem family_bound (P : PowerBasis ℚ K) {a b c : ℤ} (h : Signed a b c)
    (ht : aeval P.gen (poly (invj b c)) = 0)
    (F G : ℚ[X]) (d e : ℤ) (hF : F.Monic) (hG : G.Monic)
    (h4 : F.natDegree = 4) (h6 : G.natDegree = 6) (hd0 : d ≠ 0) (he0 : e ≠ 0)
    (hi : ∀ {L : Type} [Field L] [CharZero L], ∀ t : L, aeval t (poly (invj b c)) = 0 →
      IsIntegral ℤ (aeval ((c : L) * t) F / (d : L)) ∧
      IsIntegral ℤ (aeval ((c : L) * t) G / (e : L)))
    (N : ℤ) (hN : (d ^ 2 * e ^ 2) ^ 2 * N = raw a b) : NumberField.discr K ∣ N := by
  let f := fun i : Fin 8 => if i.val < 4 then (X : ℚ[X]) ^ i.val else
    if i.val < 6 then F * X ^ (i.val - 4) else G * X ^ (i.val - 6)
  let m := fun i : Fin 8 => if i.val < 4 then (1 : ℤ) else if i.val < 6 then d else e
  have hf (i) : (f i).Monic := by
    unfold f
    split
    · exact monic_X_pow _
    split
    · exact hF.mul (monic_X_pow _)
    · exact hG.mul (monic_X_pow _)
  have hdeg (i) : (f i).natDegree = i.val := by
    unfold f
    split
    · rw [natDegree_X_pow]
    split
    · rw [hF.natDegree_mul (monic_X_pow _), h4, natDegree_X_pow]
      omega
    · rw [hG.natDegree_mul (monic_X_pow _), h6, natDegree_X_pow]
      omega
  have hm (i) : m i ≠ 0 := by unfold m; split_ifs <;> simp [hd0, he0]
  have hprod : ∏ i, m i = d ^ 2 * e ^ 2 := by
    simp [Fin.prod_univ_succ, m]
    ring
  apply lattice_minor P h ht f m hf hdeg hm _ N (by rw [hprod, hN])
  intro L instL chL t ht' i
  have hc := h.2.2.1
  have hx := octic_integral (root_equation (by omega) t ht')
  obtain ⟨hI, hJ⟩ := hi t ht'
  unfold f m
  split_ifs
  · rw [Int.cast_one, div_one, aeval_X_pow]
    exact hx.pow _
  · rw [map_mul, aeval_X_pow, mul_div_right_comm]
    exact hI.mul (hx.pow _)
  · rw [map_mul, aeval_X_pow, mul_div_right_comm]
    exact hJ.mul (hx.pow _)

theorem factor_bound (P : PowerBasis ℚ K) {a b c : ℤ} (h : Signed a b c)
    (ht : aeval P.gen (poly (invj b c)) = 0) :
    NumberField.discr K ∣ 2 ^ 24 * 3 ^ 16 * 7 ^ 7 := by
  have ha := h.1
  have hb := h.2.1
  have hc := h.2.2.1
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hc0 : c ≠ 0 := by omega
  have h24 : 24 * a ≠ 0 := mul_ne_zero (by decide) ha0
  have h12 : 12 * b ≠ 0 := mul_ne_zero (by decide) hb0
  have hf : NumberField.discr K ∣ -(2 ^ 24 * 3 ^ 16 * 7 ^ 7 * b ^ 12) := by
    have hA : (quart c).Monic := by unfold quart; monicity!
    have h4 : (quart c).natDegree = 4 := by unfold quart; compute_degree!
    apply family_bound P h ht (quart c) (quart c * X ^ 2) (24 * a) (24 * a)
      hA (hA.mul (monic_X_pow 2)) h4 (by rw [hA.natDegree_mul (monic_X_pow _), h4, natDegree_X_pow])
      h24 h24 _ _ (by unfold raw; ring)
    intro L instL chL t ht'
    have he := root_equation hc0 t ht'
    have hi := int_quart _ ha0 h.2.2.2.2.2.2 he
    refine ⟨hi, ?_⟩
    rw [map_mul, aeval_X_pow, mul_div_right_comm]
    exact hi.mul ((octic_integral he).pow 2)
  have hg : NumberField.discr K ∣ -(2 ^ 24 * 3 ^ 12 * 7 ^ 7 * a ^ 8) := by
    have hD : (quad c).Monic := by unfold quad; monicity!
    have hB : (other c).Monic := by unfold other; monicity!
    have h2 : (quad c).natDegree = 2 := by unfold quad; compute_degree!
    have h2' : (other c).natDegree = 2 := by unfold other; compute_degree!
    apply family_bound P h ht (quad c * other c) (quad c * other c ^ 2)
      (12 * b) ((12 * b) ^ 2) (hD.mul hB) (hD.mul (hB.pow _))
      (by rw [hD.natDegree_mul hB, h2, h2'])
      (by rw [hD.natDegree_mul (hB.pow _), h2, natDegree_pow, h2'])
      h12 (pow_ne_zero _ h12) _ _ (by unfold raw; ring)
    intro L instL chL t ht'
    exact int_pair _ hb0 (root_equation hc0 t ht')
  have hcp : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr h.2.2.2.1
  obtain ⟨r, s, he⟩ := (show IsCoprime (a ^ 8) (b ^ 12) from hcp.pow_left.pow_right)
  have he' : (2 : ℤ) ^ 24 * 3 ^ 16 * 7 ^ 7 =
      -(2 ^ 24 * 3 ^ 12 * 7 ^ 7 * a ^ 8) * (-r * 3 ^ 4) +
      -(2 ^ 24 * 3 ^ 16 * 7 ^ 7 * b ^ 12) * (-s) := by
    linear_combination -(2 ^ 24 * 3 ^ 16 * 7 ^ 7) * he
  rw [he']
  exact dvd_add (hg.mul_right _) (hf.mul_right _)

theorem factor_unramified (P : PowerBasis ℚ K) {a b c : ℤ} (h : Signed a b c)
    (ht : aeval P.gen (poly (invj b c)) = 0)
    (p : ℤ) (hp : Prime p) (hs : ¬p ∣ 42) :
    Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {p}) := by
  apply (NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) hp).mp
  intro hd
  have hd' := hd.trans (factor_bound P h ht)
  apply hs
  rcases hp.dvd_or_dvd hd' with h23 | h7
  · rcases hp.dvd_or_dvd h23 with h2 | h3
    · exact (hp.dvd_of_dvd_pow h2).trans (by decide)
    · exact (hp.dvd_of_dvd_pow h3).trans (by decide)
  · exact (hp.dvd_of_dvd_pow h7).trans (by decide)

end FctCubeSeven.Octic

/-!
A common finite extension and a finite family of actual Galois
actions on the eight parameters. This is the field-theoretic
approach to Poonen, Schaefer and Stoll, sections 5 and 6. No
irreducibility of the parameter polynomial is required.
-/
namespace FctCubeSeven.Octic
open NumberField Polynomial IntermediateField
open scoped Classical

abbrev Absolute := Ambient ≃ₐ[ℚ] Ambient
abbrev Label := Fin 8
abbrev GaloisAction := Absolute →* Equiv.Perm Label

theorem common_field :
    ∃ L : SubfieldQ, FiniteDimensional ℚ L ∧
      ∀ a b c : ℤ, Signed a b c → ∀ t : Ambient,
        aeval t (poly (invj b c)) = 0 → t ∈ L := by
  let N : ℕ := 2 ^ 24 * 3 ^ 16 * 7 ^ 7
  let T := {K : {F : SubfieldQ // FiniteDimensional ℚ F} |
    letI := @NumberField.mk K.val _ inferInstance K.property
    |discr K.val| ≤ N}
  have hf : T.Finite := NumberField.finite_of_discr_bdd Ambient N
  let := hf.to_subtype
  let E : T → SubfieldQ := fun k => k.val.val
  let he (k : T) : FiniteDimensional ℚ (E k) := k.val.property
  refine ⟨⨆ k : T, E k, inferInstance, ?_⟩
  intro a b c h t ht
  have hi := Algebra.IsIntegral.isIntegral (R := ℚ) t
  let K := ℚ⟮t⟯
  let P : PowerBasis ℚ K := IntermediateField.adjoin.powerBasis hi
  let hfd : FiniteDimensional ℚ K := P.finite
  let := @NumberField.mk K _ inferInstance hfd
  have hp : aeval P.gen (poly (invj b c)) = 0 :=
    (aeval_algebraMap_eq_zero_iff Ambient P.gen _).mp ht
  have hd : |discr K| ≤ (N : ℤ) := by
    have hdiv := factor_bound P h hp
    have hdiv' : |discr K| ∣ (N : ℤ) := by
      unfold N
      push_cast
      rcases le_total 0 (discr K) with hd | hd
      · rwa [abs_of_nonneg hd]
      · rwa [abs_of_nonpos hd, neg_dvd]
    exact Int.le_of_dvd (by unfold N; positivity) hdiv'
  let i : T := ⟨⟨K,hfd⟩,hd⟩
  exact (le_iSup E i) (show t ∈ K from IntermediateField.mem_adjoin_simple_self ℚ t)

def Represents (j : ℚ) (π : GaloisAction) : Prop :=
  ∃ r : Label → Ambient, Function.Injective r ∧
    (∀ t, aeval t (poly j) = 0 ↔ ∃ i, r i = t) ∧
    (∀ (g : Absolute) i, g (r i) = r (π g i))

theorem finite_actions :
    ∃ S : Set GaloisAction, S.Finite ∧
      ∀ a b c : ℤ, Signed a b c → ∃ π ∈ S, Represents (invj b c) π := by
  obtain ⟨L,hL,hall⟩ := common_field
  let f (g : Absolute) : L →ₐ[ℚ] Ambient := g.toAlgHom.comp L.val
  let A := {π : GaloisAction | ∃ χ : (L →ₐ[ℚ] Ambient) → Label → Label,
    ∀ g i, π g i = χ (f g) i}
  have hA : A.Finite := by
    apply Set.finite_coe_iff.mp
    choose χ hχ using (fun π : A => π.property)
    apply Finite.of_injective χ
    intro x y he
    apply Subtype.ext
    ext g i
    rw [hχ x, hχ y, he]
  refine ⟨A,hA,?_⟩
  intro a b c h
  obtain ⟨hj,hk,_⟩ := invj_facts h
  obtain ⟨r,hr,hu,_⟩ := roots_octic (E := Ambient) (invj b c) hj hk
  let u (i : Label) : L := ⟨r i, hall a b c h _ ((hu _).mpr ⟨i,rfl⟩)⟩
  have hroot (i : Label) : aeval (u i) (poly (invj b c)) = 0 :=
    (aeval_algebraMap_eq_zero_iff Ambient (u i) _).mp ((hu _).mpr ⟨i,rfl⟩)
  have he (ψ : L →ₐ[ℚ] Ambient) (i : Label) : ∃ j, r j = ψ (u i) := by
    rw [← hu, aeval_algHom_apply, hroot, map_zero]
  choose χ hχ using he
  have hx (g : Absolute) (i : Label) : r (χ (f g) i) = g (r i) := hχ _ _
  have hin (g : Absolute) : Function.Injective (χ (f g)) := by
    intro i j hij
    apply hr
    apply g.injective
    rw [← hx,← hx,hij]
  let π : GaloisAction :=
    { toFun := fun g => Equiv.ofBijective (χ (f g)) ⟨hin g,Finite.surjective_of_injective (hin g)⟩
      map_one' := by
        apply Equiv.ext
        intro i
        exact hr (hx 1 i)
      map_mul' := by
        intro g h
        apply Equiv.ext
        intro i
        change χ (f (g*h)) i = χ (f g) (χ (f h) i)
        apply hr
        rw [hx,hx,hx]
        rfl }
  exact ⟨π, ⟨χ,fun _ _ => rfl⟩, r,hr,hu,fun g i => (hx g i).symm⟩

theorem no_fixed_label {a b c : ℤ} (h : Signed a b c)
    {π : GaloisAction} (hr : Represents (invj b c) π) (i : Label) :
    ∃ g : Absolute, π g i ≠ i := by
  obtain ⟨r,_,hu,hg⟩ := hr
  by_contra! hn
  have hr : r i ∈ Set.range (algebraMap ℚ Ambient) :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) (r i)).mpr
      (fun g => (hg g i).trans (congrArg r (hn g)))
  obtain ⟨t,ht⟩ := hr
  apply no_root h t
  have hz := (hu (r i)).mpr ⟨i,rfl⟩
  rw [← ht] at hz
  exact isRoot_of_aeval_algebraMap_eq_zero hz

theorem finite_all_labellings :
    {π : GaloisAction | ∃ a b c : ℤ, Signed a b c ∧ Represents (invj b c) π}.Finite := by
  obtain ⟨L,hL,hall⟩ := common_field
  let f (g : Absolute) : L →ₐ[ℚ] Ambient := g.toAlgHom.comp L.val
  let S := {π : GaloisAction | ∃ a b c : ℤ, Signed a b c ∧ Represents (invj b c) π}
  have hχ (π : S) : ∃ χ : (L →ₐ[ℚ] Ambient) → Label → Label,
      ∀ g i, π.val g i = χ (f g) i := by
    obtain ⟨a,b,c,h,r,hr,hu,hg⟩ := π.property
    let u (i : Label) : L := ⟨r i,hall a b c h _ ((hu _).mpr ⟨i,rfl⟩)⟩
    have hh (i : Label) : aeval (u i) (poly (invj b c)) = 0 :=
      (aeval_algebraMap_eq_zero_iff Ambient (u i) _).mp ((hu _).mpr ⟨i,rfl⟩)
    have he (ψ : L →ₐ[ℚ] Ambient) (i : Label) : ∃ j, r j = ψ (u i) := by
      rw [← hu, aeval_algHom_apply, hh, map_zero]
    choose χ hχ using he
    exact ⟨χ,fun g i => hr ((hg g i).symm.trans (hχ (f g) i).symm)⟩
  choose χ hχ using hχ
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective χ
  intro x y he
  apply Subtype.ext
  ext g i
  rw [hχ x,hχ y,he]

end FctCubeSeven.Octic

/-!
Poonen, Schaefer and Stoll, the cover of the Klein quartic.
We descend the entire nonbranch affine fibre for every signed input
to a single number field. This does not enumerate its rational points.
-/
namespace FctCubeSeven.Octic
open Polynomial IntermediateField Flex
open scoped Classical

def InFibre {K : Type} [Field K] [CharZero K] (j : ℚ) (y z : K) : Prop :=
  klein 1 y z = 0 ∧ phi6 1 y z ≠ 0 ∧
    phi14 1 y z ^ 3 = algebraMap ℚ K j * phi6 1 y z ^ 7

theorem param_iff {j : ℚ} {t : Ambient} :
    aeval t (poly j) = 0 ↔ IsParam (algebraMap ℚ Ambient j) t := by
  rw [poly_eq]
  simp only [IsParam, B,D,map_add,map_pow,map_mul,map_ofNat,map_one,aeval_X,aeval_C,map_neg]
  rw [neg_mul, ← sub_eq_neg_add, sub_eq_zero]
  ring_nf

private theorem seventh_unit :
    ∃ a : Ambient, a^7 = 1 ∧ a ≠ 1 := by
  let f : Ambient[X] := X^6 + X^5 + X^4 + X^3 + X^2 + X + 1
  have hd : f.natDegree = 6 := by unfold f; compute_degree!
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root f (degree_ne_of_natDegree_ne (by rw [hd]; decide))
  simp only [IsRoot, f,eval_add,eval_pow,eval_X,eval_one] at ha
  refine ⟨a,?_,?_⟩
  · linear_combination (a - 1) * ha
  · rintro rfl
    norm_num at ha

set_option maxHeartbeats 1600000 in
theorem fibre_nonempty {a b c : ℤ} (h : Signed a b c) :
    ∃ y z : Ambient, InFibre (invj b c) y z := by
  obtain ⟨hj,hk,_⟩ := invj_facts h
  obtain ⟨r,_,hu,_⟩ := roots_octic (E := Ambient) (invj b c) hj hk
  have he := param_iff.mp ((hu _).mpr ⟨0,rfl⟩)
  have hn : r 0 ≠ 0 := by
    intro hh
    rw [hh] at he
    norm_num [IsParam] at he
  obtain ⟨x,y,z,hxyz,hf,hh,_,he'⟩ := parameter_lifts _ _ hn he
  have hx : x ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hxyz)
  have h1 : x⁻¹*x = 1 := inv_mul_cancel₀ hx
  have h4 : klein 1 (x⁻¹*y) (x⁻¹*z) = x⁻¹^4 * klein x y z := by
    rw [← h1]; unfold klein; ring
  have h6 : phi6 1 (x⁻¹*y) (x⁻¹*z) = x⁻¹^6 * phi6 x y z := by
    rw [← h1]; unfold phi6; ring
  have h14 : phi14 1 (x⁻¹*y) (x⁻¹*z) = x⁻¹^14 * phi14 x y z := by
    rw [← h1]; unfold phi14; ring
  refine ⟨x⁻¹*y,x⁻¹*z,?_,?_,?_⟩
  · rw [h4,hf,mul_zero]
  · rw [h6]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hx)) hh
  · rw [h14,h6,mul_pow,he',mul_pow]
    ring

theorem fibre_field :
    ∃ L : SubfieldQ, FiniteDimensional ℚ L ∧
      ∀ a b c : ℤ, Signed a b c → ∀ y z : Ambient,
        InFibre (invj b c) y z → y ∈ L ∧ z ∈ L := by
  obtain ⟨E,hE,hall⟩ := common_field
  obtain ⟨s,hs,hne⟩ := seventh_unit
  let L := E ⊔ ℚ⟮s⟯
  let : FiniteDimensional ℚ ℚ⟮s⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral s)
  have hsL : s ∈ L := (show ℚ⟮s⟯ ≤ L from le_sup_right) (mem_adjoin_simple_self ℚ s)
  refine ⟨L, IntermediateField.finiteDimensional_sup E ℚ⟮s⟯,?_⟩
  intro a b c h y z hf
  obtain ⟨hj,hk,_⟩ := invj_facts h
  obtain ⟨hF,hH,hJ⟩ := hf
  let j := algebraMap ℚ Ambient (invj b c)
  have hj0 : j ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ Ambient).injective).mpr hj
  have hj1 : j ≠ 1728 := by
    rwa [show j = algebraMap ℚ Ambient (invj b c) by rfl,
      ← map_ofNat (algebraMap ℚ Ambient) 1728, ne_eq,
      (algebraMap ℚ Ambient).injective.eq_iff]
  have hall' : ∀ t, IsParam j t → t ∈ L :=
    fun t ht => (show E ≤ L from le_sup_left) (hall a b c h _ (param_iff.mpr ht))
  have ht : triangleValue 1 y z ∈ L := by
    apply hall'
    exact param_of_point _ _ _ _ _ hF hH hJ (div_mul_cancel₀ _ hH)
  have hv (r : Ambient) (hr : r^7=1) : companionValue r 1 y z ∈ L :=
    hall' _ (companions _ _ _ _ hF hH hJ r hr)
  have hfix (g : Ambient ≃ₐ[L] Ambient) : g y = y ∧ g z = z := by
    have fixed {u : Ambient} (hu : u ∈ L) : g u = u := g.commutes ⟨u,hu⟩
    have hFg : klein 1 (g y) (g z) = 0 := by
      simpa only [klein,map_add,map_mul,map_pow,map_one,map_zero] using congrArg g hF
    have hHg : phi6 1 (g y) (g z) ≠ 0 := by
      simpa only [phi6,map_sub,map_add,map_mul,map_pow,map_one,map_ofNat] using
        (map_ne_zero_iff g g.injective).mpr hH
    have htg : triangleValue 1 (g y) (g z) = triangleValue 1 y z := by
      simpa only [triangleValue,phi6,map_sub,map_add,map_mul,map_pow,map_one,map_ofNat,
        map_div₀] using fixed ht
    have hvg (r : Ambient) (hr : r^7=1) (hm : g r = r) :
        companionValue r 1 (g y) (g z) = companionValue r 1 y z := by
      simpa only [companionValue,label,cubic,phi6,map_sub,map_add,map_mul,map_pow,
        map_one,map_ofNat,map_div₀,map_neg,hm] using fixed (hv r hr)
    obtain ⟨d,_,hd,hu,hw⟩ := unique_lift 1 y z 1 (g y) (g z) j hF hFg hH hHg
      hJ hj0 hj1 htg (hvg 1 (one_pow 7) (map_one g)) s hs hne (hvg s hs (fixed hsL))
    rw [mul_one] at hd
    simpa only [← hd,one_mul] using And.intro hu hw
  exact ⟨(InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) y).mpr
      (fun g => (hfix g).1) |>.elim (fun u hu => hu ▸ u.property),
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) z).mpr
      (fun g => (hfix g).2) |>.elim (fun u hu => hu ▸ u.property)⟩

set_option maxHeartbeats 1600000 in
theorem common_klein_field :
    ∃ L : SubfieldQ, FiniteDimensional ℚ L ∧
      ∀ a b c : ℤ, Signed a b c → ∃ y z : L, InFibre (invj b c) y z := by
  obtain ⟨L,hL,hs⟩ := fibre_field
  refine ⟨L,hL,?_⟩
  intro a b c h
  obtain ⟨y,z,hf⟩ := fibre_nonempty h
  obtain ⟨hy,hz⟩ := hs a b c h y z hf
  let u : L := ⟨y,hy⟩
  let v : L := ⟨z,hz⟩
  obtain ⟨h1,h2,h3⟩ := hf
  refine ⟨u,v,?_,?_,?_⟩
  · apply L.val.injective
    simp only [klein,map_add,map_mul,map_pow,map_one,map_zero]
    exact h1
  · apply (map_ne_zero_iff L.val L.val.injective).mp
    simpa only [phi6,map_sub,map_add,map_mul,map_pow,map_one,map_ofNat] using
      (show phi6 1 (L.val u) (L.val v) ≠ 0 from h2)
  · apply L.val.injective
    simp only [phi14,phi6,map_sub,map_add,map_mul,map_pow,map_one,map_ofNat]
    exact h3

end FctCubeSeven.Octic
