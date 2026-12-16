import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.LinearAlgebra.Matrix.Block

section

/- Source: the X₀(7) parameter for the Frey curve of Poonen, Schaefer and
   Stoll, sections 5 and 6. At a prime where j has a pole of order prime
   to seven, the length seven Newton edge excludes factors of degrees
   two through four. We prove this directly by multiplicativity of the
   Gauss norm, using its seventh power to keep integral exponents. -/

noncomputable section
namespace FctCubeSeven.Octic
open Polynomial

def num : ℤ[X] := (X ^ 2 + 13 * X + 49) * (X ^ 2 + 5 * X + 1) ^ 3

def poly (j : ℚ) : ℚ[X] := num.map (Int.castRingHom ℚ) + monomial 1 (-j)

private theorem num_monic : num.Monic := by unfold num; monicity!
private theorem num_degree : num.natDegree = 8 := by unfold num; compute_degree!

private theorem term_lt (j : ℚ) :
    (monomial 1 (-j)).natDegree < (num.map (Int.castRingHom ℚ)).natDegree := by
  rw [num_monic.natDegree_map, num_degree]
  exact lt_of_le_of_lt (natDegree_monomial_le _) (by decide)

theorem monic (j : ℚ) : (poly j).Monic :=
  (num_monic.map _).add_of_left (degree_lt_degree (term_lt j))

theorem degree_eight (j : ℚ) : (poly j).natDegree = 8 := by
  rw [poly, natDegree_add_eq_left_of_natDegree_lt (term_lt j),
    num_monic.natDegree_map, num_degree]

variable (p : ℕ) [hp : Fact p.Prime]

private theorem gauss_leading (v : AbsoluteValue ℚ ℝ) {w : ℝ} (hw : 0 ≤ w)
    {A : ℚ[X]} (hA : A.Monic) : w ^ A.natDegree ≤ A.gaussNorm v w := by
  have h := A.le_gaussNorm v hw A.natDegree
  rw [hA.coeff_natDegree, v.map_one, one_mul] at h
  exact h

private theorem vna : IsNonarchimedean (fun x : ℚ => (padicNorm p x : ℝ) ^ 7) := by
  intro x y
  have h : padicNorm p (x + y) ≤ max (padicNorm p x) (padicNorm p y) :=
    padicNorm.nonarchimedean
  have h0 : 0 ≤ (padicNorm p (x + y) : ℝ) := by exact_mod_cast padicNorm.nonneg _
  rcases le_max_iff.mp h with hl | hr
  · exact le_sup_of_le_left (pow_le_pow_left₀ h0 (by exact_mod_cast hl) _)
  · exact le_sup_of_le_right (pow_le_pow_left₀ h0 (by exact_mod_cast hr) _)

private def v : AbsoluteValue ℚ ℝ :=
  ⟨⟨fun x => (padicNorm p x : ℝ) ^ 7,
    fun x y => by rw [padicNorm.mul, Rat.cast_mul, mul_pow]⟩,
    fun x => pow_nonneg (by exact_mod_cast padicNorm.nonneg (p := p) x) _,
    fun x => by
      constructor
      · intro h
        exact padicNorm.zero_of_padicNorm_eq_zero (p := p)
          (by exact_mod_cast (eq_zero_of_pow_eq_zero h))
      · rintro rfl
        simp,
    fun x y => (vna p x y).trans (max_le_add_of_nonneg
      (pow_nonneg (by exact_mod_cast padicNorm.nonneg (p := p) x) _)
      (pow_nonneg (by exact_mod_cast padicNorm.nonneg (p := p) y) _))⟩

private theorem int_bound (n : ℤ) : v p n ≤ 1 := by
  change (padicNorm p n : ℝ) ^ 7 ≤ 1
  exact pow_le_one₀ (by exact_mod_cast padicNorm.nonneg (p := p) (n : ℚ))
    (by exact_mod_cast padicNorm.of_int (p := p) n)

private theorem coeff_bound (i : ℕ) :
    v p ((num.map (Int.castRingHom ℚ)).coeff i) ≤ 1 := by
  rw [coeff_map]
  exact int_bound p _

private theorem radius_gt {j : ℚ} (hj : j ≠ 0) (he : padicValRat p j < 0) :
    1 < (padicNorm p j : ℝ) := by
  rw [padicNorm.eq_zpow_of_ne_zero hj, Rat.cast_zpow, Rat.cast_natCast]
  exact one_lt_zpow₀ (by exact_mod_cast hp.out.one_lt) (neg_pos.mpr he)

private theorem discrete {j : ℚ} (hj : j ≠ 0) (h7 : ¬(7 : ℤ) ∣ padicValRat p j)
    (a : ℚ) {i d : ℕ} (h : i < d) (hd : d < 7) :
    v p a * (padicNorm p j : ℝ) ^ i ≠ (padicNorm p j : ℝ) ^ d := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (p : ℝ) ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hj0 : (padicNorm p j : ℝ) ≠ 0 := by exact_mod_cast padicNorm.ne_zero (p := p) hj
  rcases eq_or_ne a 0 with rfl | ha
  · rw [(v p).map_zero, zero_mul]
    exact (pow_ne_zero d hj0).symm
  change (padicNorm p a : ℝ) ^ 7 * _ ≠ _
  rw [padicNorm.eq_zpow_of_ne_zero ha, padicNorm.eq_zpow_of_ne_zero hj,
    Rat.cast_zpow, Rat.cast_zpow, Rat.cast_natCast]
  intro he
  have he' : -padicValRat p a * (7 : ℤ) + -padicValRat p j * (i : ℤ) =
      -padicValRat p j * (d : ℤ) := by
    apply (zpow_right_strictMono₀ hp1).injective
    change (p : ℝ) ^ (_ + _) = (p : ℝ) ^ (_ * _)
    rw [zpow_add₀ hp0, zpow_mul, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    exact he
  have hdiv : (7 : ℤ) ∣ padicValRat p j * ((d : ℤ) - i) := by
    refine ⟨padicValRat p a, ?_⟩
    linear_combination he'
  have hprime : Prime (7 : ℤ) := by norm_num; decide
  have := (hprime.dvd_or_dvd hdiv).resolve_left h7
  omega

private theorem slope_bound {j : ℚ} (hw : 1 < (padicNorm p j : ℝ)) :
    (poly j).gaussNorm (v p) (padicNorm p j) ≤ (padicNorm p j : ℝ) ^ 8 ∧
    (padicNorm p j : ℝ) ^ 7 ≤ v p ((poly j).coeff 1) := by
  let w : ℝ := padicNorm p j
  have hw0 : 0 < w := zero_lt_one.trans hw
  have hna : IsNonarchimedean (v p) := vna p
  have hvj : v p (-j) = w ^ 7 := by
    rw [(v p).map_neg]
    rfl
  constructor
  · unfold poly
    apply (isNonarchimedean_gaussNorm (v p) hna hw0.le _ _).trans
    apply sup_le
    · obtain ⟨i, hi⟩ := exists_eq_gaussNorm (v p) w (num.map (Int.castRingHom ℚ))
      rw [hi]
      by_cases h : i ≤ 8
      · exact (mul_le_of_le_one_left (pow_nonneg hw0.le i) (coeff_bound p i)).trans
          (pow_le_pow_right₀ hw.le h)
      · have hz : (num.map (Int.castRingHom ℚ)).natDegree < i := by
          rw [num_monic.natDegree_map, num_degree]; omega
        rw [coeff_eq_zero_of_natDegree_lt hz, (v p).map_zero, zero_mul]
        exact pow_nonneg hw0.le _
    · rw [gaussNorm_monomial, hvj, pow_one]
      exact le_of_eq (pow_succ w 7).symm
  · let z := (num.map (Int.castRingHom ℚ)).coeff 1
    have hl : v p z < v p (-j) := by
      rw [hvj]
      exact (coeff_bound p 1).trans_lt (one_lt_pow₀ hw (by decide : 7 ≠ 0))
    have he : (poly j).coeff 1 + -z = -j := by
      rw [poly, coeff_add, coeff_monomial, Finsupp.single_eq_same]
      unfold z
      ring
    have h := hna ((poly j).coeff 1) (-z)
    rw [he, (v p).map_neg z] at h
    exact hvj ▸ (le_max_iff.mp h).resolve_right hl.not_ge

set_option maxHeartbeats 800000 in
theorem irreducible {j : ℚ} (hj : j ≠ 0) (he : padicValRat p j < 0)
    (h7 : ¬(7 : ℤ) ∣ padicValRat p j) (hr : ∀ t : ℚ, ¬(poly j).IsRoot t) :
    Irreducible (poly j) := by
  let w : ℝ := padicNorm p j
  have hw : 1 < w := radius_gt p hj he
  have hw0 : 0 < w := zero_lt_one.trans hw
  have hna : IsNonarchimedean (v p) := vna p
  obtain ⟨hs, hl⟩ := slope_bound p hw
  apply (monic j).irreducible_iff_natDegree'.mpr
  refine ⟨fun h => ?_, ?_⟩
  · have h8 := degree_eight j
    rw [h, natDegree_one] at h8
    contradiction
  intro A B hA hB hAB hmem
  rw [Finset.mem_Ioc, degree_eight] at hmem
  have hB1 : B.natDegree ≠ 1 := by
    intro hd
    obtain ⟨t, ht⟩ := B.exists_root_of_natDegree_eq_one hd
    exact hr t (hAB ▸ root_mul_left_of_isRoot A ht)
  have hsum : A.natDegree + B.natDegree = 8 := by
    rw [← hA.natDegree_mul hB, hAB, degree_eight]
  have hmul : A.gaussNorm (v p) w * B.gaussNorm (v p) w ≤ w ^ 8 := by
    rw [← gaussNorm_mul hna hw0, hAB]
    exact hs
  have hlead : w ^ A.natDegree ≤ A.gaussNorm (v p) w := gauss_leading _ hw0.le hA
  have hright : B.gaussNorm (v p) w ≤ w ^ B.natDegree := by
    apply le_of_mul_le_mul_left _ (pow_pos hw0 A.natDegree)
    rw [← pow_add, hsum]
    exact (mul_le_mul_of_nonneg_right hlead (B.gaussNorm_nonneg _ hw0.le)).trans hmul
  have hsmall (i k : ℕ) (hik : i + k = 1) :
      v p (A.coeff i * B.coeff k) < w ^ 7 := by
    have hk : v p (B.coeff k) * w ^ k < w ^ B.natDegree :=
      lt_of_le_of_ne ((B.le_gaussNorm _ hw0.le k).trans hright)
        (discrete p hj h7 _ (by omega) (by omega))
    apply lt_of_mul_lt_mul_right _ hw0.le
    calc
      _ = (v p (A.coeff i) * w ^ i) * (v p (B.coeff k) * w ^ k) := by
        rw [(v p).map_mul, mul_mul_mul_comm, ← pow_add, hik, pow_one]
      _ ≤ A.gaussNorm (v p) w * (v p (B.coeff k) * w ^ k) :=
        mul_le_mul_of_nonneg_right (A.le_gaussNorm _ hw0.le i)
          (mul_nonneg ((v p).nonneg _) (pow_nonneg hw0.le _))
      _ < A.gaussNorm (v p) w * B.gaussNorm (v p) w :=
        mul_lt_mul_of_pos_left (hk.trans_le (gauss_leading _ hw0.le hB))
          ((pow_pos hw0 _).trans_le hlead)
      _ ≤ w ^ 8 := hmul
      _ = w ^ 7 * w := pow_succ w 7
  rw [← hAB, mul_coeff_one] at hl
  exact (not_lt_of_ge (hl.trans (hna _ _))) (max_lt (hsmall 0 1 rfl) (hsmall 1 0 rfl))

end FctCubeSeven.Octic
end

end

section

/- Discriminant scaling for the octic X₀(7) field in the
Poonen, Schaefer and Stoll approach. The eight integral test
vectors are not assumed to be an integral basis. -/

namespace FctCubeSeven.Octic

open NumberField Module Polynomial Matrix
open scoped NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem family_discr (b : Basis (Fin 8) ℚ K) (Y : Fin 8 → K)
    (hi : ∀ i, IsIntegral ℤ (Y i)) :
    ∃ n : ℤ, Algebra.discr ℚ Y = (n : ℚ)^2 * (NumberField.discr K : ℚ) := by
  classical
  let B := (integralBasis K).reindex ((integralBasis K).indexEquiv b)
  have hint : IsIntegral ℤ (B.toMatrix Y).det := by
    apply IsIntegral.det
    intro i j
    dsimp only [B]
    rw [Basis.toMatrix_apply,Basis.repr_reindex_apply]
    let y : 𝓞 K := ⟨Y j,hi j⟩
    have he : Y j = algebraMap (𝓞 K) K y := rfl
    rw [he,integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨n,?_⟩
  have he := Algebra.discr_of_matrix_vecMul B (B.toMatrix Y)
  rw [B.toMatrix_map_vecMul,← hn] at he
  have hb : Algebra.discr ℚ B = (NumberField.discr K : ℚ) := by
    unfold B
    rw [Basis.coe_reindex,Algebra.discr_reindex,coe_discr]
  rw [hb] at he
  exact he

private noncomputable def M (c : ℤ) (F : Fin 8 → ℚ[X]) (m : Fin 8 → ℤ) :
    Matrix (Fin 8) (Fin 8) ℚ :=
  Matrix.of fun i j => (F j).coeff i.val * (c:ℚ)^i.val / (m j:ℚ)

private theorem determinant (c : ℤ) (F : Fin 8 → ℚ[X]) (m : Fin 8 → ℤ)
    (hF : ∀ i, (F i).Monic) (hdeg : ∀ i, (F i).natDegree = i.val)
    (hm : ∀ i, m i ≠ 0) :
    (M c F m).det * ((∏ i, m i) : ℤ) = (c : ℚ)^28 := by
  have h : (M c F m).IsUpperTriangular := by
    intro i j hji
    have hlt : (F j).natDegree < i.val := (hdeg j).trans_lt hji
    rw [M,Matrix.of_apply,coeff_eq_zero_of_natDegree_lt hlt,zero_mul,zero_div]
  rw [Matrix.det_of_isUpperTriangular h,Int.cast_prod,← Finset.prod_mul_distrib]
  calc
    _ = ∏ i : Fin 8, (c:ℚ)^i.val := by
      apply Finset.prod_congr rfl
      intro i _
      have hi : (F i).coeff i.val = 1 := by rw [← hdeg i]; exact hF i
      rw [M,Matrix.of_apply,hi,one_mul,div_mul_cancel₀ _ (by exact_mod_cast hm i)]
    _ = _ := by
      rw [Finset.prod_pow_eq_pow_sum,show (∑ i : Fin 8, i.val) = 28 by decide]

private theorem coordinates (P : PowerBasis ℚ K) (hd : P.dim = 8) (c : ℤ)
    (F : Fin 8 → ℚ[X]) (m : Fin 8 → ℤ) (hdeg : ∀ i, (F i).natDegree = i.val) :
    (P.basis.reindex (finCongr hd)) ᵥ* (M c F m).map (algebraMap ℚ K) =
      fun i => aeval ((c:K)*P.gen) (F i) / (m i:K) := by
  funext i
  have hlt : (F i).natDegree < 8 := (hdeg i).trans_lt i.isLt
  rw [aeval_eq_sum_range' hlt,← Fin.sum_univ_eq_sum_range,Finset.sum_div,
    Matrix.vecMul,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [Basis.reindex_apply,P.basis_eq_pow]
  change P.gen ^ j.val * algebraMap ℚ K ((F i).coeff j.val * (c:ℚ)^j.val / (m i:ℚ)) =
    (F i).coeff j.val • ((c:K)*P.gen)^j.val / (m i:K)
  rw [map_div₀,map_mul,map_pow,map_intCast,map_intCast,Algebra.smul_def,mul_pow]
  ring

set_option maxHeartbeats 2200000 in
theorem triangular_discr (P : PowerBasis ℚ K) (hd : P.dim = 8)
    (c : ℤ) (F : Fin 8 → ℚ[X]) (m : Fin 8 → ℤ)
    (hF : ∀ i, (F i).Monic) (hdeg : ∀ i, (F i).natDegree = i.val)
    (hm : ∀ i, m i ≠ 0)
    (hi : ∀ i, IsIntegral ℤ (aeval ((c:K)*P.gen) (F i) / (m i:K))) :
    ∃ n : ℤ, (c : ℚ)^56 * Algebra.discr ℚ P.basis =
      (↑(∏ i, m i) : ℚ)^2 * (↑(NumberField.discr K) : ℚ) * (n : ℚ)^2 := by
  let Y := fun i => aeval ((c:K)*P.gen) (F i) / (m i:K)
  obtain ⟨n,hn⟩ := family_discr (P.basis.reindex (finCongr hd)) Y hi
  refine ⟨n,?_⟩
  have he := Algebra.discr_of_matrix_vecMul (P.basis.reindex (finCongr hd)) (M c F m)
  rw [coordinates P hd c F m hdeg,Basis.coe_reindex,Algebra.discr_reindex] at he
  have h : (M c F m).det ^ 2 * Algebra.discr ℚ P.basis =
      (n:ℚ)^2 * (NumberField.discr K : ℚ) := he.symm.trans hn
  rw [show (56:ℕ) = 28 * 2 by decide,pow_mul,← determinant c F m hF hdeg hm]
  linear_combination (↑(∏ i, m i) : ℚ)^2 * h

end FctCubeSeven.Octic

end
