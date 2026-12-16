import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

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
