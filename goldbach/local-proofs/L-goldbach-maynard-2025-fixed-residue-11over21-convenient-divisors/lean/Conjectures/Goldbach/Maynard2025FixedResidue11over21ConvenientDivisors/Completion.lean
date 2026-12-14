import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmoothWeight
import Mathlib.Analysis.Fourier.ZMod

namespace MaynardReduction
namespace FactorRow
open Finset

variable {m : ℕ} [NeZero m]

theorem char_exponential (l d : ℤ) :
    exponential l d m = ZMod.stdAddChar ((l : ZMod m) * (d : ZMod m)⁻¹) := by
  let i := (d : ZMod m)⁻¹.val
  have he : ((l*(i : ℤ) : ℤ) : ZMod m) = (l : ZMod m)*(d : ZMod m)⁻¹ := by
    rw [Int.cast_mul,Int.cast_natCast]
    exact congrArg _ (ZMod.natCast_zmod_val _)
  rw [← he,ZMod.stdAddChar_coe]
  unfold exponential
  dsimp only [i]
  push_cast
  ring_nf

omit [NeZero m] in
theorem coe_unit (d n : ℤ) : IsUnit (d : ZMod n.natAbs) ↔ IsCoprime d n := by
  rw [Int.isCoprime_iff_nat_coprime,← ZMod.isUnit_iff_coprime]
  rcases le_total 0 d with h | h
  · rw [← Int.cast_natCast,Int.natAbs_of_nonneg h]
  rw [← Int.cast_natCast,show (d.natAbs : ℤ) = -d by omega,Int.cast_neg]
  exact ⟨fun hu => hu.neg,fun hu => by simpa using hu.neg⟩

noncomputable def inverseWave (l s : ℤ) (z : ZMod m) : ℂ := by
  classical
  exact if IsUnit ((s : ZMod m)*z) then ZMod.stdAddChar ((l : ZMod m)*((s : ZMod m)*z)⁻¹)
    else 0

noncomputable def completeSum (u v : ZMod m) : ℂ := by
  classical
  exact ∑ z : ZMod m, if IsUnit z then ZMod.stdAddChar (u*z+v*z⁻¹) else 0

theorem wave_dft (l s : ℤ) (hs : IsUnit (s : ZMod m)) (k : ZMod m) :
    ZMod.dft (inverseWave l s) k =
      completeSum (-k) ((l : ZMod m)*(s : ZMod m)⁻¹) := by
  classical
  rw [ZMod.dft_apply]
  unfold completeSum
  apply sum_congr rfl
  intro z _
  simp only [inverseWave,IsUnit.mul_iff,hs,true_and,smul_eq_mul]
  by_cases hz : IsUnit z
  · have he : ((s : ZMod m)*z)⁻¹ = (s : ZMod m)⁻¹*z⁻¹ := by
      apply ZMod.inv_eq_of_mul_eq_one
      rw [mul_mul_mul_comm,ZMod.mul_inv_of_unit _ hs,ZMod.mul_inv_of_unit _ hz,one_mul]
    simp only [hz,ite_true,he,← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp [hz]

noncomputable def fourierWeight (D : Finset ℤ) (G : ℤ → ℂ) (k : ZMod m) :=
  ∑ d ∈ D, G d * ZMod.stdAddChar (k*(d : ZMod m))

theorem complete_wave (D : Finset ℤ) (G : ℤ → ℂ) (l s : ℤ)
    (hs : IsUnit (s : ZMod m)) :
    ∑ d ∈ D, G d * inverseWave l s (d : ZMod m) =
    (m : ℂ)⁻¹ * ∑ k : ZMod m, fourierWeight D G k *
      completeSum (-k) ((l : ZMod m)*(s : ZMod m)⁻¹) := by
  have he (z : ZMod m) :
      inverseWave l s z = (m : ℂ)⁻¹ * ∑ k : ZMod m,
        ZMod.stdAddChar (k*z)*completeSum (-k) ((l : ZMod m)*(s : ZMod m)⁻¹) := by
    have h := ZMod.invDFT_apply (ZMod.dft (inverseWave l s)) z
    simpa only [LinearEquiv.symm_apply_apply,smul_eq_mul,wave_dft l s hs] using h
  simp_rw [he]
  unfold fourierWeight
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro d _
  ring

noncomputable def completedRow (D : Finset ℤ) (G : ℤ → ℂ) (l s n : ℤ) : ℂ := by
  classical
  exact if hn : n ≠ 0 then
    let _ : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.mpr hn⟩
    if IsCoprime s n then
      (n.natAbs : ℂ)⁻¹ * ∑ k : ZMod n.natAbs, fourierWeight D G k *
        completeSum (-k) ((l : ZMod n.natAbs)*(s : ZMod n.natAbs)⁻¹)
    else 0
  else 0

theorem complete_row (D : Finset ℤ) (G : ℤ → ℂ) (l s n : ℤ) (hn : n ≠ 0) :
    (∑ d ∈ D, if IsCoprime (s*d) n then G d * exponential l (s*d) n.natAbs else 0) =
      completedRow D G l s n := by
  classical
  let _ : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.mpr hn⟩
  rw [completedRow,dite_eq_left hn]
  by_cases hs : IsCoprime s n
  · rw [ite_eq_left hs,← complete_wave D G l s ((coe_unit s n).mpr hs)]
    apply sum_congr rfl
    intro d _
    have he : IsUnit ((s : ZMod n.natAbs)*(d : ZMod n.natAbs)) ↔ IsCoprime (s*d) n := by
      rw [← Int.cast_mul,coe_unit]
    simp only [inverseWave,he,char_exponential,Int.cast_mul,mul_ite,mul_zero]
  · simp [IsCoprime.mul_left_iff,hs]

theorem complete_kernel {C D : Finset ℤ} (hc : ∀ c ∈ C, 0 < c)
    (G : ℤ → ℤ → ℂ) (l : ℤ) (p : ℤ × ℤ) (hp : 0 < p.2) :
    kloosterman C D G l p =
      ∑ c ∈ C, completedRow D (G c) l p.1 (p.2*c) := by
  unfold kloosterman
  exact sum_congr rfl fun c h => complete_row D (G c) l p.1 _ (mul_pos hp (hc c h)).ne'

end FactorRow
end MaynardReduction
