import Conjectures.Goldbach.FctCube7.XSevenFrey
import Conjectures.Goldbach.FctCube7.CubicDiagonal
import Conjectures.Goldbach.FctCube7.SepticClose
import Conjectures.Goldbach.FctCube7.SevenContinuity

/-!
Unconditional exclusion of the reducible branch. The input is the
three-sign lift of a natural primitive solution. The curve is the
short Frey model of Poonen, Schaefer and Stoll, section 4. We use the
diagonal descent and the explicit action on actual geometric points.
-/
namespace FctCubeSeven

open CubeSeven.XSeven SevenAction

theorem no_septic : ¬SepticSolutions := by
  rintro ⟨x,y,z,h,hxy,hxz,hyz,he | he⟩
  · have hn : -z ≠ 0 := neg_ne_zero.mpr (right_ne_zero_of_mul h)
    apply CubeSeven.Real.no162 (Int.isCoprime_iff_nat_coprime.mp hxy) hn
    linear_combination he
  · exact Septic631.no_second_septic hxy hxz hyz he

theorem no_stable {a b c : ℤ} (h : Signed a b c) :
    ¬StableSeven ⟨0, 0, 0, 3 * (b : ℚ), -2 * (a : ℚ)⟩ := by
  intro hs
  exact no_septic (stable_split h hs).2

def frey (a b : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, 3 * (b : ℚ), -2 * (a : ℚ)⟩

theorem frey_delta {a b c : ℤ} (h : Signed a b c) :
    (frey a b).Δ = -1728 * (c : ℚ) ^ 7 := by
  have e : (a : ℚ) ^ 2 + (b : ℚ) ^ 3 = (c : ℚ) ^ 7 := by
    exact_mod_cast h.2.2.2.2.2.2
  simp only [frey, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  linear_combination -1728 * e

theorem frey_good {a b c : ℤ} (h : Signed a b c) : (frey a b).IsElliptic := by
  have hc := h.2.2.1
  have hz : (c : ℚ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  constructor
  rw [frey_delta h, isUnit_iff_ne_zero]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 7 hz)

theorem frey_invariant {a b c : ℤ} (h : Signed a b c) :
    letI := frey_good h
    (frey a b).j = 1728 * (b : ℚ)^3 / (c : ℚ)^7 := by
  let := frey_good h
  have hc := h.2.2.1
  have hz : (c : ℚ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  have h4 : (frey a b).c₄ = -144 * (b : ℚ) := by
    simp only [frey, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  rw [WeierstrassCurve.j_eq, frey_delta h, h4, inv_mul_eq_div]
  field_simp
  ring

theorem frey_irreducible {a b c : ℤ} (h : Signed a b c) :
    ∃ ρ : Gal →* OddTrace.Mat (ZMod 7),
      Realizes (frey a b) ρ ∧ Irred ρ ∧ IsLocallyConstant ρ := by
  let := frey_good h
  obtain ⟨ρ,hr,hi⟩ := matrix_action (frey a b) rfl rfl (no_stable h)
  exact ⟨ρ,hr,hi,hr.locally_constant⟩

end FctCubeSeven
