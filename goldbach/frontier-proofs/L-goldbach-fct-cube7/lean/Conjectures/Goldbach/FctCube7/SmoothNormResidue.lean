import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Data.ZMod.Basic

/-!
Norm interpretations of actual valuation-ring congruences. The
threshold for a congruence modulo (m^2) is ‖m‖², even if the
valuation has nondiscrete depths.
-/
noncomputable section
open scoped NNReal

namespace FctCubeSeven.Smooth.NormResidue

variable (L : Type) [NormedField L] [IsUltrametricDist L]

abbrev integers : ValuationSubring L := (NormedField.valuation (K := L)).valuationSubring

theorem integral_iff (x : L) : x ∈ integers L ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply]
  rfl

theorem residue_zero_iff (x : integers L) :
    IsLocalRing.residue (integers L) x = 0 ↔ ‖(x : L)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff,
    NormedField.valuation_apply]
  rfl

theorem residue_eq_iff (x y : integers L) :
    IsLocalRing.residue (integers L) x = IsLocalRing.residue (integers L) y ↔
      ‖(x : L) - (y : L)‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub]
  exact residue_zero_iff L (x - y)

theorem norm_one_iff (x : integers L) :
    ‖(x : L)‖ = 1 ↔ IsLocalRing.residue (integers L) x ≠ 0 := by
  constructor
  · intro he hr
    have hh := (residue_zero_iff L x).mp hr
    rw [he] at hh
    exact (lt_irrefl 1) hh
  · intro hn
    apply le_antisymm ((integral_iff L (x : L)).mp x.2)
    exact le_of_not_gt (fun h => hn ((residue_zero_iff L x).mpr h))

theorem residue_char {p : ℕ} (hp : p.Prime) (h : ‖(p : L)‖ < 1) :
    CharP (IsLocalRing.ResidueField (integers L)) p := by
  apply (CharP.charP_iff_prime_eq_zero hp).mpr
  rw [← map_natCast (IsLocalRing.residue (integers L))]
  exact (residue_zero_iff L (p : integers L)).mpr h

theorem square_dvd_iff {m : ℕ} (hm : 0 < ‖(m : L)‖) (x : integers L) :
    (m : integers L) ^ 2 ∣ x ↔ ‖(x : L)‖ ≤ ‖(m : L)‖ ^ 2 := by
  constructor
  · rintro ⟨y, hxy⟩
    have he := congrArg (integers L).subtype hxy
    change (x : L) = (m : L) ^ 2 * (y : L) at he
    rw [he, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) ((integral_iff L (y : L)).mp y.2)
  · intro hx
    let u : L := (x : L) / (m : L) ^ 2
    have hu : ‖u‖ ≤ 1 := by
      rw [show u = (x : L) / (m : L) ^ 2 by rfl, norm_div, norm_pow,
        div_le_one₀ (pow_pos hm 2)]
      exact hx
    refine ⟨⟨u, (integral_iff L u).mpr hu⟩, (integers L).subtype_injective ?_⟩
    change (x : L) = (m : L) ^ 2 * u
    dsimp only [u]
    rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_pos_iff.mp hm))]

abbrev squareIdeal (m : ℕ) : Ideal (integers L) := Ideal.span {(m : integers L) ^ 2}

abbrev ModSquare (m : ℕ) := (integers L) ⧸ squareIdeal L m

@[simp]
theorem modulus_zero (m : ℕ) : ((m ^ 2 : ℕ) : ModSquare L m) = 0 := by
  have h : Ideal.Quotient.mk (squareIdeal L m) ((m : integers L) ^ 2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  simpa only [map_pow, map_natCast, Nat.cast_pow] using h

/-- Finite coefficient arithmetic modulo (m^2) maps to the exact
valuation-ring quotient. -/
def castSquare (m : ℕ) : ZMod (m ^ 2) →+* ModSquare L m :=
  ZMod.castHom (ringChar.dvd (modulus_zero L m)) (ModSquare L m)

theorem modSquare_eq_iff {m : ℕ} (hm : 0 < ‖(m : L)‖) (x y : integers L) :
    Ideal.Quotient.mk (squareIdeal L m) x = Ideal.Quotient.mk (squareIdeal L m) y ↔
      ‖(x : L) - (y : L)‖ ≤ ‖(m : L)‖ ^ 2 := by
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact square_dvd_iff L hm (x - y)

end FctCubeSeven.Smooth.NormResidue
