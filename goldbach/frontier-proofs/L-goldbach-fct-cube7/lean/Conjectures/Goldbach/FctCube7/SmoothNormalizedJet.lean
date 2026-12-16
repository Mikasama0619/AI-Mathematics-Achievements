import Conjectures.Goldbach.FctCube7.Pack0015

/-!
Keep the normalized first digit while forming the genuine integer
relations between the marked projected points. The selected tangent
column uses the affine difference before multiplying by 252.
-/
noncomputable section

namespace FctCubeSeven.Smooth.NormalizedJet

open WeierstrassCurve WeierstrassCurve.Affine C5.Formal

variable {K : Type} [NormedField K] [IsUltrametricDist K]
variable {d x a : K}

omit [IsUltrametricDist K] in
private theorem normalized_iff (hd : d ≠ 0) :
    ‖x / d - a‖ ≤ ‖d‖ ↔ ‖x - d*a‖ ≤ ‖d‖ ^ 2 := by
  rw [show x / d - a = (x - d*a) / d by rw [sub_div, mul_div_cancel_left₀ _ hd],
    norm_div, div_le_iff₀ (norm_pos_iff.mpr hd), ← sq]

def DigitAt (d : K) (P : (E K).Point) (a : K) : Prop :=
  Near ‖d‖ P ∧ ‖t P / d - a‖ ≤ ‖d‖

variable [DecidableEq K]

theorem linear {P Q : (E K).Point} {a b : K}
    (hd : d ≠ 0) (hd' : ‖d‖ ≤ 1 / 4)
    (hP : DigitAt d P a) (hQ : DigitAt d Q b) (m n : ℤ) :
    DigitAt d (m • P + n • Q) ((m : K)*a + (n : K)*b) := by
  obtain ⟨hN, hE⟩ := Secant.linear_digit (norm_pos_iff.mpr hd) hd' hP.1 hQ.1
    ((normalized_iff hd).mp hP.2) ((normalized_iff hd).mp hQ.2) m n
  rw [show (m : K)*(d*a) + (n : K)*(d*b) = d*((m : K)*a + (n : K)*b) by ring] at hE
  exact ⟨hN, (normalized_iff hd).mpr hE⟩

theorem affine_multiple {x y u v : K} (p : (E K).Nonsingular x y)
    (q : (E K).Nonsingular u v) (k : ℕ)
    (hd : d ≠ 0) (hd' : ‖d‖ ≤ 1 / 4) (h₂ : ‖(2 : K)‖ = 1)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ = 1) (hu : ‖u - x‖ ≤ ‖d‖) (hv : ‖v - y‖ ≤ ‖d‖) :
    DigitAt d (k • (.some u v q - .some x y p : (E K).Point))
      (((k : K)*((u - x) / (2*y))) / d) := by
  have hr := norm_pos_iff.mpr hd
  obtain ⟨hN, hE⟩ := AffineJet.affine_difference p q hr hd' h₂ hx hy hu hv
  let S : (E K).Point := .some u v q - .some x y p
  change Near ‖d‖ S at hN
  change ‖t S - (u - x) / (2*y)‖ ≤ ‖d‖ ^ 2 at hE
  obtain ⟨hP, he⟩ := Infinitesimal.nsmul_error hr hd' hN k
  have he' : ‖t (k • S) - (k : K)*((u - x) / (2*y))‖ ≤ ‖d‖ ^ 2 := by
    rw [← sub_add_sub_cancel (t (k • S)) ((k : K)*t S), ← mul_sub]
    exact sum (he.trans (pow_le_pow_of_le_one hr.le (by linarith) (by decide)))
      (times (IsUltrametricDist.norm_natCast_le_one K k) hE)
  refine ⟨hP, ?_⟩
  change ‖t (k • S) / d - ((k : K)*((u - x) / (2*y))) / d‖ ≤ ‖d‖
  rw [← sub_div, norm_div, div_le_iff₀ hr, ← sq]
  exact he'

end FctCubeSeven.Smooth.NormalizedJet
