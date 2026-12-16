import Conjectures.Goldbach.FctCube7.Pack0032
import Conjectures.Goldbach.FctCube7.Pack0014
import Conjectures.Goldbach.FctCube7.Pack0015

section

/-!
One actual, invertible 251-adic chart, with the same projection labels
for every rational point. Exact second-order matrix and root data are
retained alongside the equality in the elliptic group.
-/
noncomputable section

namespace FctCubeSeven.Smooth.OddFrame

open Matrix Octic Octic.Flex Cyclic Cyclic.Family Cyclic.Special TripleTrace

variable {K : Type} [Field K] [CharZero K]

structure ActualFrame (V : ValuationSubring K) (ζ : K) (N : Pull.M K)
    (i : Fin 10) (D : Pull.M ℤ) where
  I : V
  ξ : V
  A : Pull.M V
  J : Bool → Bool → Idx × Idx
  I_sq : I ^ 2 = -1
  primitive : IsPrimitiveRoot (V.subtype ξ) 7
  root_lift : (251 : V) ^ 2 ∣ ξ - (32432 + 52271 * I)
  entries : ∀ a b, (251 : V) ^ 2 ∣ A a b - (D a b : V)
  det_ne : (A.map V.subtype).det ≠ 0
  clean : ∀ q : Pull.V ℚ, Pull.fi i q = 0 → Clean (A.map V.subtype *ᵥ Pull.incl q)
  exact_projection : ∀ e s : Bool, ∀ q : Pull.V ℚ, Pull.fi i q = 0 →
    projection ζ (N *ᵥ Pull.incl q) (J e s).1 (J e s).2 =
      value (GridFrames.exactView (V.subtype ξ) e s (A.map V.subtype *ᵥ Pull.incl q))

theorem realize [IsAlgClosed K] {F : Type} [Field F] [CharP F 251]
    {V : ValuationSubring K} (ρ : V →+* F) [IsLocalHom ρ]
    {ζ : K} (hz : IsPrimitiveRoot ζ 7)
    {i : Fin 10} {R : KleinTensor.Entry} (hR : R.Checked) (hi : R.Registered i)
    {t₀ : K} {N : Pull.M K} (hN : R.Represents t₀ N)
    {t r l b : ℤ} {D : Pull.M ℤ} (hSeed : Good.Seeds.Matches R 251 t r l b D) :
    Nonempty (ActualFrame V ζ N i D) := by
  obtain ⟨I, ξ, hI, hξ, _, hr⟩ := GridFrames.root251_exact ρ
  obtain ⟨u, A, c, hc, hA, hd⟩ := Good.Seeds.lift_model ρ hSeed hR
  obtain ⟨J, hJ⟩ := GridFrames.transport_exact hz hξ (hN.compatible hi)
    (hA.compatible hi) hA.unit R.anchor (hN.above hi) (hA.above hi)
  refine ⟨⟨I, ξ, A, J, hI, hξ, hr, hd, ?_, ?_, ?_⟩⟩
  · intro hn
    exact hA.unit (by rw [Matrix.det_smul, hn, mul_zero])
  · intro q hq
    have hclean : Clean ((c • A.map V.subtype) *ᵥ Pull.incl q) := by
      have he := hA.compatible hi q
      rw [hq, Rat.cast_zero, one_mul] at he
      exact he.symm
    rw [smul_mulVec] at hclean
    exact (by simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul]
      using Cyclic.Family.scale hclean c⁻¹)
  · intro e s q hq
    rw [hJ e s q hq, smul_mulVec, GridFrames.exactView_smul, value_invariant _ hc]

/-- Three actual rows: direct, inverse-root direct, and reflected. -/
def direction (j : Fin 3) : Bool × Bool :=
  ![(false, false), (true, false), (false, true)] j

namespace ActualFrame

variable {V : ValuationSubring K} {ζ : K} {N : Pull.M K} {i : Fin 10} {D : Pull.M ℤ}
variable (M : ActualFrame V ζ N i D)

def raw (q : Pull.V ℚ) : Pull.V K := M.A.map V.subtype *ᵥ Pull.incl q

def chart (q : Pull.V ℚ) : Pull.V K := (M.raw q 0)⁻¹ • M.raw q

def proj (q : Pull.V ℚ) (j : Fin 3) : (Cyclic.E K).Point :=
  let d := direction j
  projection ζ (N *ᵥ Pull.incl q) (M.J d.1 d.2).1 (M.J d.1 d.2).2

theorem chart_x {q : Pull.V ℚ} (h0 : M.raw q 0 ≠ 0) : M.chart q 0 = 1 := by
  simp only [chart, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ h0]

theorem chart_clean {q : Pull.V ℚ} (hq : Pull.fi i q = 0) :
    Clean (M.chart q) :=
  Cyclic.Family.scale (M.clean q hq) (M.raw q 0)⁻¹

theorem proj_chart {q : Pull.V ℚ} (hq : Pull.fi i q = 0) (h0 : M.raw q 0 ≠ 0)
    (j : Fin 3) :
    M.proj q j =
      value (GridFrames.exactView (V.subtype M.ξ) (direction j).1 (direction j).2 (M.chart q)) := by
  unfold proj
  dsimp only
  rw [M.exact_projection _ _ q hq, chart, GridFrames.exactView_smul,
    value_invariant _ (inv_ne_zero h0)]
  rfl

theorem chart_eq_projective {q o : Pull.V ℚ} (he : M.chart q = M.chart o) :
    (M.raw q 0)⁻¹ • (Pull.incl q : Pull.V K) =
      (M.raw o 0)⁻¹ • (Pull.incl o : Pull.V K) := by
  let q' : Pull.V K := (M.raw q 0)⁻¹ • Pull.incl q
  let o' : Pull.V K := (M.raw o 0)⁻¹ • Pull.incl o
  have h : (M.A.map V.subtype) *ᵥ (q' - o') = 0 := by
    dsimp only [q', o']
    rw [Matrix.mulVec_sub, mulVec_smul, mulVec_smul]
    change M.chart q - M.chart o = 0
    exact sub_eq_zero.mpr he
  exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero M.det_ne h)

end ActualFrame

end FctCubeSeven.Smooth.OddFrame

end
end

section

/-!
A genuinely different point in an exact normalized Klein disk gives
a nonzero separation scale and the actual congruent tangent
direction, at every depth. No finiteness of the disk is used.
-/
noncomputable section

namespace FctCubeSeven.Smooth.OddFrame.ActualFrame

open Matrix Octic Octic.Flex Cyclic Cyclic.Family

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {V : ValuationSubring K} {ζ : K} {N : Pull.M K} {i : Fin 10} {D : Pull.M ℤ}
variable (M : ActualFrame V ζ N i D)

omit [IsUltrametricDist K] in
theorem chart_equation {q : Pull.V ℚ} (hq : Pull.fi i q = 0) (h0 : M.raw q 0 ≠ 0) :
    KleinJet.f (M.chart q 1) (M.chart q 2) = 0 := by
  have h := M.chart_clean hq
  change (M.chart q 0) ^ 3 * M.chart q 1 + (M.chart q 1) ^ 3 * M.chart q 2 +
    (M.chart q 2) ^ 3 * M.chart q 0 = 0 at h
  rw [M.chart_x h0, one_pow, one_mul, mul_one] at h
  exact h

theorem tangent_disk {q o : Pull.V ℚ} (hq : Pull.fi i q = 0) (ho : Pull.fi i o = 0)
    (hq0 : M.raw q 0 ≠ 0) (ho0 : M.raw o 0 ≠ 0) (hneq : M.chart q ≠ M.chart o)
    (h251 : ‖(251 : K)‖ < 1) (hy : ‖M.chart o 1‖ ≤ 1) (hz : ‖M.chart o 2‖ ≤ 1)
    (hyq : ‖M.chart q 1 - M.chart o 1‖ ≤ ‖(251 : K)‖)
    (hzq : ‖M.chart q 2 - M.chart o 2‖ ≤ ‖(251 : K)‖)
    (hsmooth : ‖KleinJet.dy (M.chart o 1) (M.chart o 2)‖ = 1 ∨
      ‖KleinJet.dz (M.chart o 1) (M.chart o 2)‖ = 1) :
    ∃ d : K, d ≠ 0 ∧
      ‖d‖ = max ‖M.chart q 1 - M.chart o 1‖ ‖M.chart q 2 - M.chart o 2‖ ∧
      ‖d‖ ≤ ‖(251 : K)‖ ∧
      ‖(M.chart q 1 - M.chart o 1) / d - KleinJet.dz (M.chart o 1) (M.chart o 2)‖ < 1 ∧
      ‖(M.chart q 2 - M.chart o 2) / d + KleinJet.dy (M.chart o 1) (M.chart o 2)‖ < 1 := by
  let r := max ‖M.chart q 1 - M.chart o 1‖ ‖M.chart q 2 - M.chart o 2‖
  have h₁ : ‖M.chart q 1 - M.chart o 1‖ ≤ r := le_max_left _ _
  have h₂ : ‖M.chart q 2 - M.chart o 2‖ ≤ r := le_max_right _ _
  have hr : 0 < r := by
    by_contra! h
    apply hneq
    have e₁ := norm_eq_zero.mp (le_antisymm (h₁.trans h) (norm_nonneg _))
    have e₂ := norm_eq_zero.mp (le_antisymm (h₂.trans h) (norm_nonneg _))
    funext j
    fin_cases j
    · exact (M.chart_x hq0).trans (M.chart_x ho0).symm
    · exact sub_eq_zero.mp e₁
    · exact sub_eq_zero.mp e₂
  have hr' : r ≤ ‖(251 : K)‖ := max_le hyq hzq
  obtain ⟨d, hd, hd', hdy, hdz⟩ := KleinJet.tangent (M.chart_equation ho ho0)
    (M.chart_equation hq hq0) hy hz hr (hr'.trans_lt h251) (rfl : r = _) hsmooth
  exact ⟨d, hd, hd', hd'.trans_le hr', hdy, hdz⟩

end FctCubeSeven.Smooth.OddFrame.ActualFrame

end
end

section

/-!
Exact anchors and one fixed odd frame for the two protected C10 disks.
The finite normalization uses the already certified 251-squared seed.
A common integral relation is carried in this frame independently of
the particular radius of any proposed neighboring point.
-/

open scoped Classical
noncomputable section

namespace FctCubeSeven.Smooth.C10Odd

open Matrix Octic Cyclic
open OddFrame

abbrev frame10 : Pull.M ℤ := GridSeeds.frame10_251

theorem seed10 : Good.Seeds.Matches KleinTensor.record10 251 35929 21531 19180 45270 frame10 :=
  GridSeeds.matches10_251

def origin10 : Pull.V ℚ := ![1,0,0]

def next10 : Pull.V ℚ := ![1,1,0]

theorem origin_curve : Pull.fi 9 origin10 = 0 := by decide +kernel

theorem next_curve : Pull.fi 9 next10 = 0 := by decide +kernel

variable {K : Type} [Field K] [CharZero K]

theorem actual_frame [IsAlgClosed K] {F : Type} [Field F] [CharP F 251]
    {V : ValuationSubring K} (ρ : V →+* F) [IsLocalHom ρ]
    {ζ : K} (hz : IsPrimitiveRoot ζ 7)
    {t : K} {N : Pull.M K} (hN : KleinTensor.record10.Represents t N) :
    Nonempty (ActualFrame V ζ N 9 frame10) :=
  realize ρ hz KleinTensor.record10_ok KleinTensor.record10_registered hN seed10

def SameRelation {V : ValuationSubring K} {ζ : K} {N : Pull.M K}
    (M : ActualFrame V ζ N 9 frame10) (q : Pull.V ℚ) (a h k : ℤ) : Prop :=
  ∀ i : Fin 3,
    a • (M.proj q i - M.proj origin10 i) =
      h • (M.proj next10 i - M.proj origin10 i) +
        k • (-((4 : ℕ) • M.proj origin10 i))

end FctCubeSeven.Smooth.C10Odd

end
end
