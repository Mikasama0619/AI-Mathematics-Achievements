import Conjectures.Goldbach.FctCube7.SevenAction
import Mathlib.FieldTheory.KrullTopology
import Mathlib.Topology.LocallyConstant.Basic

/- The use of dense Frobenius elements follows Poonen, Schaefer and Stoll,
section 6. The local constancy argument uses the actual two coordinates
of each of the geometric torsion points and their Krull stabilizers. -/

namespace FctCubeSeven.SevenAction

open WeierstrassCurve WeierstrassCurve.Affine CubeSeven.XSeven Filter Matrix
open scoped Topology Classical

private theorem coordinate_near (g : Gal) (x : Kbar) :
    ∀ᶠ h : Gal in 𝓝 g, h x = g x := by
  have h₁ := (stabilizer_isOpen_of_isIntegral (K := ℚ) x).preimage
    (continuous_const_mul g⁻¹)
  have h₂ : ∀ᶠ h : Gal in 𝓝 g, g⁻¹ * h ∈ MulAction.stabilizer Gal x :=
    h₁.mem_nhds (by simp)
  apply h₂.mono
  intro h hh
  change (g⁻¹ * h) • x = x at hh
  rw [mul_smul, inv_smul_eq_iff] at hh
  exact hh

theorem locally_constant_point (W : WeierstrassCurve ℚ) (P : (EC W).Point) :
    IsLocallyConstant (fun g : Gal => Point.map (W' := W.toAffine) g.toAlgHom P) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  cases P with
  | zero => exact Eventually.of_forall fun _ => rfl
  | some x y h =>
    apply ((coordinate_near g x).and (coordinate_near g y)).mono
    intro k hk
    rw [Point.map_some, Point.map_some, Point.some.injEq]
    exact hk

variable {W W' : WeierstrassCurve ℚ} {ρ σ : Gal →* OddTrace.Mat (ZMod 7)}

theorem Realizes.locally_constant (hr : Realizes W ρ) : IsLocallyConstant ρ := by
  obtain ⟨e, he⟩ := hr
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have hp : ∀ᶠ k : Gal in 𝓝 g, ∀ v : V, ρ k *ᵥ v = ρ g *ᵥ v := by
    apply eventually_all.mpr
    intro v
    apply ((locally_constant_point W (e v).val).eventually_eq g).mono
    intro k hk
    apply e.injective
    apply Subtype.ext
    rw [he,he]
    exact hk
  exact hp.mono fun _ h => Matrix.ext_iff_mulVec.mpr h

theorem Realizes.continuous {Y : Type*} [TopologicalSpace Y]
    (hr : Realizes W ρ) (f : OddTrace.Mat (ZMod 7) → Y) : Continuous (f ∘ ρ) :=
  (hr.locally_constant.comp f).continuous

theorem discrepancy_open (hr : Realizes W ρ) (hs : Realizes W' σ) :
    IsOpen {g : Gal | (ρ g).trace ≠ (σ g).trace} := by
  exact (hr.locally_constant.prodMk hs.locally_constant)
    {p | p.1.trace ≠ p.2.trace}

theorem trace_of_dense (hr : Realizes W ρ) (hs : Realizes W' σ)
    {D : Set Gal} (hd : Dense D)
    (he : ∀ g ∈ D, (ρ g).trace = (σ g).trace) :
    ∀ g : Gal, (ρ g).trace = (σ g).trace := by
  intro g
  by_contra hn
  obtain ⟨k, hk, hk'⟩ := hd.inter_open_nonempty _ (discrepancy_open hr hs) ⟨g, hn⟩
  exact hk (he k hk')

end FctCubeSeven.SevenAction
