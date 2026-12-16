import Conjectures.Goldbach.FctCube7.OcticAction

/- Source: the geometric level seven cover in Poonen, Schaefer
and Stoll, sections 4 to 7. Galois conjugation also acts on the
chosen seventh root of unity. The label adjustment here takes
account of this action before invoking projective rigidity. -/

namespace FctCubeSeven.Octic.Flex

open Matrix

variable {k : Type} [Field k]

structure Above (v : Fin 3 → k) (j : k) : Prop where
  quartic : klein (v 0) (v 1) (v 2) = 0
  six : phi6 (v 0) (v 1) (v 2) ≠ 0
  ratio : phi14 (v 0) (v 1) (v 2) ^ 3 = j * phi6 (v 0) (v 1) (v 2) ^ 7
  nonzero : j ≠ 0
  regular : j ≠ 1728

theorem Above.ne_zero {v : Fin 3 → k} {j : k} (hv : Above v j) : v ≠ 0 := by
  intro he
  apply hv.six
  simp [he,phi6]

theorem Above.compatible {v : Fin 3 → k} {j ζ : k} {M : Matrix (Fin 3) (Fin 3) k}
    {τ : Idx → Idx} (hv : Above v j) (hM : CompanionCompatible ζ M τ) :
    Above (M *ᵥ v) j where
  quartic := (hM.quartic v).trans hv.quartic
  six := by rw [hM.six]; exact hv.six
  ratio := by rw [hM.fourteen,hM.six,hv.ratio]
  nonzero := hv.nonzero
  regular := hv.regular

variable [CharZero k]

def Matching (ζ : k) (v w : Fin 3 → k) : Prop :=
  ∀ (σ : k ≃ₐ[ℚ] k) (i l : Idx), σ (atLabel ζ v i) = atLabel ζ v l →
    σ (atLabel ζ w i) = atLabel ζ w l

theorem Above.map {v : Fin 3 → k} {j : k} (hv : Above v j) (σ : k ≃ₐ[ℚ] k) :
    Above (σ ∘ v) (σ j) where
  quartic := by simpa [klein] using congrArg σ hv.quartic
  six := by simpa [phi6,map_ofNat] using (map_ne_zero σ).mpr hv.six
  ratio := by simpa [phi14,phi6,map_ofNat] using congrArg σ hv.ratio
  nonzero := (map_ne_zero σ).mpr hv.nonzero
  regular := by
    intro h
    apply hv.regular
    exact σ.injective (by rw [map_ofNat,h])

theorem Above.rigid {v w : Fin 3 → k} {j j' ζ : k} (hv : Above v j) (hw : Above w j')
    (hζ : IsPrimitiveRoot ζ 7) (he : ∀ i, atLabel ζ w i = atLabel ζ v i) :
    ∃ d : k, d ≠ 0 ∧ w = d • v := by
  have h₁ := he (some 0)
  have h₂ := he (some 1)
  simp only [atLabel,ZMod.val_zero,pow_zero] at h₁
  simp only [atLabel,ZMod.val_one_eq_one_mod,show (1:ℕ) % 7 = 1 by decide,pow_one] at h₂
  obtain ⟨d,hd,hx,hy,hz⟩ := unique_lift _ _ _ _ _ _ _ hv.quartic hw.quartic hv.six hw.six
    hv.ratio hv.nonzero hv.regular (he none) h₁ ζ hζ.pow_eq_one (hζ.ne_one (by decide)) h₂
  refine ⟨d,hd,?_⟩
  funext i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

private theorem conjugate_label (ζ : k) (hζ : IsPrimitiveRoot ζ 7) (σ : k ≃ₐ[ℚ] k)
    (i : Idx) : ∃ l : Idx, ∀ v : Fin 3 → k, atLabel ζ (σ ∘ v) i = σ (atLabel ζ v l) := by
  cases i with
  | none =>
    refine ⟨none,fun v => ?_⟩
    simp [atLabel,triangleValue,phi6,map_ofNat]
  | some i =>
    have hp : (σ.symm (ζ^i.val))^7=1 := by
      rw [←map_pow,pow_seven ζ hζ.pow_eq_one,map_one]
    obtain ⟨n,hn,h⟩ := hζ.eq_pow_of_pow_eq_one hp
    refine ⟨some (n : ZMod 7),fun v => ?_⟩
    simp only [atLabel,ZMod.val_natCast_of_lt hn,h]
    simp [companionValue,label,cubic,phi6,map_ofNat]

theorem Matching.transport {ζ : k} {v w : Fin 3 → k} (h : Matching ζ v w)
    (hζ : IsPrimitiveRoot ζ 7) (σ : k ≃ₐ[ℚ] k) (τ : Idx → Idx)
    (he : ∀ i, atLabel ζ (σ ∘ v) i = atLabel ζ v (τ i)) :
    ∀ i, atLabel ζ (σ ∘ w) i = atLabel ζ w (τ i) := by
  intro i
  obtain ⟨l,hl⟩ := conjugate_label ζ hζ σ i
  rw [hl]
  exact h σ l (τ i) ((hl v).symm.trans (he i))

end FctCubeSeven.Octic.Flex
