import Conjectures.Goldbach.Anon16Fermat5p17.Crt084

/- Arithmetic for x^5 + y^5 = z^17. See Stoll, Chabauty without the Mordell-Weil group, section 8.
   Adapted from the approved Anon16Fermat5p11 and Anon16Fermat5p13 series.
   The new degree-seventeen identities are checked below in the kernel. -/

namespace Fermat517.C17
open NumberField Fermat517.UnitCert

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

section
variable {R : Type*} [CommRing R] {a : R}

set_option maxHeartbeats 2000000 in
theorem gap_delta {b : R} (hb : Prime b) (he : b^17=2) : Gap b 13 (delta b) := by
  refine ⟨b^13 + b^9 + b + 1,1+b*(-b^16 - b^15 - b^11 + b^8 - b^7 + b^6 - b^3 - b^2),?_,tail_not_dvd hb _⟩
  unfold delta
  linear_combination (b^27 + b^26 + b^22 - b^19 + b^18 - b^17 + b^14 + b^13 + b^10 + b^9 - 2*b^2 + b - 2) * he

theorem delta_not_dvd (hp : Prime a) (hb : a^17=2) : ¬ a ∣ delta a := by
  have hu : ¬a ∣ (5 : R) := by
    intro hd
    have htwo : a ∣ (2:R) := hb ▸ dvd_pow_self _ (by decide : 17 ≠ 0)
    apply hp.not_isUnit
    apply isUnit_of_dvd_one
    rw [show (1 : R) = 5-2*2 by ring]
    exact dvd_sub hd (dvd_mul_of_dvd_left htwo _)
  rw [delta,sq]
  exact fun hd => (hp.dvd_or_dvd hd).elim hu (tail_not_dvd hp a)

theorem word_mul_delta {c : R} (h : Word a c) (g : Gap a 13 (delta a)) :
    Word a (c*delta a) := by
  obtain ⟨x,v,hv⟩ := h
  obtain ⟨y,w,hw,_⟩ := g
  refine ⟨x*y,v*y^2+c*a*w,?_⟩
  linear_combination y^2*hv+c*hw

end

theorem global_bad (hd : Module.finrank ℚ K = 17) (hb : b^17=2) {z : K}
    (hn : ¬ IsSquare z)
    (hc : ∃ (u : (𝓞 K)ˣ) (x : K) (c : 𝓞 K),
      (c=1 ∨ c=delta b) ∧ z=(u.val:K)*(c:K)*x^2) :
    ∃ (c : 𝓞 K) (r : ℕ), Gap b r c ∧ ¬ b ∣ c ∧ (r ≤ 6 ∨ r=8 ∨ r=9 ∨ r=13) ∧
      (r=9 → Word b c) ∧ ∃ x : K, z=(c:K)*x^2 := by
  have hp := prime_root hd hb
  have hδ := gap_delta hp hb
  have hδ' := delta_not_dvd hp hb
  obtain ⟨u,x,c,hc,hz⟩ := hc
  rcases unit_square_or_gap hd hb u with ⟨v,rfl⟩ | ⟨r,hr,hr7,hg,hw⟩
  · have hv : z = (c:K)*((v.val:K)*x)^2 := by
      rw [hz,Units.val_pow_eq_pow_val]
      simp only [RingOfIntegers.coe_eq_algebraMap,map_pow]
      ring
    rcases hc with rfl|rfl
    · exfalso
      apply hn
      exact ⟨(v.val:K)*x,by rw [hv];simp only [RingOfIntegers.coe_eq_algebraMap,map_one,one_mul,sq]⟩
    exact ⟨_,13,hδ,hδ',by decide,by omega,_,hv⟩
  · have hu := unit_not_dvd hp u
    rcases hc with rfl|rfl
    · exact ⟨u.val,r,hg,hu,by omega,hw,x,
        by rw [hz];simp only [RingOfIntegers.coe_eq_algebraMap,map_one,mul_one]⟩
    exact ⟨u.val*delta b,r,hg.mul_of_lt hδ hp hδ' (by omega),
      fun h => (hp.dvd_or_dvd h).elim hu hδ',by omega,
      fun he => word_mul_delta (hw he) hδ,x,
      by rw [hz];simp only [RingOfIntegers.coe_eq_algebraMap,map_mul]⟩

end Fermat517.C17
