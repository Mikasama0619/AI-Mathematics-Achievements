import Conjectures.Goldbach.Anon16Fermat5p17.Crt079
import Conjectures.Goldbach.Anon16Fermat5p17.Crt025

/- Arithmetic for x^5 + y^5 = z^17. See Stoll, Chabauty without the Mordell-Weil group, section 8.
   Adapted from the approved Anon16Fermat5p11 and Anon16Fermat5p13 series.
   The new degree-seventeen identities are checked below in the kernel. -/

namespace Fermat517.UnitCert
open Fermat517.C17 NumberField

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

theorem prime_root (hd : Module.finrank ℚ K = 17) (he : b^17=2) : Prime b := by
  have hn : Algebra.norm ℤ b = 2 := by
    apply (Odd.strictMono_pow (R := ℤ) (by decide : Odd (17:ℕ))).injective
    change (Algebra.norm ℤ b)^17 = (2:ℤ)^17
    rw [←map_pow,he]
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,hd] using
      (Algebra.norm_natCast ℤ (S := 𝓞 K) 2)
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [Ideal.absNorm_span_singleton,hn]
  exact Nat.prime_two.prime.irreducible

theorem unit_square_or_gap (hd : Module.finrank ℚ K = 17) (he : b^17=2) (u : (𝓞 K)ˣ) :
    (∃ v : (𝓞 K)ˣ, u = v^2) ∨ ∃ r, r ≤ 9 ∧ r ≠ 7 ∧ UnitGap b r (u : 𝓞 K) := by
  have hb := prime_root hd he
  have hx : (b:K)^17=2 := by
    rw [RingOfIntegers.coe_eq_algebraMap,←map_pow,he,map_ofNat]
  obtain ⟨hc,f,⟨i0,h0⟩,hs⟩ := family_full hb he
  have hi : ∀ i j, i ≠ j → ∀ v : (𝓞 K)ˣ, f i * f j ≠ v^2 := by
    intro i j hij v hv
    obtain ⟨n,_,hn,g⟩ := hs i j hij
    have := level_prop hn
    apply g.1.no_square hb he (by omega) (v:𝓞 K)
    exact congrArg (fun t : (𝓞 K)ˣ => t.val) hv
  obtain ⟨i,v,h⟩ := cover hd hx hc f hi u
  by_cases heq : i = i0
  · exact Or.inl ⟨v,by rw [h,heq,h0,one_mul]⟩
  obtain ⟨n,_,hn,g⟩ := hs i i0 heq
  rw [h0,Units.val_one,mul_one] at g
  obtain ⟨ha,hb'⟩ := level_prop hn
  refine Or.inr ⟨level n,ha,hb',?_⟩
  rw [h,Units.val_mul,Units.val_pow_eq_pow_val]
  exact g.mul_square hb (unit_not_dvd hb v)

end Fermat517.UnitCert
