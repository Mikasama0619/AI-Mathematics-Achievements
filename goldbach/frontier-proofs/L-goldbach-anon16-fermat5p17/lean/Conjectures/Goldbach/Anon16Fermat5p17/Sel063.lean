import Conjectures.Goldbach.Anon16Fermat5p17.Sel028
import Conjectures.Goldbach.Anon16Fermat5p17.Sel055

/- Arithmetic port of Anon16Fermat5p13 A063 at f3ac09af5d4b to exponent seventeen. -/

/- Adapted from Anon16Fermat5p11.Part063 by bangbangcow. -/
noncomputable section
namespace F517Good
open F517SinglePrime NumberField IsDedekindDomain
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] {p : ℕ}

theorem norm_uniformizer (hd : Module.finrank ℚ K = 17) {t : 𝓞 K}
    (h : Associated (t^17) (p:𝓞 K)) : (Algebra.norm ℤ t).natAbs = p := by
  have hnorm := h.map (Algebra.norm ℤ)
  rw [map_pow,Algebra.norm_natCast,RingOfIntegers.rank,hd] at hnorm
  have ha := Int.associated_iff_natAbs.mp hnorm
  rw [Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_natCast] at ha
  exact Nat.pow_left_injective (by decide : 17 ≠ 0) ha

def witness_uniformizer (hd : Module.finrank ℚ K = 17) (hp : p.Prime)
    {t : 𝓞 K} (h : Associated (t^17) (p:𝓞 K)) : Witness K p where
  prime := hp
  t := t
  norm := norm_uniformizer hd h
  support := fun P hm hP => hm.isPrime.mem_of_pow_mem 17 (P.mem_of_dvd h.symm.dvd hP)

/- The simple degree-four uniformizer has norm seventeen.
The two quotient identities below are exact polynomial certificates modulo the binomial. -/
set_option maxHeartbeats 4500000 in
theorem uniformizer_seventeen {R : Type*} [CommRing R] [IsDomain R] {b : R} (h : b^17 = 2) :
    Associated ((1+b^4)^17) (17:R) := by
  have ht : (1+b^4)^17 = 2380*b^16 + 48620*b^15 + 24752*b^14 + 136*b^13 + 680*b^12 + 38896*b^11 + 49504*b^10 + 1088*b^9 + 136*b^8 + 24752*b^7 + 77792*b^6 + 5440*b^5 + 17*b^4 + 12376*b^3 + 97240*b^2 + 19040*b + 17 := by
    linear_combination (b^51 + 17*b^47 + 136*b^43 + 680*b^39 + 2380*b^35 + 2*b^34 + 6188*b^31 + 34*b^30 + 12376*b^27 + 272*b^26 + 19448*b^23 + 1360*b^22 + 24310*b^19 + 4760*b^18 + 4*b^17 + 24310*b^15 + 12376*b^14 + 68*b^13 + 19448*b^11 + 24752*b^10 + 544*b^9 + 12376*b^7 + 38896*b^6 + 2720*b^5 + 6188*b^3 + 48620*b^2 + 9520*b + 8)*h
  rw [ht]
  apply associated_of_dvd_dvd
  · exact ⟨2819822045*b^16 - 1325938818*b^15 - 5100713940*b^14 - 6414094928*b^13 - 4340588153*b^12 + 276620374*b^11 + 5135238052*b^10 + 7605712104*b^9 + 6137663433*b^8 + 1197163466*b^7 - 4816075492*b^6 - 8713347304*b^5 - 8189181121*b^4 - 3153790170*b^3 + 4029627204*b^2 + 9625451560*b + 10446657201, by
      linear_combination -(6711176467100*b^15 + 133944013441060*b^14 - 6810609250520*b^13 - 295698399516456*b^12 - 446699615335028*b^11 - 261058254396356*b^10 + 1910863045928*b^9 + 8703193581608*b^8 + 5543289315836*b^7 + 68116984086212*b^6 + 177940288726072*b^5 - 225477875040040*b^4 - 570968613372623*b^3 - 599585023795054*b^2 - 99533992891780*b - 88796586200)*h⟩
  · exact ⟨140*b^16 + 2860*b^15 + 1456*b^14 + 8*b^13 + 40*b^12 + 2288*b^11 + 2912*b^10 + 64*b^9 + 8*b^8 + 1456*b^7 + 4576*b^6 + 320*b^5 + b^4 + 728*b^3 + 5720*b^2 + 1120*b + 1, by ring⟩

end F517Good
