import Conjectures.Goldbach.Anon16Fermat5p17.BFactors
import Conjectures.Goldbach.Anon16Fermat5p17.BPrimary

/- Adapted from Goldbach Anon16Fermat5p13 BPair at f3ac09af5d4b. -/
noncomputable section
namespace F517Real

theorem ratio_power {x y u : R} (hu : IsUnit u) (hx : ¬lam ∣ x^17)
    (he : (17:R) ∣ x^17*u-y^17) : ∃ v : R, u=v^17 := by
  obtain ⟨m,hm⟩ := Digits.rational_pow x
  obtain ⟨n,hn⟩ := Digits.rational_pow y
  have hcm : IsCoprime (17:ℤ) m := by
    apply p17.coprime_iff_not_dvd.mpr
    intro h
    exact hx ((dvd_sub_left ((lam_dvd_iff m).mpr h)).mp
      ((dvd_pow_self lam (by decide : 8 ≠ 0)).trans hm))
  obtain ⟨a,b,hb⟩ := hcm
  have hbi : (a:R)*17+(b:R)*m=1 := by exact_mod_cast hb
  obtain ⟨r,hr⟩ := lam_ramified.symm.dvd.trans hm
  obtain ⟨s,hs⟩ := lam_ramified.symm.dvd.trans hn
  obtain ⟨t,ht⟩ := he
  apply primary hu
  refine ⟨b*n, a*u+b*(t-r*u+s), ?_⟩
  rw [Int.cast_mul]
  linear_combination -u*hbi + b*(ht-u*hr+hs)

theorem split_pair {b d z : R} (hb : IsCoprime b d) (hd : (17:R) ∣ d)
    (hz : Associated (z^17) (Q b d)) :
    ∃ A B : R, IsCoprime A B ∧ Associated d (A^17-B^17) := by
  obtain ⟨x,ε,hx⟩ := Q_extract hb hz Q_root1
  obtain ⟨y,η,hy⟩ := Q_extract hb hz Q_root2
  rw [one_mul] at hx
  have hbd : IsCoprime (b+d) d := by simpa using hb.add_mul_right_left 1
  have hld : lam ∣ d :=
    (dvd_pow_self lam (by decide : 8 ≠ 0)).trans (lam_ramified.dvd.trans hd)
  have hnx : ¬ lam ∣ x^17 := by
    intro hh
    apply lam_prime.not_isUnit
    exact hbd.isUnit_of_dvd' (by rw [←hx]; exact dvd_mul_of_dvd_left hh _) hld
  let u := (ε:R)*(↑η⁻¹:R)
  have hu : IsUnit u := ε.isUnit.mul (η⁻¹).isUnit
  have hxx : x^17*u=(b+d)*(↑η⁻¹:R) := by rw [←hx,mul_assoc]
  have hyy : y^17=(b+c2*d)*(↑η⁻¹:R) := by rw [←hy,mul_assoc,η.mul_inv,mul_one]
  have he : x^17*u-y^17=d*((1-c2)*(↑η⁻¹:R)) := by rw [hxx,hyy]; ring
  obtain ⟨v,hv⟩ := ratio_power (y:=y) hu hnx (by rw [he];exact dvd_mul_of_dvd_left hd _)
  refine ⟨x*v,y,?_,?_⟩
  · have hcp : IsCoprime (b+d) ((1-c2)*d) :=
      (isCoprime_mul_unit_left_right c2diff _ _).mpr hbd
    have hc : IsCoprime (b+d) (b+c2*d) := by
      rw [show b+c2*d=(b+d)-(1-c2)*d by ring]
      simpa [sub_eq_add_neg] using hcp.neg_right.mul_add_left_right 1
    have h' := (isCoprime_mul_unit_right (η⁻¹).isUnit _ _).mpr hc
    rw [←hxx,←hyy,hv,←mul_pow] at h'
    exact (h'.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide : 17 ≠ 0))).of_isCoprime_of_dvd_right
      (dvd_pow_self _ (by decide : 17 ≠ 0))
  · rw [mul_pow,←hv,he]
    exact ⟨(c2diff.mul (η⁻¹).isUnit).unit,rfl⟩

end F517Real
