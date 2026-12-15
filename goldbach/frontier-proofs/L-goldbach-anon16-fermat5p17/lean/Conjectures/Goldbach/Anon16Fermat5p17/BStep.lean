import Conjectures.Goldbach.Anon16Fermat5p17.BPair
import Conjectures.Goldbach.Anon16Fermat5p17.BFive

/- Adapted from Goldbach Anon16Fermat5p13 BStep at f3ac09af5d4b. -/
noncomputable section
namespace F517Real

/-- The unresolved prime factors can lie above 5 or 17. -/
def Supported (m : R) : Prop := ∃ n : ℕ, m ∣ (5*lam)^n

theorem Supported.mul {m t : R} (hm : Supported m) (ht : Supported t) :
    Supported (m*t) := by
  obtain ⟨i,hi⟩ := hm
  obtain ⟨j,hj⟩ := ht
  exact ⟨i+j,by rw [pow_add];exact mul_dvd_mul hi hj⟩

theorem Supported.pow {m : R} (hm : Supported m) (n : ℕ) : Supported (m^n) := by
  obtain ⟨i,hi⟩ := hm
  exact ⟨i*n,by rw [pow_mul]; exact pow_dvd_pow_of_dvd hi _⟩

theorem support_lam : Supported lam := ⟨1,by rw [pow_one]; exact dvd_mul_left _ _⟩
theorem support17 : Supported 17 :=
  ⟨8,lam_ramified.symm.dvd.trans (pow_dvd_pow_of_dvd (dvd_mul_left lam 5) _)⟩

theorem Supported.coprime {m z : R} (hm : Supported m)
    (h5 : IsCoprime 5 z) (hl : IsCoprime lam z) : IsCoprime m z := by
  obtain ⟨n,hn⟩ := hm
  exact (h5.mul_left hl).pow_left.of_isCoprime_of_dvd_left hn

def Almost (x : R) : Prop := ∃ m z : R, Supported m ∧ Associated (z^17) (x*m)

theorem almost_split {q a b d : R} (h5 : (5:R) ∣ q) (hl : lam ∣ q)
    (hb : IsCoprime q b) (hd : q ∣ d) (he : lam*d=a*q^2)
    (h : Almost (q*H b (a*q^2))) :
    Almost q ∧ ∃ z : R, Associated (z^17) (Q b d) := by
  let _ := pid
  obtain ⟨m,z,hm,hz⟩ := h
  have hs := support17.mul hm
  have hq := Q_coprime hb hd
  have hc : IsCoprime (q*(17*m)) (Q b d) :=
    hq.mul_left (hs.coprime (hq.of_isCoprime_of_dvd_left h5)
      (hq.of_isCoprime_of_dvd_left hl))
  rw [←he,Q_id,show q*(17*Q b d)*m=q*(17*m)*Q b d by ring] at hz
  obtain ⟨w,hw⟩ := exists_associated_pow_of_associated_pow_mul hc hz
  rw [mul_comm (q*(17*m))] at hz
  exact ⟨⟨17*m,w,hs,hw⟩,exists_associated_pow_of_associated_pow_mul hc.symm hz⟩

theorem almost_next {q a d z : R} (ha : a=1 ∨ a=5)
    (he : lam*d=a*q^2) (hq : Almost q) (hz : Associated d z) : Almost z := by
  obtain ⟨m,w,hm,hw⟩ := hq
  have hs : Supported a := by
    rcases ha with rfl|rfl
    · exact ⟨0,one_dvd _⟩
    · exact ⟨1,by rw [pow_one]; exact dvd_mul_right _ _⟩
  refine ⟨lam*(a^16*m^2),a*w^2,support_lam.mul ((hs.pow _).mul (hm.pow _)),?_⟩
  apply Associated.trans _ (hz.mul_right _)
  rw [show d*(lam*(a^16*m^2))=a^17*(q*m)^2 by
    linear_combination (a^16*m^2)*he]
  rw [mul_pow,←pow_mul w,mul_comm (2:ℕ) 17,pow_mul]
  exact hw.pow_pow.mul_left _

theorem diff_coprime {x y : R} (hc : IsCoprime x y) : IsCoprime (x-y) (x*y) := by
  have h1 : IsCoprime (x-y) x := by simpa [sub_eq_add_neg] using hc.symm.neg_left.mul_add_right_left 1
  have h2 : IsCoprime (x-y) y := by simpa [sub_eq_add_neg] using hc.add_mul_right_left (-1)
  exact h1.mul_right h2

theorem diff_lam {x y : R} (hc : IsCoprime x y) (hl : lam^17 ∣ x^17-y^17) :
    lam^9 ∣ x-y := by
  rw [←H_diff] at hl
  have h1 : lam ∣ x-y := by
    rcases lam_prime.dvd_or_dvd ((dvd_pow_self lam (by decide : 17 ≠ 0)).trans hl) with h|h
    · exact h
    have h17 : lam ∣ (17:R) := (dvd_pow_self lam (by decide : 8 ≠ 0)).trans lam_ramified.dvd
    let b := x*y
    let t := (x-y)^2
    let c := b^8+12*b^7*t+42*b^6*t^2+66*b^5*t^3+55*b^4*t^4+26*b^3*t^5+7*b^2*t^6+b*t^7
    have he : H b t = t^8+17*c := by unfold H c; ring
    change lam ∣ H b t at h
    rw [he] at h
    have h2 : lam ∣ t^8 := (dvd_add_left (dvd_mul_of_dvd_left h17 c)).mp h
    exact lam_prime.dvd_of_dvd_pow (lam_prime.dvd_of_dvd_pow h2)
  obtain ⟨e,he⟩ := h1
  have ht : lam*(lam*e^2)=(x-y)^2 := by rw [he];ring
  have hp := Q_coprime ((diff_coprime hc).of_isCoprime_of_dvd_left ⟨e,he⟩)
    (dvd_mul_right lam (e^2))
  rw [←ht,Q_id] at hl
  have h2 : (17:R)*lam^9 ∣ 17*((x-y)*Q (x*y) (lam*e^2)) := by
    rw [show 17*((x-y)*Q (x*y) (lam*e^2))=(x-y)*(17*Q (x*y) (lam*e^2)) by ring]
    exact (mul_dvd_mul lam_ramified.symm.dvd (dvd_refl (lam^9))).trans
      (by rw [← pow_add]; exact hl)
  exact hp.pow_left.dvd_of_dvd_mul_right ((mul_dvd_mul_iff_left (by norm_num : (17:R) ≠ 0)).mp h2)

structure Datum (q b a : R) : Prop where
  nz : q ≠ 0
  c : a=1 ∨ a=5
  cp : IsCoprime q b
  five : (5:R) ∣ q
  ram : lam^9 ∣ q
  prod : Almost (q*H b (a*q^2))

theorem Datum.step {q b a : R} (h : Datum q b a) :
    ∃ d x y : R, lam*d=a*q^2 ∧ Associated d (x^17-y^17) ∧ Datum (x-y) (x*y) 1 := by
  obtain ⟨t,ht⟩ := h.ram
  let d := a*lam^17*t^2
  have he : lam*d=a*q^2 := by unfold d; rw [ht];ring
  have hd : q ∣ d := ⟨a*lam^8*t,by unfold d; rw [ht];ring⟩
  have hd17 : lam^17 ∣ d := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hd' : (17:R) ∣ d := lam_ramified.symm.dvd.trans ((pow_dvd_pow _ (by decide : 8 ≤ 17)).trans hd17)
  have hld : lam ∣ q := (dvd_pow_self lam (by decide : 9 ≠ 0)).trans h.ram
  obtain ⟨hq,z,hz⟩ := almost_split h.five hld h.cp hd he h.prod
  have ha : a ∣ q := h.c.elim (fun e => e.symm ▸ one_dvd q) (fun e => e.symm ▸ h.five)
  have htb : IsCoprime b t := h.cp.symm.of_isCoprime_of_dvd_right
    (show t ∣ q by rw [ht]; exact dvd_mul_left _ _)
  have hdb : IsCoprime b d :=
    ((h.cp.symm.of_isCoprime_of_dvd_right ha).mul_right
      (h.cp.symm.of_isCoprime_of_dvd_right hld).pow_right).mul_right htb.pow_right
  obtain ⟨x,y,hc,hxy⟩ := split_pair hdb hd' hz
  have hd0 : d ≠ 0 := by
    intro h0
    have han := ne_zero_of_dvd_ne_zero h.nz ha
    exact (mul_ne_zero han (pow_ne_zero 2 h.nz)) (he.symm.trans (by rw [h0,mul_zero]))
  have hn : x-y ≠ 0 := by
    intro h1
    rw [sub_eq_zero.mp h1,sub_self] at hxy
    exact hd0 ((associated_zero_iff_eq_zero d).mp hxy)
  have h5 : (5:R) ∣ x-y := by
    apply (five_coprime hc).dvd_of_dvd_mul_right
    rw [H_diff]
    exact (h.five.trans hd).trans hxy.dvd
  refine ⟨d,x,y,he,hxy,hn,Or.inl rfl,diff_coprime hc,h5,diff_lam hc (hd17.trans hxy.dvd),?_⟩
  rw [one_mul,H_diff]
  exact almost_next h.c he hq hxy

end F517Real
