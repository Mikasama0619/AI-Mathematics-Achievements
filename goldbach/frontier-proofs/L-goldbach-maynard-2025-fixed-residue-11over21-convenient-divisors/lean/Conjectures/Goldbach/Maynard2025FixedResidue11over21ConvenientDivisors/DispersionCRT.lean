import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.D2Transfer

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

theorem circle_mul (a b : ℝ) : circle a * circle b = circle (a+b) := by
  unfold circle
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem circle_error (x : ℝ) : ‖circle x - 1‖ ≤ 4*Real.pi*|x| := by
  let z : ℂ := ((2*Real.pi*x:ℝ):ℂ)*Complex.I
  have hn : ‖z‖ = 2*Real.pi*|x| := by
    rw [show z = _ from rfl,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  by_cases h : ‖z‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_le h).trans (le_of_eq (by rw [hn]; ring))
  have hh : ‖circle x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  apply (norm_sub_le _ _).trans
  rw [hh,norm_one]
  linarith

-- One Bezout witness supplies all three inverses, so no CRT choices or
-- unspoken gcd condition between n and B occur.
theorem dispersion_reciprocity {A B n u : ℤ} (hA : 0 < A) (hB : 0 < B) (hn : 0 < n)
    (hc : IsCoprime (u*A) (n*B)) (l : ℤ) :
    exponential l (n*B) A.natAbs * exponential l (u*A) B.natAbs =
      exponential (l*(n-u)) (u*A) (n*B).natAbs *
        circle ((l:ℝ)/((A:ℝ)*((n*B:ℤ):ℝ))) := by
  obtain ⟨w,z,hw⟩ := hc
  have hz : z*(n*B)+(w*u)*A = 1 := by linear_combination hw
  have hw' : w*(u*A)+(z*n)*B = 1 := by linear_combination hw
  rw [exponential_repr hA hz,exponential_repr hB hw',exponential_repr (mul_pos hn hB) hw,
    circle_mul,circle_mul]
  congr 1
  have ha : (0:ℝ) < A := by exact_mod_cast hA
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  have h₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hw₁ : (w:ℝ)*(u*A)+(z:ℝ)*(n*B) = 1 := by exact_mod_cast hw
  push_cast
  field_simp
  linear_combination (l:ℝ)*hw₁

theorem fouvry_reciprocity {d y b n u k : ℤ} (hd : 0 < d*y) (hb : 0 < b) (hn : 0 < n)
    (hc : IsCoprime (u*(d*y)) (n*b)) (hk : u = n+k*d) (l : ℤ) :
    exponential l (n*b) (d*y).natAbs * exponential l (u*(d*y)) b.natAbs =
      exponential (-(l*k)) (u*y) (n*b).natAbs *
        circle ((l:ℝ)/(((d*y:ℤ):ℝ)*((n*b:ℤ):ℝ))) := by
  rw [dispersion_reciprocity hd hb hn hc]
  obtain ⟨w,z,hw⟩ := hc
  have hw' : w*d*(u*y)+z*(n*b) = 1 := by linear_combination hw
  rw [exponential_repr (mul_pos hn hb) hw,exponential_repr (mul_pos hn hb) hw']
  rw [hk]
  push_cast
  ring_nf

namespace SmallRow

noncomputable def crtAtom (a d q y : ℤ) (p : SmallRow) : ℂ :=
  exponential (a*h p) (n p*(r p*q)) (d*y).natAbs *
    exponential (a*h p) (u p*(d*y)) (r p*q).natAbs

theorem crtAtom_bound {N T H : ℝ} (hn : 0 < N) (ht : 0 < T)
    {a d q y : ℤ} {p : SmallRow} (hd : 1 ≤ d) (hy : T ≤ (y:ℝ))
    (hm : T ≤ ((r p*q:ℤ):ℝ)) (hn' : N ≤ (n p:ℝ)) (hh : ((h p).natAbs:ℝ) ≤ H)
    (hg : rawGate d q y p) {v w : ℂ} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    let c := v*w / (((y:ℝ):ℂ) * (((r p*q:ℤ):ℝ):ℂ))
    ‖c * crtAtom a d q y p -
      c * exponential (a*h p*(n p-u p)) (d*u p*y) (n p*r p*q).natAbs‖ ≤
        4*Real.pi*(a.natAbs:ℝ)*H / (N*T^4) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hdy : 0 < d*y := mul_pos (by omega : 0 < d) (by exact_mod_cast ht.trans_le hy)
  have hmq : 0 < r p*q := by exact_mod_cast ht.trans_le hm
  have hnp : 0 < n p := by exact_mod_cast hn.trans_le hn'
  have hc := (rawGate_iff d q y p).mp hg
  have hc' : IsCoprime (u p*(d*y)) (n p*(r p*q)) := by
    simpa only [base,mul_assoc] using hc.2
  have hF := dispersion_reciprocity hdy hmq hnp hc' (a*h p)
  have he : 0 < ((d*y:ℤ):ℝ) * ((n p*(r p*q):ℤ):ℝ) := by
    exact_mod_cast mul_pos hdy (mul_pos hnp hmq)
  have hy' := ht.trans_le hy
  have hm' := ht.trans_le hm
  have hd0 : 0 < (d:ℝ) := by linarith
  have hden : N*T^4 ≤ ((y:ℝ)*((r p*q:ℤ):ℝ))*(((d*y:ℤ):ℝ)*((n p*(r p*q):ℤ):ℝ)) := by
    rw [Int.cast_mul d,Int.cast_mul (n p)]
    apply le_trans (b := (T*T)*((1*T)*(N*T)))
    · exact le_of_eq (by ring)
    gcongr
  dsimp only
  rw [crtAtom,hF,show d*u p*y = u p*(d*y) by ring,
    show n p*r p*q = n p*(r p*q) by ring,← mul_sub,← mul_sub_one]
  rw [norm_mul,norm_mul,exponential_norm,one_mul,norm_div, norm_mul,norm_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hy',abs_of_pos hm']
  apply le_trans (b := 1/((y:ℝ)*((r p*q:ℤ):ℝ)) *
      (4*Real.pi*|((a*h p:ℤ):ℝ) / (((d*y:ℤ):ℝ)*((n p*(r p*q):ℤ):ℝ))|))
  · refine mul_le_mul (div_le_div_of_nonneg_right ?_ (by positivity)) (circle_error _) (norm_nonneg _) (by positivity)
    exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans hw
  have habs (j : ℤ) : |(j:ℝ)| = (j.natAbs:ℝ) := by rw [Nat.cast_natAbs,Int.cast_abs]
  rw [abs_div,abs_of_pos he,Int.cast_mul a,abs_mul,habs,habs]
  apply le_trans (b := 4*Real.pi*(a.natAbs:ℝ)*((h p).natAbs:ℝ) /
    (((y:ℝ)*((r p*q:ℤ):ℝ))*(((d*y:ℤ):ℝ)*((n p*(r p*q):ℤ):ℝ))))
  · exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev]; ring)
  have hH := (Nat.cast_nonneg (α := ℝ) (h p).natAbs).trans hh
  exact div_le_div₀ (by positivity) (by gcongr) (by positivity) hden

noncomputable def crtD2 (a d : ℤ) (P : Finset SmallRow) (I : Finset ℤ)
    (L : Factors) (w : ℤ → SmallRow → ℂ) (v : ℤ → ℤ × ℤ → ℂ) : ℂ := by
  classical
  exact ∑ q ∈ I, ∑ z ∈ L q, ∑ p ∈ P,
    if rawGate d q (z.1*z.2) p then
      v q z * w q p / ((((z.1*z.2:ℤ):ℝ):ℂ) * (((r p*q:ℤ):ℝ):ℂ)) * crtAtom a d q (z.1*z.2) p
    else 0

theorem crtD2_error {a d : ℤ} {Q N R H : ℝ} {P : Finset SmallRow}
    {I : Finset ℤ} {L : Factors} {v : ℤ → ℤ × ℤ → ℂ} {w : ℤ → SmallRow → ℂ}
    (hd : 1 ≤ d) (hq : 1 ≤ Q) (hn : 1 ≤ N) (hr : 1 ≤ R) (hh : 0 ≤ H)
    (hp : ∀ p ∈ P, Valid p N R H)
    (hl : ∀ p ∈ P, N ≤ (n p:ℝ) ∧ N ≤ (u p:ℝ) ∧ R ≤ (r p:ℝ))
    (hi : ∀ q ∈ I, central Q q)
    (hL : ∀ q ∈ I, ∀ z ∈ L q, central Q z.1 ∧ central R z.2)
    (hv : ∀ q ∈ I, ∀ z ∈ L q, ‖v q z‖ ≤ 1)
    (hw : ∀ q ∈ I, ∀ p ∈ P, ‖w q p‖ ≤ 1) :
    ‖crtD2 a d P I L w v - rawD2 a d P I L w v‖ ≤
      4096*Real.pi*(a.natAbs:ℝ)*N*H^2/(Q*R)^2 := by
  classical
  have hq₀ : 0 < Q := by linarith
  have hn₀ : 0 < N := by linarith
  have hr₀ : 0 < R := by linarith
  let C := 4*Real.pi*(a.natAbs:ℝ)*H/(N*(Q*R)^4)
  have hc₀ : 0 ≤ C := by unfold C; positivity
  have hI := short_box_card hq (show I ⊆ smoothBox Q from fun _ h => central_mem hq₀ (hi _ h))
  have hcard (q : ℤ) (h : q ∈ I) : ((L q).card:ℝ) ≤ 16*Q*R := by
    have hs : L q ⊆ smoothBox Q ×ˢ smoothBox R := fun _ hz =>
      mem_product.mpr ⟨central_mem hq₀ (hL q h _ hz).1,central_mem hr₀ (hL q h _ hz).2⟩
    apply (Nat.cast_le.mpr (card_le_card hs)).trans
    rw [card_product,Nat.cast_mul]
    exact (mul_le_mul (short_box_card hq (Subset.refl _)) (short_box_card hr (Subset.refl _))
      (by positivity) (by positivity)).trans (le_of_eq (by ring))
  simp only [crtD2,rawD2,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _q ∈ I, 16*Q*R*(16*N^2*R*H*C))
  · apply sum_le_sum
    intro q h
    apply (norm_sum_le _ _).trans
    apply le_trans (b := ∑ _z ∈ L q,16*N^2*R*H*C)
    · apply sum_le_sum
      intro z hz
      apply (norm_sum_le _ _).trans
      apply le_trans (b := ∑ _p ∈ P,C)
      · apply sum_le_sum
        intro p h₁
        by_cases hg : rawGate d q (z.1*z.2) p
        · simp only [hg,ite_true]
          apply crtAtom_bound hn₀ (mul_pos hq₀ hr₀) hd _ _ (hl p h₁).1 (hp p h₁).bh hg
            (hv q h z hz) (hw q h p h₁)
          · rw [Int.cast_mul]
            exact mul_le_mul (hL q h z hz).1.1 (hL q h z hz).2.1 hr₀.le
              (hq₀.trans_le (hL q h z hz).1.1).le
          · rw [Int.cast_mul,mul_comm Q]
            exact mul_le_mul (hl p h₁).2.2 (hi q h).1 hq₀.le (hr₀.trans_le (hl p h₁).2.2).le
        simpa only [hg,ite_false,sub_self,norm_zero] using hc₀
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (population hn₀.le hr₀.le hh hp) hc₀
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hcard q h) (by positivity)
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hI (by positivity : 0 ≤ 16*Q*R*(16*N^2*R*H*C))).trans
  unfold C
  exact le_of_eq (by field_simp; ring)

theorem crtD2_budget {x t Q N R H : ℝ} (ht : 0 < t) (hx : 1 ≤ x)
    (hq : 1 ≤ Q) (hn : 1 ≤ N) (hr : 1 ≤ R) (hh : 0 ≤ H)
    (hH : H*x ≤ Q^2*R^2*N*(x^(t/8))^2)
    (hl : N^6*Q^7*R^8 ≤ x^(4-12*t)) :
    H^2*x^t ≤ N*(Q*R)^2 := by
  have hx₀ : 0 < x := by linarith
  have hq₀ : 0 < Q := by linarith
  have hn₀ : 0 < N := by linarith
  have hr₀ : 0 < R := by linarith
  have hscale : Q^2*R^2*N*x^(6*t) ≤ x^2 := by
    apply le_of_sq_le_sq _ (sq_nonneg _)
    rw [mul_pow,← Real.rpow_mul_natCast hx₀.le]
    have hp : (Q^2*R^2*N)^2 ≤ N^6*Q^7*R^8 := by
      apply le_trans (b := N^2*Q^4*R^4)
      · exact le_of_eq (by ring)
      exact mul_le_mul (mul_le_mul (pow_le_pow_right₀ hn (by decide))
        (pow_le_pow_right₀ hq (by decide)) (by positivity) (by positivity))
          (pow_le_pow_right₀ hr (by decide)) (by positivity) (by positivity)
    apply (mul_le_mul_of_nonneg_right (hp.trans hl) (by positivity : 0 ≤ x^(6*t*(2:ℕ)))).trans
    rw [← Real.rpow_add hx₀]
    push_cast
    rw [show 4-12*t+6*t*2 = 4 by ring,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact le_of_eq (by ring)
  have hs : (x^(t/8))^4*x^t ≤ x^(6*t) := by
    rw [← Real.rpow_mul_natCast hx₀.le,← Real.rpow_add hx₀]
    apply Real.rpow_le_rpow_of_exponent_le hx
    push_cast
    linarith
  apply le_of_mul_le_mul_right _ (by positivity : 0 < x^2)
  calc
    _ = (H*x)^2*x^t := by ring
    _ ≤ (Q^2*R^2*N*(x^(t/8))^2)^2*x^t :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hh hx₀.le) hH 2) (by positivity)
    _ = N*(Q*R)^2 * (Q^2*R^2*N * ((x^(t/8))^4*x^t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ Q^2*R^2*N)).trans hscale) (by positivity)

theorem crtD2_bound {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) {a : ℤ} (ha : a ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {d : ℤ} {Q N R H D : ℝ} {P : Finset SmallRow}
      {I : Finset ℤ} {L : Factors} {v : ℤ → ℤ × ℤ → ℂ} {w : ℤ → SmallRow → ℂ},
      1 ≤ d → 1 ≤ Q → 1 ≤ N → 1 ≤ R → 0 ≤ H → Q ≤ x → N ≤ x → R ≤ x →
      0 ≤ D → D ≤ x^(t/8) → H*x ≤ D*Q^2*R^2*N*(Real.log x)^5 →
      (∀ p ∈ P, Valid p N R H) →
      (∀ p ∈ P, N ≤ (n p:ℝ) ∧ N ≤ (u p:ℝ) ∧ R ≤ (r p:ℝ)) →
      (∀ q ∈ I, central Q q) →
      (∀ q ∈ I, ∀ z ∈ L q, central Q z.1 ∧ central R z.2) →
      (∀ q ∈ I, ∀ z ∈ L q, ‖v q z‖ ≤ 1) →
      (∀ q ∈ I, ∀ p ∈ P, ‖w q p‖ ≤ 1) →
      Q^2*R ≤ x^(1-6*t)*N → N^6*Q^7*R^8 ≤ x^(4-12*t) →
      ‖crtD2 a d P I L w v‖ ≤ A*N^2/x^t := by
  obtain ⟨A,hA,h⟩ := rawD2_bound ht ht' ha
  let K := 4096*Real.pi*(a.natAbs:ℝ)
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨K+A,by positivity,?_⟩
  filter_upwards [h,cutoff_absorb ht,eventually_ge_atTop (1:ℝ)] with x he hcut hx
  intro d Q N R H D P I L v w hd hq hn hr hh hq' hn' hr' hD hD' hH hp hl hi hL hv hw h₁ h₂
  have hx₀ : 0 < x := by linarith
  have hq₀ : 0 < Q := by linarith
  have hn₀ : 0 < N := by linarith
  have hr₀ : 0 < R := by linarith
  have hb := crtD2_budget ht hx hq hn hr hh (hcut hD hD' hn₀.le hH) h₂
  have hf := crtD2_error (a := a) hd hq hn hr hh hp hl hi hL hv hw
  have hu := he (d := d) hq hn hr hh hq' hn' hr' hD hD' hH hp hl hi hL hv hw h₁ h₂
  have herr : K*N*H^2/(Q*R)^2 ≤ K*N^2/x^t := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ K*N)]
  linarith only [(norm_sub_norm_le _ _).trans (hf.trans herr),hu,
    show (K+A)*N^2/x^t = K*N^2/x^t+A*N^2/x^t by ring]

end SmallRow

end FactorRow
end MaynardReduction
