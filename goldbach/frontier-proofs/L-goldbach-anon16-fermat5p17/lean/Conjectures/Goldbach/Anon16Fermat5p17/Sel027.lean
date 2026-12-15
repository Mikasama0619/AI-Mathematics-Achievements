import Conjectures.Goldbach.Anon16Fermat5p17.Sel007
import Conjectures.Goldbach.Anon16Fermat5p17.Sel006

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A027 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part027 by bangbangcow. -/
namespace F517Profile
open Polynomial F517BoundedPole
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S] {φ : R →+* S}
variable {k n m i j : ℕ} {f g t : R[X]}

def TopAgree (k n : ℕ) (f g : R[X]) : Prop :=
  ∀ j : ℕ, n ≤ j+8 → (2:R)^(k+1) ∣ f.coeff j - g.coeff j

theorem TopAgree.symm (h : TopAgree k n f g) : TopAgree k n g f := by
  intro j hj;rw [← neg_sub];exact dvd_neg.mpr (h j hj)

theorem TopAgree.trans (h : TopAgree k n f g) (h' : TopAgree k n g t) :
    TopAgree k n f t := by
  intro j hj
  simpa only [sub_add_sub_cancel] using dvd_add (h j hj) (h' j hj)

theorem top_of_deep {r : ℕ} (hr : k < r) {e : R[X]} (he : f = g + 2^r*e) :
    TopAgree k n f g := by
  intro j _
  rw [he,coeff_add,add_sub_cancel_left,← map_ofNat (C:R →+* R[X]) 2,
    ← map_pow,coeff_C_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ hr) _

theorem top_of_perturb {r : ℕ} (hr : k < r) (h : Perturb φ r n i f g) :
    TopAgree k n f g := by
  obtain ⟨e,he,_,_⟩ := h
  exact top_of_deep hr he

theorem norm_linear_top (a b u v P : R[X]) (hab : Bounded n a b) (huv : Bounded n u v)
    (hk : 0 < k) :
    TopAgree k n (normPoly P 390625 (a+2^k*u) (b+2^k*v)) (normPoly P 390625 a b) := by
  let l := 2^(k-1)*normPoly P 390625 u v + a*u - P*b*v
  have he : normPoly P 390625 (a+2^k*u) (b+2^k*v)-normPoly P 390625 a b =
      2^(k+1)*l - 390625 * 2^k * (a*v+u*b) := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp only [l,normPoly,show r.succ-1=r by omega,pow_succ]
    ring
  intro j hj
  have hz : (a*v+u*b).coeff j = 0 := by
    have ht : Weight 17 (n+n) (a*v+u*b) := add_weight (mul_weight hab.1 huv.2) (mul_weight huv.1 hab.2)
    rcases ht with ht|ht
    · rw [ht,coeff_zero]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [← coeff_sub,he,coeff_sub,← map_ofNat (C:R →+* R[X]) 390625,← map_ofNat (C:R →+* R[X]) 2,
    ← map_pow,← map_pow,← map_mul,coeff_C_mul,coeff_C_mul,hz,mul_zero,sub_zero]
  exact dvd_mul_right _ _

section
variable [IsDomain R] [CharZero R]

theorem bounded_diff {a b c d u v : R[X]} (hab : Bounded n a b) (hcd : Bounded n c d)
    (hc : c = a+2^k*u) (hd : d = b+2^k*v) : Bounded n u v := by
  have step {x y z : R[X]} {r : ℕ} (hx : Weight r n x) (hy : Weight r n y)
      (hz : y=x+2^k*z) : Weight r n z := by
    have hh := add_weight hy (neg_weight hx)
    rw [hz,add_comm x,add_assoc,add_neg_cancel,add_zero,← map_ofNat (C:R →+* R[X]) 2,
      ← map_pow] at hh
    have hn := pow_ne_zero k (by norm_num : (2:R) ≠ 0)
    rcases hh with he|he
    · exact Or.inl ((mul_eq_zero.mp he).resolve_left (C_ne_zero.mpr hn))
    · rw [natDegree_C_mul hn] at he;exact Or.inr he
  exact ⟨step hab.1 hcd.1 hc,step hab.2 hcd.2 hd⟩

theorem top_from_bounds {a b c d u v P q W : R[X]} (hab : Bounded n a b) (hcd : Bounded n c d)
    (hc : c = a+2^k*u) (hd : d = b+2^k*v)
    (hq : normPoly P 390625 c d = q+2^(k+1)*W) (hk : 0 < k) :
    TopAgree k n q (normPoly P 390625 a b) := by
  have huv := bounded_diff hab hcd hc hd
  exact (top_of_deep (k:=k) (by omega) hq).symm.trans
    (by rw [hc,hd]; exact norm_linear_top a b u v P hab huv hk)

theorem TopAgree.eq_residual {u v : R[X]} (h : TopAgree k n (g+2^k*u) (g+2^k*v))
    (ht : (2:S)=0) (j : ℕ) (hj : n ≤ j+8) :
    (u.map φ).coeff j = (v.map φ).coeff j := by
  have hh := h j hj
  rw [coeff_add,coeff_add,add_sub_add_left_eq_sub,← map_ofNat (C:R →+* R[X]) 2,
    ← map_pow,coeff_C_mul,coeff_C_mul,← mul_sub,pow_succ] at hh
  have hd : (2:R) ∣ u.coeff j - v.coeff j :=
    (mul_dvd_mul_iff_left (pow_ne_zero k (by norm_num : (2:R) ≠ 0))).mp hh
  obtain ⟨z,hz⟩ := hd
  rw [coeff_map,coeff_map,← sub_eq_zero,← map_sub,hz,map_mul,map_ofNat,ht,zero_mul]

theorem Perturb.no_top (h : Perturb φ k n i f g) (hi : i ≤ 8) (ht : (2:S) = 0) :
    ¬ TopAgree k n f g := by
  obtain ⟨u,rfl,hu,hd⟩ := h
  intro ha
  have he : TopAgree k n (g+2^k*u) (g+2^k*0) := by simpa using ha
  have hz := TopAgree.eq_residual (φ:=φ) he ht (u.map φ).natDegree (by omega)
  rw [Polynomial.map_zero,coeff_zero,← leadingCoeff,leadingCoeff_eq_zero] at hz
  exact hu hz

theorem Perturb.separate (h : Perturb φ k n i f g) (h' : Perturb φ k n j t g)
    (hi : i ≤ 8) (hij : i < j) (ht : (2:S) = 0) :
    ¬ TopAgree k n f t := by
  obtain ⟨u,rfl,hu,hdu⟩ := h
  obtain ⟨v,rfl,hv,hdv⟩ := h'
  intro ha
  have hz := TopAgree.eq_residual (φ:=φ) ha ht (u.map φ).natDegree (by omega)
  rw [coeff_eq_zero_of_natDegree_lt (show (v.map φ).natDegree < _ by omega),
    ← leadingCoeff,leadingCoeff_eq_zero] at hz
  exact hu hz

theorem Perturb.separate_min (h : Perturb φ k n i f g) (h' : Perturb φ m n j t g)
    (hi : i ≤ 8) (hj : j ≤ 8) (hij : i ≠ j) (ht : (2:S) = 0) :
    ¬ TopAgree (min k m) n f t := by
  rcases lt_trichotomy k m with hm|rfl|hm
  · rw [min_eq_left hm.le]
    exact fun ha => h.no_top hi ht (ha.trans (top_of_perturb hm h'))
  · rw [min_self]
    rcases lt_or_gt_of_ne hij with he|he
    · exact h.separate h' hi he ht
    · exact fun ha => h'.separate h hj he ht ha.symm
  · rw [min_eq_right hm.le]
    exact fun ha => h'.no_top hj ht (ha.symm.trans (top_of_perturb hm h))

end

end
end F517Profile
