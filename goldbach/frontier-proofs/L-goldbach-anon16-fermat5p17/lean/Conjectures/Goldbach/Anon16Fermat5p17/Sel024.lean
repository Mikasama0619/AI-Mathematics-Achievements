import Conjectures.Goldbach.Anon16Fermat5p17.Sel002
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A024 and Stoll section 8. -/

/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part024.
   The degree-17 generators and identities are verified below formally. -/

namespace Fermat517.C17
open Polynomial
noncomputable section
variable {R D S : Type*} [CommRing R] [CommRing D] [CommRing S]
variable {b : D} {n i : ℕ} {E : R[X]}

def weighted (ι : R →+* D) (b : D) (n : ℕ) (E : R[X]) : D :=
  ∑ j ∈ Finset.range (n+1), ι (E.coeff j)*(-5)^j*b^(2*(n-j))

theorem weighted_eval {K : Type*} [CommRing K] (ι : R →+* D) (l : D →+* K) (t : K)
    (ht : (l b)^2*t= -5) (hd : E.natDegree ≤ n) :
    l (weighted ι b n E) = (l b)^(2*n)*E.eval₂ (l.comp ι) t := by
  rw [weighted,map_sum,eval₂_eq_sum_range' _ (show E.natDegree < n+1 by omega),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [map_mul,map_mul,map_pow,map_pow,map_neg,map_ofNat,RingHom.comp_apply,← ht,mul_pow,
    ← pow_mul,show 2*n=2*j+2*(n-j) by omega,pow_add]
  ring

structure Dyadic (ι : R →+* D) (φ : R →+* S) (b : D) : Prop where
  prime : Prime b
  two : b^17=2
  zero : ∀ x, φ x = 0 → 2 ∣ ι x
  unit : ∀ x, φ x ≠ 0 → ¬ b ∣ ι x

variable {ι : R →+* D} {φ : R →+* S}

theorem Dyadic.odd (h : Dyadic ι φ b) : ¬ b ∣ (-5:D) := by
  intro ht
  have h2 : b ∣ (2:D) := h.two ▸ dvd_pow_self b (by decide : 17 ≠ 0)
  have h1 : b ∣ (1:D) := by
    rw [show (1:D) = -5+2*3 by ring]
    exact dvd_add ht (dvd_mul_of_dvd_left h2 _)
  exact h.prime.not_isUnit (isUnit_of_dvd_one h1)

theorem Dyadic.high (h : Dyadic ι φ b)
    (hz : ∀ j, n ≤ j+8 → (E.map φ).coeff j = 0) :
    b^17 ∣ weighted ι b n E := by
  apply Finset.dvd_sum
  intro j _
  by_cases hj : n ≤ j+8
  · have hd := hz j hj
    rw [coeff_map] at hd
    rw [h.two]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (h.zero _ hd) _) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow b (by omega)) _

theorem Dyadic.low [IsDomain D] (h : Dyadic ι φ b) (hi : i ≤ 8)
    (hh : E.map φ ≠ 0) (hd : (E.map φ).natDegree+i=n) :
    ∃ d : D, weighted ι b n E = b^(2*i)*d ∧ ¬ b ∣ d := by
  let m := (E.map φ).natDegree
  let q (j : ℕ) := ι (E.coeff j)*(-5)^j*b^(2*(n-j))
  have hm : m+i=n := hd
  have hs : b^(2*i+1) ∣ ∑ j ∈ (Finset.range (n+1)).erase m, q j := by
    apply Finset.dvd_sum
    intro j hj
    have hj' := (Finset.mem_erase.mp hj).1
    unfold q
    rcases lt_or_gt_of_ne hj' with hlt|hgt
    · exact dvd_mul_of_dvd_right (pow_dvd_pow b (by omega)) _
    · have hz : φ (E.coeff j) = 0 := by
        rw [← coeff_map]
        exact coeff_eq_zero_of_natDegree_lt hgt
      have h2 := h.zero _ hz
      rw [← h.two] at h2
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        ((pow_dvd_pow b (show 2*i+1 ≤ 17 by omega)).trans h2) _) _
  obtain ⟨u,hu⟩ := hs
  refine ⟨ι (E.coeff m)*(-5)^m+b*u,?_,?_⟩
  · change ∑ j ∈ Finset.range (n+1), q j = _
    rw [←Finset.add_sum_erase _ q (show m ∈ Finset.range (n+1) by
      exact Finset.mem_range.mpr (by omega)),hu]
    unfold q
    rw [show n-m=i by omega,pow_succ]
    ring
  · intro ht
    have ha : b ∣ ι (E.coeff m)*(-5)^m := by
      simpa only [add_sub_cancel_right] using dvd_sub ht (dvd_mul_right b u)
    rcases h.prime.dvd_or_dvd ha with h1|h2
    · apply h.unit _ _ h1
      rw [← coeff_map,show m = (E.map φ).natDegree from rfl,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hh
    · exact h.odd (h.prime.dvd_of_dvd_pow h2)

theorem Dyadic.profile [IsDomain D] (h : Dyadic ι φ b) (hE : E.natDegree ≤ n)
    {z x : D} (hz : z=x^2+2*weighted ι b n E) {r : ℕ}
    (hr : r<17) (hg : Gap b r z) :
    E.map φ ≠ 0 ∧ (E.map φ).natDegree+(r-8)=n ∧ 8 ≤ r := by
  by_cases ha : ∀ j, n ≤ j+8 → (E.map φ).coeff j=0
  · have hs : b^(2*r+2) ∣ x^2-z := by
      rw [hz,sub_add_cancel_left,←h.two]
      apply dvd_neg.mpr
      apply (pow_dvd_pow b (show 2*r+2 ≤ 17+17 by omega)).trans
      rw [pow_add]
      exact mul_dvd_mul_left _ (h.high ha)
    exact ((hg.shift hs).no_square h.prime h.two hr x rfl).elim
  push Not at ha
  obtain ⟨j,hj,hne⟩ := ha
  have hm : (E.map φ).natDegree ≤ n := natDegree_map_le.trans hE
  have hm' : j ≤ (E.map φ).natDegree := le_natDegree_of_ne_zero hne
  have hne' : E.map φ ≠ 0 := fun hh => hne (by rw [hh,coeff_zero])
  obtain ⟨d,hd,hnd⟩ := h.low (n:=n) (i:=n-(E.map φ).natDegree) (by omega) hne' (by omega)
  have hgap : Gap b (8+(n-(E.map φ).natDegree)) z := by
    refine ⟨x,d,?_,hnd⟩
    rw [hz,hd,←h.two,←mul_assoc,←pow_add]
    congr 3
    omega
  have := hg.unique hgap h.prime h.two hr (by omega)
  exact ⟨hne',by omega,by omega⟩

end
end Fermat517.C17

namespace Fermat517.C17
open Polynomial
noncomputable section
variable {R D S K : Type*} [CommRing R] [CommRing D] [CommRing S] [Field K]
variable {b : D} {n : ℕ} {t : K} {l : D →+* K}
variable {ι : R →+* D} {φ : R →+* S} {A B E q : R[X]}

theorem weighted_half (ι : R →+* D) (ht : (l b)^2*t= -5)
    {e : ℕ} (hd : A=0 ∨ 2*A.natDegree+e ≤ n) :
    ∃ u : D, l b ^ n*A.eval₂ (l.comp ι) t = (l b)^e*l u := by
  rcases hd with rfl|hd
  · exact ⟨0,by simp⟩
  refine ⟨∑ j ∈ Finset.range (A.natDegree+1),
    ι (A.coeff j)*(-5)^j*b^(n-(2*j+e)),?_⟩
  rw [map_sum,eval₂_eq_sum_range,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [map_mul,map_mul,map_pow,map_pow,map_neg,map_ofNat,RingHom.comp_apply,←ht,mul_pow,
    ←pow_mul]
  calc
    _ = l b ^ (2*j+e+(n-(2*j+e))) * (l (ι (A.coeff j))*t^j) := by
      rw [show 2*j+e+(n-(2*j+e))=n by omega]
    _ = _ := by rw [pow_add,pow_add];ring

theorem weighted_norm (ι : R →+* D) (hl : Function.Injective l) (ht : (l b)^2*t= -5)
    (he : b^17=2) (hq : q.natDegree ≤ n) (hE : E.natDegree ≤ n)
    (hA : A=0 ∨ 2*A.natDegree+0 ≤ n) (hB : B=0 ∨ 2*B.natDegree+17 ≤ n)
    (hn : q=A^2-5^8*A*B-(X^17+5^16)*B^2+2*E) :
    ∃ x : D, weighted ι b n q = x^2+2*weighted ι b n E := by
  obtain ⟨u,hu⟩ := weighted_half ι ht hA
  obtain ⟨v,hv⟩ := weighted_half ι ht hB
  have h2 : l b ^ 17 = 2 := by rw [←map_pow,he,map_ofNat]
  have hθ : 4*(t^17+5^16)+5^16=0 := by
    have hp := congrArg (fun x : K => x^17) ht
    simp only [mul_pow,←pow_mul,show 2*17=17*2 by decide,pow_mul (l b) 17 2,h2] at hp
    linear_combination hp
  rw [pow_zero,one_mul] at hu
  rw [h2] at hv
  refine ⟨u-5^8*v,hl ?_⟩
  rw [map_add,map_pow,map_sub,map_mul,map_pow,map_ofNat,map_mul,map_ofNat,
    weighted_eval _ _ _ ht hq,weighted_eval _ _ _ ht hE,hn]
  let f := eval₂RingHom (l.comp ι) t
  change l b ^ (2*n)*f _ = _ + 2*(l b ^ (2*n)* f E)
  change l b ^ n * f A = l u at hu
  change l b ^ n * f B = 2*l v at hv
  rw [map_add,map_sub,map_sub,map_pow,map_mul,map_mul,map_pow,map_ofNat,map_mul,
    map_add,map_pow,map_pow,map_ofNat,map_pow,map_mul,map_ofNat,
    show f X=t from eval₂_X _ _,mul_comm 2 n,pow_mul]
  calc
    _ = (l b^n*f A)^2-5^8*(l b^n*f A)*(l b^n*f B)-
        (t^17+5^16)*(l b^n*f B)^2+2*((l b^n)^2*f E) := by ring
    _ = _ := by rw [hu,hv];linear_combination -(l v)^2*hθ


end
end Fermat517.C17
