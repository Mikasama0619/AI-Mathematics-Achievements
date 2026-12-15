import Conjectures.Goldbach.Anon16Fermat5p17.Sel024
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.QWord and Stoll section 8. -/

namespace Fermat517.C17
open Polynomial
noncomputable section
variable {R D D' S K : Type*} [CommRing R] [CommRing D] [CommRing D'] [CommRing S] [Field K]
variable {b z : D} {n i : ℕ} {E q : R[X]}
variable {ι : R →+* D} {φ : R →+* S} {l : D →+* K} {t : K}

/-- The leading degree discrepancy now has just one possible word through order 25. -/
def Profile (φ : R →+* S) (n : ℕ) (q E : R[X]) : Prop :=
  ∃ T : R[X], T=X^3+X ∧ ∀ j, n ≤ j → ((E*X^4-q*T).map φ).coeff j = 0

private theorem check_word (h : Word b z) (ι : R →+* D) :
    ∃ T : R[X], T=X^3+X ∧
      T.natDegree ≤ 4 ∧ ∃ a y d, b^26 ∣ z-(1+2*a)*y^2 ∧ weighted ι b 4 T = a+2*d := by
  obtain ⟨y,hd⟩ := h
  refine ⟨X^3+X,rfl,by compute_degree!,_,y,-63*b^2-3*b^6,hd,?_⟩
  norm_num [weighted,Finset.sum_range_succ,coeff_add,coeff_X_pow,coeff_X]
  ring

private theorem weighted_difference (hl : Function.Injective l) (ht : (l b)^2*t= -5)
    (hq : q.natDegree ≤ n) (hE : E.natDegree ≤ n) {T : R[X]} (hT : T.natDegree ≤ 4)
    (ι : R →+* D) :
    weighted ι b (n+4) (E*X^4-q*T) =
      (-5)^4*weighted ι b n E-weighted ι b n q*weighted ι b 4 T := by
  have hX : (X^4 : R[X]).natDegree ≤ 4 := by compute_degree!
  have hd : (E*X^4-q*T).natDegree ≤ n+4 := natDegree_sub_le _ _ |>.trans
    (max_le (natDegree_mul_le.trans (Nat.add_le_add hE hX))
       (natDegree_mul_le.trans (Nat.add_le_add hq hT)))
  apply hl
  rw [weighted_eval _ _ _ ht hd,map_sub,map_mul,map_mul,weighted_eval _ _ _ ht hE,
    weighted_eval _ _ _ ht hq,weighted_eval _ _ _ ht hT,map_pow,map_neg,map_ofNat,
    eval₂_sub,eval₂_mul,eval₂_mul,eval₂_pow,eval₂_X,mul_add,pow_add,← ht]
  ring

private theorem zero_top [IsDomain D] (h : Dyadic ι φ b) {f : R[X]}
    (hf : f.natDegree ≤ n+4) {x y : D}
    (he : b^26 ∣ x^2+2*weighted ι b (n+4) f-y^2) :
    ∀ j, n ≤ j → (f.map φ).coeff j = 0 := by
  intro j hj
  by_contra ha
  have hm : (f.map φ).natDegree ≤ n+4 := natDegree_map_le.trans hf
  have hm' := le_natDegree_of_ne_zero ha
  have hn : f.map φ ≠ 0 := fun hh => ha (by rw [hh,coeff_zero])
  let i := n+4-(f.map φ).natDegree
  have hi : i ≤ 4 := by unfold i;omega
  obtain ⟨d,hd,hnd⟩ := h.low (n:=n+4) (i:=i) (by omega) hn (by unfold i;omega)
  have hg : Gap b (8+i) (x^2+2*weighted ι b (n+4) f) := by
    refine ⟨x,d,?_,hnd⟩
    rw [hd,←h.two,←mul_assoc,←pow_add,show 17+2*i=2*(8+i)+1 by omega]
  have hdv : b^(2*(8+i)+2) ∣ y^2-(x^2+2*weighted ι b (n+4) f) :=
    (pow_dvd_pow b (show 2*(8+i)+2 ≤ 26 by omega)).trans (by rw [←neg_sub];exact dvd_neg.mpr he)
  exact (hg.shift hdv).no_square h.prime h.two (by omega) y rfl

theorem Dyadic.word_profile [IsDomain D] (h : Dyadic ι φ b)
    (hl : Function.Injective l) (ht : (l b)^2*t= -5)
    (hq : q.natDegree ≤ n) (hE : E.natDegree ≤ n) {x : D}
    (hz : weighted ι b n q=x^2+2*weighted ι b n E) (hw : Word b (weighted ι b n q)) :
    Profile φ n q E := by
  obtain ⟨T,hc,hT,a,y,d,hw',ht'⟩ := check_word hw ι
  have hX : (X^4 : R[X]).natDegree ≤ 4 := by compute_degree!
  have hd : (E*X^4-q*T).natDegree ≤ n+4 := natDegree_sub_le _ _ |>.trans
    (max_le (natDegree_mul_le.trans (Nat.add_le_add hE hX))
      (natDegree_mul_le.trans (Nat.add_le_add hq hT)))
  refine ⟨T,hc,zero_top h hd (x:=x) (y:=y) ?_⟩
  rw [weighted_difference hl ht hq hE hT,ht']
  have h4 : b^26 ∣ (4:D) := by
    rw [show (4:D)=2^2 by ring,←h.two,←pow_mul]
    exact pow_dvd_pow b (by decide)
  have heq :
      x^2+2*((-5)^4*weighted ι b n E-weighted ι b n q*(a+2*d))-y^2 =
      (weighted ι b n q-(1+2*a)*y^2)*(1-2*a)+
      4*(312*weighted ι b n E-weighted ι b n q*d-a^2*y^2) := by
    rw [hz];ring
  rw [heq]
  exact dvd_add (dvd_mul_of_dvd_left hw' _) (dvd_mul_of_dvd_left h4 _)

end
end Fermat517.C17
