import Mathlib.Tactic
import Mathlib.Algebra.Ring.GeomSum

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A007 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part007 by bangbangcow. -/
namespace F517Profile
open Polynomial
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]

def Perturb (φ : R →+* S) (k n i : ℕ) (f g : R[X]) : Prop :=
  ∃ E : R[X], f = g + 2^k * E ∧ E.map φ ≠ 0 ∧ (E.map φ).natDegree + i = n

def Full (φ : R →+* S) (n : ℕ) (g : R[X]) : Prop :=
  g.map φ ≠ 0 ∧ (g.map φ).natDegree = n

variable {φ : R →+* S} {k n m i : ℕ} {f g t : R[X]}

theorem two_poly (ht : (2:S)=0) : (2:S[X]) = 0 := by
  rw [← map_ofNat (C : S →+* S[X]) 2,ht,map_zero]

theorem Perturb.eq_mod (h : Perturb φ k n i f g) (hk : 0 < k) (ht : (2:S)=0) :
    f.map φ = g.map φ := by
  obtain ⟨E,he,_,_⟩ := h
  rw [he,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_ofNat,
    two_poly ht,zero_pow hk.ne',zero_mul,add_zero]

theorem Full.left (h : Full φ n g) (he : Perturb φ k n i f g) (hk : 0 < k) (ht : (2:S)=0) :
    Full φ n f := by
  unfold Full;rw [he.eq_mod hk ht];exact h

section
variable [IsDomain S]

theorem Full.pow (h : Full φ n g) (r : ℕ) : Full φ (n*r) (g^r) := by
  unfold Full
  rw [Polynomial.map_pow,natDegree_pow,h.2,mul_comm r n]
  exact ⟨pow_ne_zero _ h.1,rfl⟩

theorem Full.mul (h : Full φ n g) (ht : Full φ m t) : Full φ (n+m) (g*t) := by
  unfold Full
  rw [Polynomial.map_mul,natDegree_mul h.1 ht.1,h.2,ht.2]
  exact ⟨mul_ne_zero h.1 ht.1,rfl⟩

theorem Perturb.mul_right (h : Perturb φ k n i f g) (ht : Full φ m t) :
    Perturb φ k (n+m) i (f*t) (g*t) := by
  obtain ⟨E,he,hE,hd⟩ := h
  refine ⟨E*t,by rw [he];ring,?_,?_⟩
  · rw [Polynomial.map_mul];exact mul_ne_zero hE ht.1
  · rw [Polynomial.map_mul,natDegree_mul hE ht.1,ht.2];omega

theorem Perturb.mul_left (h : Perturb φ k n i f g) (ht : Full φ m t) :
    Perturb φ k (m+n) i (t*f) (t*g) := by
  rw [add_comm,mul_comm t f,mul_comm t g];exact h.mul_right ht

theorem Perturb.odd_pow (h : Perturb φ k n i f g) (hf : Full φ n g)
    (hk : 0 < k) (ht : (2:S)=0) {r : ℕ} (hr : Odd r) :
    Perturb φ k (n*r) i (f^r) (g^r) := by
  have hfg := h.eq_mod hk ht
  obtain ⟨E,he,hE,hd⟩ := h
  let T := ∑ j ∈ Finset.range r, f^j*g^(r-1-j)
  have hm : T.map φ = (g.map φ)^(r-1) := by
    change mapRingHom φ (∑ j ∈ Finset.range r, f^j*g^(r-1-j)) = _
    rw [map_sum]
    simp only [map_mul,map_pow,show mapRingHom φ f = f.map φ from rfl,show mapRingHom φ g = g.map φ from rfl,hfg]
    rw [geom_sum₂_self]
    obtain ⟨s,rfl⟩ := hr
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,two_poly ht,zero_mul,zero_add,Nat.cast_one,one_mul]
  refine ⟨E*T,?_,?_,?_⟩
  · rw [← sub_eq_iff_eq_add',← mul_assoc,← sub_eq_iff_eq_add'.mpr he]
    exact (Commute.all f g).mul_geom_sum₂ r |>.symm
  · rw [Polynomial.map_mul,hm];exact mul_ne_zero hE (pow_ne_zero _ hf.1)
  · rw [Polynomial.map_mul,hm,natDegree_mul hE (pow_ne_zero _ hf.1),natDegree_pow,hf.2]
    have hp : 0 < r := hr.pos
    rw [Nat.sub_mul,one_mul,mul_comm r n]
    have hi := Nat.le_mul_of_pos_right n hp
    omega

theorem Perturb.square (h : Perturb φ k n i f g) (hf : Full φ n g)
    (hk : 0 < k) (hi : 0 < i) :
    Perturb φ (k+1) (n*2) i (f^2) (g^2) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨E,he,hE,hd⟩ := h
  have he' : (g*E+(2:R[X])^s*E^2).map φ ≠ 0 ∧
      ((g*E+(2:R[X])^s*E^2).map φ).natDegree+i = n*2 := by
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,
      Polynomial.map_ofNat]
    have ht : ((2:S[X])^s*(E.map φ)^2).natDegree < (g.map φ * E.map φ).natDegree := by
      apply lt_of_le_of_lt natDegree_mul_le
      rw [natDegree_pow,natDegree_pow,natDegree_mul hf.1 hE,hf.2,
        ← map_ofNat (C : S →+* S[X]) 2,natDegree_C,mul_zero];omega
    have hd' := natDegree_add_eq_left_of_natDegree_lt ht
    rw [natDegree_mul hf.1 hE,hf.2] at hd'
    exact ⟨ne_zero_of_natDegree_gt (show 0 < _ by omega),by omega⟩
  refine ⟨g*E+2^s*E^2,?_,he'⟩
  rw [he,pow_succ (2:R[X]) (s+1),pow_succ (2:R[X]) s];ring

theorem Perturb.pow_two (h : Perturb φ k n i f g) (hf : Full φ n g)
    (hk : 0 < k) (hi : 0 < i) (r : ℕ) :
    Perturb φ (k+r) (n*2^r) i (f^(2^r)) (g^(2^r)) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ (2:ℕ),pow_mul,pow_mul,← mul_assoc,← Nat.add_assoc]
    exact ih.square (hf.pow _) (by omega) hi

end

end
end F517Profile
