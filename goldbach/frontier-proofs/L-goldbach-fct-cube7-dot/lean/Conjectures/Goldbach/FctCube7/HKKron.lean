import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
A checked Kronecker substitution for homogeneous forms of
degree at most 72. Each term carries its own integral coefficient.
The budget is the sum of the absolute values before cancellation.
Zero at the encoded integer point forces every signed digit to
vanish, including the full exponents by homogeneity.
-/

namespace FctCubeSeven.HK.Kron

open Finset

def radix : ℤ := 19342813113834066795298816

private theorem digits {I : Type} [Fintype I] (a : I → ℤ) (e : I → ℕ)
    (hb : ∑ i, |a i| < radix) (he : ∑ i, a i * radix ^ e i = 0) (m : ℕ) :
    ∑ i ∈ univ.filter (fun i => e i = m), a i = 0 := by
  let c (n : ℕ) := ∑ i, if n ≤ e i then a i * radix ^ (e i - n) else 0
  let d (n : ℕ) := ∑ i, if e i = n then a i else 0
  have hc (n : ℕ) : c n = d n + radix * c (n+1) := by
    unfold c d
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rcases lt_trichotomy (e i) n with h|h|h
    · simp [not_le.mpr h,h.ne,not_le.mpr (Nat.lt_succ_of_lt h)]
    · simp [h]
    · rw [ite_eq_left h.le,ite_eq_right h.ne',ite_eq_left (show n+1 ≤ e i from h),
        show e i - n = (e i - (n+1))+1 by omega,pow_succ]
      ring
  have hd (n : ℕ) (h : c n = 0) : d n = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd
    · refine ⟨-c (n+1),?_⟩
      rw [mul_neg,eq_neg_iff_add_eq_zero,← hc,h]
    · unfold d
      apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
      apply lt_of_le_of_lt _ hb
      exact Finset.sum_le_sum fun i _ => by split <;> simp
  have hz (n : ℕ) : c n = 0 := by
    induction n with
    | zero => simpa [c] using he
    | succ n ih =>
      have h := hc n
      rw [hd n ih,zero_add,ih] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (by decide : radix ≠ 0)
  rw [Finset.sum_filter]
  exact hd m (hz m)

variable {k : Type} [CommRing k]

def Cert (x y z : k) (d : ℕ) (b : ℤ) (f : k) (n : ℤ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a : I → ℤ) (u v w : I → ℕ),
    (∀ i, u i + v i + w i = d) ∧
    b = ∑ i, |a i| ∧
    f = ∑ i, (a i : k)*x^u i*y^v i*z^w i ∧
    n = ∑ i, a i * radix ^ (v i + 73*w i)

variable {x y z : k} {d t : ℕ} {b c m n : ℤ} {f g : k}

theorem Cert.mono (x y z : k) (r : ℤ) (u v w : ℕ) :
    Cert x y z (u+v+w) |r| ((r:k)*x^u*y^v*z^w) (r * radix^(v+73*w)) := by
  refine ⟨Unit,inferInstance,fun _ => r,fun _ => u,fun _ => v,fun _ => w,?_⟩
  simp

theorem const (x y z : k) (r : ℤ) : Cert x y z 0 |r| (r : k) r := by
  simpa using Cert.mono x y z r 0 0 0

theorem number (x y z : k) (r : ℕ) : Cert x y z 0 (r : ℤ) (r : k) (r : ℤ) := by
  simpa only [Int.cast_natCast,abs_of_nonneg (Int.natCast_nonneg r)] using const x y z r

theorem first (x y z : k) : Cert x y z 1 1 x 1 := by
  simpa using Cert.mono x y z 1 1 0 0

theorem second (x y z : k) : Cert x y z 1 1 y radix := by
  simpa using Cert.mono x y z 1 0 1 0

theorem third (x y z : k) : Cert x y z 1 1 z (radix^73) := by
  simpa using Cert.mono x y z 1 0 0 1

theorem Cert.add (h : Cert x y z d b f n) (k' : Cert x y z d c g m) :
    Cert x y z d (b+c) (f+g) (n+m) := by
  obtain ⟨I,_,a,u,v,w,ha,rb,rf,rn⟩ := h
  obtain ⟨J,_,a',u',v',w',ha',rc,rg,rm⟩ := k'
  refine ⟨I ⊕ J,inferInstance,Sum.elim a a',Sum.elim u u',Sum.elim v v',Sum.elim w w',?_⟩
  refine ⟨fun i => ?_,?_⟩
  · cases i with
    | inl i => exact ha i
    | inr i => exact ha' i
  · simp only [rb,rf,rn,rc,rg,rm,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,and_self]

theorem Cert.neg (h : Cert x y z d b f n) : Cert x y z d b (-f) (-n) := by
  obtain ⟨I,_,a,u,v,w,ha,rb,rf,rn⟩ := h
  refine ⟨I,inferInstance,fun i => -a i,u,v,w,ha,?_⟩
  simp only [rb,rf,rn,Int.cast_neg,neg_mul,abs_neg,Finset.sum_neg_distrib,and_self]

theorem Cert.sub (h : Cert x y z d b f n) (k' : Cert x y z d c g m) :
    Cert x y z d (b+c) (f-g) (n-m) := by
  simpa only [sub_eq_add_neg] using h.add k'.neg

theorem Cert.mul (h : Cert x y z d b f n) (k' : Cert x y z t c g m) :
    Cert x y z (d+t) (b*c) (f*g) (n*m) := by
  obtain ⟨I,_,a,u,v,w,ha,rb,rf,rn⟩ := h
  obtain ⟨J,_,a',u',v',w',ha',rc,rg,rm⟩ := k'
  refine ⟨I × J,inferInstance,fun i => a i.1*a' i.2,fun i => u i.1+u' i.2,
    fun i => v i.1+v' i.2,fun i => w i.1+w' i.2,?_,?_,?_,?_⟩
  · intro i
    dsimp only
    have := ha i.1
    have := ha' i.2
    omega
  · rw [rb,rc,Fintype.sum_prod_type,Finset.sum_mul_sum]
    simp only [abs_mul]
  · rw [rf,rg,Fintype.sum_prod_type,Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Int.cast_mul,pow_add]
    ring
  · rw [rn,rm,Fintype.sum_prod_type,Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show v i + v' j + 73*(w i+w' j) = (v i+73*w i)+(v' j+73*w' j) by ring,pow_add]
    ring

theorem Cert.pow (h : Cert x y z d b f n) (p : ℕ) :
    Cert x y z (d*p) (b^p) (f^p) (n^p) := by
  induction p with
  | zero => simpa using const x y z 1
  | succ p ih => simpa only [Nat.mul_succ,pow_succ] using ih.mul h

theorem Cert.vanish (h : Cert x y z d b f n) (hd : d ≤ 72)
    (hb : b < radix) (hn : n = 0) : f = 0 := by
  obtain ⟨I,_,a,u,v,w,ha,rb,rf,rn⟩ := h
  let e := fun i => v i + 73*w i
  rw [rb] at hb
  rw [rn] at hn
  rw [rf, ← Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem e)]
  refine Finset.sum_eq_zero ?_
  intro j hj
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
  have hz := digits a e hb hn (e i)
  calc
    _ = ∑ t ∈ univ.filter (fun l => e l = e i), (a t:k)*(x^u i*y^v i*z^w i) := by
      refine Finset.sum_congr rfl ?_
      intro l hl
      have he := (Finset.mem_filter.mp hl).2
      unfold e at he
      have hi := ha i
      have hl' := ha l
      rw [show u l = u i by omega,show v l = v i by omega,show w l = w i by omega]
      ring
    _ = 0 := by rw [←Finset.sum_mul,← Int.cast_sum,hz,Int.cast_zero,zero_mul]

theorem agree (h : Cert x y z d b f n) (k' : Cert x y z d c g m) (hd : d ≤ 72)
    (hb : b+c < radix) (hn : n = m) : f = g :=
  sub_eq_zero.mp ((h.sub k').vanish hd hb (sub_eq_zero.mpr hn))

end FctCubeSeven.HK.Kron
