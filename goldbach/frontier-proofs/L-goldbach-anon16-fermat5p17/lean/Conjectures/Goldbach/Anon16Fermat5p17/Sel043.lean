import Conjectures.Goldbach.Anon16Fermat5p17.Sel012
import Conjectures.Goldbach.Anon16Fermat5p17.Sel031

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A043 and Stoll section 8. -/

/- Adapted from Anon16Fermat5p11.Part043 by bangbangcow. -/
namespace Fermat517.NormCert
open NumberField

theorem plus_length (u v : List ℤ) :
    (plus u v).length ≤ max u.length v.length := by
  induction u generalizing v with
  | nil => simp [plus]
  | cons c u ih =>
    cases v with
    | nil => simp [plus]
    | cons d v =>
      simp only [plus,List.length_cons]
      have := ih v
      omega

theorem times_length (u v : List ℤ) :
    (times u v).length ≤ u.length + v.length := by
  induction u with
  | nil => simp [times]
  | cons c u ih =>
    rw [times]
    apply le_trans (plus_length _ _)
    simp only [List.length_map, List.length_cons]
    omega

theorem reps_length {u : List ℤ} (hu : u.length ≤ 17) (k : ℕ) :
    (reps u k).length ≤ 17 := by
  induction k with
  | zero => simp [reps]
  | succ k ih =>
    rw [reps,reduceOnce]
    refine le_trans (plus_length _ _) ?_
    simp only [List.length_map, List.length_drop, List.length_take]
    have := times_length u (reps u k)
    omega

theorem reps_val {R : Type*} [CommRing R] {x : R} (hx : x^17=2) (u : List ℤ) (k : ℕ) :
    valAt x (reps u k) = (valAt x u)^k := by
  induction k with
  | zero => simp [reps,valAt]
  | succ k ih => rw [reps,valAt_reduce hx,valAt_times,ih,pow_succ']

variable {K : Type*} [Field K] [NumberField K]

theorem power_trace_zero (pb : PowerBasis ℚ K) (hd : pb.dim = 17) (hx : pb.gen^17 = 2)
    (k : ℕ) (hk : 0 < k) (hu : k < 17) :
    Algebra.trace ℚ K (pb.gen^k) = 0 := by
  rw [Algebra.trace_eq_matrix_trace pb.basis, Matrix.trace]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Matrix.diag_apply,Algebra.leftMulMatrix_eq_repr_mul,pb.basis_eq_pow,←pow_add]
  by_cases hb : k + i.val < 17
  · let j : Fin pb.dim := ⟨k+i.val,by omega⟩
    have hn : j ≠ i := by
      intro h
      have hh : k+i.val = i.val := congrArg Fin.val h
      omega
    have he : pb.gen^(k+i.val) = pb.basis j := (pb.basis_eq_pow j).symm
    rw [he, Module.Basis.repr_self_apply, ite_eq_right hn]
  · let j : Fin pb.dim := ⟨k+i.val-17,by omega⟩
    have hn : j ≠ i := by
      intro h
      have hh : k+i.val-17 = i.val := congrArg Fin.val h
      omega
    have he : pb.gen^(k+i.val) = pb.basis j + pb.basis j := by
      rw [show k + i.val = 17 + j.val by dsimp [j]; omega, pow_add, hx,
          two_mul, pb.basis_eq_pow]
    rw [he, map_add, Finsupp.add_apply, Module.Basis.repr_self_apply, ite_eq_right hn,add_zero]

theorem tail_trace_zero (pb : PowerBasis ℚ K) (hd : pb.dim = 17) (hx : pb.gen^17 = 2)
    (u : List ℤ) (k : ℕ) (hk : 0 < k) (hu : k + u.length ≤ 17) :
    Algebra.trace ℚ K (pb.gen^k * valAt pb.gen u) = 0 := by
  induction u generalizing k with
  | nil => simp [valAt]
  | cons c u ih =>
    rw [List.length_cons] at hu
    have hm : pb.gen^k * (c : K) = (c:ℚ) • pb.gen^k := by
      rw [Algebra.smul_def,map_intCast,mul_comm]
    rw [valAt,mul_add,hm, ← mul_assoc, ← pow_succ, map_add, map_smul,
        power_trace_zero pb hd hx k hk (by omega),smul_zero,zero_add]
    exact ih (k+1) (by omega) (by omega)

theorem val_trace (pb : PowerBasis ℚ K) (hd : pb.dim = 17) (hx : pb.gen^17 = 2)
    (u : List ℤ) (hu : u.length ≤ 17) :
    Algebra.trace ℚ K (valAt pb.gen u) = ((17 * u.headD 0 : ℤ) : ℚ) := by
  cases u with
  | nil => simp [valAt]
  | cons c u =>
    rw [List.length_cons] at hu
    have ht := tail_trace_zero pb hd hx u 1 (by decide) (by omega)
    rw [pow_one] at ht
    rw [valAt,map_add,ht,add_zero]
    have hc : (c:K) = algebraMap ℚ K (c:ℚ) := by rw [map_intCast]
    rw [hc,Algebra.trace_algebraMap,pb.finrank,hd]
    simp [nsmul_eq_mul]

theorem trace_eq (pb : PowerBasis ℚ K) (hd : pb.dim = 17) (hx : pb.gen^17 = 2)
    (u : List ℤ) (hu : u.length ≤ 17) (k : ℕ) :
    (directTrace u k : ℚ) = Algebra.trace ℚ K ((valAt pb.gen u)^k) := by
  rw [← reps_val hx, val_trace pb hd hx _ (reps_length hu k)]
  rfl

end Fermat517.NormCert
