import Conjectures.Goldbach.Anon16Fermat5p17.BClass

/- Adapted from Goldbach Anon16Fermat5p13 BHeight at f3ac09af5d4b. -/
noncomputable section
namespace F517Real
open NumberField InfinitePlace
open scoped NumberField

def ht (x : R) := (Algebra.norm ℤ x).natAbs

theorem ht_mul (x y : R) : ht (x*y)=ht x*ht y := by
  unfold ht
  rw [map_mul,Int.natAbs_mul]

theorem ht_pow (x : R) (n : ℕ) : ht (x^n)=ht x^n := by
  unfold ht
  rw [map_pow,Int.natAbs_pow]

theorem ht_assoc {x y : R} (h : Associated x y) : ht x=ht y := by
  unfold ht
  rw [← Ideal.absNorm_span_singleton, ← Ideal.absNorm_span_singleton,
    Ideal.span_singleton_eq_span_singleton.mpr h]

theorem ht_dvd {x y : R} (h : x ∣ y) : ht x ∣ ht y :=
  Int.natAbs_dvd_natAbs.mpr (map_dvd (Algebra.norm ℤ (S:=R)) h)

theorem ht_lam : ht lam=17 := by
  unfold ht
  rw [← Ideal.absNorm_span_singleton]
  exact lam_norm

set_option maxHeartbeats 1000000 in
private theorem root_bound (x y : ℝ) (hxy : y ≤ x) :
    |x-y|^17 ≤ 2^16 * |x^17-y^17| := by
  have hx : 0 ≤ x-y := sub_nonneg.mpr hxy
  rw [abs_of_nonneg hx]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  have he : 2^16*(x^17-y^17) - (x-y)^17 =
    136*(x-y)^15*(x+y)^2 +
    2380*(x-y)^13*(x+y)^4 +
    12376*(x-y)^11*(x+y)^6 +
    24310*(x-y)^9*(x+y)^8 +
    19448*(x-y)^7*(x+y)^10 +
    6188*(x-y)^5*(x+y)^12 +
    680*(x-y)^3*(x+y)^14 +
    17*(x-y)*(x+y)^16 := by ring
  rw [←sub_nonneg,he]
  positivity

private theorem all_bound (x y : ℝ) :
    |x-y|^17 ≤ 2^16 * |x^17-y^17| := by
  rcases le_total y x with h|h
  · exact root_bound _ _ h
  · rw [abs_sub_comm,abs_sub_comm (x^17)]
    exact root_bound _ _ h

theorem ht_prod (x : R) : (∏ w : InfinitePlace K, w (x:K)) = (ht x:ℝ) := by
  have he := InfinitePlace.prod_eq_abs_norm (x:K)
  simp only [IsTotallyReal.mult_eq,pow_one,← Algebra.coe_norm_int] at he
  rw [he]
  unfold ht
  norm_cast
  rw [← Int.natCast_natAbs,Int.cast_natCast]

theorem ht_bound (x y : R) : ht (x-y)^17 ≤ 2^128 * ht (x^17-y^17) := by
  have hc : Fintype.card (InfinitePlace K) = 8 := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces,IsTotallyReal.nrComplexPlaces_eq_zero,add_zero,
      ← IsTotallyReal.finrank,degree]
  have hb (w : InfinitePlace K) :
      w ((↑(x-y):K)) ^ 17 ≤ (2:ℝ)^16 * w ((↑(x^17-y^17):K)) := by
    have hr := IsTotallyReal.isReal w
    rw [←norm_embedding_of_isReal hr, ←norm_embedding_of_isReal hr]
    change |embedding_of_isReal hr ((x:K)-(y:K))|^17 ≤
      2^16 * |embedding_of_isReal hr ((x:K)^17-(y:K)^17)|
    rw [map_sub,map_sub,map_pow,map_pow]
    exact all_bound _ _
  have h :
      (∏ w : InfinitePlace K, w ((↑(x-y):K)) ^ 17) ≤
      ∏ w : InfinitePlace K, ((2:ℝ)^16*w ((↑(x^17-y^17):K))) :=
    Finset.prod_le_prod₀ (fun i _ => pow_nonneg (apply_nonneg _ _) _) (fun i _ => hb i)
  rw [Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hc,
      ← pow_mul, ht_prod, ht_prod] at h
  exact_mod_cast h

theorem ht_descend {q d a x y : R} (hn : q ≠ 0)
    (hl : lam^9 ∣ q) (ha : a=1 ∨ a=5) (he : lam*d=a*q^2)
    (hd : Associated d (x^17-y^17)) : ht (x-y) < ht q := by
  have hp : 0 < ht q := Int.natAbs_pos.mpr (mt Algebra.norm_eq_zero_iff.mp hn)
  have hq : 17^9 ≤ ht q := by
    have htq := ht_dvd hl
    rw [ht_pow,ht_lam] at htq
    exact Nat.le_of_dvd hp htq
  have h1 : ht a ≤ 5^8 := by
    rcases ha with rfl|rfl
    · simp [ht]
    · have h5 := Ideal.absNorm_span_natCast (S:=R) 5
      rw [Ideal.absNorm_span_singleton,RingOfIntegers.rank,degree,Nat.cast_ofNat] at h5
      exact h5.le
  have h2 : ht (x^17-y^17) ≤ 5^8 * ht q^2 := by
    have h := congrArg ht he
    rw [ht_mul,ht_lam,ht_mul,ht_pow] at h
    rw [←ht_assoc hd]
    exact le_trans (show ht d ≤ ht a * ht q ^ 2 by omega) (Nat.mul_le_mul_right _ h1)
  by_contra! h
  have h3 := (Nat.pow_le_pow_left h 17).trans ((ht_bound x y).trans (Nat.mul_le_mul_left _ h2))
  have h4 : 2^128*5^8 < ht q^15 :=
    lt_of_lt_of_le (by decide : 2^128*5^8 < ((17:ℕ)^9)^15) (Nat.pow_le_pow_left hq _)
  rw [show ht q^17=ht q^15*ht q^2 by ring,←mul_assoc] at h3
  exact h4.not_ge (Nat.le_of_mul_le_mul_right h3 (by positivity))

end F517Real
