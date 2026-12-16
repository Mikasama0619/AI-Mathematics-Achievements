import Conjectures.Goldbach.FctCube7.RealSeven

/-!
The real cubic factorization in the diagonal descent, following the
cyclotomic pairing method of Patel.  The three coefficients and the
certificates for their pairwise differences are computed directly
modulo the defining cubic of the real septic subfield.
-/
noncomputable section
namespace CubeSeven.Real

def invθ : Fin 3 → R := ![1, lam^2-3*lam+2, (-lam^2+4*lam-2)^2]

def piece (i : Fin 3) (a b e : R) := invθ i * e - a*b

def prodPieces (a b e : R) :=
  piece 0 a b e * (piece 1 a b e * piece 2 a b e)

set_option maxHeartbeats 1400000 in
private theorem prod_eval (e t : R) :
    7*((invθ 0*e-t)*((invθ 1*e-t)*(invθ 2*e-t))) =
    (lam*e)^3-7*(lam*e)^2*t+14*(lam*e)*t^2-7*t^3 := by
  change 7*((1*e-t)*(((lam^2-3*lam+2)*e-t)*((-lam^2+4*lam-2)^2*e-t))) = _
  linear_combination ((7*lam^3-28*lam^2+28*lam-8)*e^3+
    (-7*lam^3+28*lam^2-35*lam+14)*e^2*t+(7*lam-7)*e*t^2)*lam_eq

theorem factor_pow {a b e : R} (he : lam*e=(a+b)^2) :
    a^7+b^7=(7:R)*(a+b)*prodPieces a b e := by
  rw [mul_comm (7:R),mul_assoc]
  unfold prodPieces piece
  rw [prod_eval,he]
  ring

private theorem diff₀₁ : IsUnit (invθ 0 - invθ 1) := by
  change IsUnit ((1:R)-(lam^2-3*lam+2))
  refine isUnit_iff_exists_inv.mpr ⟨-lam^2+4*lam-1,?_⟩
  linear_combination lam*lam_eq

private theorem diff₀₂ : IsUnit (invθ 0 - invθ 2) := by
  change IsUnit ((1:R)-(-lam^2+4*lam-2)^2)
  refine isUnit_iff_exists_inv.mpr ⟨2-lam,?_⟩
  linear_combination (lam^2-3*lam+1)*lam_eq

private theorem diff₁₂ : IsUnit (invθ 1 - invθ 2) := by
  change IsUnit ((lam^2-3*lam+2)-(-lam^2+4*lam-2)^2)
  refine isUnit_iff_exists_inv.mpr ⟨2*lam^2-12*lam+17,?_⟩
  linear_combination (-2*lam^3+14*lam^2-25*lam+5)*lam_eq

private theorem swap_diff {x y : R} (h : IsUnit (x-y)) : IsUnit (y-x) := by
  rw [← neg_sub]
  exact h.neg

theorem piece_diff_unit {i j : Fin 3} (hij : i ≠ j) :
    IsUnit (invθ i - invθ j) := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact diff₀₁
  · exact diff₀₂
  · exact swap_diff diff₀₁
  · exact (hij rfl).elim
  · exact diff₁₂
  · exact swap_diff diff₀₂
  · exact swap_diff diff₁₂
  · exact (hij rfl).elim

theorem piece_cp_d {a b e : R} (h : IsCoprime a b) (he : lam*e=(a+b)^2)
    (i : Fin 3) : IsCoprime (a+b) (piece i a b e) := by
  have ha : IsCoprime (a+b) a := by simpa only [mul_one] using h.symm.mul_add_left_left 1
  have hb : IsCoprime (a+b) b := by simpa only [mul_one] using h.add_mul_left_left 1
  have hd : lam ∣ a+b := lam_prime.dvd_of_dvd_pow ⟨e,he.symm⟩
  obtain ⟨u,hu⟩ := hd
  have he' : e = (a+b)*u := by
    apply mul_left_cancel₀ lam_prime.ne_zero
    rw [he,hu]
    ring
  unfold piece
  rw [he',← mul_assoc,mul_comm (invθ i),mul_assoc,IsCoprime.mul_sub_left_right_iff]
  exact ha.mul_right hb

theorem piece_cp_other {a b e : R} (h : IsCoprime a b) (he : lam*e=(a+b)^2)
    {i j : Fin 3} (hij : i ≠ j) : IsCoprime (piece i a b e) (piece j a b e) := by
  have hi : IsCoprime (piece i a b e) e :=
    ((piece_cp_d h he i).symm.pow_right (n:=2)).of_isCoprime_of_dvd_right
      ⟨lam,he.symm.trans (mul_comm _ _)⟩
  have hc := (isCoprime_mul_unit_left_right (piece_diff_unit (Ne.symm hij)) _ _).mpr hi
  have heq : (invθ j - invθ i)*e + piece i a b e * 1 = piece j a b e := by
    unfold piece
    ring
  rw [←heq]
  exact hc.add_mul_left_right 1

end CubeSeven.Real
