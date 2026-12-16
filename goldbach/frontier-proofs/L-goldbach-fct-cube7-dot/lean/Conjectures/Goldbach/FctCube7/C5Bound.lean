import Conjectures.Goldbach.FctCube7.C5Field

/- Source: reduction of the octic in Poonen, Schaefer and Stoll,
section 11. A monic polynomial in the generator divided by 19949
is integral by completing one square, so no integral basis assumption
is needed for the discriminant and Minkowski bounds. -/

noncomputable section
namespace FctCubeSeven.C5.Octic
open NumberField Polynomial Module

def lift7 {R : Type} [CommRing R] (x : R) : R :=
  x^7 - 1506*x^6 - 3138*x^5 + 4191*x^4 + 3784*x^3 - 858*x^2 - 2737*x - 2077

private theorem square {R : Type} [CommRing R] (x : R) (h : Rel x) :
    (lift7 x - 19949*272)^2 =
      19949^2 * (40*x^6 + 84*x^5 - 107*x^4 - 100*x^3 + 4*x^2 + 76*x + 74062) := by
  unfold Rel at h
  unfold lift7
  linear_combination (x^6 - 3014*x^5 + 2267788*x^4 + 4924462*x^3 - 12617583*x^2 -
    12529968*x + 69078319)*h

variable {K : Type} [Field K] [NumberField K]

private theorem integral (θ : 𝓞 K) (hθ : Rel θ) :
    IsIntegral ℤ (lift7 (θ:K) / 19949) := by
  let y := (40*θ^6 + 84*θ^5 - 107*θ^4 - 100*θ^3 + 4*θ^2 + 76*θ + 74062)
  have he : (lift7 (θ:K) / 19949 - 272)^2 = (y:K) := by
    change _ = algebraMap (𝓞 K) K y
    dsimp only [y]
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat]
    have h := square (θ:K) (hθ.map (algebraMap (𝓞 K) K))
    field_simp
    linear_combination h
  have hy : IsIntegral ℤ ((lift7 (θ:K) / 19949 - 272)^2) := he.symm ▸ y.2
  have ha : IsIntegral ℤ (272:K) :=
    isIntegral_natCast (R := ℤ) (B := K) 272
  simpa only [sub_add_cancel] using (hy.of_pow (by decide : (0:ℕ)<2)).add ha

def basisSeven (θ : 𝓞 K) (hθ : Rel θ) : 𝓞 K :=
  ⟨lift7 (θ:K) / 19949, integral θ hθ⟩

theorem basisSeven_eq (θ : 𝓞 K) (hθ : Rel θ) :
    19949 * basisSeven θ hθ = lift7 θ := by
  apply IsFractionRing.injective (𝓞 K) K
  rw [map_mul,map_ofNat]
  change 19949 * (lift7 (θ:K) / 19949) = _
  rw [mul_div_cancel₀ _ (by norm_num : (19949:K) ≠ 0)]
  simp only [lift7,map_pow,map_sub,map_add,map_mul,map_ofNat]

set_option maxHeartbeats 1600000 in
theorem field_disc (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K)
    (hp : P.gen = (θ:K)) (hd : P.dim = 8) :
    ∃ n : ℤ, -2459086221312 = NumberField.discr K * n^2 := by
  let F := fun i : Fin 8 => if i = 7 then lift7 (X:ℚ[X]) else X ^ i.val
  let m := fun i : Fin 8 => if i = 7 then (19949:ℤ) else 1
  have hF (i : Fin 8) : (F i).Monic := by
    dsimp only [F]
    split
    · unfold lift7; monicity!
    · exact monic_X_pow _
  have hdeg (i : Fin 8) : (F i).natDegree = i.val := by
    dsimp only [F]
    split
    · subst i
      change (lift7 (X:ℚ[X])).natDegree = 7
      unfold lift7
      compute_degree!
    · rw [natDegree_X_pow]
  have hm (i : Fin 8) : m i ≠ 0 := by dsimp only [m]; split <;> norm_num
  have hi (i : Fin 8) : IsIntegral ℤ (aeval (((1:ℤ):K)*P.gen) (F i) / (m i:K)) := by
    dsimp only [F,m]
    rw [Int.cast_one,one_mul,hp]
    by_cases e : i = 7
    · simp only [ite_eq_left e, lift7, map_pow, map_sub, map_add, map_mul, map_ofNat,
        aeval_X,Int.cast_ofNat]
      exact integral θ hθ
    · simp only [ite_eq_right e, map_pow, aeval_X, Int.cast_one, div_one]
      exact (show IsIntegral ℤ (θ:K) from θ.2).pow _
  obtain ⟨n,hn⟩ := FctCubeSeven.Octic.triangular_discr P hd 1 F m hF hdeg hm hi
  have hprod : ∏ i : Fin 8, m i = 19949 := by simp [m]
  rw [power_discr θ hθ P hp hd, hprod, Int.cast_one, Int.cast_ofNat, one_pow, one_mul] at hn
  refine ⟨n,?_⟩
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_neg, Int.cast_ofNat, Int.cast_mul, Int.cast_pow]
  linear_combination hn / 397962601

open NumberField.InfinitePlace Real

set_option maxHeartbeats 1600000 in
theorem minkowski_lt (θ : 𝓞 K) (hθ : Rel θ) (P : PowerBasis ℚ K)
    (hP : P.gen = (θ : K)) (hd : P.dim = 8) :
    (4 / π) ^ nrComplexPlaces K * ((Nat.factorial (finrank ℚ K) : ℝ) /
      (finrank ℚ K) ^ (finrank ℚ K) * √|NumberField.discr K|) < 7779 := by
  have hf : finrank ℚ K = 8 := P.finrank.trans hd
  obtain ⟨n,hn⟩ := field_disc θ hθ P hP hd
  have hneg : NumberField.discr K < 0 := by
    by_contra! h
    have h' := mul_nonneg h (sq_nonneg n)
    rw [← hn] at h'
    norm_num at h'
  have hr : nrComplexPlaces K ≤ 3 := by
    have hh := card_add_two_mul_card_eq_rank K
    by_contra! h
    have h4 : nrComplexPlaces K = 4 := by omega
    have hs := sign_discr K
    rw [Int.sign_eq_neg_one_of_neg hneg, h4] at hs
    norm_num at hs
  have hD : |NumberField.discr K| ≤ 2459086221312 := by
    have hu := Int.natAbs_le_of_dvd_ne_zero (show NumberField.discr K ∣ -2459086221312 from ⟨_, hn⟩) (by decide)
    rw [Int.abs_eq_natAbs]
    omega
  have hs : √|NumberField.discr K| ≤ (1568148 : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    have hh : (↑|NumberField.discr K| : ℝ) ≤ 2459086221312 := by exact_mod_cast hD
    rw [Int.cast_abs] at hh
    norm_num
    linarith
  have hp : (4 / π) ^ nrComplexPlaces K ≤ ((4 : ℝ) / 3.141592) ^ 3 := by
    calc
      _ ≤ (4 / π) ^ 3 := pow_le_pow_right₀ ((one_le_div Real.pi_pos).mpr Real.pi_lt_four.le) hr
      _ ≤ _ := by gcongr; exact Real.pi_gt_d6.le
  rw [hf]
  calc
    _ ≤ ((4 : ℝ) / 3.141592) ^ 3 * ((Nat.factorial 8 : ℝ) / (8 : ℝ) ^ 8 * 1568148) := by
      simp only [Nat.cast_ofNat]
      exact mul_le_mul hp (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)
        (by positivity)
    _ < _ := by norm_num [Nat.factorial]

end FctCubeSeven.C5.Octic
end
