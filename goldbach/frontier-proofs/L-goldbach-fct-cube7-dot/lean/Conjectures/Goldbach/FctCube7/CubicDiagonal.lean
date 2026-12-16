import Conjectures.Goldbach.FctCube7.CubicFactors
import Conjectures.Goldbach.FctCube7.RealSevenAlmost
import Conjectures.Goldbach.FctCube7.RealSevenRatio
import Mathlib.Data.ZMod.Units

/-
The real cubic descent is motivated by Gandhi, Generalized Fermat's Last Theorem
and Regular Primes, Proc. Japan Acad. 46, 1970, section 2. We allow one of the
three nonrational factors to be contaminated at two and choose the other two.
The final norm descent uses the strategy of the official Anon16Fermat5p17 BConclusion.
-/
noncomputable section
namespace CubeSeven.Real

local instance : IsPrincipalIdealRing R := pid

private theorem piece_dvd_prod (i : Fin 3) (a b e : R) :
    piece i a b e ∣ prodPieces a b e := by
  fin_cases i
  · exact ⟨piece 1 a b e * piece 2 a b e,by unfold prodPieces; rfl⟩
  · exact ⟨piece 0 a b e * piece 2 a b e,by
      change piece 0 a b e*(piece 1 a b e*piece 2 a b e) =
        piece 1 a b e*(piece 0 a b e*piece 2 a b e)
      ring⟩
  · exact ⟨piece 0 a b e * piece 1 a b e,by
      change piece 0 a b e*(piece 1 a b e*piece 2 a b e) =
        piece 2 a b e*(piece 0 a b e*piece 1 a b e)
      ring⟩

private theorem cp_prod {a b e : R} (hc : IsCoprime a b)
    (he : lam*e=(a+b)^2) : IsCoprime (a+b) (prodPieces a b e) := by
  exact (piece_cp_d hc he 0).mul_right ((piece_cp_d hc he 1).mul_right (piece_cp_d hc he 2))

private theorem split_piece {a b e : R} (hc : IsCoprime a b)
    (he : lam*e=(a+b)^2) (i : Fin 3) :
    ∃ y : R, (a+b)*prodPieces a b e = piece i a b e*y ∧ IsCoprime (piece i a b e) y := by
  fin_cases i
  · refine ⟨(a+b)*(piece 1 a b e*piece 2 a b e),?_,?_⟩
    · change (a+b)*(piece 0 a b e*(piece 1 a b e*piece 2 a b e)) =
          piece 0 a b e*((a+b)*(piece 1 a b e*piece 2 a b e))
      ring
    · exact (piece_cp_d hc he 0).symm.mul_right
        ((piece_cp_other hc he (by decide : (0:Fin 3) ≠ 1)).mul_right
          (piece_cp_other hc he (by decide : (0:Fin 3) ≠ 2)))
  · refine ⟨(a+b)*(piece 0 a b e*piece 2 a b e),?_,?_⟩
    · change (a+b)*(piece 0 a b e*(piece 1 a b e*piece 2 a b e)) =
          piece 1 a b e*((a+b)*(piece 0 a b e*piece 2 a b e))
      ring
    · exact (piece_cp_d hc he 1).symm.mul_right
        ((piece_cp_other hc he (by decide : (1:Fin 3) ≠ 0)).mul_right
          (piece_cp_other hc he (by decide : (1:Fin 3) ≠ 2)))
  · refine ⟨(a+b)*(piece 0 a b e*piece 1 a b e),?_,?_⟩
    · change (a+b)*(piece 0 a b e*(piece 1 a b e*piece 2 a b e)) =
          piece 2 a b e*((a+b)*(piece 0 a b e*piece 1 a b e))
      ring
    · exact (piece_cp_d hc he 2).symm.mul_right
        ((piece_cp_other hc he (by decide : (2:Fin 3) ≠ 0)).mul_right
          (piece_cp_other hc he (by decide : (2:Fin 3) ≠ 1)))

private theorem cp_three_piece {a b e : R} (hc : IsCoprime a b)
    (he : lam*e=(a+b)^2) (i : Fin 3) : IsCoprime (3:R) (piece i a b e) := by
  apply prime_three.coprime_iff_not_dvd.mpr
  intro h
  have hd : (3:R) ∣ a+b := by
    apply three_dvd_sum_of_dvd_pow_sum
    rw [factor_pow he]
    exact ((h.trans (piece_dvd_prod i a b e)).mul_left _)
  exact prime_three.not_isUnit ((piece_cp_d hc he i).isUnit_of_dvd' hd h)

private theorem cp_lam_piece {a b e : R} (hc : IsCoprime a b)
    (hd : lam ∣ a+b) (hl : lam ∣ e) (i : Fin 3) : IsCoprime lam (piece i a b e) := by
  apply lam_prime.coprime_iff_not_dvd.mpr
  intro h
  unfold piece at h
  have hab : lam ∣ a*b := (dvd_sub_right (hl.mul_left _)).mp h
  rcases lam_prime.dvd_or_dvd hab with ha|hb
  · have hb : lam ∣ b := by
      simpa only [add_sub_cancel_left] using dvd_sub hd ha
    exact lam_prime.not_isUnit (hc.isUnit_of_dvd' ha hb)
  · have ha : lam ∣ a := by
      simpa only [add_sub_cancel_right] using dvd_sub hd hb
    exact lam_prime.not_isUnit (hc.isUnit_of_dvd' ha hb)

private theorem cp_two_prod {a b e : R} (hc : IsCoprime a b)
    (he : lam*e=(a+b)^2) (h : (2:R) ∣ a+b) : IsCoprime (2:R) (prodPieces a b e) := by
  have aux (i : Fin 3) : IsCoprime (2:R) (piece i a b e) :=
    prime_two.coprime_iff_not_dvd.mpr
      (fun hi => prime_two.not_isUnit ((piece_cp_d hc he i).isUnit_of_dvd' h hi))
  exact (aux 0).mul_right ((aux 1).mul_right (aux 2))

private theorem two_clean {a b e : R} (hc : IsCoprime a b)
    (he : lam*e=(a+b)^2) :
    ∃ i j : Fin 3, i≠j ∧ IsCoprime (2:R) (piece i a b e) ∧ IsCoprime (2:R) (piece j a b e) := by
  have other {i j : Fin 3} (hij : i≠j) (hi : (2:R) ∣ piece i a b e) :
      IsCoprime (2:R) (piece j a b e) :=
    prime_two.coprime_iff_not_dvd.mpr
      (fun hj => prime_two.not_isUnit ((piece_cp_other hc he hij).isUnit_of_dvd' hi hj))
  by_cases h0 : (2:R) ∣ piece 0 a b e
  · exact ⟨1,2,by decide,other (by decide) h0,other (by decide) h0⟩
  by_cases h1 : (2:R) ∣ piece 1 a b e
  · exact ⟨0,2,by decide,prime_two.coprime_iff_not_dvd.mpr h0,other (by decide) h1⟩
  · exact ⟨0,1,by decide,prime_two.coprime_iff_not_dvd.mpr h0,prime_two.coprime_iff_not_dvd.mpr h1⟩

private theorem e_of_lam4 {d : R} (h : lam^4 ∣ d) :
    ∃ e : R, lam*e=d^2 ∧ lam^7 ∣ e := by
  obtain ⟨r,hr⟩ := h
  exact ⟨lam^7*r^2,by rw [hr]; ring,dvd_mul_right _ _⟩

private theorem lam4_of_sum {a b : R} (hc : IsCoprime a b)
    (hp : lam^7 ∣ a^7+b^7) : lam^4 ∣ a+b := by
  have h7 : lam ∣ (7:R) := (dvd_pow_self lam (by decide : (3:ℕ) ≠ 0)).trans lam_ramified.dvd
  have hp' : lam ∣ a^7+b^7 := (dvd_pow_self lam (by decide : (7:ℕ) ≠ 0)).trans hp
  have hd : lam ∣ a+b := by
    apply lam_prime.dvd_of_dvd_pow (n:=7)
    rw [show (a+b)^7 = a^7+b^7+7*(a^6*b+3*a^5*b^2+5*a^4*b^3+
      5*a^3*b^4+3*a^2*b^5+a*b^6) by ring]
    exact dvd_add hp' (h7.mul_right _)
  have hd' := hd
  obtain ⟨r,hr⟩ := hd'
  let e := lam*r^2
  have he : lam*e=(a+b)^2 := by unfold e; rw [hr]; ring
  have hle : lam ∣ e := dvd_mul_right _ _
  have hcp : IsCoprime lam (prodPieces a b e) :=
    (cp_lam_piece hc hd hle 0).mul_right
      ((cp_lam_piece hc hd hle 1).mul_right (cp_lam_piece hc hd hle 2))
  apply hcp.pow_left.dvd_of_dvd_mul_right
  apply (mul_dvd_mul_iff_left (by norm_num : (7:R) ≠ 0)).mp
  apply (mul_dvd_mul lam_ramified.symm.dvd (dvd_refl (lam^4))).trans
  rw [← pow_add,← mul_assoc,← factor_pow he]
  exact hp

private structure Datum (a b : R) : Prop where
  cp : IsCoprime a b
  nz : a+b ≠ 0
  ram : lam^4 ∣ a+b
  data : ∃ e : R, lam*e=(a+b)^2 ∧ lam^7∣e ∧ Almost ((a+b)*prodPieces a b e)

private theorem step {a b : R} (h : Datum a b) :
    ∃ x y : R, ht (x+y) < ht (a+b) ∧ Datum x y := by
  obtain ⟨e,he,hle,ha⟩ := h.data
  have hld := (dvd_pow_self lam (by decide : (4:ℕ) ≠ 0)).trans h.ram
  have hl' := (dvd_pow_self lam (by decide : (7:ℕ) ≠ 0)).trans hle
  have h3 (i : Fin 3) := cp_three_piece h.cp he i
  have h7 (i : Fin 3) := cp_lam_piece h.cp hld hl' i
  have hd := almost_factor_left (cp_prod h.cp he) ((h3 0).mul_right ((h3 1).mul_right (h3 2)))
    ((h7 0).mul_right ((h7 1).mul_right (h7 2))) (cp_two_prod h.cp he) ha
  obtain ⟨i,j,hij,hi,hj⟩ := two_clean h.cp he
  have ex (k : Fin 3) (hk : IsCoprime (2:R) (piece k a b e)) :
      ∃ z:R, Associated (z^7) (piece k a b e) := by
    obtain ⟨t,ht,hct⟩ := split_piece h.cp he k
    have ha' : Almost (piece k a b e*t) := ht ▸ ha
    exact clean_factor hct hk (h3 k) (h7 k) ha'
  have hm : (7:R) ∣ e := lam_ramified.symm.dvd.trans
    ((pow_dvd_pow lam (by decide : 3 ≤ 7)).trans hle)
  have hdiff : piece i a b e - piece j a b e = e*(invθ i-invθ j) := by
    unfold piece
    ring
  obtain ⟨x,y,hcp,hx⟩ := split_next (piece_diff_unit hij) hdiff hm
    (piece_cp_other h.cp he hij) (lam_prime.coprime_iff_not_dvd.mp (h7 i)) (ex i hi) (ex j hj)
  have hs := ht_descend h.nz h.ram he hx
  have hp : lam^7 ∣ x^7+y^7 := hle.trans hx.dvd
  have hram := lam4_of_sum hcp hp
  obtain ⟨e',he',hle'⟩ := e_of_lam4 hram
  have he0 : e ≠ 0 := by
    intro hh
    exact (pow_ne_zero 2 h.nz) (he.symm.trans (by rw [hh,mul_zero]))
  have hn : x+y ≠ 0 := by
    intro hz
    have hb : y= -x := by linear_combination hz
    rw [hb,show x^7+(-x)^7=0 by ring] at hx
    exact he0 ((associated_zero_iff_eq_zero e).mp hx)
  have hnxt := almost_next he hx hd
  rw [factor_pow he',mul_assoc] at hnxt
  obtain ⟨u,v,m,z,hh⟩ := hnxt
  refine ⟨x,y,hs,hcp,hn,hram,e',he',hle',u,v,m+3,z,?_⟩
  rw [pow_add]
  apply hh.trans
  have hAs := lam_ramified.symm.mul_left (((x+y)*prodPieces x y e')*2^u*3^v*lam^m)
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hAs

private theorem descent {a b : R} (h : Datum a b) : False := by
  have all (d : R) : ∀ a b : R, a+b=d → Datum a b → False := by
    induction d using WellFounded.induction (measure ht).wf with
    | h d ih =>
      intro a b he hd
      obtain ⟨x,y,hxy,hs⟩ := step hd
      exact ih (x+y) (he ▸ hxy) x y rfl hs
  exact all (a+b) a b rfl h

theorem ramified_diagonal {x y z : ℤ} {u v : ℕ} (hu : u ≤ 7) (hv : v ≤ 7)
    (hc : Nat.Coprime x.natAbs y.natAbs) (hn : z ≠ 0) (h7 : (7:ℤ) ∣ z)
    (he : x^7+y^7=(2:ℤ)^u*(3:ℤ)^v*z^7) : False := by
  let a : R := x
  let b : R := y
  let c : R := z
  have hc0 : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast hn
  have hp : a^7+b^7=(2:R)^u*(3:R)^v*c^7 := by
    dsimp [a,b,c]
    exact_mod_cast he
  have hcp : IsCoprime a b := (Int.isCoprime_iff_nat_coprime.mpr hc).map (Int.castRingHom R)
  have hz : (7:R) ∣ c := by
    dsimp [c]
    simpa only [map_ofNat,Int.coe_castRingHom] using map_dvd (Int.castRingHom R) h7
  have hl : lam ∣ c := (dvd_pow_self lam (by decide : (3:ℕ) ≠ 0)).trans (lam_ramified.dvd.trans hz)
  have hd : lam^7 ∣ a^7+b^7 := by
    rw [hp]
    exact (pow_dvd_pow_of_dvd hl 7).mul_left _
  have hd' := lam4_of_sum hcp hd
  obtain ⟨e,he',hle'⟩ := e_of_lam4 hd'
  have hn' : a+b ≠ 0 := by
    intro h
    have hb : b=-a := by linear_combination h
    rw [hb,show a^7+(-a)^7=0 by ring] at hp
    have h2n := pow_ne_zero u (by norm_num : (2:R) ≠ 0)
    have h3n := pow_ne_zero v (by norm_num : (3:R) ≠ 0)
    exact (mul_ne_zero (mul_ne_zero h2n h3n) (pow_ne_zero _ hc0)) hp.symm
  apply descent
  refine ⟨hcp,hn',hd',e,he',hle',7-u,7-v,3,6*c,?_⟩
  have hsum : (7:R)*((a+b)*prodPieces a b e)=(2:R)^u*(3:R)^v*c^7 := by
    simpa only [mul_assoc] using (factor_pow he').symm.trans hp
  have hconst : ((2:R)^(7-u)*(3:R)^(7-v))*((2:R)^u*(3:R)^v)=6^7 := by
    rw [show (6:R)^7=(2:R)^7*(3:R)^7 by norm_num]
    rw [show ((2:R)^(7-u)*(3:R)^(7-v))*((2:R)^u*(3:R)^v)=
        (2:R)^(7-u+u)*(3:R)^(7-v+v) by rw [pow_add,pow_add];ring,
        Nat.sub_add_cancel hu,Nat.sub_add_cancel hv]
  have heq : (6*c)^7 =
      ((a+b)*prodPieces a b e)*(2:R)^(7-u)*(3:R)^(7-v)*7 := by
    rw [mul_pow,← hconst]
    rw [show ((a+b)*prodPieces a b e)*(2:R)^(7-u)*(3:R)^(7-v)*7 =
      ((2:R)^(7-u)*(3:R)^(7-v))*((7:R)*((a+b)*prodPieces a b e)) by ring,hsum]
    ring
  exact (Associated.of_eq heq).trans (lam_ramified.symm.mul_left _)

private theorem forces_seven {x y z : ℤ} {A : ℕ}
    (hlocal : ∀ u v : ZMod 49, u^7+v^7 ≠ (A:ZMod 49))
    (he : x^7+y^7=(A:ℤ)*z^7) : (7:ℤ) ∣ z := by
  by_contra hn
  have hp : Prime (7:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)
  have hz : IsCoprime (49:ℤ) z := by
    change IsCoprime ((7:ℤ)^2) z
    exact (hp.coprime_iff_not_dvd.mpr hn).pow_left
  have hu := (ZMod.isUnit_intCast_iff_isCoprime z 49).mpr hz
  let V : ZMod 49 := (↑(hu.unit⁻¹):ZMod 49)
  have hV : (z:ZMod 49)*V=1 := by
    calc
      (z:ZMod 49)*V = (↑hu.unit : ZMod 49)*V := congrArg (fun t => t*V) hu.unit_spec.symm
      _ = 1 := hu.unit.mul_inv
  have e : (x:ZMod 49)^7+(y:ZMod 49)^7=(A:ZMod 49)*(z:ZMod 49)^7 := by
    simpa only [map_add,map_mul,map_pow,map_natCast,Int.cast_natCast,Int.coe_castRingHom] using congrArg (Int.castRingHom (ZMod 49)) he
  apply hlocal ((x:ZMod 49)*V) ((y:ZMod 49)*V)
  rw [mul_pow,mul_pow,← add_mul,e,mul_assoc,← mul_pow,hV,one_pow,mul_one]

private theorem mod162 : ∀ u v : ZMod 49, u^7+v^7 ≠ 162 := by decide +kernel
private theorem mod144 : ∀ u v : ZMod 49, u^7+v^7 ≠ 144 := by decide +kernel

theorem no162 {x y z : ℤ} (hc : Nat.Coprime x.natAbs y.natAbs) (hn : z ≠ 0) :
    x^7+y^7 ≠ 162*z^7 := by
  intro h
  have hz : (7:ℤ) ∣ z := forces_seven (A:=162) mod162 h
  apply ramified_diagonal (u:=1) (v:=4) (by decide) (by decide) hc hn hz
  norm_num
  exact h

theorem no144 {x y z : ℤ} (hc : Nat.Coprime x.natAbs y.natAbs) (hn : z ≠ 0) :
    x^7+y^7 ≠ 144*z^7 := by
  intro h
  have hz : (7:ℤ) ∣ z := forces_seven (A:=144) mod144 h
  apply ramified_diagonal (u:=4) (v:=2) (by decide) (by decide) hc hn hz
  norm_num
  exact h

end CubeSeven.Real

