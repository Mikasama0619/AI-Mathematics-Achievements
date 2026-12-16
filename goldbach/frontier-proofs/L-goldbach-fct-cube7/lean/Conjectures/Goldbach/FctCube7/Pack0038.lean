import Conjectures.Goldbach.FctCube7.Pack0037
import Conjectures.Goldbach.FctCube7.SmoothNormResidue
import Conjectures.Goldbach.FctCube7.Pack0017
import Conjectures.Goldbach.FctCube7.Pack0032
import Mathlib.Tactic.NormNum.Prime
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Conjectures.Goldbach.FctCube7.Pack0022
import Conjectures.Goldbach.FctCube7.SmoothNormalizedJet
import Conjectures.Goldbach.FctCube7.Pack0014
import Conjectures.Goldbach.FctCube7.Pack0015

section

/-!
Interpret the concrete quadratic-ring calculations in the actual
251-adic chart. Both the integral matrix and the chosen seventh root
are compared modulo (251²), not merely in the residue field.
-/
open scoped Classical
noncomputable section

namespace FctCubeSeven.Smooth.OddFrame
open Matrix Octic Grid251 NormResidue

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]

abbrev q251 : integers K →+* ModSquare K 251 :=
  Ideal.Quotient.mk (squareIdeal K 251)

theorem q251_eq_of_dvd {x y : integers K} (h : (251 : integers K)^2 ∣ x - y) :
    q251 x = q251 y := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)

theorem q251_local (hr : ‖(251 : K)‖ < 1) : IsLocalHom (q251 (K := K)) := by
  let ρ := IsLocalRing.residue (integers K)
  have hp : ρ (251 : integers K) = 0 :=
    (residue_zero_iff K (251 : integers K)).mpr (by
      change ‖(integers K).subtype (251 : integers K)‖ < 1
      rwa [map_ofNat])
  have hle : squareIdeal K 251 ≤ RingHom.ker ρ := by
    refine Ideal.span_le.mpr ?_
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    change ρ w = 0
    rw [hw, map_pow, Nat.cast_ofNat, hp, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have ht : squareIdeal K 251 ≠ ⊤ := ne_top_of_le_ne_top (RingHom.ker_ne_top ρ) hle
  letI : Nontrivial (ModSquare K 251) := Ideal.Quotient.nontrivial_iff.mpr ht
  exact IsLocalHom.of_surjective q251 Ideal.Quotient.mk_surjective

def castVec (T : Type) [Ring T] (v : Pull.V ℤ) : Pull.V T :=
  fun j => (v j : T)

def coordsTriple {T : Type} (v : Pull.V T) : Triple T :=
  (v 0, v 1, v 2)

namespace ActualFrame

variable {ζ : K} {N : Pull.M K} {i : Fin 10} {D : Pull.M ℤ}
variable (M : ActualFrame (integers K) ζ N i D)

private theorem square_I : (q251 M.I)^2 = -1 := by
  rw [← map_pow, M.I_sq, map_neg, map_one]

def coefficients : R →+* ModSquare K 251 :=
  quadraticHom (castSquare K 251) (q251 M.I) M.square_I

theorem root_match : Match q251 M.coefficients ((integers K).subtype M.ξ) zeta := by
  refine ⟨M.ξ, rfl, ?_⟩
  calc
    q251 M.ξ = q251 (32432 + 52271 * M.I) := q251_eq_of_dvd M.root_lift
    _ = M.coefficients zeta := by
      change q251 (32432 + 52271 * M.I) =
        castSquare K 251 (32432 : ZMod 63001) +
          castSquare K 251 (52271 : ZMod 63001) * q251 M.I
      simp only [map_add, map_mul, map_ofNat]

theorem raw_coord_match (w : Pull.V ℤ) (j : Fin 3) :
    Match q251 M.coefficients (M.raw (castVec ℚ w) j) (((D *ᵥ w) j : ℤ) : R) := by
  let V := integers K
  let B := D.map (Int.castRingHom V)
  have hsub : V.subtype ∘ castVec V w = Pull.incl (castVec ℚ w) := by
    funext k
    simp only [castVec, Function.comp_apply, Pull.incl, map_intCast, Rat.cast_intCast]
  have hB : B.map q251 = M.A.map q251 := by
    ext u v
    change q251 ((D u v : ℤ) : V) = q251 (M.A u v)
    exact (q251_eq_of_dvd (M.entries u v)).symm
  have hD : (((D *ᵥ w) j : ℤ) : V) = (B *ᵥ castVec V w) j := by
    exact RingHom.map_mulVec (Int.castRingHom V) D w j
  refine ⟨(M.A *ᵥ castVec V w) j, ?_, ?_⟩
  · have he := RingHom.map_mulVec V.subtype M.A (castVec V w) j
    rw [hsub] at he
    exact he
  · calc
      q251 ((M.A *ᵥ castVec V w) j) =
          ((M.A.map q251) *ᵥ (q251 ∘ castVec V w)) j :=
        RingHom.map_mulVec q251 M.A (castVec V w) j
      _ = q251 ((B *ᵥ castVec V w) j) := by rw [← hB, ← RingHom.map_mulVec]
      _ = M.coefficients (((D *ᵥ w) j : ℤ) : R) := by rw [← hD, map_intCast, map_intCast]

theorem raw_triple_match (w : Pull.V ℤ) :
    MatchTriple q251 M.coefficients (coordsTriple (M.raw (castVec ℚ w)))
      (coordsTriple (castVec R (D *ᵥ w))) :=
  ⟨M.raw_coord_match w 0, M.raw_coord_match w 1, M.raw_coord_match w 2⟩

theorem chart_match (hr : ‖(251 : K)‖ < 1) (w : Pull.V ℤ) {a : Triple R}
    (ha : normalize (coordsTriple (castVec R (D *ᵥ w))) = some a) :
    M.raw (castVec ℚ w) 0 ≠ 0 ∧
      MatchTriple q251 M.coefficients (coordsTriple (M.chart (castVec ℚ w))) a := by
  letI : IsLocalHom (q251 (K := K)) := q251_local hr
  obtain ⟨h0, hMatch⟩ := normalize_sound ha (M.raw_triple_match w)
  refine ⟨h0, ?_⟩
  have he : coordsTriple (M.chart (castVec ℚ w)) =
      (1, M.raw (castVec ℚ w) 1 / M.raw (castVec ℚ w) 0,
        M.raw (castVec ℚ w) 2 / M.raw (castVec ℚ w) 0) := by
    change (M.chart (castVec ℚ w) 0, M.chart (castVec ℚ w) 1, M.chart (castVec ℚ w) 2) = _
    rw [M.chart_x h0]
    simp only [chart, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [he]
  exact hMatch

end ActualFrame

end FctCubeSeven.Smooth.OddFrame

end
end

section

/-!
The exact integer frame controls the radius of a protected disk.
Equal residues in a possibly nondiscrete valuation alone would only
give a strict bound by one. Here the actual entries are congruent to
an integer matrix modulo 251² and the cross numerator is divisible
by 251 over the integers, giving the required actual 251 radius.
-/
noncomputable section
namespace FctCubeSeven.Smooth.OddFrame.ActualFrame

open Matrix Octic NormResidue
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {ζ : K} {N : Pull.M K} {i : Fin 10} {D : Pull.M ℤ}
variable (M : ActualFrame (integers K) ζ N i D)

def rawLift (w : Pull.V ℤ) (j : Fin 3) : integers K :=
  (M.A *ᵥ castVec (integers K) w) j

theorem rawLift_coe (w : Pull.V ℤ) (j : Fin 3) :
    ((M.rawLift w j : integers K) : K) = M.raw (castVec ℚ w) j := by
  have hsub : (integers K).subtype ∘ castVec (integers K) w =
      Pull.incl (castVec ℚ w) := by
    funext k
    simp only [castVec, Function.comp_apply, Pull.incl, map_intCast, Rat.cast_intCast]
  change (integers K).subtype ((M.A *ᵥ castVec (integers K) w) j) =
    ((M.A.map (integers K).subtype) *ᵥ Pull.incl (castVec ℚ w)) j
  rw [RingHom.map_mulVec, hsub]

theorem rawLift_congr (w : Pull.V ℤ) (j : Fin 3) :
    (251 : integers K) ^ 2 ∣ M.rawLift w j - ((D *ᵥ w) j : integers K) := by
  have hV : GridFrames.vint (integers K) (w 0) (w 1) (w 2) = castVec (integers K) w := by
    funext k
    fin_cases k <;> rfl
  have hZ : GridFrames.vint ℤ (w 0) (w 1) (w 2) = w := by
    funext k
    fin_cases k <;> simp [GridFrames.vint]
  have hh := GridFrames.lift_coordinates (p := 251) M.entries (w 0) (w 1) (w 2) j
  simpa only [hV, hZ, rawLift, Nat.cast_ofNat] using hh

private theorem rawLift_dvd (w : Pull.V ℤ) (j : Fin 3) :
    (251 : integers K) ∣ M.rawLift w j - ((D *ᵥ w) j : integers K) :=
  (dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)).trans (M.rawLift_congr w j)

set_option maxRecDepth 10000 in
theorem first_unit (hr : ‖(251 : K)‖ < 1) (w : Pull.V ℤ)
    (h : ((D *ᵥ w) 0 : ZMod 251) ≠ 0) : ‖M.raw (castVec ℚ w) 0‖ = 1 := by
  let ρ := IsLocalRing.residue (integers K)
  have hrN : ‖((251 : ℕ) : K)‖ < 1 := by rwa [Nat.cast_ofNat]
  letI : CharP (IsLocalRing.ResidueField (integers K)) 251 :=
    residue_char K (by norm_num : Nat.Prime 251) hrN
  have hp : ρ (251 : integers K) = 0 := by
    apply (residue_zero_iff K (251 : integers K)).mpr
    change ‖(integers K).subtype (251 : integers K)‖ < 1
    rwa [map_ofNat]
  obtain ⟨r, hrw⟩ := M.rawLift_dvd w 0
  have he := congrArg ρ hrw
  rw [map_sub, map_intCast, map_mul, hp, zero_mul] at he
  rw [← M.rawLift_coe w 0]
  apply (norm_one_iff K _).mpr
  change ρ (M.rawLift w 0) ≠ 0
  rw [sub_eq_zero.mp he]
  intro hz
  exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd ((D *ᵥ w) 0) 251).mpr
    ((CharP.intCast_eq_zero_iff (IsLocalRing.ResidueField (integers K)) 251 _).mp hz))

private theorem dvd_mul_approx {a b x y : integers K}
    (ha : (251 : integers K) ∣ x - a) (hb : (251 : integers K) ∣ y - b) :
    (251 : integers K) ∣ x*y - a*b := by
  rw [show x*y-a*b = (x-a)*y + a*(y-b) by ring]
  exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)

private theorem cross_dvd (w o : Pull.V ℤ) (j : Fin 3)
    (h : (((D *ᵥ w) j : ℤ) : ZMod 251) * (((D *ᵥ o) 0 : ℤ) : ZMod 251) =
      (((D *ᵥ o) j : ℤ) : ZMod 251) * (((D *ᵥ w) 0 : ℤ) : ZMod 251)) :
    (251 : integers K) ∣ M.rawLift w j * M.rawLift o 0 - M.rawLift o j * M.rawLift w 0 := by
  let a := (D *ᵥ w) j
  let b := (D *ᵥ o) 0
  let c := (D *ᵥ o) j
  let d := (D *ᵥ w) 0
  have hprod : (251 : ℤ) ∣ a*b-c*d := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa only [Int.cast_sub, Int.cast_mul] using sub_eq_zero.mpr h
  obtain ⟨r, hr⟩ := hprod
  have hv : (251 : integers K) ∣ (a : integers K)*(b : integers K) -
      (c : integers K)*(d : integers K) := by
    refine ⟨(r : integers K), ?_⟩
    exact_mod_cast hr
  have h1 := dvd_mul_approx (M.rawLift_dvd w j) (M.rawLift_dvd o 0)
  have h2 := dvd_mul_approx (M.rawLift_dvd o j) (M.rawLift_dvd w 0)
  change (251 : integers K) ∣ M.rawLift w j * M.rawLift o 0 -
    (a : integers K)*(b : integers K) at h1
  change (251 : integers K) ∣ M.rawLift o j * M.rawLift w 0 -
    (c : integers K)*(d : integers K) at h2
  rw [show M.rawLift w j * M.rawLift o 0 - M.rawLift o j * M.rawLift w 0 =
    ((M.rawLift w j * M.rawLift o 0 - (a : integers K)*(b : integers K)) -
      (M.rawLift o j * M.rawLift w 0 - (c : integers K)*(d : integers K))) +
      ((a : integers K)*(b : integers K) - (c : integers K)*(d : integers K)) by ring]
  exact dvd_add (dvd_sub h1 h2) hv

private theorem norm_cross_of_dvd {x : integers K} (hx : (251 : integers K) ∣ x) :
    ‖(x : K)‖ ≤ ‖(251 : K)‖ := by
  obtain ⟨v, hv⟩ := hx
  have h := congrArg (integers K).subtype hv
  rw [map_mul, map_ofNat] at h
  change ‖(integers K).subtype x‖ ≤ _
  rw [h, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) ((integral_iff K (v : K)).mp v.2)

theorem chart_close_of_cross (hr : ‖(251 : K)‖ < 1) (w o : Pull.V ℤ)
    (hw : ((D *ᵥ w) 0 : ZMod 251) ≠ 0) (ho : ((D *ᵥ o) 0 : ZMod 251) ≠ 0)
    (j : Fin 3)
    (hc : (((D *ᵥ w) j : ℤ) : ZMod 251) * (((D *ᵥ o) 0 : ℤ) : ZMod 251) =
      (((D *ᵥ o) j : ℤ) : ZMod 251) * (((D *ᵥ w) 0 : ℤ) : ZMod 251)) :
    ‖M.chart (castVec ℚ w) j - M.chart (castVec ℚ o) j‖ ≤ ‖(251 : K)‖ := by
  have hW := M.first_unit hr w hw
  have hO := M.first_unit hr o ho
  have hW₀ : M.raw (castVec ℚ w) 0 ≠ 0 := norm_pos_iff.mp (by rw [hW]; exact zero_lt_one)
  have hO₀ : M.raw (castVec ℚ o) 0 ≠ 0 := norm_pos_iff.mp (by rw [hO]; exact zero_lt_one)
  have hm := norm_cross_of_dvd (M.cross_dvd w o j hc)
  change ‖(integers K).subtype (M.rawLift w j * M.rawLift o 0 -
    M.rawLift o j * M.rawLift w 0)‖ ≤ _ at hm
  rw [map_sub, map_mul, map_mul] at hm
  change ‖(M.rawLift w j : K) * (M.rawLift o 0 : K) -
    (M.rawLift o j : K) * (M.rawLift w 0 : K)‖ ≤ _ at hm
  rw [M.rawLift_coe w j, M.rawLift_coe o 0, M.rawLift_coe o j, M.rawLift_coe w 0] at hm
  have hs (v : Pull.V ℤ) :
      M.chart (castVec ℚ v) j = M.raw (castVec ℚ v) j / M.raw (castVec ℚ v) 0 := by
    simp only [chart, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [hs w, hs o, div_sub_div _ _ hW₀ hO₀, norm_div, norm_mul, hW, hO, mul_one, div_one]
  simpa only [mul_comm] using hm

end FctCubeSeven.Smooth.OddFrame.ActualFrame

end
end

section

/-!
An abstract finite determinant unit becomes an actual norm-one
determinant for the unramified quadratic representatives. The same
representatives bound leading entries established in the square
quotient, without imposing a discreteness assumption on the field.
-/
noncomputable section

namespace FctCubeSeven.Smooth.OddFrame.ActualFrame
open Matrix Octic Grid251 NormResidue

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {ζ : K} {N : Pull.M K} {i : Fin 10} {D : Pull.M ℤ}
variable (M : ActualFrame (integers K) ζ N i D)

def digitVal (a : S) : integers K :=
  (a.re.val : integers K) + (a.im.val : integers K) * M.I

theorem digitVal_q (a : S) : q251 (M.digitVal a) = M.coefficients (liftDigit a) := by
  change q251 ((a.re.val : integers K) + (a.im.val : integers K) * M.I) =
    (castSquare K 251) (a.re.val : ZMod 63001) +
      (castSquare K 251) (a.im.val : ZMod 63001) * q251 M.I
  simp only [map_add, map_mul, map_natCast]

theorem digitVal_close (hr : 0 < ‖(251 : K)‖) (hr' : ‖(251 : K)‖ ≤ 1)
    {x : K} {a : S}
    (h : ∃ u : integers K, q251 u = M.coefficients (liftDigit a) ∧
      ‖x - (u : K)‖ ≤ ‖(251 : K)‖) :
    ‖x - (M.digitVal a : K)‖ ≤ ‖(251 : K)‖ := by
  obtain ⟨u, hu, hn⟩ := h
  have he := (modSquare_eq_iff K hr u (M.digitVal a)).mp (hu.trans (M.digitVal_q a).symm)
  have hr₂ : ‖(251 : K)‖ ^ 2 ≤ ‖(251 : K)‖ := by
    rw [sq]
    exact mul_le_of_le_one_right (norm_nonneg _) hr'
  rw [← sub_add_sub_cancel x (u : K) (M.digitVal a : K)]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hn (he.trans hr₂))

abbrev digits (a : Matrix (Fin 3) (Fin 3) S) : Matrix (Fin 3) (Fin 3) K :=
  a.map (fun x => (M.digitVal x : K))

theorem digit_entry_norm (a : Matrix (Fin 3) (Fin 3) S) (j k : Fin 3) :
    ‖M.digits a j k‖ ≤ 1 :=
  (integral_iff K _).mp (M.digitVal (a j k)).2

private theorem residue_digit {F : Type} [Field F] [CharP F 251]
    (ρ : integers K →+* F) (κ : ZMod 251 →+* F)
    (hI : (ρ M.I)^2 = -1) (a : S) :
    ρ (M.digitVal a) = quadraticHom κ (ρ M.I) hI a := by
  have cast_val (c : ZMod 251) : (c.val : F) = κ c :=
    (map_natCast κ c.val).symm.trans (congrArg κ (ZMod.natCast_zmod_val c))
  change ρ ((a.re.val : integers K) + (a.im.val : integers K) * M.I) =
    κ a.re + κ a.im * ρ M.I
  simp only [map_add, map_mul, map_natCast, cast_val]

theorem exists_residue_digit_hom (hr : ‖(251 : K)‖ < 1) :
    ∃ χ : S →+* IsLocalRing.ResidueField (integers K), ∀ a : S,
      IsLocalRing.residue (integers K) (M.digitVal a) = χ a := by
  let V := integers K
  let F := IsLocalRing.ResidueField V
  letI : CharP F 251 := residue_char K (by norm_num : Nat.Prime 251) hr
  let ρ : V →+* F := IsLocalRing.residue V
  let κ : ZMod 251 →+* F := ZMod.castHom dvd_rfl F
  have hI : (ρ M.I)^2 = -1 := by rw [← map_pow, M.I_sq, map_neg, map_one]
  exact ⟨quadraticHom κ (ρ M.I) hI, M.residue_digit ρ κ hI⟩

theorem digitVal_sub_small (hr : ‖(251 : K)‖ < 1) (a b : S) :
    ‖(M.digitVal a : K) - (M.digitVal b : K) - (M.digitVal (a-b) : K)‖ < 1 := by
  obtain ⟨χ, hχ⟩ := M.exists_residue_digit_hom hr
  have he : IsLocalRing.residue (integers K)
      (M.digitVal a - M.digitVal b - M.digitVal (a-b)) = 0 := by
    simp only [map_sub, hχ, sub_self]
  have hn := (residue_zero_iff K _).mp he
  change ‖(integers K).subtype (M.digitVal a - M.digitVal b - M.digitVal (a-b))‖ < 1 at hn
  rw [map_sub, map_sub] at hn
  exact hn

theorem digitVal_mul_int_small (hr : ‖(251 : K)‖ < 1) (k : ℤ) (a : S) :
    ‖(k : K)*(M.digitVal a : K) - (M.digitVal ((k : S)*a) : K)‖ < 1 := by
  obtain ⟨χ, hχ⟩ := M.exists_residue_digit_hom hr
  have he : IsLocalRing.residue (integers K)
      ((k : integers K)*M.digitVal a - M.digitVal ((k : S)*a)) = 0 := by
    simp only [map_sub, map_mul, map_intCast, hχ, sub_self]
  have hn := (residue_zero_iff K _).mp he
  change ‖(integers K).subtype ((k : integers K)*M.digitVal a - M.digitVal ((k : S)*a))‖ < 1 at hn
  rw [map_sub, map_mul, map_intCast] at hn
  exact hn

theorem digit_det_norm (hr : ‖(251 : K)‖ < 1)
    (a : Matrix (Fin 3) (Fin 3) S) (ha : IsUnit a.det) :
    ‖(M.digits a).det‖ = 1 := by
  let V := integers K
  let F := IsLocalRing.ResidueField V
  letI : CharP F 251 := residue_char K (by norm_num : Nat.Prime 251) hr
  let ρ : V →+* F := IsLocalRing.residue V
  let κ : ZMod 251 →+* F := ZMod.castHom dvd_rfl F
  have hI : (ρ M.I)^2 = -1 := by rw [← map_pow, M.I_sq, map_neg, map_one]
  let χ : S →+* F := quadraticHom κ (ρ M.I) hI
  let B : Pull.M V := a.map M.digitVal
  have hmap : B.map ρ = a.map χ := by
    ext j k
    exact M.residue_digit ρ κ hI (a j k)
  have hdR : ρ B.det = χ a.det := by
    calc
      ρ B.det = (B.map ρ).det := ρ.map_det B
      _ = (a.map χ).det := congrArg Matrix.det hmap
      _ = χ a.det := (χ.map_det a).symm
  have hunit : IsUnit (ρ B.det) := hdR.symm ▸ ha.map χ
  change ‖(B.map V.subtype).det‖ = 1
  have hdet : (B.map V.subtype).det = V.subtype B.det := (V.subtype.map_det B).symm
  rw [hdet]
  exact (norm_one_iff K B.det).mpr hunit.ne_zero

end FctCubeSeven.Smooth.OddFrame.ActualFrame

end
end

section

/-!
A finite synthetic tangent digit controls the genuine elliptic
difference at an arbitrary nonzero separation depth. The trial's
coordinates are used only as rational expressions; only the actual
anchor and unknown point furnish group elements.
-/
open scoped Classical
noncomputable section
namespace FctCubeSeven.Smooth.OddFrame.ActualFrame

open Octic Grid251 NormResidue C5.Formal ProjectionJet
open WeierstrassCurve WeierstrassCurve.Affine
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {ζ : K} {N : Pull.M K} {i : Fin 10} {D : Pull.M ℤ}
variable (M : ActualFrame (integers K) ζ N i D)

theorem tangent_fit_of_parallel
    (hr : 0 < ‖(251 : K)‖) (hr' : ‖(251 : K)‖ ≤ 1 / 4) (h₂ : ‖(2 : K)‖ = 1)
    {d : K} (hd : d ≠ 0) (hd' : ‖d‖ ≤ ‖(251 : K)‖)
    {x y u v x' y' : K} (p : (Cyclic.E K).Nonsingular x y) (q : (Cyclic.E K).Nonsingular u v)
    (hX : Parallel d (251 : K) x u x') (hY : Parallel d (251 : K) y v y')
    {P Q : Pt} {a : S}
    (hx : Match q251 M.coefficients x P.x) (hy : Match q251 M.coefficients y P.y)
    (htx : Match q251 M.coefficients x' Q.x) (hty : Match q251 M.coefficients y' Q.y)
    (ha : tangentDigit P Q = some a) :
    let T := (252 : ℕ) •
      (Point.some u v q - Point.some x y p : (Cyclic.E K).Point)
    Near ‖d‖ T ∧ ‖t T / d - (M.digitVal a : K)‖ < 1 := by
  have hr₁ : ‖(251 : K)‖ < 1 := by linarith
  letI : IsLocalHom (q251 (K := K)) := q251_local hr₁
  obtain ⟨_, _, hUnit, hTrial⟩ :=
    tangentDigit_sound M.coefficients hr hr₁.le h₂ hx hy htx hty ha
  let T := (252 : ℕ) • (Point.some u v q - Point.some x y p : (Cyclic.E K).Point)
  have hm : NormalizedJet.DigitAt d T (((252 : K)*((u-x)/(2*y)))/d) := by
    have he := NormalizedJet.affine_multiple p q 252 hd (hd'.trans hr') h₂ hX.1 hUnit hX.2.1 hY.2.1
    simp only [Nat.cast_ofNat] at he
    exact he
  have hU : ‖(252 : K)/(2*y)‖ ≤ 1 := by
    rw [norm_div, norm_mul, h₂, hUnit, mul_one, div_one]
    simpa only [Nat.cast_ofNat] using IsUltrametricDist.norm_natCast_le_one K 252
  have hId : (((252 : K)*((u-x)/(2*y)))/d) -
        (((252 : K)*(x'-x)/(2*y))/(251 : K)) =
      ((252 : K)/(2*y))*((u-x)/d-(x'-x)/(251 : K)) := by
    simp only [div_eq_mul_inv]
    ring
  have hP : ‖(((252 : K)*((u-x)/(2*y)))/d) -
      (((252 : K)*(x'-x)/(2*y))/(251 : K))‖ < 1 := by
    rw [hId, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hU).trans_lt hX.2.2.2
  have hQ : ‖(((252 : K)*(x'-x)/(2*y))/(251 : K)) - (M.digitVal a : K)‖ < 1 :=
    (M.digitVal_close hr hr₁.le hTrial).trans_lt hr₁
  change Near ‖d‖ T ∧ ‖t T / d - (M.digitVal a : K)‖ < 1
  refine ⟨hm.1, ?_⟩
  rw [← sub_add_sub_cancel (t T / d) (((252 : K)*((u-x)/(2*y)))/d),
    ← sub_add_sub_cancel (((252 : K)*((u-x)/(2*y)))/d)
      (((252 : K)*(x'-x)/(2*y))/(251 : K))]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    (max_lt (hm.2.trans_lt (hd'.trans_lt hr₁))
      ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hP hQ)))

end FctCubeSeven.Smooth.OddFrame.ActualFrame

end
end

section

/-! The three computational views are exactly the selected elliptic
projections of the actual global chart. -/
open scoped Classical
noncomputable section

namespace FctCubeSeven.Smooth.OddFrame
open Matrix Octic Octic.Flex Cyclic Cyclic.Family TripleTrace Grid251 NormResidue

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]

private theorem view_diag (η : K) (v : Pull.V K) :
    coordsTriple (diagonalM η *ᵥ v) = (η * v 0, η^4 * v 1, η^2 * v 2) := by
  rw [diagonal_vec]
  rfl

private theorem view_raw (u : K) (v : Pull.V K) :
    coordsTriple (rawM u *ᵥ v) =
      (v 0 + u * v 1 + (1 - u^2) * v 2,
        u * v 0 + (1 - u^2) * v 1 + v 2,
        (1 - u^2) * v 0 + v 1 + u * v 2) := by
  simp [coordsTriple, rawM, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem exactView_triple {ξ : K} (hξ : IsPrimitiveRoot ξ 7) (e s : Bool) (v : Pull.V K) :
    coordsTriple (GridFrames.exactView ξ e s v) = transformOver ξ e s (coordsTriple v) := by
  let η := Good.sign ξ e
  cases s
  · change coordsTriple (diagonalM η *ᵥ v) = _
    exact view_diag η v
  · let u := ξ + ξ^6
    have hu : η + η^6 = u := Good.sign_parameter e hξ.pow_eq_one
    change coordsTriple (diagonalM η *ᵥ (rawM u *ᵥ v)) =
      (η * (v 0 + (η + η^6) * v 1 + (1 - (η + η^6)^2) * v 2),
        η^4 * ((η + η^6) * v 0 + (1 - (η + η^6)^2) * v 1 + v 2),
        η^2 * ((1 - (η + η^6)^2) * v 0 + v 1 + (η + η^6) * v 2))
    rw [hu, view_diag]
    have hh := view_raw u v
    change ((rawM u *ᵥ v) 0, (rawM u *ᵥ v) 1, (rawM u *ᵥ v) 2) = _ at hh
    exact congrArg (fun x : Triple K => (η*x.1, η^4*x.2.1, η^2*x.2.2)) hh

theorem exactView_clean {ξ : K} (hξ : IsPrimitiveRoot ξ 7) (e s : Bool) {v : Pull.V K}
    (hv : Clean v) : Clean (GridFrames.exactView ξ e s v) := by
  have hw : Clean (if s then rawM (ξ + ξ^6) *ᵥ v else v) := by
    cases s
    · exact hv
    · change Clean (rawM (ξ + ξ^6) *ᵥ v)
      rw [raw_vec]
      have ht := row_parameter ξ hξ.pow_eq_one (hξ.ne_one (by decide))
      exact (klein_row _ ht _ _ _).trans (by rw [show klein (v 0) (v 1) (v 2) = 0 from hv, mul_zero])
  unfold GridFrames.exactView
  rw [diagonal_vec]
  exact (Octic.Flex.diagonal _ (Good.sign_pow e hξ.pow_eq_one) _ _ _).1.trans hw

namespace ActualFrame
variable {ζ : K} {N : Pull.M K} {i : Fin 10} {D : Pull.M ℤ}
variable (M : ActualFrame (integers K) ζ N i D)

theorem projection_matches_view [IsLocalHom (q251 (K := K))]
    {q : Pull.V ℚ} (hq : Pull.fi i q = 0) (h0 : M.raw q 0 ≠ 0)
    {v : Triple R} (hM : MatchTriple q251 M.coefficients (coordsTriple (M.chart q)) v)
    (j : Fin 3) {p : Pt} (hv : view (direction j).1 (direction j).2 v = some p) :
    MatchesPoint q251 M.coefficients (M.proj q j) p := by
  let e := (direction j).1
  let s := (direction j).2
  let y := GridFrames.exactView ((integers K).subtype M.ξ) e s (M.chart q)
  have hc : Clean y := exactView_clean M.primitive e s (M.chart_clean hq)
  have ht := transform_sound M.root_match e s hM
  rw [← exactView_triple M.primitive e s] at ht
  have hh := M.proj_chart hq h0 j
  change M.proj q j = value y at hh
  rw [hh, value_eq hc]
  exact view_sound e s hv ht hc

end ActualFrame
end FctCubeSeven.Smooth.OddFrame

end
end

section

/-!
The computed tangent column specializes to three real elliptic
differences, using one common actual depth. The auxiliary first-order
trial is not promoted to an elliptic group point.
-/
open scoped Classical
noncomputable section
namespace FctCubeSeven.Smooth.OddFrame

open Matrix Octic Octic.Flex Cyclic Cyclic.Family Grid251 NormResidue
open ProjectionJet ProjectionTransport C5.Formal

def trialSource {A : Type} [CommRing A] (p : Triple A) : Triple A :=
  let (x,y,z) := p
  (x, y + (251 : A)*(y^3+3*z^2), z - (251 : A)*(1+3*y^2*z))

def asVec {A : Type} (p : Triple A) : Pull.V A := ![p.1,p.2.1,p.2.2]

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]

private theorem first_order_pow {x : K} (h : ‖x‖ ≤ 1) (n : ℕ) : ‖x^n‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) h

theorem source_parallel {a b : Pull.V K} {d : K}
    (he : (251 : K) ≠ 0) (ha : a 0 = 1) (hb : b 0 = 1)
    (hy : ‖a 1‖ ≤ 1) (hz : ‖a 2‖ ≤ 1)
    (hyq : ‖b 1-a 1‖ ≤ ‖d‖) (hzq : ‖b 2-a 2‖ ≤ ‖d‖)
    (hY : ‖(b 1-a 1)/d-KleinJet.dz (a 1) (a 2)‖ < 1)
    (hZ : ‖(b 2-a 2)/d+KleinJet.dy (a 1) (a 2)‖ < 1) :
    PVec d (251 : K) a b (asVec (trialSource (coordsTriple a))) := by
  have h₃ : ‖(3 : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K 3
  have hdy : ‖KleinJet.dy (a 1) (a 2)‖ ≤ 1 :=
    sum norm_one.le (times (times h₃ (first_order_pow hy 2)) hz)
  have hdz : ‖KleinJet.dz (a 1) (a 2)‖ ≤ 1 :=
    sum (first_order_pow hy 3) (times h₃ (first_order_pow hz 2))
  intro j
  fin_cases j
  · change Parallel d (251 : K) (a 0) (b 0) (a 0)
    rw [ha, hb]
    exact Parallel.const d (251 : K) norm_one.le
  · let t := KleinJet.dz (a 1) (a 2)
    change Parallel d (251 : K) (a 1) (b 1) (a 1 + 251*t)
    have ht : a 1 + 251*t - a 1 = 251*t := by ring
    refine ⟨hy, hyq, ?_, ?_⟩
    · rw [ht, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hdz
    · rw [ht, mul_div_cancel_left₀ _ he]
      exact hY
  · let t := KleinJet.dy (a 1) (a 2)
    change Parallel d (251 : K) (a 2) (b 2) (a 2 - 251*t)
    have ht : a 2 - 251*t - a 2 = (251 : K)*(-t) := by ring
    refine ⟨hz, hzq, ?_, ?_⟩
    · rw [ht, norm_mul, norm_neg]
      exact mul_le_of_le_one_right (norm_nonneg _) hdy
    · rw [ht, mul_div_cancel_left₀ _ he, sub_neg_eq_add]
      exact hZ

namespace ActualFrame
variable {ζ : K} {N : Pull.M K} {i : Fin 10} {D : Pull.M ℤ}
variable (M : ActualFrame (integers K) ζ N i D)

theorem trial_match {a : Triple K} {v : Triple R} (h : MatchTriple q251 M.coefficients a v) :
    MatchTriple q251 M.coefficients (trialSource a) (trialSource v) := by
  obtain ⟨x,y,z⟩ := a
  obtain ⟨r,s,t⟩ := v
  obtain ⟨hx,hy,hz⟩ := h
  have m1 : Match q251 M.coefficients (1 : K) (1 : R) := by
    simpa only [Nat.cast_one] using Match.nat q251 M.coefficients 1
  have m3 : Match q251 M.coefficients (3 : K) (3 : R) := by
    simpa only [Nat.cast_ofNat] using Match.nat q251 M.coefficients 3
  have m251 : Match q251 M.coefficients (251 : K) (251 : R) := by
    simpa only [Nat.cast_ofNat] using Match.nat q251 M.coefficients 251
  exact ⟨hx, hy.add (m251.mul ((hy.pow 3).add (m3.mul (hz.pow 2)))),
    hz.sub (m251.mul (m1.add ((m3.mul (hy.pow 2)).mul hz)))⟩

theorem dy_unit_of_inverse {a : Triple K} {v : Triple R}
    (h : MatchTriple q251 M.coefficients a v) [IsLocalHom (q251 (K := K))] {c : R}
    (hc : unitInv (1+3*v.2.1^2*v.2.2) = some c) :
    ‖KleinJet.dy a.2.1 a.2.2‖ = 1 := by
  have hm := (Match.nat q251 M.coefficients 1).add
    (((Match.nat q251 M.coefficients 3).mul (h.2.1.pow 2)).mul h.2.2)
  have hd : Match q251 M.coefficients (KleinJet.dy a.2.1 a.2.2) (1+3*v.2.1^2*v.2.2) := by
    simpa only [KleinJet.dy, Nat.cast_one, Nat.cast_ofNat] using hm
  obtain ⟨h0, hinv⟩ := hd.inverse hc
  refine le_antisymm (match_integral_norm hd) ?_
  have he : ‖KleinJet.dy a.2.1 a.2.2 * (KleinJet.dy a.2.1 a.2.2)⁻¹‖ = 1 := by
    rw [mul_inv_cancel₀ h0, norm_one]
  rw [← he, norm_mul (KleinJet.dy a.2.1 a.2.2)]
  exact mul_le_of_le_one_right (norm_nonneg _) (match_integral_norm hinv)

theorem tangent_vector_of_disk
    (hr : 0 < ‖(251 : K)‖) (hr' : ‖(251 : K)‖ ≤ 1 / 4) (h₂ : ‖(2 : K)‖ = 1)
    {q o : Pull.V ℚ} (hq : Pull.fi i q = 0) (ho : Pull.fi i o = 0)
    (hq0 : M.raw q 0 ≠ 0) (ho0 : M.raw o 0 ≠ 0) (hne : M.chart q ≠ M.chart o)
    (hyq : ‖M.chart q 1-M.chart o 1‖ ≤ ‖(251 : K)‖)
    (hzq : ‖M.chart q 2-M.chart o 2‖ ≤ ‖(251 : K)‖)
    {v : Triple R} (hv : MatchTriple q251 M.coefficients (coordsTriple (M.chart o)) v)
    (hsmooth : ‖KleinJet.dy (M.chart o 1) (M.chart o 2)‖ = 1 ∨
      ‖KleinJet.dz (M.chart o 1) (M.chart o 2)‖ = 1)
    {w : Triple S} (hw : vectorTangent (trialSource v) v = some w) :
    ∃ d : K, d ≠ 0 ∧ ‖d‖ ≤ ‖(251 : K)‖ ∧ ∀ j : Fin 3,
      let T := (252 : ℕ) • (M.proj q j - M.proj o j)
      Near ‖d‖ T ∧ ‖t T / d - (M.digitVal (tripleAt w j) : K)‖ < 1 := by
  have hsmall : ‖(251 : K)‖ < 1 := by linarith
  have h251 : (251 : K) ≠ 0 := norm_pos_iff.mp hr
  letI : IsLocalHom (q251 (K := K)) := q251_local hsmall
  have hy : ‖M.chart o 1‖ ≤ 1 := match_integral_norm hv.2.1
  have hz : ‖M.chart o 2‖ ≤ 1 := match_integral_norm hv.2.2
  obtain ⟨d, hd, he, hd', hY, hZ⟩ :=
    M.tangent_disk hq ho hq0 ho0 hne hsmall hy hz hyq hzq hsmooth
  have htry := source_parallel h251 (M.chart_x ho0) (M.chart_x hq0) hy hz
    (by rw [he]; exact le_max_left _ _) (by rw [he]; exact le_max_right _ _) hY hZ
  obtain ⟨P,Q,hPQ⟩ := vectorTangent_certificate hw
  refine ⟨d, hd, hd', ?_⟩
  intro j
  let e := (direction j).1
  let s := (direction j).2
  let ξ := (integers K).subtype M.ξ
  let a := GridFrames.exactView ξ e s (M.chart o)
  let b := GridFrames.exactView ξ e s (M.chart q)
  let c := GridFrames.exactView ξ e s (asVec (trialSource (coordsTriple (M.chart o))))
  have hξ : ‖ξ‖ ≤ 1 := (integral_iff K ξ).mp M.ξ.2
  have hId (i j : Fin 3) : ‖(1 : Pull.M K) i j‖ ≤ 1 := by
    rw [Matrix.one_apply]
    split <;> simp
  have hPa : PVec d (251 : K) a b c := by
    simpa only [one_mulVec] using exact_view_parallel (1 : Pull.M K) hId
      h251 (hd'.trans_lt hsmall) hsmall htry ξ hξ e s
  have hta : MatchTriple q251 M.coefficients (coordsTriple a) (transform e s v) := by
    change MatchTriple q251 M.coefficients (coordsTriple (GridFrames.exactView ξ e s (M.chart o))) _
    rw [exactView_triple M.primitive e s]
    exact transform_sound M.root_match e s hv
  have htc : MatchTriple q251 M.coefficients (coordsTriple c) (transform e s (trialSource v)) := by
    change MatchTriple q251 M.coefficients
      (coordsTriple (GridFrames.exactView ξ e s (asVec (trialSource (coordsTriple (M.chart o)))))) _
    rw [exactView_triple M.primitive e s]
    exact transform_sound M.root_match e s (M.trial_match hv)
  have hAP : view e s v = some (P j) := (hPQ j).1
  have hCQ : view e s (trialSource v) = some (Q j) := (hPQ j).2.1
  obtain ⟨haU, haX, haY⟩ := view_coordinates_unit e s hAP hta
  obtain ⟨_, hcX, hcY⟩ := view_coordinates_unit e s hCQ htc
  change ‖a 0*a 1*a 2‖ = 1 at haU
  have hdR := hd'.trans_lt hsmall
  have hprod := ((hPa 0).mul (hPa 1) h251 hdR hsmall).mul (hPa 2) h251 hdR hsmall
  have hSub : ‖b 0*b 1*b 2-a 0*a 1*a 2‖ < ‖a 0*a 1*a 2‖ := by
    rw [haU]
    exact hprod.2.1.trans_lt hdR
  have hbU : ‖b 0*b 1*b 2‖ = 1 := by
    rw [← sub_add_cancel (b 0*b 1*b 2) (a 0*a 1*a 2),
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hSub.ne, max_eq_right hSub.le, haU]
  have hPx := cyclic_x (hPa 0) (hPa 1) (hPa 2) haU h251 hdR hsmall
  have hPy := cyclic_y (hPa 0) (hPa 1) (hPa 2) haU h251 hdR hsmall
  obtain ⟨p, hp⟩ := value_of_unit_chart a
    (OddFrame.exactView_clean M.primitive e s (M.chart_clean ho)) haU
  obtain ⟨r, hq'⟩ := value_of_unit_chart b
    (OddFrame.exactView_clean M.primitive e s (M.chart_clean hq)) hbU
  have ho' : M.proj o j = WeierstrassCurve.Affine.Point.some _ _ p :=
    (M.proj_chart ho ho0 j).trans hp
  have hq'' : M.proj q j = WeierstrassCurve.Affine.Point.some _ _ r :=
    (M.proj_chart hq hq0 j).trans hq'
  dsimp only
  rw [hq'', ho']
  exact M.tangent_fit_of_parallel hr hr' h₂ hd hd' p r hPx hPy haX haY hcX hcY (hPQ j).2.2

end ActualFrame
end FctCubeSeven.Smooth.OddFrame

end
end

section

/-!
The actual elliptic anchor columns inherit the digits from successful
finite calculations. Addition and integral multiples preserve these
first digits with the error estimates of the actual local group.
-/
open scoped Classical
noncomputable section

namespace FctCubeSeven.Smooth.OddFrame.ActualFrame
open Octic Grid251 NormResidue C5.Formal

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {ζ : K} {N : Pull.M K} {i : Fin 10} {D : Pull.M ℤ}
variable (M : ActualFrame (integers K) ζ N i D)

def AnchorFit (P : (Cyclic.E K).Point) (a : S) : Prop :=
  Near ‖(251 : K)‖ P ∧ ‖t P / (251 : K) - (M.digitVal a : K)‖ < 1

theorem anchor_vector_sound
    (hr : 0 < ‖(251 : K)‖) (hr' : ‖(251 : K)‖ ≤ 1 / 4) (h₂ : ‖(2 : K)‖ = 1)
    {q : Pull.V ℚ} (hq : Pull.fi i q = 0) (h0 : M.raw q 0 ≠ 0)
    {v : Triple R} (hM : MatchTriple q251 M.coefficients (coordsTriple (M.chart q)) v)
    {o u : ℕ} {w : Triple S} (hW : vectorAnchor o u v = some w) :
    ∀ j : Fin 3, M.AnchorFit ((252 : ℕ) • M.proj q j) (tripleAt w j) := by
  have hr₁ : ‖(251 : K)‖ < 1 := by linarith
  letI : IsLocalHom (q251 (K := K)) := q251_local hr₁
  obtain ⟨P, hP⟩ := vectorAnchor_certificate hW
  intro j
  have hv : view (direction j).1 (direction j).2 v = some (P j) := (hP j).1
  have hm := M.projection_matches_view hq h0 hM j hv
  obtain ⟨hNear, hErr⟩ := anchorDigit_sound M.coefficients hr hr' h₂ hm (hP j).2
  exact ⟨hNear, (M.digitVal_close hr hr₁.le hErr).trans_lt hr₁⟩

private theorem ultra_add_lt {x y : K} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖x+y‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)

private theorem ultra_sub_lt {x y : K} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖x-y‖ < 1 := by
  rw [sub_eq_add_neg]
  exact ultra_add_lt hx (by rwa [norm_neg])

private theorem error_over_prime (hr : 0 < ‖(251 : K)‖) (hr' : ‖(251 : K)‖ < 1)
    {x : K} (h : ‖x‖ ≤ ‖(251 : K)‖ ^ 5) : ‖x / (251 : K)‖ < 1 := by
  rw [norm_div, div_lt_one₀ hr]
  apply h.trans_lt
  rw [show (5 : ℕ) = 4+1 by decide, pow_succ]
  exact mul_lt_of_lt_one_left hr (pow_lt_one₀ hr.le hr' (by decide))

theorem anchor_fit_sub {P Q : (Cyclic.E K).Point} {a b : S}
    (hr : 0 < ‖(251 : K)‖) (hr' : ‖(251 : K)‖ ≤ 1 / 4)
    (hp : M.AnchorFit P a) (hq : M.AnchorFit Q b) : M.AnchorFit (P-Q) (a-b) := by
  have hr₁ : ‖(251 : K)‖ < 1 := by linarith
  refine ⟨?_, ?_⟩
  · rw [sub_eq_add_neg]
    exact (Near.plus hr hr' hp.1 hq.1.neg).1
  have hE : ‖t (P-Q) / (251 : K) - (t P / (251 : K) - t Q / (251 : K))‖ < 1 := by
    rw [← sub_div (t P) (t Q), ← sub_div]
    apply error_over_prime hr hr₁
    have he : ‖t (P + -Q) - (t P + t (-Q))‖ ≤ ‖(251 : K)‖ ^ 5 :=
      Infinitesimal.add_error hr hr' hp.1 hq.1.neg
    have htQ : t (-Q) = -t Q := neg_t Q
    rw [htQ] at he
    rw [sub_eq_add_neg P Q, sub_eq_add_neg (t P) (t Q)]
    exact he
  have hB : ‖(t P / (251 : K) - t Q / (251 : K)) -
      ((M.digitVal a : K) - (M.digitVal b : K))‖ < 1 := by
    rw [show (t P / (251 : K) - t Q / (251 : K)) -
      ((M.digitVal a : K) - (M.digitVal b : K)) =
      (t P / (251 : K) - (M.digitVal a : K)) - (t Q / (251 : K) - (M.digitVal b : K)) by ring]
    exact ultra_sub_lt hp.2 hq.2
  rw [← sub_add_sub_cancel (t (P-Q) / (251 : K)) (t P / (251 : K) - t Q / (251 : K)),
    ← sub_add_sub_cancel (t P / (251 : K) - t Q / (251 : K))
      ((M.digitVal a : K) - (M.digitVal b : K))]
  exact ultra_add_lt hE (ultra_add_lt hB (M.digitVal_sub_small hr₁ a b))

theorem anchor_fit_zsmul {P : (Cyclic.E K).Point} {a : S}
    (hr : 0 < ‖(251 : K)‖) (hr' : ‖(251 : K)‖ ≤ 1 / 4)
    (hp : M.AnchorFit P a) (k : ℤ) : M.AnchorFit (k • P) ((k : S)*a) := by
  have hr₁ : ‖(251 : K)‖ < 1 := by linarith
  obtain ⟨hn, he⟩ := Infinitesimal.zsmul_error hr hr' hp.1 k
  refine ⟨hn, ?_⟩
  have hE : ‖t (k • P) / (251 : K) - (k : K)*(t P / (251 : K))‖ < 1 := by
    rw [show t (k • P) / (251 : K) - (k : K)*(t P / (251 : K)) =
      (t (k • P) - (k : K)*t P) / (251 : K) by simp only [div_eq_mul_inv]; ring]
    exact error_over_prime hr hr₁ he
  have hB : ‖(k : K)*(t P / (251 : K)) - (k : K)*(M.digitVal a : K)‖ < 1 := by
    rw [← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one K k)).trans_lt hp.2
  rw [← sub_add_sub_cancel (t (k • P) / (251 : K)) ((k : K)*(t P / (251 : K))),
    ← sub_add_sub_cancel ((k : K)*(t P / (251 : K))) ((k : K)*(M.digitVal a : K))]
  exact ultra_add_lt hE (ultra_add_lt hB (M.digitVal_mul_int_small hr₁ k a))

end FctCubeSeven.Smooth.OddFrame.ActualFrame

end
end

section

/-! Actual main-prime projections for all three C7 marked points. -/
open scoped Classical
noncomputable section

namespace FctCubeSeven.Smooth.C7Actual
open Matrix Octic Grid251 OddFrame NormResidue

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {ζ : K} {N : Pull.M K}
variable (M : ActualFrame (integers K) ζ N 6 frame7)

theorem mark_chart_match (hr : ‖(251 : K)‖ < 1) (b : Fin 3) :
    M.raw (mark b) 0 ≠ 0 ∧
      MatchTriple q251 M.coefficients (coordsTriple (M.chart (mark b))) (normalized7 b) := by
  have hN : normalize (coordsTriple (castVec R (frame7 *ᵥ markZ b))) = some (normalized7 b) := by
    have he : coordsTriple (castVec R (frame7 *ᵥ markZ b)) = frameImage b := frame_hits b
    rw [he]
    exact normalize_marks b
  exact M.chart_match hr (markZ b) hN

theorem actual_mark_digit (hr : 0 < ‖(251 : K)‖) (hr' : ‖(251 : K)‖ ≤ 1 / 4)
    (h₂ : ‖(2 : K)‖ = 1) (b : Fin 3) (j : Fin 3) :
    M.AnchorFit ((252 : ℕ) • M.proj (mark b) j) (tripleAt (anchorDigits7 b) j) := by
  have hsmall : ‖(251 : K)‖ < 1 := by linarith
  obtain ⟨h0, hmatch⟩ := mark_chart_match M hsmall b
  exact M.anchor_vector_sound hr hr' h₂ (mark_quartic b) h0 hmatch (anchor_certificate7 b) j

def anchorColumn (b j : Fin 3) : (Cyclic.E K).Point :=
  (252 : ℕ) • (M.proj (mark b) j - M.proj (mark 0) j)

theorem actual_anchor (hr : 0 < ‖(251 : K)‖) (hr' : ‖(251 : K)‖ ≤ 1 / 4)
    (h₂ : ‖(2 : K)‖ = 1) (b j : Fin 3) :
    M.AnchorFit (anchorColumn M b j)
      (tripleAt (anchorDigits7 b) j - tripleAt (anchorDigits7 0) j) := by
  have hA := actual_mark_digit M hr hr' h₂ b j
  have hO := actual_mark_digit M hr hr' h₂ 0 j
  have hfit := M.anchor_fit_sub hr hr' hA hO
  let f : (Cyclic.E K).Point →+ (Cyclic.E K).Point := nsmulAddMonoidHom (252 : ℕ)
  change M.AnchorFit (f (M.proj (mark b) j - M.proj (mark 0) j)) _
  rw [map_sub]
  exact hfit

end FctCubeSeven.Smooth.C7Actual

end
end
