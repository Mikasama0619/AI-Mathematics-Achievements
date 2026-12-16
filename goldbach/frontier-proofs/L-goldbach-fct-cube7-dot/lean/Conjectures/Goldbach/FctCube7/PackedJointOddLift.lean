import Mathlib.Tactic.NormNum.Prime
import Conjectures.Goldbach.FctCube7.PackedJointOddBase
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Conjectures.Goldbach.FctCube7.KleinDyadic
import Conjectures.Goldbach.FctCube7.PackedJointGrid
import Mathlib.Algebra.Algebra.Hom.Rat
import Conjectures.Goldbach.FctCube7.ReductionRadical
import Mathlib.NumberTheory.Padics.Complex

section JoinSmoothOddDigitMatrix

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
  let _ : CharP F 251 := residue_char K (by norm_num : Nat.Prime 251) hr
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
  let _ : CharP F 251 := residue_char K (by norm_num : Nat.Prime 251) hr
  let ρ : V →+* F := IsLocalRing.residue V
  let κ : ZMod 251 →+* F := ZMod.castHom dvd_rfl F
  have hI : (ρ M.I)^2 = -1 := by rw [← map_pow, M.I_sq, map_neg, map_one]
  let χ : S →+* F := quadraticHom κ (ρ M.I) hI
  let B : Pull.M V := a.map M.digitVal
  have hmap : ρ.mapMatrix B = χ.mapMatrix a := by
    ext j k
    exact M.residue_digit ρ κ hI (a j k)
  have hdR : ρ B.det = χ a.det := by
    rw [ρ.map_det, hmap, ← χ.map_det]
  have hunit : IsUnit (ρ B.det) := hdR.symm ▸ ha.map χ
  change ‖(V.subtype.mapMatrix B).det‖ = 1
  rw [← V.subtype.map_det]
  exact (norm_one_iff K B.det).mpr hunit.ne_zero

end FctCubeSeven.Smooth.OddFrame.ActualFrame

end
end JoinSmoothOddDigitMatrix

section JoinSmoothOddFrameView

/-! The three computational views are exactly the selected elliptic
projections of the actual global chart. -/
open scoped Classical
noncomputable section

namespace FctCubeSeven.Smooth.OddFrame
open Matrix Octic Octic.Flex Cyclic Cyclic.Family TripleTrace Grid251 NormResidue

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]

omit [IsUltrametricDist K] [CharZero K] in
private theorem view_diag (η : K) (v : Pull.V K) :
    coordsTriple (diagonalM η *ᵥ v) = (η * v 0, η^4 * v 1, η^2 * v 2) := by
  rw [diagonal_vec]
  rfl

omit [IsUltrametricDist K] [CharZero K] in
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
    exact congrArg (fun p : Triple K => (η*p.1, η^4*p.2.1, η^2*p.2.2)) (view_raw u v)

omit [IsUltrametricDist K] [CharZero K] in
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
end JoinSmoothOddFrameView

section JoinSmoothGridDigitTransfer

/-!
A modular checked digit lifts to the correct normalized first digit
in the actual normed field. In particular a finite quantity divisible
by 251, interpreted modulo 251², is small at the 251 radius, not just
smaller than one.
-/
noncomputable section

namespace FctCubeSeven.Smooth.Grid251

open C5.Formal NormResidue

variable {L : Type} [NormedField L] [IsUltrametricDist L]

abbrev quotMap : (integers L) →+* ModSquare L 251 :=
  Ideal.Quotient.mk (squareIdeal L 251)

theorem digit_lifts (F : R →+* ModSquare L 251) (hr : 0 < ‖(251 : L)‖)
    {x : L} {a : R} {b : S} (h : Match quotMap F x a) (hd : digit a = some b) :
    ∃ u : integers L, quotMap u = F (liftDigit b) ∧
      ‖x / (251 : L) - (u : L)‖ ≤ ‖(251 : L)‖ := by
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (F (liftDigit b))
  obtain ⟨z, rfl, hz⟩ := h
  have hEq : quotMap z = quotMap (251 * u) := by
    rw [hz, digit_sound hd, map_mul, map_mul, map_ofNat, map_ofNat, hu]
  have hdis := (modSquare_eq_iff L hr z (251 * u)).mp hEq
  change ‖(z : L) - 251 * (u : L)‖ ≤ ‖(251 : L)‖ ^ 2 at hdis
  refine ⟨u, hu, ?_⟩
  change ‖(z : L) / (251 : L) - (u : L)‖ ≤ ‖(251 : L)‖
  rw [show (z : L) / (251 : L) - (u : L) = (z - 251 * (u : L)) / 251 by
      field_simp [norm_pos_iff.mp hr],
    norm_div, div_le_iff₀ hr, ← sq]
  exact hdis

/-- The two reduction conditions in an opposite-reduction secant give
distances at most the actual 251 radius when the affine points match
the verified coordinates modulo 251². -/
theorem small_of_zero_residue (F : R →+* ModSquare L 251)
    (hr : 0 < ‖(251 : L)‖) (hr' : ‖(251 : L)‖ ≤ 1)
    {x : L} {a : R} (h : Match quotMap F x a) (hR : R251 a = 0) :
    ‖x‖ ≤ ‖(251 : L)‖ := by
  have hd : digit a =
      some ⟨((a.re.val / 251 : ℕ) : ZMod 251), ((a.im.val / 251 : ℕ) : ZMod 251)⟩ := by
    simp only [digit, hR, ite_true]
  obtain ⟨u, _, hu⟩ := digit_lifts F hr h hd
  have hX : ‖x / (251 : L)‖ ≤ 1 := by
    rw [← sub_add_cancel (x / (251 : L)) (u : L)]
    exact sum (hu.trans hr') ((integral_iff L (u : L)).mp u.2)
  rwa [norm_div, div_le_one₀ hr] at hX

/-- A genuine analytic estimate of precision 251² may replace the
finite matched expression without changing its normalized digit. -/
theorem approximate_digit (F : R →+* ModSquare L 251) (hr : 0 < ‖(251 : L)‖)
    {x y : L} {a : R} {b : S} (h : Match quotMap F x a) (hd : digit a = some b)
    (he : ‖y - x‖ ≤ ‖(251 : L)‖ ^ 2) :
    ∃ u : integers L, quotMap u = F (liftDigit b) ∧
      ‖y / (251 : L) - (u : L)‖ ≤ ‖(251 : L)‖ := by
  obtain ⟨u, hu, hxu⟩ := digit_lifts F hr h hd
  refine ⟨u, hu, ?_⟩
  have hyx : ‖(y - x) / (251 : L)‖ ≤ ‖(251 : L)‖ := by
    rwa [norm_div, div_le_iff₀ hr, ← sq]
  rw [← sub_add_sub_cancel (y / (251 : L)) (x / (251 : L)) (u : L), ← sub_div]
  exact sum hyx hxu

end FctCubeSeven.Smooth.Grid251

end
end JoinSmoothGridDigitTransfer

section JoinSmoothSecant

/-!
Transport the final step of a short affine addition certificate into
the infinity-chart digit. The two points at the final addition have
opposite reduction and unit ordinates.
-/
noncomputable section

namespace FctCubeSeven.Smooth.Secant

open WeierstrassCurve WeierstrassCurve.Affine C5.Formal

variable {L : Type} [NormedField L] [IsUltrametricDist L] [DecidableEq L]
variable {r : ℝ}

private theorem fifth_le_square (hr : 0 < r) (hr' : r ≤ 1 / 4) : r ^ 5 ≤ r ^ 2 :=
  pow_le_pow_of_le_one hr.le (by linarith) (by decide)

/-- The infinity digit of a multiple at an opposite-reduction secant
is fixed by the affine horizontal difference with the negative point. -/
theorem last_secant_digit {x y u v : L} (p : (E L).Nonsingular x y)
    (q : (E L).Nonsingular u v) (n k : ℕ)
    (hn : (.some u v q : (E L).Point) = n • (.some x y p : (E L).Point))
    (hr : 0 < r) (hr' : r ≤ 1 / 4) (h₂ : ‖(2 : L)‖ = 1)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ = 1) (hu : ‖u - x‖ ≤ r) (hv : ‖v + y‖ ≤ r) :
    let T : (E L).Point := ((n + 1) * k) • (.some x y p : (E L).Point)
    Near r T ∧ ‖t T - (k : L) * ((u - x) / (2 * (-y)))‖ ≤ r ^ 2 := by
  have ep : (E L).negY x y = -y := by simp only [negY, zero_mul, sub_zero]
  have p' : (E L).Nonsingular x (-y) := by rw [← ep]; exact (nonsingular_neg ..).mpr p
  have hneg : (.some x (-y) p' : (E L).Point) = -(.some x y p : (E L).Point) := by
    rw [Point.neg_some, Point.some.injEq]
    exact ⟨rfl, ep.symm⟩
  have ht : (.some u v q : (E L).Point) - .some x (-y) p' =
      (n + 1) • (.some x y p : (E L).Point) := by
    rw [hneg, sub_neg_eq_add, hn, succ_nsmul]
  have hny : ‖(-y)‖ = 1 := by rwa [norm_neg]
  have hnv : ‖v - (-y)‖ ≤ r := by rwa [sub_neg_eq_add]
  obtain ⟨hN, hE⟩ := AffineJet.affine_difference p' q hr hr' h₂ hx hny hu hnv
  rw [ht] at hN hE
  let S : (E L).Point := (n + 1) • (.some x y p : (E L).Point)
  change Near r S at hN
  change ‖t S - (u - x) / (2 * (-y))‖ ≤ r ^ 2 at hE
  dsimp only
  rw [mul_nsmul]
  change Near r (k • S) ∧ ‖t (k • S) - (k : L) * ((u - x) / (2 * (-y)))‖ ≤ r ^ 2
  obtain ⟨hK, hK'⟩ := Infinitesimal.nsmul_error hr hr' hN k
  refine ⟨hK, ?_⟩
  rw [← sub_add_sub_cancel (t (k • S)) ((k : L) * t S),
    ← mul_sub]
  exact sum (hK'.trans (fifth_le_square hr hr'))
    (times (IsUltrametricDist.norm_natCast_le_one L k) hE)

/-- Independently certified digits can be subtracted and multiplied
by integers, without leaving the precision of the certificates. -/
theorem linear_digit {P Q : (E L).Point} {a b : L}
    (hr : 0 < r) (hr' : r ≤ 1 / 4) (hp : Near r P) (hq : Near r Q)
    (ha : ‖t P - a‖ ≤ r ^ 2) (hb : ‖t Q - b‖ ≤ r ^ 2) (m n : ℤ) :
    Near r (m • P + n • Q) ∧
      ‖t (m • P + n • Q) - ((m : L) * a + (n : L) * b)‖ ≤ r ^ 2 := by
  have hR := fifth_le_square hr hr'
  obtain ⟨hP, hP'⟩ := Infinitesimal.zsmul_error hr hr' hp m
  obtain ⟨hQ, hQ'⟩ := Infinitesimal.zsmul_error hr hr' hq n
  have hP'' : ‖t (m • P) - (m : L) * a‖ ≤ r ^ 2 := by
    rw [← sub_add_sub_cancel (t (m • P)) ((m : L) * t P), ← mul_sub]
    exact sum (hP'.trans hR) (times (IsUltrametricDist.norm_intCast_le_one L m) ha)
  have hQ'' : ‖t (n • Q) - (n : L) * b‖ ≤ r ^ 2 := by
    rw [← sub_add_sub_cancel (t (n • Q)) ((n : L) * t Q), ← mul_sub]
    exact sum (hQ'.trans hR) (times (IsUltrametricDist.norm_intCast_le_one L n) hb)
  refine ⟨(Near.plus hr hr' hP hQ).1, ?_⟩
  have hE := (Infinitesimal.add_error hr hr' hP hQ).trans hR
  calc
    _ = ‖(t (m • P + n • Q) - (t (m • P) + t (n • Q))) +
        ((t (m • P) - (m : L) * a) + (t (n • Q) - (n : L) * b))‖ := by congr 1; ring
    _ ≤ _ := sum hE (sum hP'' hQ'')

end FctCubeSeven.Smooth.Secant

end
end JoinSmoothSecant

section JoinSmoothGridAnchorSound

/-!
Soundness of the final opposite-reduction secant and finite tangent
quotient for an actual 251-adic model with matched affine coordinates.
-/
noncomputable section

namespace FctCubeSeven.Smooth.Grid251

open WeierstrassCurve WeierstrassCurve.Affine C5.Formal NormResidue

def ladderIndex (o : ℕ) : ℕ := (ordBits o).foldl (fun a b => 2 * a + if b then 1 else 0) 1

private theorem anchor_payload {o : ℕ} {P : Pt} {a : S} (h : anchorDigit o P = some a) :
    ladderIndex o + 1 = o ∧ 252 % o = 0 ∧ ∃ (Q : Pt) (v : R),
      ladder P (ordBits o) P = some Q ∧
      R251 (Q.x - P.x) = 0 ∧ R251 (Q.y + P.y) = 0 ∧
      unitInv (2 * (-P.y)) = some v ∧
      digit ((252 / o : ℕ) * ((Q.x - P.x) * v)) = some a := by
  let f (Q : Pt) : Option S :=
    if R251 (Q.x - P.x) ≠ 0 ∨ R251 (Q.y + P.y) ≠ 0 then none
    else (unitInv (2 * (-P.y))).bind fun v => digit ((252 / o : ℕ) * ((Q.x - P.x) * v))
  change (if ladderIndex o + 1 ≠ o ∨ 252 % o ≠ 0 then none
    else (ladder P (ordBits o) P).bind f) = some a at h
  by_cases hn : ladderIndex o + 1 ≠ o ∨ 252 % o ≠ 0
  · rw [ite_eq_left hn] at h
    contradiction
  · rw [ite_eq_right hn] at h
    have hN := not_or.mp hn
    cases hQ : ladder P (ordBits o) P with
    | none => rw [hQ, Option.bind_none] at h; contradiction
    | some Q =>
      rw [hQ, Option.bind_some] at h
      change (if R251 (Q.x - P.x) ≠ 0 ∨ R251 (Q.y + P.y) ≠ 0 then none
        else (unitInv (2 * (-P.y))).bind
          (fun v => digit ((252 / o : ℕ) * ((Q.x - P.x) * v)))) = some a at h
      by_cases hq : R251 (Q.x - P.x) ≠ 0 ∨ R251 (Q.y + P.y) ≠ 0
      · rw [ite_eq_left hq] at h
        contradiction
      · rw [ite_eq_right hq] at h
        have hClose := not_or.mp hq
        cases hv : unitInv (2 * (-P.y)) with
        | none => rw [hv, Option.bind_none] at h; contradiction
        | some v =>
          rw [hv, Option.bind_some] at h
          refine ⟨not_not.mp hN.1, not_not.mp hN.2, Q, v, ?_,
            not_not.mp hClose.1, not_not.mp hClose.2, ?_, h⟩
          · rfl
          · rfl

variable {L : Type} [NormedField L] [IsUltrametricDist L]

private theorem match_norm_le {F : R →+* ModSquare L 251} {x : L} {b : R}
    (hx : Match quotMap F x b) : ‖x‖ ≤ 1 := by
  obtain ⟨u, rfl, _⟩ := hx
  exact (integral_iff L (u : L)).mp u.2

private theorem match_norm_unit [IsLocalHom (quotMap (L:=L))] {F : R →+* ModSquare L 251}
    {x : L} {a b : R} (hx : Match quotMap F x a) (h : unitInv a = some b) :
    ‖x‖ = 1 := by
  obtain ⟨h₀, hinv⟩ := hx.inverse h
  refine le_antisymm (match_norm_le hx) ?_
  have he : ‖x * x⁻¹‖ = 1 := by rw [mul_inv_cancel₀ h₀, norm_one]
  rw [← he, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (match_norm_le hinv)

theorem anchorDigit_sound [DecidableEq L] [IsLocalHom (quotMap (L:=L))]
    (F : R →+* ModSquare L 251) (hr : 0 < ‖(251 : L)‖) (hr' : ‖(251 : L)‖ ≤ 1 / 4)
    (h₂ : ‖(2 : L)‖ = 1) {o : ℕ} {P : Pt} {p : (E L).Point} {a : S}
    (hP : MatchesPoint quotMap F p P) (ha : anchorDigit o P = some a) :
    Near ‖(251 : L)‖ ((252 : ℕ) • p) ∧
      ∃ u : integers L, quotMap u = F (liftDigit a) ∧
        ‖t ((252 : ℕ) • p) / (251 : L) - (u : L)‖ ≤ ‖(251 : L)‖ := by
  obtain ⟨ho, hrem, Q, v, hQ, hqx, hqy, hinv, hd⟩ := anchor_payload ha
  have hM := ladder_sound (ordBits o) 1 hQ hP (by simpa only [one_nsmul] using hP)
  change MatchesPoint quotMap F ((ladderIndex o) • p) Q at hM
  obtain ⟨x, y, p₀, hp, hx, hy⟩ := hP
  obtain ⟨u, w, q₀, hq, hu, hw⟩ := hM
  rw [hp] at hq
  have hr₁ : ‖(251 : L)‖ ≤ 1 := by linarith
  have hdiff := small_of_zero_residue F hr hr₁ (hu.sub hx) hqx
  have hopp := small_of_zero_residue F hr hr₁ (hw.add hy) hqy
  have hny : Match quotMap F (-y) (-P.y) := by
    simpa only [Nat.cast_zero, zero_sub] using (Match.nat quotMap F 0).sub hy
  have hm₂ : Match quotMap F (2 : L) (2 : R) := by
    simpa only [Nat.cast_ofNat] using Match.nat quotMap F 2
  have hden := hm₂.mul hny
  have hUnit := match_norm_unit hden hinv
  rw [norm_mul, h₂, one_mul, norm_neg] at hUnit
  have hmult : (ladderIndex o + 1) * (252 / o) = 252 := by
    rw [ho]
    exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hrem)
  have hAn := Secant.last_secant_digit p₀ q₀ (ladderIndex o) (252 / o) hq.symm
    hr hr' h₂ (match_norm_le hx) hUnit hdiff hopp
  dsimp only at hAn
  rw [hmult, ← hp] at hAn
  have hExpr := (Match.nat quotMap F (252 / o)).mul ((hu.sub hx).mul (hden.inverse hinv).2)
  rw [← div_eq_mul_inv] at hExpr
  exact ⟨hAn.1, approximate_digit F hr hExpr hd hAn.2⟩

private theorem tangent_payload {P Q : Pt} {a : S} (h : tangentDigit P Q = some a) :
    R251 (Q.x - P.x) = 0 ∧ R251 (Q.y - P.y) = 0 ∧ ∃ v : R,
      unitInv (2 * P.y) = some v ∧ digit (252 * (Q.x - P.x) * v) = some a := by
  change (if R251 (Q.x - P.x) ≠ 0 ∨ R251 (Q.y - P.y) ≠ 0 then none
    else (unitInv (2 * P.y)).bind (fun v => digit (252 * (Q.x - P.x) * v))) = some a at h
  by_cases hq : R251 (Q.x - P.x) ≠ 0 ∨ R251 (Q.y - P.y) ≠ 0
  · rw [ite_eq_left hq] at h
    contradiction
  · rw [ite_eq_right hq] at h
    have hClose := not_or.mp hq
    cases hv : unitInv (2 * P.y) with
    | none => rw [hv, Option.bind_none] at h; contradiction
    | some v =>
      rw [hv, Option.bind_some] at h
      refine ⟨not_not.mp hClose.1, not_not.mp hClose.2, v, ?_, h⟩
      rfl

theorem tangentDigit_sound [IsLocalHom (quotMap (L:=L))]
    (F : R →+* ModSquare L 251) (hr : 0 < ‖(251 : L)‖) (hr' : ‖(251 : L)‖ ≤ 1)
    (h₂ : ‖(2 : L)‖ = 1) {P Q : Pt} {x y u w : L} {a : S}
    (hx : Match quotMap F x P.x) (hy : Match quotMap F y P.y)
    (hu : Match quotMap F u Q.x) (hw : Match quotMap F w Q.y)
    (ha : tangentDigit P Q = some a) :
    ‖u - x‖ ≤ ‖(251 : L)‖ ∧ ‖w - y‖ ≤ ‖(251 : L)‖ ∧ ‖y‖ = 1 ∧
      ∃ z : integers L, quotMap z = F (liftDigit a) ∧
        ‖(252 * (u - x) / (2 * y)) / (251 : L) - (z : L)‖ ≤ ‖(251 : L)‖ := by
  obtain ⟨hxz, hyz, v, hv, hd⟩ := tangent_payload ha
  have hm₂ : Match quotMap F (2 : L) (2 : R) := by
    simpa only [Nat.cast_ofNat] using Match.nat quotMap F 2
  have hden := hm₂.mul hy
  have hUnit := match_norm_unit hden hv
  rw [norm_mul, h₂, one_mul] at hUnit
  have hm₂₅₂ : Match quotMap F (252 : L) (252 : R) := by
    simpa only [Nat.cast_ofNat] using Match.nat quotMap F 252
  have hExpr := (hm₂₅₂.mul (hu.sub hx)).mul (hden.inverse hv).2
  rw [← div_eq_mul_inv] at hExpr
  exact ⟨small_of_zero_residue F hr hr' (hu.sub hx) hxz,
    small_of_zero_residue F hr hr' (hw.sub hy) hyz, hUnit, digit_lifts F hr hExpr hd⟩

end FctCubeSeven.Smooth.Grid251

end
end JoinSmoothGridAnchorSound

section JoinSmoothOddAnchorColumns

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
  let _ : IsLocalHom (q251 (K := K)) := q251_local hr₁
  obtain ⟨P, hP⟩ := vectorAnchor_certificate hW
  intro j
  have hv : view (direction j).1 (direction j).2 v = some (P j) := (hP j).1
  have hm := M.projection_matches_view hq h0 hM j hv
  obtain ⟨hNear, hErr⟩ := anchorDigit_sound M.coefficients hr hr' h₂ hm (hP j).2
  exact ⟨hNear, (M.digitVal_close hr hr₁.le hErr).trans_lt hr₁⟩

omit [CharZero K] in
private theorem ultra_add_lt {x y : K} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖x+y‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)

omit [CharZero K] in
private theorem ultra_sub_lt {x y : K} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖x-y‖ < 1 := by
  rw [sub_eq_add_neg]
  exact ultra_add_lt hx (by rwa [norm_neg])

omit [IsUltrametricDist K] [CharZero K] in
private theorem error_over_prime (hr : 0 < ‖(251 : K)‖) (hr' : ‖(251 : K)‖ < 1)
    {x : K} (h : ‖x‖ ≤ ‖(251 : K)‖ ^ 5) : ‖x / (251 : K)‖ < 1 := by
  rw [norm_div, div_lt_one₀ hr]
  apply h.trans_lt
  rw [show (5 : ℕ) = 4+1 by decide, pow_succ]
  exact mul_lt_of_lt_one_left hr (pow_lt_one₀ hr.le hr' (by decide))

theorem anchor_fit_sub {P Q : (C5.Formal.E K).Point} {a b : S}
    (hr : 0 < ‖(251 : K)‖) (hr' : ‖(251 : K)‖ ≤ 1 / 4)
    (hp : M.AnchorFit P a) (hq : M.AnchorFit Q b) : M.AnchorFit (P-Q) (a-b) := by
  have hr₁ : ‖(251 : K)‖ < 1 := by linarith
  refine ⟨by rw [sub_eq_add_neg]; exact (Near.plus hr hr' hp.1 hq.1.neg).1, ?_⟩
  have hE : ‖t (P-Q) / (251 : K) - (t P / (251 : K) - t Q / (251 : K))‖ < 1 := by
    rw [← sub_div (t P) (t Q), ← sub_div]
    apply error_over_prime hr hr₁
    rw [sub_eq_add_neg P Q, sub_eq_add_neg (t P) (t Q), ← neg_t Q]
    exact Infinitesimal.add_error hr hr' hp.1 hq.1.neg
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
end JoinSmoothOddAnchorColumns

section JoinSmoothOddDisk

/-!
A genuinely different point in an exact normalized Klein disk gives
a nonzero separation scale and the actual congruent tangent
direction, at every depth. No finiteness of the disk is used.
-/
noncomputable section

namespace FctCubeSeven.Smooth.OddFrame.ActualFrame

open Matrix Octic Octic.Flex Cyclic Cyclic.Family

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {V : ValuationSubring K} {ζ : K} {N : Pull.M K} {i : Fin 10} {D : Pull.M ℤ}
variable (M : ActualFrame V ζ N i D)

omit [IsUltrametricDist K] in
theorem chart_equation {q : Pull.V ℚ} (hq : Pull.fi i q = 0) (h0 : M.raw q 0 ≠ 0) :
    KleinJet.f (M.chart q 1) (M.chart q 2) = 0 := by
  have h := M.chart_clean hq
  change (M.chart q 0) ^ 3 * M.chart q 1 + (M.chart q 1) ^ 3 * M.chart q 2 +
    (M.chart q 2) ^ 3 * M.chart q 0 = 0 at h
  rw [M.chart_x h0, one_pow, one_mul, mul_one] at h
  exact h

theorem tangent_disk {q o : Pull.V ℚ} (hq : Pull.fi i q = 0) (ho : Pull.fi i o = 0)
    (hq0 : M.raw q 0 ≠ 0) (ho0 : M.raw o 0 ≠ 0) (hneq : M.chart q ≠ M.chart o)
    (h251 : ‖(251 : K)‖ < 1) (hy : ‖M.chart o 1‖ ≤ 1) (hz : ‖M.chart o 2‖ ≤ 1)
    (hyq : ‖M.chart q 1 - M.chart o 1‖ ≤ ‖(251 : K)‖)
    (hzq : ‖M.chart q 2 - M.chart o 2‖ ≤ ‖(251 : K)‖)
    (hsmooth : ‖KleinJet.dy (M.chart o 1) (M.chart o 2)‖ = 1 ∨
      ‖KleinJet.dz (M.chart o 1) (M.chart o 2)‖ = 1) :
    ∃ d : K, d ≠ 0 ∧
      ‖d‖ = max ‖M.chart q 1 - M.chart o 1‖ ‖M.chart q 2 - M.chart o 2‖ ∧
      ‖d‖ ≤ ‖(251 : K)‖ ∧
      ‖(M.chart q 1 - M.chart o 1) / d - KleinJet.dz (M.chart o 1) (M.chart o 2)‖ < 1 ∧
      ‖(M.chart q 2 - M.chart o 2) / d + KleinJet.dy (M.chart o 1) (M.chart o 2)‖ < 1 := by
  let r := max ‖M.chart q 1 - M.chart o 1‖ ‖M.chart q 2 - M.chart o 2‖
  have h₁ : ‖M.chart q 1 - M.chart o 1‖ ≤ r := le_max_left _ _
  have h₂ : ‖M.chart q 2 - M.chart o 2‖ ≤ r := le_max_right _ _
  have hr : 0 < r := by
    by_contra! h
    apply hneq
    have e₁ := norm_eq_zero.mp (le_antisymm (h₁.trans h) (norm_nonneg _))
    have e₂ := norm_eq_zero.mp (le_antisymm (h₂.trans h) (norm_nonneg _))
    funext j
    fin_cases j
    · exact (M.chart_x hq0).trans (M.chart_x ho0).symm
    · exact sub_eq_zero.mp e₁
    · exact sub_eq_zero.mp e₂
  have hr' : r ≤ ‖(251 : K)‖ := max_le hyq hzq
  obtain ⟨d, hd, hd', hdy, hdz⟩ := KleinJet.tangent (M.chart_equation ho ho0)
    (M.chart_equation hq hq0) hy hz hr (hr'.trans_lt h251) (rfl : r = _) hsmooth
  exact ⟨d, hd, hd', hd'.trans_le hr', hdy, hdz⟩

end FctCubeSeven.Smooth.OddFrame.ActualFrame

end
end JoinSmoothOddDisk

section JoinSmoothSyntheticView

/-!
The affine formula of a successful finite view also matches a synthetic
tangent trial in the actual field. That trial is on the curve modulo
251², and need not be an exact point of the curve over the field.
Only its rational formulas are used here, not a group element.
-/
noncomputable section
namespace FctCubeSeven.Smooth.Grid251

variable {L : Type} [Field L] {T : Type*} [CommRing T]
    {V : ValuationSubring L} {φ : V →+* T} {F : R →+* T}

theorem view_coordinates_sound (e s : Bool) {a : Triple R} {b : Pt} {p : Triple L}
    (h : view e s a = some b) (hp : MatchTriple φ F p (transform e s a))
    [IsLocalHom φ] :
    p.1 * p.2.1 * p.2.2 ≠ 0 ∧
      (∃ u v : R, Match φ F (p.1*p.2.1*p.2.2) u ∧
        Match φ F ((p.1*p.2.1*p.2.2)⁻¹) v) ∧
      Match φ F (Cyclic.X p.1 p.2.1 p.2.2) b.x ∧
      Match φ F (Cyclic.Y p.1 p.2.1 p.2.2) b.y := by
  obtain ⟨g,hg,hb⟩ := view_payload e s h
  obtain ⟨x, y, z⟩ := p
  generalize ha : transform e s a = q at hp
  rw [ha] at hg hb
  obtain ⟨r,t,u⟩ := q
  obtain ⟨hx,hy,hz⟩ := hp
  have hT := (hx.mul hy).mul hz
  have hInv := hT.inverse hg
  let U := r ^ 2 * t + t ^ 2 * u + u ^ 2 * r + r * t * u
  let D := r * t ^ 2 + t * u ^ 2 + u * r ^ 2
  let W₀ := -3 * U + 2 * D + 4 * (r * t * u)
  let S : Pt := ⟨7 - 4 * U * g, 4 * W₀ * g⟩
  have hS : S = b := hb
  have hU : Match φ F (Cyclic.U x y z) U :=
    (((hx.pow 2).mul hy).add ((hy.pow 2).mul hz)).add ((hz.pow 2).mul hx) |>.add hT
  have hD : Match φ F (Cyclic.V x y z) D :=
    (hx.mul (hy.pow 2)).add (hy.mul (hz.pow 2)) |>.add (hz.mul (hx.pow 2))
  have hm2 : Match φ F (2 : L) (2 : R) := by
    simpa only [Nat.cast_ofNat] using Match.nat φ F 2
  have hm3 : Match φ F (-3 : L) (-3 : R) := by
    simpa only [Nat.cast_zero, Nat.cast_ofNat, zero_sub] using (Match.nat φ F 0).sub (Match.nat φ F 3)
  have hm4 : Match φ F (4 : L) (4 : R) := by
    simpa only [Nat.cast_ofNat] using Match.nat φ F 4
  have hm7 : Match φ F (7 : L) (7 : R) := by
    simpa only [Nat.cast_ofNat] using Match.nat φ F 7
  have hW : Match φ F (Cyclic.W x y z) W₀ := by
    simpa only [Cyclic.W, W₀, mul_assoc] using ((hm3.mul hU).add (hm2.mul hD)).add (hm4.mul hT)
  have hX : Match φ F (Cyclic.X x y z) S.x := by
    simpa only [Cyclic.X, div_eq_mul_inv] using
      hm7.sub ((hm4.mul hU).mul hInv.2)
  have hY : Match φ F (Cyclic.Y x y z) S.y := by
    simpa only [Cyclic.Y, div_eq_mul_inv] using (hm4.mul hW).mul hInv.2
  rw [← hS]
  exact ⟨hInv.1, ⟨_, g, hT, hInv.2⟩, hX, hY⟩



variable {K : Type} [NormedField K] [IsUltrametricDist K]
    {T' : Type*} [CommRing T'] {φ' : (NormResidue.integers K) →+* T'}
    {F' : R →+* T'}

theorem match_integral_norm {x : K} {a : R} (hx : Match φ' F' x a) : ‖x‖ ≤ 1 := by
  obtain ⟨u, rfl, _⟩ := hx
  exact (NormResidue.integral_iff K (u : K)).mp u.2

theorem view_coordinates_unit (e s : Bool) {a : Triple R} {b : Pt} {p : Triple K}
    (h : view e s a = some b) (hp : MatchTriple φ' F' p (transform e s a))
    [IsLocalHom φ'] :
    ‖p.1*p.2.1*p.2.2‖ = 1 ∧
      Match φ' F' (Cyclic.X p.1 p.2.1 p.2.2) b.x ∧
      Match φ' F' (Cyclic.Y p.1 p.2.1 p.2.2) b.y := by
  obtain ⟨h0, ⟨u, v, hu, hv⟩, hx, hy⟩ := view_coordinates_sound e s h hp
  refine ⟨le_antisymm (match_integral_norm hu) ?_, hx, hy⟩
  have he : ‖(p.1*p.2.1*p.2.2) * (p.1*p.2.1*p.2.2)⁻¹‖ = 1 := by rw [mul_inv_cancel₀ h0, norm_one]
  rw [← he, norm_mul (p.1*p.2.1*p.2.2)]
  exact mul_le_of_le_one_right (norm_nonneg _) (match_integral_norm hv)

end FctCubeSeven.Smooth.Grid251

end
end JoinSmoothSyntheticView

section JoinSmoothProjectionJet

/-!
Compare two first-order directions of potentially different depths.
Arithmetic in a unit-denominator chart preserves their agreement.
Thus the 251² check can be compared with an arbitrary separating
depth without treating the unknown point's depth as discrete.
-/
noncomputable section

namespace FctCubeSeven.Smooth.ProjectionJet

open C5.Formal

variable {L : Type} [NormedField L] [IsUltrametricDist L]
variable {d e x y z u v w : L}

def Parallel (d e x y z : L) : Prop :=
  ‖x‖ ≤ 1 ∧ ‖y - x‖ ≤ ‖d‖ ∧ ‖z - x‖ ≤ ‖e‖ ∧
    ‖(y - x) / d - (z - x) / e‖ < 1

namespace Parallel

theorem const (d e : L) {x : L} (hx : ‖x‖ ≤ 1) : Parallel d e x x x := by
  exact ⟨hx, by simpa only [sub_self, norm_zero] using norm_nonneg d,
    by simpa only [sub_self, norm_zero] using norm_nonneg e, by simp⟩

private theorem norm_add_lt {a b : L} {r : ℝ} (ha : ‖a‖ < r) (hb : ‖b‖ < r) :
    ‖a + b‖ < r :=
  (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)

private theorem norm_sub_lt {a b : L} {r : ℝ} (ha : ‖a‖ < r) (hb : ‖b‖ < r) :
    ‖a - b‖ < r := by
  rw [sub_eq_add_neg]
  exact norm_add_lt ha (by rwa [norm_neg])

private theorem norm_perturb_le {a b d : L} (ha : ‖a‖ ≤ 1) (h : ‖b - a‖ ≤ ‖d‖)
    (hd : ‖d‖ < 1) : ‖b‖ ≤ 1 := by
  rw [← sub_add_cancel b a]
  exact sum (h.trans hd.le) ha

private theorem norm_perturb_eq {a b d : L} (ha : ‖a‖ = 1) (h : ‖b - a‖ ≤ ‖d‖)
    (hd : ‖d‖ < 1) : ‖b‖ = 1 := by
  have hh : ‖b - a‖ < ‖a‖ := by rw [ha]; exact h.trans_lt hd
  rw [← sub_add_cancel b a,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hh.ne, max_eq_right hh.le, ha]

theorem add (h : Parallel d e x y z) (g : Parallel d e u v w) :
    Parallel d e (x + u) (y + v) (z + w) := by
  refine ⟨sum h.1 g.1, ?_, ?_, ?_⟩
  · rw [show y + v - (x + u) = (y - x) + (v - u) by ring]
    exact sum h.2.1 g.2.1
  · rw [show z + w - (x + u) = (z - x) + (w - u) by ring]
    exact sum h.2.2.1 g.2.2.1
  · rw [show (y + v - (x + u)) / d - (z + w - (x + u)) / e =
      ((y - x) / d - (z - x) / e) + ((v - u) / d - (w - u) / e) by
      simp only [div_eq_mul_inv]; ring]
    exact norm_add_lt h.2.2.2 g.2.2.2

theorem neg (h : Parallel d e x y z) : Parallel d e (-x) (-y) (-z) := by
  have he (a b : L) : -a - -b = -(a - b) := by ring
  refine ⟨by rw [norm_neg]; exact h.1, by rw [he, norm_neg]; exact h.2.1,
    by rw [he, norm_neg]; exact h.2.2.1, ?_⟩
  rw [he, he, neg_div, neg_div, he, norm_neg]
  exact h.2.2.2

theorem sub (h : Parallel d e x y z) (g : Parallel d e u v w) :
    Parallel d e (x - u) (y - v) (z - w) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem mul (h : Parallel d e x y z) (g : Parallel d e u v w) (he : e ≠ 0)
    (hd₁ : ‖d‖ < 1) (he₁ : ‖e‖ < 1) :
    Parallel d e (x * u) (y * v) (z * w) := by
  have hv := norm_perturb_le g.1 g.2.1 hd₁
  have hw := norm_perturb_le g.1 g.2.2.1 he₁
  refine ⟨times h.1 g.1, ?_, ?_, ?_⟩
  · rw [show y * v - x * u = v * (y - x) + x * (v - u) by ring]
    exact sum (times hv h.2.1) (times h.1 g.2.1)
  · rw [show z * w - x * u = w * (z - x) + x * (w - u) by ring]
    exact sum (times hw h.2.2.1) (times h.1 g.2.2.1)
  · have hZ : ‖(z - x) / e‖ ≤ 1 := by
      rw [norm_div, div_le_one₀ (norm_pos_iff.mpr he)]
      exact h.2.2.1
    have hVW : ‖v - w‖ < 1 := by
      rw [show v - w = (v - u) - (w - u) by ring]
      exact norm_sub_lt (g.2.1.trans_lt hd₁) (g.2.2.1.trans_lt he₁)
    rw [show (y * v - x * u) / d - (z * w - x * u) / e =
      v * ((y - x) / d - (z - x) / e) + ((z - x) / e) * (v - w) +
        x * ((v - u) / d - (w - u) / e) by simp only [div_eq_mul_inv]; ring]
    exact norm_add_lt (norm_add_lt ((times hv le_rfl).trans_lt h.2.2.2)
      ((times hZ le_rfl).trans_lt hVW)) ((times h.1 le_rfl).trans_lt g.2.2.2)

theorem inv (h : Parallel d e x y z) (hx : ‖x‖ = 1) (he : e ≠ 0)
    (hd₁ : ‖d‖ < 1) (he₁ : ‖e‖ < 1) : Parallel d e x⁻¹ y⁻¹ z⁻¹ := by
  have hy := norm_perturb_eq hx h.2.1 hd₁
  have hz := norm_perturb_eq hx h.2.2.1 he₁
  have hX : x ≠ 0 := norm_pos_iff.mp (by rw [hx]; norm_num)
  have hY : y ≠ 0 := norm_pos_iff.mp (by rw [hy]; norm_num)
  have hZ : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; norm_num)
  have hxy : y⁻¹ - x⁻¹ = -(y - x) / (x * y) := by field_simp [hX, hY] <;> ring
  have hxz : z⁻¹ - x⁻¹ = -(z - x) / (x * z) := by field_simp [hX, hZ] <;> ring
  have hYZ : ‖y - z‖ < 1 := by
    rw [show y - z = (y - x) - (z - x) by ring]
    exact norm_sub_lt (h.2.1.trans_lt hd₁) (h.2.2.1.trans_lt he₁)
  have hxy' : ‖(x * y)⁻¹‖ = 1 := by rw [norm_inv, norm_mul, hx, hy, mul_one, inv_one]
  have hInv : ‖(x * z)⁻¹ - (x * y)⁻¹‖ < 1 := by
    rw [show (x * z)⁻¹ - (x * y)⁻¹ = x * (y - z) / ((x * z) * (x * y)) by
      field_simp [hX, hY, hZ] <;> ring,
      norm_div, norm_mul x _, norm_mul (x * z) _, norm_mul x z, norm_mul x y, hx, hy, hz]
    simpa only [one_mul, div_one] using hYZ
  have hZ' : ‖(z - x) / e‖ ≤ 1 := by
    rw [norm_div, div_le_one₀ (norm_pos_iff.mpr he)]
    exact h.2.2.1
  refine ⟨by rw [norm_inv, hx, inv_one], ?_, ?_, ?_⟩
  · rw [hxy, norm_div, norm_neg, norm_mul, hx, hy, one_mul, div_one]
    exact h.2.1
  · rw [hxz, norm_div, norm_neg, norm_mul, hx, hz, one_mul, div_one]
    exact h.2.2.1
  · rw [hxy, hxz, show -(y - x) / (x * y) / d - -(z - x) / (x * z) / e =
      (x * y)⁻¹ * -((y - x) / d - (z - x) / e) +
        ((z - x) / e) * ((x * z)⁻¹ - (x * y)⁻¹) by
        simp only [div_eq_mul_inv]; ring]
    exact norm_add_lt
      ((times hxy'.le (le_refl _)).trans_lt (by rw [norm_neg]; exact h.2.2.2))
      ((times hZ' (le_refl _)).trans_lt hInv)

theorem pow (h : Parallel d e x y z) (he : e ≠ 0) (hd₁ : ‖d‖ < 1) (he₁ : ‖e‖ < 1)
    (n : ℕ) : Parallel d e (x ^ n) (y ^ n) (z ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using const d e (norm_one : ‖(1 : L)‖ = 1).le
  | succ n ih => simpa only [pow_succ] using ih.mul h he hd₁ he₁

end Parallel

/-- Comparison of the horizontal coordinates of the true cyclic
quotient, after its three integral chart coordinates have been matched. -/
theorem cyclic_x (h : Parallel d e x y z) (g : Parallel d e u v w)
    {a b c : L} (k : Parallel d e a b c) (hUnit : ‖x * u * a‖ = 1) (he : e ≠ 0)
    (hd₁ : ‖d‖ < 1) (he₁ : ‖e‖ < 1) :
    Parallel d e (Cyclic.X x u a) (Cyclic.X y v b) (Cyclic.X z w c) := by
  have ht := (h.mul g he hd₁ he₁).mul k he hd₁ he₁
  have h₁ := (h.pow he hd₁ he₁ 2).mul g he hd₁ he₁
  have h₂ := (g.pow he hd₁ he₁ 2).mul k he hd₁ he₁
  have h₃ := (k.pow he hd₁ he₁ 2).mul h he hd₁ he₁
  have hU := ((h₁.add h₂).add h₃).add ht
  have hinv := ht.inv hUnit he hd₁ he₁
  have h4 := Parallel.const d e (IsUltrametricDist.norm_natCast_le_one L 4)
  have h7 := Parallel.const d e (IsUltrametricDist.norm_natCast_le_one L 7)
  simpa only [Cyclic.X, Cyclic.U, div_eq_mul_inv, Nat.cast_ofNat] using
    h7.sub ((h4.mul hU he hd₁ he₁).mul hinv he hd₁ he₁)

end FctCubeSeven.Smooth.ProjectionJet

end
end JoinSmoothProjectionJet

section JoinSmoothProjectionTransport

/-! Integral linear maps and the exact Klein-to-cyclic projection
preserve parallel infinitesimal displacements. This contains no
C10-specific point, chart or numeric parameters. -/
namespace FctCubeSeven.Smooth.ProjectionTransport

open Matrix Octic Octic.Flex Cyclic Cyclic.Family
open ProjectionJet C5.Formal GridFrames
open scoped Classical

noncomputable section

variable {L : Type} [NormedField L] [IsUltrametricDist L] [CharZero L]

def PVec (d e:L) (a b c:Pull.V L) : Prop := ∀ i,Parallel d e (a i) (b i) (c i)

omit [CharZero L] in
theorem matrix_parallel {d e:L} {a b c:Pull.V L} (M:Pull.M L)
    (hM:∀ i j, ‖M i j‖≤1) (he:e≠0) (hdR:‖d‖<1) (heR:‖e‖<1)
    (h:PVec d e a b c) : PVec d e (M *ᵥ a) (M *ᵥ b) (M *ᵥ c) := by
  intro i
  have ht (j:Fin 3) : Parallel d e (M i j*a j) (M i j*b j) (M i j*c j) :=
    (Parallel.const d e (hM i j)).mul (h j) he hdR heR
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  exact ((ht 0).add (ht 1)).add (ht 2)

omit [IsUltrametricDist L] [CharZero L] in
private theorem pow_unit {x:L} (h:‖x‖≤1) (n:ℕ) : ‖x^n‖≤1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) h

omit [CharZero L] in
private theorem raw_unit (ξ:L) (hξ:‖ξ‖≤1) (i j:Fin 3) :
    ‖rawM (ξ+ξ^6) i j‖≤1 := by
  have hT := sum hξ (pow_unit hξ 6)
  have hJ := diff (norm_one.le : ‖(1:L)‖≤1) (pow_unit hT 2)
  fin_cases i <;> fin_cases j <;>
    simp only [rawM] <;> first | exact hT | exact hJ | exact norm_one.le

omit [IsUltrametricDist L] [CharZero L] in
private theorem diag_unit (ξ:L) (hξ:‖ξ‖≤1) (e:Bool) (i j:Fin 3) :
    ‖diagonalM (Good.sign ξ e) i j‖≤1 := by
  have hh : ‖Good.sign ξ e‖≤1 := by
    cases e
    · exact hξ
    · exact pow_unit hξ 6
  have h₄ := pow_unit hh 4
  have h₂ := pow_unit hh 2
  fin_cases i <;> fin_cases j <;>
    simp only [diagonalM] <;>
    first | exact hh | exact h₄ | exact h₂ | exact norm_zero.trans_le zero_le_one

theorem exact_view_parallel {d e:L} {a b c:Pull.V L} (M:Pull.M L)
    (hM:∀ i j, ‖M i j‖≤1) (he:e≠0) (hdR:‖d‖<1) (heR:‖e‖<1)
    (h:PVec d e a b c) (ξ:L) (hξ:‖ξ‖≤1) (j k:Bool) :
    PVec d e (exactView ξ j k (M *ᵥ a)) (exactView ξ j k (M *ᵥ b)) (exactView ξ j k (M *ᵥ c)) := by
  have hbase := matrix_parallel M hM he hdR heR h
  cases k
  · change PVec d e (diagonalM (Good.sign ξ j) *ᵥ M *ᵥ a)
      (diagonalM (Good.sign ξ j) *ᵥ M *ᵥ b) (diagonalM (Good.sign ξ j) *ᵥ M *ᵥ c)
    exact matrix_parallel _ (diag_unit ξ hξ j) he hdR heR hbase
  · change PVec d e (diagonalM (Good.sign ξ j) *ᵥ (rawM (ξ+ξ^6) *ᵥ M *ᵥ a))
      (diagonalM (Good.sign ξ j) *ᵥ (rawM (ξ+ξ^6) *ᵥ M *ᵥ b))
      (diagonalM (Good.sign ξ j) *ᵥ (rawM (ξ+ξ^6) *ᵥ M *ᵥ c))
    exact matrix_parallel _ (diag_unit ξ hξ j) he hdR heR
      (matrix_parallel _ (raw_unit ξ hξ) he hdR heR hbase)

omit [CharZero L] in
theorem cyclic_y {d e x y z u v w a b c:L}
    (h:Parallel d e x y z) (g:Parallel d e u v w) (k:Parallel d e a b c)
    (hUnit:‖x*u*a‖=1) (he:e≠0) (hdR:‖d‖<1) (heR:‖e‖<1) :
    Parallel d e (Cyclic.Y x u a) (Cyclic.Y y v b) (Cyclic.Y z w c) := by
  let c2 := Parallel.const d e (IsUltrametricDist.norm_natCast_le_one L 2)
  let c3 := (Parallel.const d e (IsUltrametricDist.norm_natCast_le_one L 3)).neg
  let c4 := Parallel.const d e (IsUltrametricDist.norm_natCast_le_one L 4)
  have ht := (h.mul g he hdR heR).mul k he hdR heR
  have hU := (((h.pow he hdR heR 2).mul g he hdR heR).add
    ((g.pow he hdR heR 2).mul k he hdR heR)).add
      ((k.pow he hdR heR 2).mul h he hdR heR)
  have hU' := hU.add ht
  have hV := ((h.mul (g.pow he hdR heR 2) he hdR heR).add
    (g.mul (k.pow he hdR heR 2) he hdR heR)).add (k.mul (h.pow he hdR heR 2) he hdR heR)
  have h4t := ((c4.mul h he hdR heR).mul g he hdR heR).mul k he hdR heR
  have hW := ((c3.mul hU' he hdR heR).add (c2.mul hV he hdR heR)).add h4t
  have hi := ht.inv hUnit he hdR heR
  simpa only [Cyclic.Y,Cyclic.W,Cyclic.U,Cyclic.V,div_eq_mul_inv,Nat.cast_ofNat] using
    (c4.mul hW he hdR heR).mul hi he hdR heR

def ex (v:Pull.V L) : L := Cyclic.X (v 0) (v 1) (v 2)
def ey (v:Pull.V L) : L := Cyclic.Y (v 0) (v 1) (v 2)

omit [IsUltrametricDist L] [CharZero L] in
theorem root_norm_le_one {ξ:L} (hξ:ξ^7=1) : ‖ξ‖≤1 := by
  by_contra! h
  have hp := one_lt_pow₀ h (by decide : (7:ℕ)≠0)
  rw [←norm_pow,hξ,norm_one] at hp
  exact (lt_irrefl 1) hp

theorem value_of_unit_chart (a:Pull.V L) (ha:Clean a) (hUnit:‖a 0*a 1*a 2‖=1) :
    ∃ p:(Cyclic.E L).Nonsingular (ex a) (ey a), value a=WeierstrassCurve.Affine.Point.some _ _ p := by
  have hn : a 0*a 1*a 2≠0 := by
    intro h
    exact zero_ne_one (by simpa only [h,norm_zero] using hUnit)
  refine ⟨Cyclic.finite_lift ha hn,?_⟩
  rw [value_eq ha,image_finite ha hn]
  rfl

end
end FctCubeSeven.Smooth.ProjectionTransport

end JoinSmoothProjectionTransport

section JoinSmoothNormalizedJet

/-!
Keep the normalized first digit while forming the genuine integer
relations between the marked projected points. The selected tangent
column uses the affine difference before multiplying by 252.
-/
noncomputable section

namespace FctCubeSeven.Smooth.NormalizedJet

open WeierstrassCurve WeierstrassCurve.Affine C5.Formal

variable {K : Type} [NormedField K] [IsUltrametricDist K]
variable {d x a : K}

omit [IsUltrametricDist K] in
private theorem normalized_iff (hd : d ≠ 0) :
    ‖x / d - a‖ ≤ ‖d‖ ↔ ‖x - d*a‖ ≤ ‖d‖ ^ 2 := by
  rw [show x / d - a = (x - d*a) / d by rw [sub_div, mul_div_cancel_left₀ _ hd],
    norm_div, div_le_iff₀ (norm_pos_iff.mpr hd), ← sq]

def DigitAt (d : K) (P : (E K).Point) (a : K) : Prop :=
  Near ‖d‖ P ∧ ‖t P / d - a‖ ≤ ‖d‖

variable [DecidableEq K]

theorem linear {P Q : (E K).Point} {a b : K}
    (hd : d ≠ 0) (hd' : ‖d‖ ≤ 1 / 4)
    (hP : DigitAt d P a) (hQ : DigitAt d Q b) (m n : ℤ) :
    DigitAt d (m • P + n • Q) ((m : K)*a + (n : K)*b) := by
  obtain ⟨hN, hE⟩ := Secant.linear_digit (norm_pos_iff.mpr hd) hd' hP.1 hQ.1
    ((normalized_iff hd).mp hP.2) ((normalized_iff hd).mp hQ.2) m n
  rw [show (m : K)*(d*a) + (n : K)*(d*b) = d*((m : K)*a + (n : K)*b) by ring] at hE
  exact ⟨hN, (normalized_iff hd).mpr hE⟩

theorem affine_multiple {x y u v : K} (p : (E K).Nonsingular x y)
    (q : (E K).Nonsingular u v) (k : ℕ)
    (hd : d ≠ 0) (hd' : ‖d‖ ≤ 1 / 4) (h₂ : ‖(2 : K)‖ = 1)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ = 1) (hu : ‖u - x‖ ≤ ‖d‖) (hv : ‖v - y‖ ≤ ‖d‖) :
    DigitAt d (k • (.some u v q - .some x y p : (E K).Point))
      (((k : K)*((u - x) / (2*y))) / d) := by
  have hr := norm_pos_iff.mpr hd
  obtain ⟨hN, hE⟩ := AffineJet.affine_difference p q hr hd' h₂ hx hy hu hv
  let S : (E K).Point := .some u v q - .some x y p
  change Near ‖d‖ S at hN
  change ‖t S - (u - x) / (2*y)‖ ≤ ‖d‖ ^ 2 at hE
  obtain ⟨hP, he⟩ := Infinitesimal.nsmul_error hr hd' hN k
  have he' : ‖t (k • S) - (k : K)*((u - x) / (2*y))‖ ≤ ‖d‖ ^ 2 := by
    rw [← sub_add_sub_cancel (t (k • S)) ((k : K)*t S), ← mul_sub]
    exact sum (he.trans (pow_le_pow_of_le_one hr.le (by linarith) (by decide)))
      (times (IsUltrametricDist.norm_natCast_le_one K k) hE)
  refine ⟨hP, ?_⟩
  change ‖t (k • S) / d - ((k : K)*((u - x) / (2*y))) / d‖ ≤ ‖d‖
  rw [← sub_div, norm_div, div_le_iff₀ hr, ← sq]
  exact he'

end FctCubeSeven.Smooth.NormalizedJet

end
end JoinSmoothNormalizedJet

section JoinSmoothOddTangentFit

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
  have hm : NormalizedJet.DigitAt d T (((252 : K)*((u-x)/(2*y)))/d) :=
    NormalizedJet.affine_multiple p q 252 hd (hd'.trans hr') h₂ hX.1 hUnit hX.2.1 hY.2.1
  have hU : ‖(252 : K)/(2*y)‖ ≤ 1 := by
    rw [norm_div, norm_mul, h₂, hUnit, mul_one, div_one]
    exact IsUltrametricDist.norm_natCast_le_one K 252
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
end JoinSmoothOddTangentFit

section JoinSmoothOddRealTangent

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
end JoinSmoothOddRealTangent

section JoinGridLaneDraft

/-! Build both actual specializations and apply the archived two-prime sieve. -/
namespace FctCubeSeven.GridFrames

open Matrix Octic Cyclic Cyclic.Family Grid Grid.Sieve IsLocalRing
open scoped Classical

noncomputable section

def toRat (v:Fin 3→ℤ) : Pull.V ℚ := vint ℚ (v 0) (v 1) (v 2)

theorem rowAt_map {F S:Type} [Field F] [Field S] (φ:F→+*S)
    {D:Pull.M ℤ} {g:Grid.Data} {r:ℕ} {w:Fin 3→ℤ} (h:RowAt F D g r w) :
    RowAt S D g r w := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨φ a,(map_ne_zero φ).mpr ha,?_⟩
  rw [←coordinates_map φ D (w 0) (w 1) (w 2),h]
  funext i
  fin_cases i <;> simp [rowPoint,Function.comp_apply,Pi.smul_apply,smul_eq_mul]

structure LaneCertificate (l:Grid.Sieve.Lane) : Prop where
  pprime : l.g.p.Prime
  not_two : ¬ l.g.p ∣ (2:ℕ)
  not_seven : ¬ l.g.p ∣ (7:ℕ)
  discriminant : ¬ l.g.p ∣ l.g.D
  divides : l.d ∣ l.g.p+1
  cover : 7 ∣ l.g.p+1
  checked : Grid.check l.g=true
  coeff : Grid.coeffCheck l.g=true
  root : ∀ {F:Type} [Field F] [CharP F l.g.p] {I:F},
    I^2=(l.g.D:F) → IsPrimitiveRoot ((l.g.a:F)+(l.g.b:F)*I) 7

private theorem cast_minus {p a b:ℕ} {F:Type} [Field F] [CharP F p] (hp:a+b=p) :
    (a:F)= -(b:F) := by
  have h := congrArg (fun n:ℕ => (n:F)) hp
  rw [Nat.cast_add,CharP.cast_eq_zero F p] at h
  linear_combination h

theorem main_cert (i:Fin 4) : LaneCertificate (main i) := by
  refine ⟨Marks.prime251, ?_, ?_, ?_, ?_, ?_, check251, coeff251, ?_⟩
  · change ¬ (251 : ℕ) ∣ 2
    decide
  · change ¬ (251 : ℕ) ∣ 7
    decide
  · change ¬ (251 : ℕ) ∣ 250
    decide
  · change (63 : ℕ) ∣ 252
    decide
  · change (7 : ℕ) ∣ 252
    decide
  intro F _ _ I hi
  change I^2=((250:ℕ):F) at hi
  rw [cast_minus (p:=251) (a:=250) (b:=1) (by decide),Nat.cast_one] at hi
  exact Good.Seeds.root251 hi

theorem aux_cert (i:Fin 4) : LaneCertificate (aux i) := by
  fin_cases i
  · refine ⟨Marks.aux_prime (0:Fin 4),by decide,by decide,by decide,by decide,by decide,check13,coeff13,?_⟩
    intro F _ _ I hi
    change I^2=((11:ℕ):F) at hi
    rw [cast_minus (p:=13) (a:=11) (b:=2) (by decide),Nat.cast_ofNat] at hi
    exact Good.Seeds.root13 hi
  · refine ⟨Marks.aux_prime (1:Fin 4),by decide,by decide,by decide,by decide,by decide,check503,coeff503,?_⟩
    intro F _ _ I hi
    change I^2=((502:ℕ):F) at hi
    rw [cast_minus (p:=503) (a:=502) (b:=1) (by decide),Nat.cast_one] at hi
    exact Good.Seeds.root503 hi
  · refine ⟨Marks.aux_prime (2:Fin 4),by decide,by decide,by decide,by decide,by decide,check167,coeff167,?_⟩
    intro F _ _ I hi
    change I^2=((166:ℕ):F) at hi
    rw [cast_minus (p:=167) (a:=166) (b:=1) (by decide),Nat.cast_one] at hi
    exact Good.Seeds.root167 hi
  · refine ⟨Marks.aux_prime (3:Fin 4),by decide,by decide,by decide,by decide,by decide,check461,coeff461,?_⟩
    intro F _ _ I hi
    change I^2=((459:ℕ):F) at hi
    rw [cast_minus (p:=461) (a:=459) (b:=2) (by decide),Nat.cast_ofNat] at hi
    exact Good.Seeds.root461 hi

variable {k:Type} [Field k] [CharZero k] [IsAlgClosed k]

theorem lane_holds {l:Grid.Sieve.Lane} (hl:LaneCertificate l) [Fact l.g.p.Prime]
    {ζ:k} (hz:IsPrimitiveRoot ζ 7) {i:Fin 4} {ic:Fin 10}
    {E:KleinTensor.Entry} (he:E.Checked) (hr:E.Registered ic)
    {t₀:k} {N:Pull.M k} (hN:E.Represents t₀ N)
    {t r l₀ b:ℤ} {D:Pull.M ℤ} (hSeed:Good.Seeds.Matches E l.g.p t r l₀ b D)
    (w:Fin 3→ℤ) (hprim:PrimitiveRep (w 0) (w 1) (w 2))
    (hquartic:Quartic ic (w 0) (w 1) (w 2)=0)
    (marks:Fin 3→Fin 3→ℤ)
    (hMarkPrim:∀ j, PrimitiveRep (marks j 0) (marks j 1) (marks j 2))
    (hMarkQuartic:∀ j, Quartic ic (marks j 0) (marks j 1) (marks j 2)=0)
    (hMarkBound:∀ j, Marks.label l j≤l.g.p)
    (hMarkRows:∀ j, RowAt (ZMod l.g.p) D l.g (Marks.label l j) (marks j))
    {a h h₀:ℤ} (hrel:GlobalRelation ζ N i (toRat w) (toRat (marks 0))
      (toRat (marks 1)) (toRat (marks 2)) a h h₀) :
    ∃ n:ℕ, n≤l.g.p ∧ RowAt (ZMod l.g.p) D l.g n w ∧ l.holds i n a h h₀ := by
  obtain ⟨R,hchar⟩ := Good.over_prime k l.g.p hl.pprime
  let F := ResidueField R
  letI : CharP F l.g.p := hchar
  let ρ : R→+*F := residue R
  let φ : ZMod l.g.p →+* F := ZMod.castHom dvd_rfl F
  have hρ : Function.Surjective ρ := residue_surjective
  have h2 : (2:F)≠0 := mt (CharP.cast_eq_zero_iff F l.g.p 2).mp hl.not_two
  have h7 : (7:F)≠0 := mt (CharP.cast_eq_zero_iff F l.g.p 7).mp hl.not_seven
  obtain ⟨I,hI⟩ := Good.Seeds.quadratic R (l.g.D:ℤ)
  have hDI : (ρ I)^2=(l.g.D:F) := by
    have hin : I ^ 2 = (l.g.D : R) := by
      simpa only [Int.cast_natCast] using hI
    calc
      (ρ I) ^ 2 = ρ (I ^ 2) := (map_pow ρ I 2).symm
      _ = ρ (l.g.D : R) := congrArg ρ hin
      _ = (l.g.D : F) := map_natCast ρ l.g.D
  have hI0 : ρ I≠0 := by
    intro he₀
    rw [he₀,zero_pow (by decide : (2:ℕ)≠0)] at hDI
    exact hl.discriminant ((CharP.cast_eq_zero_iff F l.g.p _).mp hDI.symm)
  have hη := hl.root hDI
  obtain ⟨J,B,C,hB,hC,hproof⟩ :=
    one_prime_model hρ h2 h7 hl.checked hI0 hDI hl.coeff hη hz he hr hN hSeed
  have hclean : Clean (coordinates (ZMod l.g.p) D (w 0) (w 1) (w 2)) := by
    have hf := coordinates_clean ρ he hr hSeed hquartic
    apply φ.injective
    rw [←coordinates_map φ D (w 0) (w 1) (w 2)] at hf
    unfold Clean at hf
    unfold klein at hf ⊢
    simpa only [Function.comp_apply,map_add,map_mul,map_pow,map_zero] using hf
  have hDet : ¬ (l.g.p:ℤ) ∣ Good.Seeds.vol D := hSeed.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨n,hn,hw⟩ := classify_coords hl.checked hl.cover D (w 0) (w 1) (w 2) hclean
    (coordinates_ne hl.pprime hDet hprim)
  have hwe : ![w 0,w 1,w 2]=w := by
    funext j
    fin_cases j <;> rfl
  rw [hwe] at hw
  let π (w:Fin 3→ℤ) := fun e s=>Good.red ρ hρ h2 h7 (AtPoint ζ N (toRat w) (J e s).1 (J e s).2)
  have ha (j:Fin 3) : recognized l.g (π (marks j)) (Marks.label l j) B C := by
    apply hproof _ _ _ (hMarkPrim j) (hMarkQuartic j) _ (hMarkBound j)
    have he' : ![marks j 0,marks j 1,marks j 2]=marks j := by
      funext x
      fin_cases x <;> rfl
    rw [he']
    exact rowAt_map φ (hMarkRows j)
  have hP : recognized l.g (π w) n B C := by
    apply hproof _ _ _ hprim hquartic n hn
    rw [hwe]
    exact rowAt_map φ hw
  refine ⟨n,hn,hw,?_⟩
  exact recognized.trail hB hC hl.divides hP (ha 0) (ha 1) (fun _=>ha 2)
    (relation_specializes hρ h2 h7 hrel J)

theorem two_lane_filter {ζ:k} (hz:IsPrimitiveRoot ζ 7) (i:Fin 4)
    {t₀:k} {N:Pull.M k} (hN:(Marks.entry i).Represents t₀ N)
    (w:Fin 3→ℤ) (hprim:PrimitiveRep (w 0) (w 1) (w 2))
    (hq:Quartic (Marks.curve i) (w 0) (w 1) (w 2)=0)
    {a h h₀:ℤ} (h3:¬3∣a ∨ ¬3∣h ∨ ¬3∣h₀) (h7:¬7∣a ∨ ¬7∣h ∨ ¬7∣h₀)
    (hrel:GlobalRelation ζ N i (toRat w) (toRat (Marks.point i 0))
      (toRat (Marks.point i 1)) (toRat (Marks.point i 2)) a h h₀) :
    letI : Fact (Nat.Prime 251) := ⟨Marks.prime251⟩
    a≠0 ∧ ∃ r:ℕ, Grid.Sieve.anchor i r ∧
      RowAt (ZMod 251) (Marks.mainFrame i) (main i).g r w := by
  letI : Fact (Nat.Prime 251) := ⟨Marks.prime251⟩
  letI : Fact (Nat.Prime (main i).g.p) := ⟨by
    change Nat.Prime 251
    exact Marks.prime251⟩
  letI : Fact (aux i).g.p.Prime := ⟨Marks.aux_prime i⟩
  obtain ⟨t,r,l,b,hm⟩ := Marks.main_seed i
  obtain ⟨u,s,v,c,ha⟩ := Marks.aux_seed i
  have hmb : ∀ j, Marks.label (main i) j≤(main i).g.p := by
    intro j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hab : ∀ j, Marks.label (aux i) j≤(aux i).g.p := by
    intro j; fin_cases i <;> fin_cases j <;> decide +kernel
  obtain ⟨r',hr',hwm,hmain⟩ := lane_holds (main_cert i) hz (Marks.entry_checked i)
    (Marks.entry_registered i) hN hm w hprim hq (Marks.point i)
    (Marks.mark_primitive i) (Marks.mark_quartic i) hmb (Marks.mark_main i) hrel
  obtain ⟨b',hb',_,haux⟩ := lane_holds (aux_cert i) hz (Marks.entry_checked i)
    (Marks.entry_registered i) hN ha w hprim hq (Marks.point i)
    (Marks.mark_primitive i) (Marks.mark_quartic i) hab (Marks.mark_aux i) hrel
  obtain ⟨ha₀,hanch⟩ := Grid.Sieve.rows h3 h7 hr' hb' hmain haux
  exact ⟨ha₀,r',hanch,hwm⟩

end
end FctCubeSeven.GridFrames

end JoinGridLaneDraft

section JoinSmoothOddEmbedding

/-!
Carry the common global matrix to the odd prime without a new
choice of geometric model. Equip the image of the global algebraic
closure inside the 251-adic algebraic closure with its induced norm.
Surjectivity onto that image preserves the universal model identities.
-/
noncomputable section

namespace FctCubeSeven.Smooth.OddEmbedding

open Matrix Octic Octic.Flex C5.Octic KleinTensor
open Cyclic Cyclic.Family Cyclic.Special

section MoveModel

variable {k L : Type} [Field k] [Field L]

private theorem map_vec (f : k →+* L) (A : Pull.M k) (x : Pull.V k) :
    f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) :=
  funext (f.map_mulVec A x)

private theorem map_klein (f : k →+* L) (x : Pull.V k) :
    f (Pull.F x) = Pull.F (f ∘ x) := by
  simp [Pull.F, klein]

private theorem map_form (f : k →+* L) (e : Entry) (x : Pull.V k) :
    f (e.form x) = e.form (f ∘ x) := by
  simp [Entry.form, Form4.val]

private theorem map_scale (f : k →+* L) (e : Entry) (x : Pull.V k) :
    f (e.scale x) = e.scale (f ∘ x) := by
  simp [Entry.scale, Form3.val]

private theorem map_cubic (f : k →+* L) (e : Entry) (t : k) (x : Pull.V k) :
    f (e.cub t x) = e.cub (f t) (f ∘ x) := by
  simp [Entry.cub, Form3.val, Row.value_map]

private theorem map_coords (f : k →+* L) (x : Pull.V k) :
    f (coords x) = coords (f ∘ x) := by
  simp [coords]

private theorem map_embed (f : k →+* L) (p : Form1 ℤ) :
    f ∘ (KleinTensor.embed p : Pull.V k) = (KleinTensor.embed p : Pull.V L) := by
  funext i
  fin_cases i <;> simp [KleinTensor.embed]

private theorem vec_surj (f : k →+* L) (hf : Function.Surjective f) :
    Function.Surjective (fun x : Pull.V k => (f ∘ x : Pull.V L)) := by
  intro x
  choose y hy using fun j => hf (x j)
  exact ⟨y, funext hy⟩

theorem represents_of_surjective (f : k →+* L) (hf : Function.Surjective f)
    {e : Entry} {t : k} {N : Pull.M k} (h : e.Represents t N) :
    e.Represents (f t) (N.map f) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← f.mapMatrix_apply, ← f.map_det]
    exact (map_ne_zero f).mpr h.unit
  · intro x
    obtain ⟨y, rfl⟩ := vec_surj f hf x
    simpa only [map_klein, map_vec, map_form] using congrArg f (h.quartic y)
  · simpa only [map_mul, map_intCast, map_pow, f.map_det, f.mapMatrix_apply, map_coords, map_vec,
      map_embed, Row.value_map] using congrArg f h.label
  · obtain ⟨μ, hμ, hT⟩ := h.touch
    refine ⟨f μ, (map_ne_zero f).mpr hμ, ?_⟩
    intro x hx
    obtain ⟨y, rfl⟩ := vec_surj f hf x
    have hy : e.form y = 0 := f.injective (by rw [map_form, hx, map_zero])
    simpa only [map_mul, map_pow, map_scale, map_coords, map_vec, map_cubic]
      using congrArg f (hT y hy)

variable [CharZero k] [CharZero L]

theorem projection_of_embedding (φ : k →ₐ[ℚ] L) {ζ : k} (hz : IsPrimitiveRoot ζ 7)
    {N : Pull.M k} {q : Pull.V ℚ} (hq : Clean (N *ᵥ Pull.incl q)) (i j : Idx) :
    pointMap φ (projection ζ (N *ᵥ Pull.incl q) i j) =
      projection (φ ζ) (N.map φ *ᵥ Pull.incl q) i j := by
  rw [pointMap_projection φ hz hq]
  have hi : φ ∘ (Pull.incl q : Pull.V k) = (Pull.incl q : Pull.V L) := by
    funext r
    exact map_ratCast φ (q r)
  rw [show φ ∘ (N *ᵥ Pull.incl q) = N.map φ *ᵥ (φ ∘ Pull.incl q) from map_vec φ.toRingHom _ _, hi]

end MoveModel

local instance : Fact (Nat.Prime 251) := ⟨by norm_num⟩
open scoped NNReal

theorem with_odd_image {k : Type} [Field k] [CharZero k] [IsAlgClosure ℚ k] {P : Prop}
    (body : ∀ {L : Type} [NormedField L] [CharZero L] [IsAlgClosed L] [IsUltrametricDist L],
      ∀ f : k →ₐ[ℚ] L, Function.Surjective f → ‖(251 : L)‖ = 1 / 251 → P) : P := by
  let _ : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  let f : k →ₐ[ℚ] PadicAlgCl 251 := IsAlgClosed.lift
  let S := f.toRingHom.fieldRange
  let e : k ≃+* S := f.toRingHom.rangeRestrictFieldEquiv
  let _ : IsAlgClosed S := ⟨fun p => by
    have h : e.toRingHom.comp e.symm.toRingHom = RingHom.id S := by
      exact RingHom.ext (fun x => e.apply_symm_apply x)
    have hm : (p.map e.symm.toRingHom).map e.toRingHom = p := by
      rw [Polynomial.map_map, h, Polynomial.map_id]
    simpa only [hm] using (IsAlgClosed.splits (p.map e.symm.toRingHom)).map e.toRingHom⟩
  let _ : IsUltrametricDist S :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      (fun x y : S => IsUltrametricDist.norm_add_le_max (x : PadicAlgCl 251) (y : PadicAlgCl 251))
  let F : k →ₐ[ℚ] S := e.toRingHom.toRatAlgHom
  have hn : ‖(251 : S)‖ = ‖(251 : PadicAlgCl 251)‖ := by
    change ‖(S.subtype (251 : S) : PadicAlgCl 251)‖ = _
    rw [map_ofNat]
  refine body F e.surjective (hn.trans ?_)
  have hv := congrArg (fun x : ℝ≥0 => (x : ℝ)) (PadicAlgCl.valuation_p 251)
  rw [PadicAlgCl.valuation_coe] at hv
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Nat.cast_ofNat] using hv

end FctCubeSeven.Smooth.OddEmbedding

end
end JoinSmoothOddEmbedding
