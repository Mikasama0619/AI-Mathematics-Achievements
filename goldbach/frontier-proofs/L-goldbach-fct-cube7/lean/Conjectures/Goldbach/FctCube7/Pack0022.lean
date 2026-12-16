import Conjectures.Goldbach.FctCube7.Pack0017
import Conjectures.Goldbach.FctCube7.SmoothNormResidue
import Conjectures.Goldbach.FctCube7.Pack0015

section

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
end

section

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
      rw [sub_div, mul_div_cancel_left₀ _ (norm_pos_iff.mp hr)],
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
end

section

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
  have hden : Match quotMap F (2 * -y) (2 * -P.y) := by
    simpa only [Nat.cast_ofNat] using (Match.nat quotMap F 2).mul hny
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
  have hden : Match quotMap F (2 * y) (2 * P.y) := by
    simpa only [Nat.cast_ofNat] using (Match.nat quotMap F 2).mul hy
  have hUnit := match_norm_unit hden hv
  rw [norm_mul, h₂, one_mul] at hUnit
  have h252 : Match quotMap F 252 252 := by simpa only [Nat.cast_ofNat] using Match.nat quotMap F 252
  have hExpr := (h252.mul (hu.sub hx)).mul (hden.inverse hv).2
  rw [← div_eq_mul_inv] at hExpr
  exact ⟨small_of_zero_residue F hr hr' (hu.sub hx) hxz,
    small_of_zero_residue F hr hr' (hw.sub hy) hyz, hUnit, digit_lifts F hr hExpr hd⟩

end FctCubeSeven.Smooth.Grid251

end
end
