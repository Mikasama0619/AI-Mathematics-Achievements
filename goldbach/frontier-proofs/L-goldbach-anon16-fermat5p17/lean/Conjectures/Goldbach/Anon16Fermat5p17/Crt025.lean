import Conjectures.Goldbach.Anon16Fermat5p17.Sel002
import Mathlib.Data.Fintype.Prod

/- Arithmetic for x^5 + y^5 = z^17. See Stoll, Chabauty without the Mordell-Weil group, section 8.
   Adapted from the approved Anon16Fermat5p11 and Anon16Fermat5p13 series.
   The new degree-seventeen identities are checked below in the kernel. -/

section
namespace Fermat517.C17
variable {R : Type*} [CommRing R] {b z w : R} {r s : ℕ}

theorem Gap.mul_of_lt (g : Gap b r z) (h : Gap b s w) (hb : Prime b)
    (hw : ¬ b ∣ w) (hr : r < s) : Gap b r (z*w) := by
  obtain ⟨x,u,hu,_⟩ := h
  have hx : ¬ b ∣ x := by
    intro hd
    apply hw
    rw [hu,sq]
    exact dvd_add (dvd_mul_of_dvd_left hd _)
      (dvd_mul_of_dvd_left (dvd_pow_self b (Nat.succ_ne_zero _)) _)
  apply (g.mul_square hb hx).shift
  rw [hu,mul_add,add_sub_cancel_left]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow b (by omega)) _) _

end Fermat517.C17

namespace Fermat517.UnitCert
open Fermat517.C17

variable {R : Type*} [CommRing R] {b : R} {r : ℕ}
variable {I : Type*} [Fintype I]

theorem unit_not_dvd (hb : Prime b) (u : Rˣ) : ¬ b ∣ (u:R) :=
  fun hd => hb.not_isUnit (isUnit_of_dvd_unit hd u.isUnit)

def UnitGap (b : R) (r : ℕ) (z : R) : Prop :=
  Gap b r z ∧ (r = 9 → Word b z)

theorem UnitGap.mul_square {z : R} (g : UnitGap b r z) (hb : Prime b)
    {x : R} (hx : ¬ b ∣ x) : UnitGap b r (z*x^2) := by
  refine ⟨g.1.mul_square hb hx,?_⟩
  intro h
  obtain ⟨y,u,hu⟩ := g.2 h
  refine ⟨y*x,u*x^2,?_⟩
  linear_combination x^2 * hu

def level (r : ℕ) := if r < 7 then r else r+1

theorem level_lt {r i : ℕ} (hi : r+1 ≤ i) : level r < level i := by
  unfold level
  split_ifs <;> omega

theorem level_prop {r : ℕ} (hi : r ≤ 8) : level r ≤ 9 ∧ level r ≠ 7 := by
  unfold level
  split_ifs <;> omega

def Family (b : R) (r : ℕ) (I : Type*) [Fintype I] : Prop :=
  Fintype.card I = 2 ^ (9-r) ∧ ∃ f : I → Rˣ, (∃ i, f i = 1) ∧
    ∀ i j, i ≠ j → ∃ n, r ≤ n ∧ n ≤ 8 ∧ UnitGap b (level n) ((f i:R)*(f j:R))

theorem family_empty (b : R) : Family b 9 Unit := by
  exact ⟨by simp,fun _ => 1,⟨(),rfl⟩,fun i j h => False.elim (h (Subsingleton.elim i j))⟩

theorem family_add (hb : Prime b) (hr : r ≤ 8)
    (h : ∃ u : Rˣ, UnitGap b (level r) (u:R)) (hf : Family b (r+1) I) : Family b r (Bool × I) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨hc,f,⟨i0,h0⟩,hs⟩ := hf
  have hh (i j : I) : UnitGap b (level r) ((u:R)*((f i:R)*(f j:R))) := by
    by_cases he : i = j
    · rw [he,←sq]
      exact hu.mul_square hb (unit_not_dvd hb (f j))
    obtain ⟨n,hn,hn6,g⟩ := hs i j he
    have hr' := level_lt hn
    have hi := level_prop hn6
    exact ⟨hu.1.mul_of_lt g.1 hb (unit_not_dvd hb (f i*f j)) hr',by omega⟩
  refine ⟨?_,fun p => if p.1 then u * f p.2 else f p.2,⟨(false,i0),h0⟩,?_⟩
  · rw [Fintype.card_prod,Fintype.card_bool,hc,←pow_succ',show 9-(r+1)+1=9-r by omega]
  rintro ⟨a,i⟩ ⟨c,j⟩ hne
  cases a <;> cases c
  · obtain ⟨n,hn,hn',g⟩ := hs i j (by intro he;exact hne (by rw [he]))
    exact ⟨n,by omega,hn',g⟩
  · refine ⟨r,le_rfl,hr,?_⟩
    change UnitGap b (level r) ((f i:R)*((u:R)*(f j:R)))
    rw [mul_left_comm]
    exact hh i j
  · refine ⟨r,le_rfl,hr,?_⟩
    change UnitGap b (level r) ((u:R)*(f i:R)*(f j:R))
    rw [mul_assoc]
    exact hh i j
  · obtain ⟨n,hn,hn',g⟩ := hs i j (by intro he;exact hne (by rw [he]))
    refine ⟨n,by omega,hn',?_⟩
    change UnitGap b (level n) ((u:R)*(f i:R)*((u:R)*(f j:R)))
    rw [show (u:R)*(f i:R)*((u:R)*(f j:R))=(f i:R)*(f j:R)*(u:R)^2 by ring]
    exact g.mul_square hb (unit_not_dvd hb u)

end Fermat517.UnitCert

end

section
namespace Fermat517.UnitCert
open Fermat517.C17
variable {R : Type*} [CommRing R] {b : R}

theorem tail_not_dvd (hb : Prime b) (t : R) : ¬ b ∣ 1+b*t := by
  intro h
  have hd : b ∣ 1 := by simpa only [add_sub_cancel_right] using dvd_sub h (dvd_mul_right b t)
  exact hb.not_isUnit (isUnit_of_dvd_one hd)

set_option maxHeartbeats 5000000 in
theorem generator0 (hb : Prime b) (he : b^17=2) :
    ∃ u : Rˣ, UnitGap b (level 0) (u:R) := by
  let z := (b^13 + b^11 - b^7 + b^6 + b^4 + b^3 + b - 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-b^10 - b^9 + b^2 + b + 1,?_⟩
    unfold z
    linear_combination (-b^6 - b^5 - b^4 - b^3 + 1) * he
  refine ⟨hz.unit,?_,?_⟩
  · change Gap b 0 (hz.unit : R)
    refine ⟨1,1+b*(-b^15 + b^11 + b^9 - b^5 + b^4 + b^2 + b),?_,tail_not_dvd hb _⟩
    rw [IsUnit.unit_spec]
    unfold z
    linear_combination (1) * he
  · exact fun h => False.elim ((by decide : level 0 ≠ 9) h)

set_option maxHeartbeats 5000000 in
theorem generator1 (hb : Prime b) (he : b^17=2) :
    ∃ u : Rˣ, UnitGap b (level 1) (u:R) := by
  let z := (b^16 - b^14 - b^12 + 2*b^10 - 2*b^6 + b^4 - b^3 + b^2 - 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-b^16 - b^12 + b^10 - b^9 + b^7 + b^3 - b^2 + 1,?_⟩
    unfold z
    linear_combination (-b^15 + b^13 - b^8 + 2*b^6 - b^5 + b^3 - b^2 + 1) * he
  refine ⟨hz.unit,?_,?_⟩
  · change Gap b 1 (hz.unit : R)
    refine ⟨b + 1,1+b*(-b^16 - b^14 - b^13 + b^12 - b^10 - b^8 + 2*b^6 - 2*b^2 + 1),?_,tail_not_dvd hb _⟩
    rw [IsUnit.unit_spec]
    unfold z
    linear_combination (b^3 + b + 1) * he
  · exact fun h => False.elim ((by decide : level 1 ≠ 9) h)

set_option maxHeartbeats 5000000 in
theorem generator2 (hb : Prime b) (he : b^17=2) :
    ∃ u : Rˣ, UnitGap b (level 2) (u:R) := by
  let z := (b^14 + b^13 + b^10 - b^8 - b^5 - b^4 + 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨b^16 - b^15 + 2*b^13 - 3*b^12 + 2*b^11 - 2*b^9 + 2*b^8 - 2*b^6 + 3*b^5 - b^4 - 2*b^3 + 4*b^2 - 4*b + 1,?_⟩
    unfold z
    linear_combination (b^13 - b^11 + 2*b^10 - 2*b^8 + b^7 + b^6 - 3*b^5 + b^4 + b^3 - 2*b^2 + 2*b) * he
  refine ⟨hz.unit,?_,?_⟩
  · change Gap b 2 (hz.unit : R)
    refine ⟨b^2 + 1,1+b*(-b^16 - b^15 - b^13 + b^8 + b^7 + b^4 - b^2),?_,tail_not_dvd hb _⟩
    rw [IsUnit.unit_spec]
    unfold z
    linear_combination (b^5 + b^4 + b^2) * he
  · exact fun h => False.elim ((by decide : level 2 ≠ 9) h)

set_option maxHeartbeats 5000000 in
theorem generator3 (hb : Prime b) (he : b^17=2) :
    ∃ u : Rˣ, UnitGap b (level 3) (u:R) := by
  let z := (-b^16 - b^15 - 2*b^14 - b^13 + b^11 + b^9 + 2*b^8 + 3*b^7 + b^6 - 2*b^2 - 4*b - 3 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨b^16 - b^15 - b^14 + b^13 - b^12 + b^11 + 2*b^10 - 3*b^9 + b^7 - b^6 + 2*b^5 - 2*b^3 + 1,?_⟩
    unfold z
    linear_combination (-b^15 + b^12 + 3*b^11 - 3*b^9 + 2*b^6 + b^5 - 4*b^4 - 3*b^3 + b^2 + 2*b + 2) * he
  refine ⟨hz.unit,?_,?_⟩
  · change Gap b 3 (hz.unit : R)
    refine ⟨b^3 + 1,1+b*(b^16 - b^12 - b^11 - 2*b^10 - 2*b^9 - b^8 - b^7 - 2*b^6 - b^5 + b^3 + b + 2),?_,tail_not_dvd hb _⟩
    rw [IsUnit.unit_spec]
    unfold z
    linear_combination (-b^7 + b^3 + b^2 + 2*b + 2) * he
  · exact fun h => False.elim ((by decide : level 3 ≠ 9) h)

set_option maxHeartbeats 5000000 in
theorem generator4 (hb : Prime b) (he : b^17=2) :
    ∃ u : Rˣ, UnitGap b (level 4) (u:R) := by
  let z := (b^15 + b^14 + b^13 - b^11 - b^10 - b^9 + b^6 + 2*b^5 + b^4 - 2*b^2 - 2*b - 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨b^15 + b^13 + b^11 - b^10 + b^9 - b^8 - b^6 - b^4 + 1,?_⟩
    unfold z
    linear_combination (b^13 + b^12 + 2*b^11 + b^10 + b^9 - b^8 - b^7 - 2*b^6 - 2*b^5 - b^4 + b^2 + b + 1) * he
  refine ⟨hz.unit,?_,?_⟩
  · change Gap b 4 (hz.unit : R)
    refine ⟨b^3 + b^2 + 1,1+b*(-b^16 - b^10 - 2*b^9 - b^8 - b^7 + b^5 + b^4 + b^3 - b - 1),?_,tail_not_dvd hb _⟩
    rw [IsUnit.unit_spec]
    unfold z
    linear_combination (b^9 + b^3 + 2*b^2 + b + 1) * he
  · exact fun h => False.elim ((by decide : level 4 ≠ 9) h)

set_option maxHeartbeats 5000000 in
theorem generator5 (hb : Prime b) (he : b^17=2) :
    ∃ u : Rˣ, UnitGap b (level 5) (u:R) := by
  let z := (-b^16 - b^15 - b^14 - b^13 + b^11 + 2*b^9 + b^8 + 2*b^7 + 2*b^5 - b^2 - 3 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨8*b^16 + 10*b^15 - 11*b^13 - 10*b^12 + 3*b^11 + 13*b^10 + 8*b^9 - 6*b^8 - 14*b^7 - 7*b^6 + 8*b^5 + 15*b^4 + 6*b^3 - 11*b^2 - 18*b - 5,?_⟩
    unfold z
    linear_combination (-8*b^15 - 18*b^14 - 18*b^13 - 7*b^12 + 11*b^11 + 26*b^10 + 15*b^9 + 2*b^8 - b^7 + 15*b^6 + 20*b^5 + 17*b^4 - 19*b^2 - 27*b - 7) * he
  refine ⟨hz.unit,?_,?_⟩
  · change Gap b 5 (hz.unit : R)
    refine ⟨b^4 + b + 1,1+b*(b^14 + b^12 - b^9 - b^7 - b^6 - 2*b^5 - b^4 - b^3 - b^2 - b),?_,tail_not_dvd hb _⟩
    rw [IsUnit.unit_spec]
    unfold z
    linear_combination (-b^9 - b^7 + b^4 + b^2 + b + 2) * he
  · exact fun h => False.elim ((by decide : level 5 ≠ 9) h)

set_option maxHeartbeats 5000000 in
theorem generator6 (hb : Prime b) (he : b^17=2) :
    ∃ u : Rˣ, UnitGap b (level 6) (u:R) := by
  let z := (b^16 - b^14 - b^13 - b^12 + b^6 - b^4 - 2*b^3 - 2*b^2 + 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨b^16 - b^13 + b^12 - b^8 + 2*b^7 - b^6 - b^4 + 2*b^3 - 2*b^2 + 2*b - 3,?_⟩
    unfold z
    linear_combination (b^15 - b^13 - 2*b^12 + b^10 - 2*b^7 + 2*b^6 + b^5 - b^4 - 2*b^3 - 2*b^2 - b + 2) * he
  refine ⟨hz.unit,?_,?_⟩
  · change Gap b 6 (hz.unit : R)
    refine ⟨b^6 + b^3 + b^2 + 1,1+b*(-b^16 - b^15 - b^12 - b^11 - b^9 - b^8 - b^7 - 2*b^6 - 2*b^5 + b^2 - 1),?_,tail_not_dvd hb _⟩
    rw [IsUnit.unit_spec]
    unfold z
    linear_combination (b^13 + b^12 + b^9 + b^8 + b^6 + b^5 + b^4 + 2*b^3 + 2*b^2) * he
  · exact fun h => False.elim ((by decide : level 6 ≠ 9) h)

set_option maxHeartbeats 5000000 in
theorem generator7 (hb : Prime b) (he : b^17=2) :
    ∃ u : Rˣ, UnitGap b (level 7) (u:R) := by
  let z := (-1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-1,?_⟩
    unfold z
    linear_combination (0) * he
  refine ⟨hz.unit,?_,?_⟩
  · change Gap b 8 (hz.unit : R)
    refine ⟨1,1+b*(-b^16),?_,tail_not_dvd hb _⟩
    rw [IsUnit.unit_spec]
    unfold z
    linear_combination (b^17 + 1) * he
  · exact fun h => False.elim ((by decide : level 7 ≠ 9) h)

set_option maxHeartbeats 5000000 in
theorem generator8 (hb : Prime b) (he : b^17=2) :
    ∃ u : Rˣ, UnitGap b (level 8) (u:R) := by
  let z := (-4*b^16 + 4*b^14 + 6*b^13 + 6*b^12 + 2*b^11 - 2*b^10 - 8*b^9 - 8*b^8 - 6*b^7 + 3*b^6 + 8*b^5 + 12*b^4 + 6*b^3 - b^2 - 10*b - 11 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-5*b^16 + 2*b^15 + 7*b^14 - 4*b^13 - 4*b^12 + 6*b^10 + 2*b^9 - 9*b^8 + 6*b^6 + 4*b^5 - 7*b^4 - 6*b^3 + 9*b^2 + 4*b - 3,?_⟩
    unfold z
    linear_combination (20*b^15 - 8*b^14 - 48*b^13 - 6*b^12 + 26*b^11 + 28*b^10 - 8*b^9 - 6*b^8 + 38*b^7 + 2*b^6 - 55*b^5 - 58*b^4 + 23*b^3 + 68*b^2 + 7*b - 16) * he
  refine ⟨hz.unit,?_,?_⟩
  · change Gap b 9 (hz.unit : R)
    refine ⟨b^3 + b + 1,1+b*(-b^16 - 3*b^15 - 3*b^14 - 2*b^13 + 2*b^11 + 3*b^10 + 3*b^9 + b^8 - b^7 - 4*b^6 - 4*b^5 - 3*b^4 + b^3 + 4*b^2 + 5*b + 2),?_,tail_not_dvd hb _⟩
    rw [IsUnit.unit_spec]
    unfold z
    linear_combination (b^19 + 3*b^18 + 3*b^17 + 2*b^16 - 2*b^14 - 3*b^13 - 3*b^12 - b^11 + b^10 + 4*b^9 + 4*b^8 + 3*b^7 - b^6 - 4*b^5 - 5*b^4 - 2*b^3 + b^2 + 6*b + 6) * he
  · intro _
    refine ⟨b^12 + b^3 + b + 1,-3*b^16 - 3*b^15 - b^14 + b^13 - 3*b^10 - 5*b^9 - 5*b^8 - 2*b^7 - 3*b^6 + b^3 + b^2 - 3*b - 8,?_⟩
    rw [IsUnit.unit_spec]
    unfold z
    linear_combination (3*b^25 + 3*b^24 + b^23 - b^22 + 3*b^19 + 5*b^18 + 5*b^17 + 2*b^16 + 3*b^15 - 2*b^13 - b^12 - b^11 + 3*b^10 + 6*b^9 + 6*b^8 + 5*b^7 + 2*b^6 - 2*b^5 - 4*b^4 + 2*b^2 + 6*b + 6) * he

abbrev Code := Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Unit

theorem family_full (hb : Prime b) (he : b^17=2) : Family b 0 Code := by
  apply family_add (r:=0) hb (by decide) (generator0 hb he)
  apply family_add (r:=1) hb (by decide) (generator1 hb he)
  apply family_add (r:=2) hb (by decide) (generator2 hb he)
  apply family_add (r:=3) hb (by decide) (generator3 hb he)
  apply family_add (r:=4) hb (by decide) (generator4 hb he)
  apply family_add (r:=5) hb (by decide) (generator5 hb he)
  apply family_add (r:=6) hb (by decide) (generator6 hb he)
  apply family_add (r:=7) hb (by decide) (generator7 hb he)
  apply family_add (r:=8) hb (by decide) (generator8 hb he)
  exact family_empty b

end Fermat517.UnitCert

end
