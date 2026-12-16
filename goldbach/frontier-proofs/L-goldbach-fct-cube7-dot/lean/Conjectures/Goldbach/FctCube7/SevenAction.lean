import Mathlib.Algebra.Field.ZMod
import Conjectures.Goldbach.FctCube7.OddTrace
import Conjectures.Goldbach.FctCube7.XSevenPoint
import Conjectures.Goldbach.FnsTwistsAtTwo.TorsionCount
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
Actual geometric 7-torsion in Poonen, Schaefer and Stoll, section 6.
The division-polynomial criterion is the TorsionCount module of
FnsTwistsAtTwo. Degree gives at most 49 points; without a stable
subgroup, existence of one nonzero torsion point forces equality.
-/
namespace FctCubeSeven.SevenAction

open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open CubeSeven.XSeven Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

abbrev Gal := Kbar ≃ₐ[ℚ] Kbar
abbrev V := Fin 2 → ZMod 7
noncomputable abbrev EC (W : WeierstrassCurve ℚ) := W.toAffine.baseChange Kbar

noncomputable def tors (W : WeierstrassCurve ℚ) : AddSubgroup (EC W).Point :=
  ((7 : ℕ) • AddMonoidHom.id (EC W).Point).ker

private theorem killed (W : WeierstrassCurve ℚ) (P : tors W) :
    (7 : ℕ) • P = 0 := by
  apply Subtype.ext
  exact P.property

noncomputable abbrev modSeven (W : WeierstrassCurve ℚ) : Module (ZMod 7) (tors W) :=
  AddCommGroup.zmodModule (killed W)

variable (W : WeierstrassCurve ℚ) [W.IsElliptic] (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)

include h₁ h₃ in
private theorem tors_bound :
    ∃ S : Finset (EC W).Point, S.card ≤ 49 ∧ ∀ P : tors W, P.val ∈ S := by
  have e₁ : (EC W).a₁ = 0 := by
    change algebraMap ℚ Kbar W.a₁ = 0
    rw [h₁, map_zero]
  have e₃ : (EC W).a₃ = 0 := by
    change algebraMap ℚ Kbar W.a₃ = 0
    rw [h₃, map_zero]
  have h₇ : ((7 : ℤ) : Kbar) ≠ 0 := by norm_num
  have hn : ¬ Even (7 : ℤ) := by decide
  let Xs := ((EC W).preΨ 7).roots.toFinset
  have hs : Xs.card ≤ 24 := by
    have hcard : Xs.card ≤ ((EC W).preΨ 7).natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
    rw [(EC W).natDegree_preΨ h₇, ite_eq_right hn] at hcard
    exact hcard
  let : (EC W).IsElliptic := show (W.map (algebraMap ℚ Kbar)).IsElliptic from inferInstance
  choose y hy using TorsionCount.exists_point e₁ e₃
  let f : Kbar → (EC W).Point := fun x => Point.some x (y x) (hy x)
  refine ⟨insert 0 ((Xs.image f) ∪ (Xs.image fun x => -f x)), ?_, ?_⟩
  · refine (Finset.card_insert_le _ _).trans ?_
    have h := Finset.card_union_le (Xs.image f) (Xs.image fun x => -f x)
    have ha : (Xs.image f).card ≤ 24 := Finset.card_image_le.trans hs
    have hb : (Xs.image fun x => -f x).card ≤ 24 := Finset.card_image_le.trans hs
    omega
  · rintro ⟨(_ | ⟨x,z,hz⟩), he⟩
    · exact Finset.mem_insert_self _ _
    have h0 := (TorsionCount.smul_eq_zero_iff_ΨSq e₁ e₃ hz 7).mp he
    have hx : x ∈ Xs := by
      unfold Xs
      rw [Multiset.mem_toFinset,
        mem_roots ((EC W).preΨ_ne_zero h₇), IsRoot]
      change ((EC W).ΨSq 7).eval x = 0 at h0
      rw [WeierstrassCurve.ΨSq, ite_eq_right hn, mul_one, eval_pow, pow_eq_zero_iff two_ne_zero] at h0
      exact h0
    apply Finset.mem_insert_of_mem
    rw [Finset.mem_union]
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep
        (P := Point.some x z hz) (Q := f x) rfl with eq | eq
    · exact Or.inl (Finset.mem_image.mpr ⟨x,hx,eq.symm⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨x,hx,eq.symm⟩)

private noncomputable def operation (g : Gal) : tors W →+ tors W :=
  let f := Point.map (W' := W.toAffine) g.toAlgHom
  { toFun := fun P => ⟨f P.val, show (7 : ℕ) • f P.val = 0 by
      rw [← map_nsmul, show (7 : ℕ) • P.val = 0 from P.property, map_zero]⟩
    map_zero' := Subtype.ext (map_zero f)
    map_add' := fun _ _ => Subtype.ext (map_add f _ _) }

include h₁ h₃ in
theorem rank_two (h : ¬StableSeven W) :
    letI := modSeven W
    Module.finrank (ZMod 7) (tors W) = 2 := by
  let := modSeven W
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨S,hs,hsub⟩ := tors_bound W h₁ h₃
  let f : tors W → S := fun P => ⟨P.val, hsub P⟩
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun t : S => t.val) e)
  let : Fintype (tors W) := Fintype.ofInjective f inj
  have hcard := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe, Module.card_eq_pow_finrank (K := ZMod 7), ZMod.card] at hcard
  have upper : Module.finrank (ZMod 7) (tors W) ≤ 2 := by
    by_contra! hi
    have hp : 7^3 ≤ 7^Module.finrank (ZMod 7) (tors W) :=
      Nat.pow_le_pow_right (by decide) hi
    omega
  suffices lower : ¬Module.finrank (ZMod 7) (tors W) ≤ 1 by omega
  intro hj
  obtain ⟨P,hP⟩ := finrank_le_one_iff.mp hj
  have e₁ : (EC W).a₁ = 0 := by
    change algebraMap ℚ Kbar W.a₁ = 0
    rw [h₁, map_zero]
  have e₃ : (EC W).a₃ = 0 := by
    change algebraMap ℚ Kbar W.a₃ = 0
    rw [h₃, map_zero]
  let : (EC W).IsElliptic := show (W.map (algebraMap ℚ Kbar)).IsElliptic from inferInstance
  obtain ⟨Q,hQ,h7⟩ := exists_nonzero_prime_torsion e₁ e₃ (by decide : Nat.Prime 7)
  have hn : P.val ≠ 0 := by
    intro e
    obtain ⟨a,ha⟩ := hP ⟨Q,h7⟩
    rw [show P = 0 from Subtype.ext e, smul_zero] at ha
    exact hQ (congrArg Subtype.val ha.symm)
  apply h
  refine ⟨P.val, hn, P.property, ?_⟩
  intro g
  obtain ⟨a,ha⟩ := hP (operation W g P)
  exact ⟨a.val, congrArg Subtype.val ha.symm⟩


open Matrix

def Realizes (ρ : Gal →* OddTrace.Mat (ZMod 7)) : Prop :=
  ∃ e : V ≃+ tors W, ∀ g v, (e (ρ g *ᵥ v)).val =
    Point.map (W' := W.toAffine) g.toAlgHom (e v).val

def Irred (ρ : Gal →* OddTrace.Mat (ZMod 7)) : Prop :=
  ∀ v : V, v ≠ 0 → ∃ g : Gal, ∀ a : ZMod 7, ρ g *ᵥ v ≠ a • v

omit [W.IsElliptic] in
theorem noLine_of_realizes (h : ¬StableSeven W) {ρ : Gal →* OddTrace.Mat (ZMod 7)}
    (hr : Realizes W ρ) : Irred ρ := by
  obtain ⟨e,he⟩ := hr
  intro v hv
  by_contra! hn
  have hp : (e v).val ≠ 0 := by
    intro E
    exact hv (e.injective ((show e v = 0 from Subtype.ext E).trans (map_zero e).symm))
  apply h
  refine ⟨(e v).val,hp,(e v).property,?_⟩
  intro g
  obtain ⟨a,ha⟩ := hn g
  refine ⟨a.val, ?_⟩
  rw [← he,ha, ← ZMod.natCast_zmod_val a, Nat.cast_smul_eq_nsmul, map_nsmul]
  simp

include h₁ h₃ in
theorem matrix_action (h : ¬StableSeven W) :
    ∃ ρ : Gal →* OddTrace.Mat (ZMod 7), Realizes W ρ ∧ Irred ρ := by
  let := modSeven W
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨S,_,hsub⟩ := tors_bound W h₁ h₃
  let f : tors W → S := fun P => ⟨P.val,hsub P⟩
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun t : S => t.val) e)
  let : Fintype (tors W) := Fintype.ofInjective f inj
  let b := Module.finBasisOfFinrankEq (ZMod 7) (tors W) (rank_two W h₁ h₃ h)
  let L := fun g : Gal => (operation W g).toZModLinearMap 7
  have h1 : L 1 = LinearMap.id := by
    apply LinearMap.ext
    intro P
    apply Subtype.ext
    exact Point.map_id (W' := W.toAffine) P.val
  have hmul (g h : Gal) : L (g*h) = (L g).comp (L h) := by
    apply LinearMap.ext
    intro P
    apply Subtype.ext
    exact (Point.map_map (W' := W.toAffine) h.toAlgHom g.toAlgHom P.val).symm
  let ρ : Gal →* OddTrace.Mat (ZMod 7) :=
    { toFun := fun g => LinearMap.toMatrix b b (L g)
      map_one' := by rw [h1, LinearMap.toMatrix_id]
      map_mul' := fun g h => by rw [hmul, LinearMap.toMatrix_comp b b b] }
  suffices hr : Realizes W ρ from ⟨ρ,hr,noLine_of_realizes W h hr⟩
  refine ⟨b.equivFun.symm.toAddEquiv, ?_⟩
  intro g v
  change (b.equivFun.symm (LinearMap.toMatrix b b (L g) *ᵥ v)).val =
    (L g (b.equivFun.symm v)).val
  obtain ⟨x,rfl⟩ := b.equivFun.surjective v
  have he : LinearMap.toMatrix b b (L g) *ᵥ b.equivFun x = b.equivFun (L g x) :=
    LinearMap.toMatrix_mulVec_repr b b (L g) x
  rw [he, b.equivFun.symm_apply_apply, b.equivFun.symm_apply_apply]

end FctCubeSeven.SevenAction
