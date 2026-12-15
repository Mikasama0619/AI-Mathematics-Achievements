import Conjectures.Goldbach.Anon16Fermat5p17.BReal
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/- Adapted from the verified Anon16Fermat5p13 at f3ac09af5d4b, conductor changed to 17. -/

noncomputable section
namespace F517Real.Digits
open NumberField NumberField.InfinitePlace

theorem real_places : nrRealPlaces K = 8 := (IsTotallyReal.finrank K).symm.trans degree

theorem tor (x : NumberField.Units.torsion K) : x.val^17 = x.val := by
  by_cases! hc : 2 < orderOf x.val
  · rw [← orderOf_units] at hc
    have hroot := (IsPrimitiveRoot.orderOf (x.val:R)).map_of_injective
      (f:=algebraMap R K) (IsFractionRing.injective R K)
    linarith [IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hc hroot,real_places]
  · interval_cases hi : orderOf x.val
    · linarith [orderOf_pos_iff.2 ((CommGroup.mem_torsion x.1).1 x.2)]
    · rw [orderOf_eq_one_iff.1 hi, one_pow]
    · have he := pow_orderOf_eq_one x.val
      rw [hi] at he
      rw [show (17:ℕ)=2*8+1 by decide,pow_succ,pow_mul,he,one_pow,one_mul]

abbrev Bucket := Fin (NumberField.Units.rank K) → Fin 17

theorem card : Fintype.card Bucket = 17^7 := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,NumberField.Units.rank,
    card_eq_nrRealPlaces_add_nrComplexPlaces,real_places,IsTotallyReal.nrComplexPlaces_eq_zero]

def represent (c : Bucket) : Rˣ :=
  ∏ i, NumberField.Units.fundSystem K i ^ (c i).val

theorem decomp (u : Rˣ) : ∃ c : Bucket, ∃ v : Rˣ, u = represent c * v^17 := by
  obtain ⟨⟨ζ,e⟩,hu,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  refine ⟨fun i => ⟨(e i % 17).toNat,by omega⟩,
    ζ.val * ∏ i, NumberField.Units.fundSystem K i ^ (e i / 17),?_⟩
  change u = ζ.val * ∏ i, NumberField.Units.fundSystem K i ^ (e i) at hu
  rw [hu,represent,mul_pow,tor,mul_left_comm _ ζ.val,←Finset.prod_pow,←Finset.prod_mul_distrib]
  apply congrArg (ζ.val * ·)
  apply Finset.prod_congr rfl
  intro i _
  dsimp only
  rw [←zpow_natCast,←zpow_natCast,←zpow_mul,←zpow_add]
  congr 1
  norm_num
  omega

theorem cover {I : Type} [Fintype I] (hc : Fintype.card I = 17^7)
    (f : I → Rˣ) (hinj : ∀ i j (v : Rˣ), f i = f j * v^17 → i=j)
    (u : Rˣ) : ∃ i, ∃ v : Rˣ, f i = u * v^17 := by
  classical
  choose t v hv using fun i => decomp (f i)
  have hi : Function.Injective t := by
    intro i j he
    apply hinj i j (v i/v j)
    rw [hv i,hv j,he,div_pow]
    simp [mul_assoc]
  have hs := ((Fintype.bijective_iff_injective_and_card t).mpr ⟨hi,hc.trans card.symm⟩).2
  obtain ⟨c,w,hw⟩ := decomp u
  obtain ⟨i,hi'⟩ := hs c
  refine ⟨i,v i/w,?_⟩
  rw [hw,hv i,hi',div_pow]
  simp [mul_assoc]

end F517Real.Digits
