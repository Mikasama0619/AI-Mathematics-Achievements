import Conjectures.Goldbach.FctCube7.Pack0006
import Conjectures.Goldbach.FctCube7.Pack0019
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Conjectures.Goldbach.FctCube7.Pack0008

section

/-! Orbit of the roots on a simple-plus-septic factorization, proved by
distinct powers of the dyadic norm, not by counting approximate roots. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open NumberField Polynomial
open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {L:Type} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L]

theorem septic_minpoly {t:L} {g:ℚ_[2][X]} (hg:g.Monic) (hd:g.natDegree=7)
    (hroot:g.aeval t=0) (ht:‖t‖^7=1/4) : minpoly ℚ_[2] t=g := by
  let p := minpoly ℚ_[2] t
  have hInt : IsIntegral ℚ_[2] t := ⟨g,hg,hroot⟩
  have hm : p.Monic := minpoly.monic hInt
  have hp : p ∣ g := minpoly.dvd ℚ_[2] t hroot
  have h7 : p.natDegree≤7 := (natDegree_le_of_dvd hp hg.ne_zero).trans hd.le
  have h7' : p.natDegree=7 := by
    by_contra hn
    have hlt : p.natDegree<7 := lt_of_le_of_ne h7 hn
    have hr := congrArg (aeval t : ℚ_[2][X] →ₐ[ℚ_[2]] L) (p.as_sum_range_C_mul_X_pow' hlt)
    have hroot' : p.aeval t=0 := minpoly.aeval ℚ_[2] t
    rw [hroot',map_sum,←Fin.sum_univ_eq_sum_range] at hr
    let a : Fin 7→ℚ_[2] := fun i=>p.coeff i.val*(2:ℚ_[2])^weight i
    have ha : ∑ i:Fin 7, algebraMap ℚ_[2] L (a i)*basisTerm t i=0 := by
      rw [hr]
      apply Finset.sum_congr rfl
      intro i _
      simp only [a,map_mul,map_pow,map_ofNat,aeval_C,aeval_X,basisTerm]
      field_simp
    let i : Fin 7 := ⟨p.natDegree,hlt⟩
    have h0 := weighted_sum_faithful ht a ha i
    have h1 : a i≠0 := mul_ne_zero (by simpa only [i,hm.coeff_natDegree] using
      (show (1:ℚ_[2])≠0 from one_ne_zero)) (pow_ne_zero _ (by norm_num))
    exact h1 h0
  exact (eq_of_monic_of_dvd_of_natDegree_le hm hg hp (hd.trans_le h7'.ge)).symm


variable {K:Type} [Field K] [NumberField K] [IsAlgClosure ℚ_[2] L]

private theorem form_octQ : (f 0).map (Int.castRingHom ℚ) = Smooth.form ℚ (Smooth.original 3) := by
  simp [f,Smooth.form,Smooth.original,
    C5.Octic.Row.value,Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_C,Polynomial.map_X, map_intCast]
  <;> ring

private theorem form_octP : (f 0).map (Int.castRingHom ℚ_[2]) = Smooth.form ℚ_[2] (Smooth.original 3) := by
  simp [f,Smooth.form,Smooth.original,
    C5.Octic.Row.value,Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_C,Polynomial.map_X, map_intCast]
  <;> ring

private theorem root_norm {α:ℤ_[2]} {t:L}
    (hmod:PadicInt.toZModPow (p:=2) 3 α=(5:ZMod 8))
    (ht:(septicPoly (α:ℚ_[2])).aeval t=0) : ‖t‖^7=1/4 := by
  obtain ⟨h0,hlo,hhi⟩ := septic_limits hmod
  let g := (algebraMap ℚ_[2] L).comp (algebraMap ℤ_[2] ℚ_[2])
  have hmap : (algebraMap ℤ_[2] ℚ_[2]) ∘ rowAtRoot α=rowAtRoot (α:ℚ_[2]) := row_map _ _
  have he : t^7+g (rowAtRoot α 0)+(∑ i:Fin 6, g (rowAtRoot α i.succ)*t^(i.val+1))=0 := by
    rw [septicPoly,map_add,map_pow,aeval_X,map_sum,Fin.sum_univ_succ] at ht
    simp only [map_mul,map_pow,aeval_X,aeval_C,Fin.val_zero,pow_zero,mul_one,Fin.val_succ,←hmap,
      Function.comp_apply,←add_assoc] at ht
    exact ht
  have hg (i:Fin 7) : ‖g (rowAtRoot α i)‖=‖rowAtRoot α i‖ := by
    simp only [g,RingHom.comp_apply,norm_algebraMap',PadicInt.algebraMap_apply,PadicInt.norm_coe]
  exact septic_norm (fun i=>g (rowAtRoot α i.succ)) ((hg 0).trans h0)
    (fun i hi => (hg i.succ).trans_le (hlo i hi)) (fun i hi => (hg i.succ).trans_le (hhi i hi)) he

theorem c10_split {θ:𝓞 K} (hθ:θ^8=C5.Octic.Row.value θ (Smooth.original 3))
    (P:PowerBasis ℚ K) (hp:P.gen=(θ:K)) :
    ∃ α:ℤ_[2], PadicInt.toZModPow (p:=2) 72 α=alphaSeed ∧
      (∃ ρ:K→ₐ[ℚ]L, ρ (θ:K)=algebraMap ℚ_[2] L (α:ℚ_[2])) ∧
      (∀ s:K→ₐ[ℚ]L, s (θ:K)=algebraMap ℚ_[2] L (α:ℚ_[2]) ∨
        (septicPoly (α:ℚ_[2])).aeval (s (θ:K))=0) ∧
      ∀ t:L, (septicPoly (α:ℚ_[2])).aeval t=0 → ‖t‖^7=1/4 := by
  obtain ⟨w,hw⟩ := root_near 0
  let α : ℤ_[2] := (centre 0:ℤ_[2])+2^72*w
  have ha : (f 0).aeval α=0 := hw
  have hmod : PadicInt.toZModPow (p:=2) 3 α=(5:ZMod 8) := by
    simp only [α,map_add,map_mul,map_pow,map_ofNat,map_intCast,
      show (2:ZMod 8)^72=0 by decide +kernel,zero_mul,add_zero]
    decide +kernel
  let a : L := algebraMap ℚ_[2] L (α:ℚ_[2])
  have hα : (Smooth.form ℚ (Smooth.original 3)).aeval a=0 := by
    have h := map_aeval_eq_aeval_map (φ:=Int.castRingHom ℚ)
      (ψ:=(algebraMap ℚ_[2] L).comp (algebraMap ℤ_[2] ℚ_[2])) (by ext; simp) (f 0) α
    rw [ha,map_zero,form_octQ] at h
    exact h.symm
  have hθK : (θ:K)^8=C5.Octic.Row.value (θ:K) (Smooth.original 3) := by
    simpa only [map_pow,C5.Octic.Row.value_map] using congrArg (algebraMap (𝓞 K) K) hθ
  have hfθ : (Smooth.form ℚ (Smooth.original 3)).aeval (θ:K)=0 := by
    rw [Smooth.form_eval,hθK,sub_self]
  have hmin : minpoly ℚ P.gen=Smooth.form ℚ (Smooth.original 3) := by
    rw [hp]
    exact (minpoly.eq_of_irreducible_of_monic (Smooth.irreducible_form 3) hfθ
      (Smooth.form_monic ℚ _)).symm
  have ha' : (minpoly ℚ P.gen).aeval a=0 := hmin.symm ▸ hα
  let ρ := P.lift a ha'
  have hρ : ρ (θ:K)=a := by rw [←hp];exact P.lift_gen a ha'
  have hM : PadicInt.toZModPow (p:=2) 72 α=alphaSeed := by
    simp only [α,map_add,map_mul,map_pow,map_ofNat,map_intCast,
      show (2:Base)^72=0 by decide +kernel,zero_mul,add_zero]
    decide +kernel
  refine ⟨α,hM,⟨ρ,hρ⟩,?_,fun _ h=>root_norm hmod h⟩
  intro s
  have hf : (Smooth.form ℚ_[2] (Smooth.original 3)).aeval (s (θ:K))=0 := by
    rw [Smooth.form_eval]
    have h := congrArg s.toRingHom hθK
    simp only [map_pow,C5.Octic.Row.value_map] at h
    exact sub_eq_zero.mpr h
  rw [←form_octP,factor_with α ha,map_mul,map_sub,aeval_X,aeval_C] at hf
  exact (mul_eq_zero.mp hf).imp sub_eq_zero.mp id

end
end FctCubeSeven.GridFrames.C10Dyadic

end

section

/-! Orbit of the roots on a simple-plus-septic factorization, proved by
distinct powers of the dyadic norm, not by counting approximate roots. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open NumberField Polynomial Octic Octic.Flex
open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {L:Type} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L]

variable {K:Type} [Field K] [NumberField K] [IsAlgClosure ℚ_[2] L]

def localTranslate (g:Gal(L/ℚ_[2])) (s:K →ₐ[ℚ] L) : K →ₐ[ℚ] L :=
  (g.toRingHom.comp s.toRingHom).toRatAlgHom

theorem one_plus_seven {θ:K} (P:PowerBasis ℚ K) (hP:P.gen=θ)
    (τ:(K→ₐ[ℚ] L)≃Idx) {p:Gal(L/ℚ_[2])→Idx→Idx}
    (hPerm:∀ g ρ,p g (τ ρ)=τ (localTranslate g ρ))
    (α:ℚ_[2]) (G:ℚ_[2][X]) (hG:G.Monic) (hd:G.natDegree=7)
    (hNewton:∀ t:L,G.aeval t=0→‖t‖^7=1/4)
    (hsplit:∀ ρ:K→ₐ[ℚ]L, ρ θ=algebraMap ℚ_[2] L α ∨ G.aeval (ρ θ)=0)
    (hA:∃ ρ:K→ₐ[ℚ]L, ρ θ=algebraMap ℚ_[2] L α) :
    ∃ a:Idx, (∀ g,p g a=a) ∧ ∀ i l:Idx,i≠a→l≠a→∃ g,p g i=l := by
  obtain ⟨ρ,hρ⟩ := hA
  refine ⟨τ ρ,?_,?_⟩
  · intro g
    rw [hPerm]
    congr 1
    apply P.algHom_ext
    rw [hP,show localTranslate g ρ θ = g (ρ θ) from rfl,hρ,g.commutes]
  intro i l hi hl
  obtain ⟨s,rfl⟩ := τ.surjective i
  obtain ⟨t,rfl⟩ := τ.surjective l
  have hn (z:K→ₐ[ℚ]L) (hn:τ z≠τ ρ) : G.aeval (z θ)=0 := by
    apply (hsplit z).resolve_left
    intro hh
    apply hn
    congr 1
    apply P.algHom_ext
    rw [hP]
    exact hh.trans hρ.symm
  have h1 := hn s hi
  have h2 := hn t hl
  have hc : IsConjRoot ℚ_[2] (t θ) (s θ) :=
    (septic_minpoly hG hd h2 (hNewton _ h2)).trans
      (septic_minpoly hG hd h1 (hNewton _ h1)).symm
  obtain ⟨g,hg⟩ := hc.exists_algEquiv
  refine ⟨g,?_⟩
  rw [hPerm]
  congr 1
  apply P.algHom_ext
  rw [hP]
  exact hg

end
end FctCubeSeven.GridFrames.C10Dyadic

end

section

/-! Specialize the 1+7 orbit theorem to the frozen C10 octic. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open NumberField Octic Octic.Flex Polynomial
open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {K L:Type} [Field K] [NumberField K] [NormedField L] [CharZero L] [NormedAlgebra ℚ_[2] L]
    [IsUltrametricDist L] [IsAlgClosure ℚ_[2] L]

theorem c10_orbits {θ:𝓞 K} (hθ:θ^8=C5.Octic.Row.value θ (Smooth.original 3))
    (P:PowerBasis ℚ K) (hp:P.gen=(θ:K))
    (τ:(K→ₐ[ℚ]L)≃Idx) {p:Gal(L/ℚ_[2])→Idx→Idx}
    (hPerm:∀ g ρ,p g (τ ρ)=τ (localTranslate g ρ)) :
    ∃ a:Idx, (∀ g,p g a=a) ∧ ∀ i l:Idx,i≠a→l≠a→∃ g,p g i=l := by
  obtain ⟨α,_,ha,hSplit,hNewton⟩ := c10_split (L:=L) hθ P hp
  exact one_plus_seven P hp τ hPerm (α:ℚ_[2]) (septicPoly (α:ℚ_[2]))
    (septic_monic _) (septic_degree _) hNewton hSplit ha

end
end FctCubeSeven.GridFrames.C10Dyadic

end
