import Conjectures.Goldbach.FctCube7.Pack0010
import Conjectures.Goldbach.FctCube7.SmoothUnits
import Conjectures.Goldbach.FctCube7.Pack0020

section

/-! Bind the three stored global generators to the five polynomials checked in the residue table. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open NumberField
open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def rowCoeff (r:C5.Octic.Row) : Fin 8→ℤ :=
  ![r.a,r.b,r.c,r.d,r.e,r.f,r.g,r.h]

def unitData (i:Fin 3) := Smooth.markers 3 (Smooth.markIndex 3 i.succ)

def unitPoly (i:Fin 3) (j:Fin 8) : ℤ_[2] := (rowCoeff (unitData i).num j:ℤ_[2])

def unitIndex (i:Fin 3) : Fin 5 := ⟨i.val,by omega⟩

theorem unit_poly_mod (i:Fin 3) : modData ∘ unitPoly i=poly (unitIndex i) := by
  funext j
  simp only [Function.comp_apply,unitPoly,map_intCast]
  fin_cases i <;> fin_cases j <;> decide +kernel

variable {K L:Type} [Field K] [NumberField K] [NormedField L] [CharZero L]
    [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L]

private theorem ambient_int (a:ℤ) : (ambient (a:ℤ_[2]):L)=(a:L) := map_intCast _ a

private theorem row_eval (t:L) (r:C5.Octic.Row) :
    eval8 ambient t (fun j=>(rowCoeff r j:ℤ_[2]))=C5.Octic.Row.value t r := by
  simp [eval8,Fin.sum_univ_succ,rowCoeff,ambient_int,C5.Octic.Row.value]
  <;> ring

private theorem c10_generator {θ:𝓞 K} (hθ:θ^8=C5.Octic.Row.value θ (Smooth.original 3)) :
    (Smooth.generator 3 θ hθ:K)=(θ:K) := by
  change C5.Octic.Row.value (θ:K) (Smooth.genData 3).num/(Smooth.genData 3).den=(θ:K)
  rw [show (Smooth.genData 3).num=C5.Octic.Row.point from rfl,
    show (Smooth.genData 3).den=1 from rfl,Int.cast_one,div_one,C5.Octic.Row.value_point]

theorem unit_eval {θ:𝓞 K} (hθ:θ^8=C5.Octic.Row.value θ (Smooth.original 3))
    (s:K→ₐ[ℚ]L) (i:Fin 3) :
    s (Smooth.unitVal 3 θ hθ i.succ)=
      eval8 ambient (s (θ:K)) (unitPoly i)/((unitData i).den:L) := by
  have hi : ¬ ((3:Fin 4)=3 ∧ i.succ=0) := fun h=>Fin.succ_ne_zero i h.2
  rw [Smooth.unitVal,ite_eq_right hi]
  change s (C5.Octic.Row.value (Smooth.generator 3 θ hθ:K) (unitData i).num/
      ((unitData i).den:K))=_
  rw [c10_generator hθ,map_div₀,map_intCast,
    show eval8 ambient (s (θ:K)) (unitPoly i)=_ from row_eval (s (θ:K)) (unitData i).num]
  exact congrArg (fun x:L=>x/((unitData i).den:L))
    (C5.Octic.Row.value_map s.toRingHom (θ:K) (unitData i).num)

theorem unit_ratio {θ:𝓞 K} (hθ:θ^8=C5.Octic.Row.value θ (Smooth.original 3))
    (s t:K→ₐ[ℚ]L) (i:Fin 3) :
    t (Smooth.unitVal 3 θ hθ i.succ)/s (Smooth.unitVal 3 θ hθ i.succ)=
      eval8 ambient (t (θ:K)) (unitPoly i)/eval8 ambient (s (θ:K)) (unitPoly i) := by
  have hd : ((unitData i).den:L)≠0 := by
    fin_cases i <;> norm_num [unitData,Smooth.markIndex,Smooth.markers]
  rw [unit_eval hθ t,unit_eval hθ s,div_div_div_cancel_right₀ hd]

end
end FctCubeSeven.GridFrames.C10Dyadic

end

section

/-! Square-class separation for the three actual global units and arbitrary
local cubics in the two prescribed residue classes. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open NumberField Polynomial IntermediateField Octic.Flex
open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {K L:Type} [Field K] [NumberField K] [NormedField L] [CharZero L]
    [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L] [IsAlgClosure ℚ_[2] L] [IsAlgClosed L]
    {θ:𝓞 K}

private theorem map_selected (s:K→ₐ[ℚ]L) (b:Bool) (v:K) :
    s (if b then v else 1)=pick b (s v) := by
  cases b <;> simp [pick]

private theorem product_ambient_fixed (g:Gal(L/ℚ_[2])) {v:L} (hv:g v=v)
    (b₀ b₁ b₂ b₃ b₄:Bool) :
    g (product5 b₀ b₁ b₂ b₃ b₄ (normalSquare v))=
      product5 b₀ b₁ b₂ b₃ b₄ (normalSquare v) := by
  have h (j:Fin 5) : g (normalSquare v j)=normalSquare v j := by
    fin_cases j <;> simp [normalSquare,map_pow,map_div₀,map_ofNat,hv]
  have hp (b:Bool) (j:Fin 5) : g (pick b (normalSquare v j))=pick b (normalSquare v j) := by
    cases b <;> simp [pick,h]
  simp only [product5,map_mul,hp]

theorem actual_separation (loc:(K→ₐ[ℚ]L)≃Idx)
    (hθ:θ^8=C5.Octic.Row.value θ (Smooth.original 3))
    (P:PowerBasis ℚ K) (hp:P.gen=(θ:K))
    (F₁ F₂:Fin 8→ℤ_[2]) (hM₁:modData ∘ F₁=poly 3) (hM₂:modData ∘ F₂=poly 4)
    (x:K) (q:ℚ) (e:Fin 4→Bool) (z:K) (hx:x≠0) (hq:q≠0) (he0:e 0=false)
    (hxe:x=(q:K)*(∏ j,if e j then Smooth.unitVal 3 θ hθ j else 1)*z^2)
    (b c:Bool) (Z : (K→ₐ[ℚ]L)→(K→ₐ[ℚ]L)→L)
    (heZ:∀ s t:K→ₐ[ℚ]L,s≠t →
      t x/s x*(if b then eval8 ambient (t (θ:K)) F₁/eval8 ambient (s (θ:K)) F₁ else 1)*
        (if c then eval8 ambient (t (θ:K)) F₂/eval8 ambient (s (θ:K)) F₂ else 1)=(Z s t)^2)
    (hG:∀ g:Gal(L/ℚ_[2]),∀ s t,g (Z s t)=Z (localTranslate g s) (localTranslate g t)) :
    b=false ∧ c=false ∧ ∀ j,e j=false := by
  obtain ⟨α,hMα,⟨s,hs⟩,hSplit,hNewton⟩ := c10_split (L:=L) hθ P hp
  have ha : s (θ:K)=ambient α := hs
  obtain ⟨a,ha'⟩ := exists_ne (loc s)
  let t := loc.symm a
  have hst : s≠t := by
    intro he
    exact ha' ((loc.apply_symm_apply a).symm.trans (congrArg loc he).symm)
  let u := t (θ:K)
  have hu : (septicPoly (α:ℚ_[2])).aeval u=0 := by
    apply (hSplit t).resolve_left
    intro h
    apply hst
    apply P.algHom_ext
    rw [hp]
    exact hs.trans h.symm
  have huN := hNewton u hu
  let D := rowAtRoot α
  have hD := staged_coeffs hMα
  have hDC : (algebraMap ℤ_[2] ℚ_[2]) ∘ rowAtRoot α=rowAtRoot (α:ℚ_[2]) := row_map _ _
  have hRoot : u^7+eval7 ambient u D=0 := by
    have huv := hu
    rw [septicPoly,map_add,map_pow,aeval_X,map_sum] at huv
    simp only [map_mul,map_pow,aeval_X,aeval_C,←hDC,Function.comp_apply] at huv
    exact huv
  let F : Fin 5→Fin 8→ℤ_[2] := ![unitPoly 0,unitPoly 1,unitPoly 2,F₁,F₂]
  have hF (j:Fin 5) : modData ∘ F j=poly j := by
    fin_cases j
    · exact unit_poly_mod 0
    · exact unit_poly_mod 1
    · exact unit_poly_mod 2
    · exact hM₁
    · exact hM₂
  let Y (j:Fin 5) : L := eval8 ambient u (F j)/eval8 ambient (ambient α) (F j)
  let X (j:Fin 5) : L := normalFactor u j*Y j
  have hX (i:Fin 5) : ResidueRep u (X i) (generators i) :=
    generator_rep huN D hD hRoot α hMα (F i) i (hF i)
  have hY0 : t (Smooth.unitVal 3 θ hθ 1)/s (Smooth.unitVal 3 θ hθ 1)=Y 0 := by
    change _ = eval8 ambient u (unitPoly 0)/eval8 ambient (ambient α) (unitPoly 0)
    rw [←ha]
    exact unit_ratio hθ s t 0
  have hY1 : t (Smooth.unitVal 3 θ hθ 2)/s (Smooth.unitVal 3 θ hθ 2)=Y 1 := by
    change _ = eval8 ambient u (unitPoly 1)/eval8 ambient (ambient α) (unitPoly 1)
    rw [←ha]
    exact unit_ratio hθ s t 1
  have hY2 : t (Smooth.unitVal 3 θ hθ 3)/s (Smooth.unitVal 3 θ hθ 3)=Y 2 := by
    change _ = eval8 ambient u (unitPoly 2)/eval8 ambient (ambient α) (unitPoly 2)
    rw [←ha]
    exact unit_ratio hθ s t 2
  let A (ρ:K→ₐ[ℚ]L) := pick (e 1) (ρ (Smooth.unitVal 3 θ hθ 1))*
    pick (e 2) (ρ (Smooth.unitVal 3 θ hθ 2))*pick (e 3) (ρ (Smooth.unitVal 3 θ hθ 3))
  have hA (ρ:K→ₐ[ℚ]L) : ρ x=(q:L)*A ρ*(ρ z)^2 := by
    rw [hxe,Fin.prod_univ_four,he0]
    simp only [Bool.false_eq_true,not_false_eq_true,ite_eq_right,one_mul,map_mul,map_ratCast,map_pow,
      map_selected,A]
  let r := t z/s z
  have hz0 : z≠0 := by
    intro he
    apply hx
    rw [hxe,he]
    simp
  have hr : r≠0 := div_ne_zero ((map_ne_zero t).mpr hz0) ((map_ne_zero s).mpr hz0)
  have hqL : (q:L)≠0 := by exact_mod_cast hq
  have hRatio : t x/s x=(pick (e 1) (Y 0)*pick (e 2) (Y 1)*pick (e 3) (Y 2))*r^2 := by
    rw [hA t,hA s]
    calc
      _ = (A t/A s)*r^2 := by
        rw [show (q:L)*A t*(t z)^2=(q:L)*(A t*(t z)^2) by ring,
          show (q:L)*A s*(s z)^2=(q:L)*(A s*(s z)^2) by ring,
          mul_div_mul_left _ _ hqL,mul_div_mul_comm,←div_pow]
      _ = _ := by
        simp only [A,mul_div_mul_comm,←pick_div,hY0,hY1,hY2]
  have hSqZ := heZ s t hst
  rw [hRatio,ha] at hSqZ
  change pick (e 1) (Y 0)*pick (e 2) (Y 1)*pick (e 3) (Y 2)*r^2*
    pick b (Y 3)*pick c (Y 4)=(Z s t)^2 at hSqZ
  have hSqY : product5 (e 1) (e 2) (e 3) b c Y=(Z s t/r)^2 := by
    rw [div_pow,eq_div_iff (pow_ne_zero _ hr)]
    change (pick (e 1) (Y 0)*pick (e 2) (Y 1)*pick (e 3) (Y 2)*
      pick b (Y 3)*pick c (Y 4))*r^2=(Z s t)^2
    rw [←hSqZ]
    ring
  let y := product5 (e 1) (e 2) (e 3) b c (normalSquare u)*(Z s t/r)
  have hSq : product5 (e 1) (e 2) (e 3) b c X=y^2 := by
    change product5 (e 1) (e 2) (e 3) b c (fun j=>normalFactor u j*Y j)=_
    simp only [normalFactor_square,product5_mul,product5_square,hSqY,y,mul_pow]
  have hy : y∈ℚ_[2]⟮u⟯ := by
    apply in_septic
    intro g hg
    have hgs : localTranslate g s=s := by
      apply P.algHom_ext
      rw [hp,show localTranslate g s (θ:K)=g (s (θ:K)) from rfl,hs,g.commutes]
    have hgt : localTranslate g t=t := by
      apply P.algHom_ext
      rw [hp]
      exact hg
    have hR : g r=r := by
      change g (t z/s z)=t z/s z
      rw [map_div₀,show g (t z)=t z from DFunLike.congr_fun hgt z,
        show g (s z)=s z from DFunLike.congr_fun hgs z]
    simp only [y,map_mul,map_div₀,product_ambient_fixed g hg,hG,hgs,hgt,hR]
  obtain ⟨h1,h2,h3,hb,hc⟩ := actual_square_excluded huN (septic_monic _) (septic_degree _)
    hu D hD hRoot X hX (e 1) (e 2) (e 3) b c hy hSq
  exact ⟨hb,hc,fun j=>by fin_cases j <;> assumption⟩

end
end FctCubeSeven.GridFrames.C10Dyadic

end
