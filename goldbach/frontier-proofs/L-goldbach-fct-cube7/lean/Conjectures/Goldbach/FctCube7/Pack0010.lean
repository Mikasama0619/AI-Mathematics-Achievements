import Conjectures.Goldbach.FctCube7.Pack0006

section

/-! From the checked integer divisions to actual normalized generator
classes in the C10 septic field. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {L:Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L]

def eval8 {R S:Type*} [CommRing R] [CommRing S] (ι:R→+*S) (t:S) (P:Fin 8→R) : S :=
  ∑ j:Fin 8, ι (P j)*t^j.val

def normalFactor (t:L) (i:Fin 5) : L :=
  t^rawHop i/(2:L)^highShift i

def normalSquare (t:L) (i:Fin 5) : L :=
  if i=3 then (t^4/2)^15 else if i=4 then t^4/2 else 1

theorem normalFactor_square (t:L) (i:Fin 5) : normalFactor t i=(normalSquare t i)^2 := by
  fin_cases i <;>
    norm_num [normalFactor,normalSquare,rawHop,highShift,←pow_mul,div_pow]

private theorem ambient_norm (a:ℤ_[2]) : ‖(ambient a:L)‖=‖a‖ := by
  simp only [ambient,RingHom.comp_apply,norm_algebraMap',PadicInt.algebraMap_apply,PadicInt.norm_coe]

private theorem norm_two : ‖(2:L)‖=1/2 := by
  rw [←map_ofNat ambient,ambient_norm]
  simpa only [Nat.cast_ofNat,one_div] using (PadicInt.norm_p (p:=2))

private theorem eval_at_ambient (a:ℤ_[2]) (P:Fin 8→ℤ_[2]) :
    ambient (eval8 (RingHom.id _) a P)=eval8 ambient (ambient a:L) P := by
  simp only [eval8,RingHom.id_apply,map_sum,map_mul,map_pow]

theorem eval_at_mod (α:ℤ_[2]) (hα:modData α=alphaSeed)
    (P:Fin 8→ℤ_[2]) (i:Fin 5) (hP:modData ∘ P=poly i) :
    modData (eval8 (RingHom.id _) α P)=atRoot i := by
  simp only [eval8,RingHom.id_apply,map_sum,map_mul,map_pow,hα,atRoot]
  apply Finset.sum_congr rfl
  intro j _
  rw [show modData (P j)=poly i j from congrFun hP j]

theorem eval_at_norm (α:ℤ_[2]) (hα:modData α=alphaSeed)
    (P:Fin 8→ℤ_[2]) (i:Fin 5) (hP:modData ∘ P=poly i) :
    ‖eval8 (RingHom.id _) α P‖=(2:ℝ)^(-(rootVal i:ℤ)) := by
  have hm := eval_at_mod α hα P i hP
  have hn : rootVal i+1≤72 := by fin_cases i <;> decide +kernel
  apply norm_mod_exact hn
  · rw [hm]
    exact (atRoot_order i).1
  · rw [hm]
    exact (atRoot_order i).2

theorem eval_at_nonzero (α:ℤ_[2]) (hα:modData α=alphaSeed)
    (P:Fin 8→ℤ_[2]) (i:Fin 5) (hP:modData ∘ P=poly i) :
    eval8 ambient (ambient α:L) P≠0 := by
  rw [←eval_at_ambient]
  intro h
  have hz := congrArg norm h
  simp only [ambient_norm,norm_zero,eval_at_norm α hα P i hP] at hz
  exact (zpow_pos (by norm_num : (0:ℝ)<2) _).ne' hz

private theorem double_basis (t:L) (j:Fin 7) :
    2*basisTerm t j=(2:L)^(1-weight j)*t^j.val := by
  have h : weight j=0 ∨ weight j=1 := by unfold weight; omega
  rcases h with h|h <;> simp [basisTerm,h] <;> field_simp

theorem generator_rep {t:L} (ht:‖t‖^7=1/4)
    (c:Row7 ℤ_[2]) (hc:modData ∘ c=septic) (hroot:t^7+eval7 ambient t c=0)
    (α:ℤ_[2]) (hα:modData α=alphaSeed)
    (P:Fin 8→ℤ_[2]) (i:Fin 5) (hP:modData ∘ P=poly i) :
    ResidueRep t (normalFactor t i*(eval8 ambient t P/eval8 ambient (ambient α) P)) (generators i) := by
  let d := eval8 (RingHom.id _) α P
  let a : Fin 7→ℤ_[2] := fun j=>(generators i j).val
  let N := highShift i+rootVal i+1
  let A : L := 2*(t^rawHop i*eval8 ambient t P)
  let B : L := ambient ((2:ℤ_[2])^(highShift i+1)*d)
  let x (j:Fin 7) : ℤ_[2] :=
    2*high c P i j-2^highShift i*d*a j*2^(1-weight j)
  have hdM : modData d=atRoot i := eval_at_mod α hα P i hP
  have hdN : ‖d‖=(2:ℝ)^(-(rootVal i:ℤ)) := eval_at_norm α hα P i hP
  have hBn : ‖B‖=(2:ℝ)^(-(N:ℤ)) := by
    change ‖ambient ((2:ℤ_[2])^(highShift i+1)*d)‖=_
    have h2 : ‖(2:ℤ_[2])‖=1/2 := by
      simpa only [Nat.cast_ofNat,one_div] using (PadicInt.norm_p (p:=2))
    rw [ambient_norm,norm_mul,norm_pow,h2,hdN,
      show (1/2:ℝ)=(2:ℝ)⁻¹ by norm_num,inv_pow,←zpow_natCast,←zpow_neg,
      ←zpow_add₀ (by norm_num : (2:ℝ)≠0)]
    congr 1
    simp only [N,Nat.cast_add,Nat.cast_one]
    ring
  have hB : B≠0 := by
    intro h
    rw [h,norm_zero] at hBn
    exact (zpow_pos (by norm_num : (0:ℝ)<2) _).ne' hBn.symm
  have hw (j:Fin 7) : weight j≤N+2 := by
    unfold weight N
    omega
  have hmx (j:Fin 7) : modData (x j)=difference i j := by
    change modData (2*high c P i j-2^highShift i*d*a j*2^(1-weight j))=_
    have hh := congrFun (high_spec c hc P i hP) j
    change modData (high c P i j)=highEval i j at hh
    simp only [map_sub,map_mul,map_pow,map_ofNat,hh,hdM,a,map_natCast,difference]
    rfl
  have hprec (j:Fin 7) : N+2-weight j≤72 := by
    fin_cases i <;> fin_cases j <;> decide +kernel
  have hx (j:Fin 7) : ‖x j‖≤(2:ℝ)^(-((N+2-weight j:ℕ):ℤ)) := by
    apply norm_mod_bound (hprec j)
    rw [show PadicInt.toZModPow (p:=2) 72 (x j)=difference i j from hmx j]
    simpa only [N,weight,div2,←Nat.add_assoc,Nat.reduceAdd] using coeffs_checked i j
  have hEq : A-B*expansion t a=eval7 ambient t x := by
    have hA := high_eval ambient t c hroot P i
    change eval7 ambient t (high c P i)=t^rawHop i*eval8 ambient t P at hA
    rw [show A=2*eval7 ambient t (high c P i) by rw [hA]]
    simp only [eval7,expansion,Finset.mul_sum,←Finset.sum_sub_distrib,
      x,map_sub,map_mul,map_pow,map_ofNat]
    apply Finset.sum_congr rfl
    intro j _
    simp only [sub_mul,B,map_mul,map_pow,map_ofNat,pow_succ _ (highShift i)]
    have hh : (ambient (a j):L)=algebraMap ℚ_[2] L (a j:ℚ_[2]) := rfl
    rw [←hh]
    linear_combination -((2:L)^highShift i*ambient d*ambient (a j))*double_basis t j
  have hratio : A/B=normalFactor t i*(eval8 ambient t P/eval8 ambient (ambient α) P) := by
    have hd0 := eval_at_nonzero (L:=L) α hα P i hP
    rw [←eval_at_ambient] at hd0 ⊢
    simp only [A,B,d,normalFactor,map_mul,map_pow,map_ofNat,pow_succ _ (highShift i)]
    field_simp [hd0]
  refine ⟨⟨a,?_,?_⟩⟩
  · rw [←hratio]
    exact compare_ratio ht hB a x hw hx hBn hEq
  · funext j
    simp only [Function.comp_apply,a,map_natCast,ZMod.natCast_zmod_val]

end
end FctCubeSeven.GridFrames.C10Dyadic

end

section

/-! Actual products of the five normalized generators are excluded
whenever their square root lies in the septic field. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open Polynomial IntermediateField
open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {L:Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L]

def pick (b:Bool) (x:L) : L := if b then x else 1

theorem pick_mul (b:Bool) (x y:L) : pick b (x*y)=pick b x*pick b y := by
  cases b <;> simp [pick]

theorem pick_div (b:Bool) (x y:L) : pick b (x/y)=pick b x/pick b y := by
  cases b <;> simp [pick]

theorem pick_square (b:Bool) (x:L) : pick b (x^2)=(pick b x)^2 := by
  cases b <;> simp [pick]

def product5 (b₀ b₁ b₂ b₃ b₄:Bool) (X:Fin 5→L) : L :=
  pick b₀ (X 0)*pick b₁ (X 1)*pick b₂ (X 2)*pick b₃ (X 3)*pick b₄ (X 4)

theorem product5_mul (b₀ b₁ b₂ b₃ b₄:Bool) (X Y:Fin 5→L) :
    product5 b₀ b₁ b₂ b₃ b₄ (fun j=>X j*Y j)=
      product5 b₀ b₁ b₂ b₃ b₄ X*product5 b₀ b₁ b₂ b₃ b₄ Y := by
  simp only [product5,pick_mul]
  ring

theorem product5_square (b₀ b₁ b₂ b₃ b₄:Bool) (X:Fin 5→L) :
    product5 b₀ b₁ b₂ b₃ b₄ (fun j=>(X j)^2) =
      (product5 b₀ b₁ b₂ b₃ b₄ X)^2 := by
  simp only [product5,pick_square,mul_pow]

private theorem selected_rep {t x:L} {a:Coeff} (b:Bool) (hx:ResidueRep t x a) :
    ResidueRep t (pick b x) (chooseFactor b a) := by
  cases b
  · exact one_rep t
  · exact hx

theorem actual_square_excluded {t:L} (ht:‖t‖^7=1/4)
    {g:ℚ_[2][X]} (hg:g.Monic) (hg':g.natDegree=7) (hgt:g.aeval t=0)
    (c:Row7 ℤ_[2]) (hc:modData ∘ c=septic) (hroot:t^7+eval7 ambient t c=0)
    (X:Fin 5→L) (hX:∀ i,ResidueRep t (X i) (generators i))
    (b₀ b₁ b₂ b₃ b₄:Bool) {y:L} (hy:y∈ℚ_[2]⟮t⟯) (hs:product5 b₀ b₁ b₂ b₃ b₄ X=y^2) :
    b₀=false ∧ b₁=false ∧ b₂=false ∧ b₃=false ∧ b₄=false := by
  let u := mask3 b₀ b₁ b₂
  let b := mask2 b₃ b₄
  have hU : e0 u=b₀ ∧ e1 u=b₁ ∧ e2 u=b₂ := mask3_read _ _ _
  have hB : b0 b=b₃ ∧ b1 b=b₄ := mask2_read _ _
  have h0 := selected_rep b₀ (hX 0)
  have h1 := selected_rep b₁ (hX 1)
  have h2 := selected_rep b₂ (hX 2)
  have h3 := selected_rep b₃ (hX 3)
  have h4 := selected_rep b₄ (hX 4)
  let combine := fun {v w:L} {a d:Coeff} (hx:ResidueRep t v a) (hy:ResidueRep t w d) =>
    hx.mul ht hg hg' hgt c hc hroot hy
  have he := combine (combine (combine (combine h0 h1) h2) h3) h4
  change ResidueRep t (product5 b₀ b₁ b₂ b₃ b₄ X) _ at he
  have hp : ResidueRep t (y^2) (classCell u b) := by
    rw [←verified_product,classProd,hU.1,hU.2.1,hU.2.2,hB.1,hB.2,←hs]
    exact he
  obtain ⟨d,hd⟩ := residue_square ht hg hg' hgt c hc hroot hy hp
  obtain ⟨hu,hb⟩ := square_only_zero u b hd
  rw [hu] at hU
  rw [hb] at hB
  exact ⟨hU.1.symm,hU.2.1.symm,hU.2.2.symm,hB.1.symm,hB.2.symm⟩

end
end FctCubeSeven.GridFrames.C10Dyadic

end
