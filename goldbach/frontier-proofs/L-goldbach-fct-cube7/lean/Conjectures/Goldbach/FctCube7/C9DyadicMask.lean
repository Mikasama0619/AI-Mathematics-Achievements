import Conjectures.Goldbach.FctCube7.C9DyadicBase
import Conjectures.Goldbach.FctCube7.Pack0021

/-! The explicit local characters exclude all seven imported bits,
including both scalar corrections, once genuine cyclic root ratios exist. -/
namespace FctCubeSeven.C9.Dyadic

open C5.Octic C5.Octic.Row NumberField
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def pick {A : Type} [One A] (b : Bool) (x : A) : A := if b then x else 1

def pointProd {A : Type} [Monoid A] (f : Fin 3→A) (b c d : Bool) : A :=
  pick b (f 0)*pick c (f 1)*pick d (f 2)

def unitProd {K : Type} [Field K] [NumberField K] (θ : 𝓞 K)
    (hθ : θ^8=value θ (Smooth.original 2)) (e : Fin 4→Bool) : K :=
  ∏ i, pick (e i) (Smooth.unitVal 2 θ hθ i)

private theorem datum_agrees (i : Fin 4) :
    (markDatum i).num=(Smooth.markers 2 (Smooth.markIndex 2 i)).num ∧
      (markDatum i).den=(Smooth.markers 2 (Smooth.markIndex 2 i)).den := by
  fin_cases i <;> exact ⟨rfl,rfl⟩

private theorem value_global_mark {K : Type} [Field K] [NumberField K]
    (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 2))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (i : Fin 4) :
    globalEmbedding θ hθ P hp (Smooth.unitVal 2 θ hθ i)=
      value uniformRoot (globalNum i)/(globalDen i:LocalField) := by
  let j := globalEmbedding θ hθ P hp
  have hj : j (θ:K)=uniformRoot := globalEmbedding_gen θ hθ P hp
  have jval (t : K) (u : Row) : j (value t u) = value (j t) u := value_map j.toRingHom t u
  have hα : j (Smooth.generator 2 θ hθ:K)=
      value uniformRoot (Smooth.genData 2).num/((Smooth.genData 2).den:LocalField) := by
    change j (value (θ:K) (Smooth.genData 2).num/((Smooth.genData 2).den:K))=_
    rw [map_div₀,jval,hj,map_intCast]
  have hfalse : ¬ ((2:Fin 4)=3 ∧ i=0) := fun he => (by decide : (2:Fin 4) ≠ 3) he.1
  unfold Smooth.unitVal
  rw [if_neg hfalse]
  change j (value (Smooth.generator 2 θ hθ:K) (Smooth.markers 2 (Smooth.markIndex 2 i)).num/
    ((Smooth.markers 2 (Smooth.markIndex 2 i)).den:K))=_
  rw [←(datum_agrees i).1,←(datum_agrees i).2]
  have hd : ((Smooth.genData 2).den:LocalField)≠0 := by
    exact_mod_cast (by decide +kernel : (Smooth.genData 2).den≠0)
  rw [map_div₀,jval,map_intCast,hα,globalNum,value_homogeneous uniformRoot_eq _ _ hd,
    globalDen,Int.cast_mul,Int.cast_pow]
  rw [mul_comm ((markDatum i).den:LocalField) _,mul_div_mul_left _ _ (pow_ne_zero 7 hd)]

private def numBit (b : Bool) : ℕ := if b then 1 else 0

private def tailMask (a b c d e f : Bool) : Fin 64 :=
  ⟨numBit a+2*(numBit b+2*(numBit c+2*(numBit d+2*(numBit e+2*numBit f)))),
    by have h : ∀ b, numBit b≤1 := by decide
       have ha:=h a; have hb:=h b; have hc:=h c; have hd:=h d; have he:=h e; have hf:=h f
       omega⟩

private theorem tailBits (a b c d e f : Bool) :
    (tailMask a b c d e f).val.testBit 0=a ∧
    (tailMask a b c d e f).val.testBit 1=b ∧
    (tailMask a b c d e f).val.testBit 2=c ∧
    (tailMask a b c d e f).val.testBit 3=d ∧
    (tailMask a b c d e f).val.testBit 4=e ∧
    (tailMask a b c d e f).val.testBit 5=f := by
  revert a b c d e f
  decide +kernel

private theorem global_tail_row :
    globalRow 1=globalTail 0 ∧ globalRow 2=globalTail 1 ∧ globalRow 3=globalTail 2 := by
  exact ⟨rfl,rfl,rfl⟩

private def tailOrd (b c d : Bool) : ℕ :=
  (if b then testOrd 0 else 0)+((if c then testOrd 1 else 0)+(if d then testOrd 2 else 0))

private theorem parity_bit (v b c d : Bool)
    (h : Even ((if v then globalOrd 0 else 0)+tailOrd b c d)) :
    v=firstBit b c := by
  obtain ⟨k,hk⟩ := h
  cases v <;> cases b <;> cases c <;> cases d <;>
    norm_num [globalOrd,tailOrd,testOrd,firstBit] at hk ⊢ <;> omega

set_option maxHeartbeats 1800000 in
theorem unit_and_contact_bits {K : Type} [Field K] [NumberField K]
    (θ : 𝓞 K) (hθ : θ^8=value θ (Smooth.original 2))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (e : Fin 4→Bool)
    (w : Fin 3→ℤ_[2]) (b c d : Bool)
    (h : LocalScalarSquare (globalEmbedding θ hθ P hp (unitProd θ hθ e)*
      pointProd (fun i => algebraMap LocalOrder LocalField (contact i (w i))) b c d)) :
    b=false ∧ c=false ∧ d=false ∧ ∀ i,e i=false := by
  let j := globalEmbedding θ hθ P hp
  let A (i : Fin 4) := j (Smooth.unitVal 2 θ hθ i)
  let T (i : Fin 3) := algebraMap LocalOrder LocalField (contact i (w i))
  let tX := ((pick (e 1) (A 1)*pick (e 2) (A 2))*(pick (e 3) (A 3)*pick b (T 0)))*
    (pick c (T 1)*pick d (T 2))
  let n := tailMask (e 1) (e 2) (e 3) b c d
  have hv (i : Fin 4) : Witness (globalOrd i) (globalRow i) (A i) := by
    change Witness _ _ (j (Smooth.unitVal 2 θ hθ i))
    rw [show j (Smooth.unitVal 2 θ hθ i)=_ from value_global_mark θ hθ P hp i]
    exact global_num_witness i
  have ht (i : Fin 3) : Witness (testOrd i) (testRows i) (T i) := test_contact_witness i (w i)
  have hr := (((hv 1).choose (e 1)).mul ((hv 2).choose (e 2))).mul
    (((hv 3).choose (e 3)).mul ((ht 0).choose b))
  have hrt := hr.mul (((ht 1).choose c).mul ((ht 2).choose d))
  obtain ⟨a0,a1,a2,a3,a4,a5⟩ := tailBits (e 1) (e 2) (e 3) b c d
  have hre : Witness (tailOrd b c d) (selectedTail n) tX := by
    have hO (y : Bool) : (if y then (0:ℕ) else 0)=0 := by cases y <;> rfl
    rw [selectedTail]
    simp only [n,a0,a1,a2,a3,a4,a5]
    rw [global_tail_row.1,global_tail_row.2.1,global_tail_row.2.2] at hrt
    have h1 : globalOrd 1=0 := rfl
    have h2 : globalOrd 2=0 := rfl
    have h3 : globalOrd 3=0 := rfl
    simpa only [h1,h2,h3,hO,zero_add,tailOrd,tX,pick] using hrt
  have heq : j (unitProd θ hθ e)*pointProd T b c d=pick (e 0) (A 0)*tX := by
    rw [unitProd,Fin.prod_univ_four]
    simp only [pointProd,tX,A,map_mul,apply_ite j,map_one,pick]
    ring
  change LocalScalarSquare (j (unitProd θ hθ e)*pointProd T b c d) at h
  rw [heq] at h
  have hwhole := ((hv 0).choose (e 0)).mul hre
  obtain ⟨v,hv,_,hval⟩ := hwhole.factored
  change pick (e 0) (A 0)*tX=algebraMap LocalOrder LocalField
    (v*pi^((if e 0 then globalOrd 0 else 0)+tailOrd b c d)) at hval
  have hp0 : Even ((if e 0 then globalOrd 0 else 0)+tailOrd b c d) :=
    (strip_to_four _ hv _ (hval ▸ h)).1
  have he0 : e 0=firstBit b c := parity_bit _ _ _ _ hp0
  have hindex : mulResidue (includeRow (e 0) (globalRow 0)) (selectedTail n)=selected n := by
    rw [selected,he0]
    simp only [n,a3,a4] <;> rfl
  rw [hindex] at hwhole
  have hn := (witness_tail_even n _ _ hwhole h).2
  have h0 : n.val.testBit 0=false := by rw [hn];decide
  have h1 : n.val.testBit 1=false := by rw [hn];decide
  have h2 : n.val.testBit 2=false := by rw [hn];decide
  have h3 : n.val.testBit 3=false := by rw [hn];decide
  have h4 : n.val.testBit 4=false := by rw [hn];decide
  have h5 : n.val.testBit 5=false := by rw [hn];decide
  exact ⟨a3.symm.trans h3,a4.symm.trans h4,a5.symm.trans h5,fun i=>by
    fin_cases i
    · change e 0 = false
      rw [he0,a3.symm.trans h3,a4.symm.trans h4] <;> rfl
    · exact a0.symm.trans h0
    · exact a1.symm.trans h1
    · exact a2.symm.trans h2⟩


end
end FctCubeSeven.C9.Dyadic
