import Conjectures.Goldbach.FctCube7.PackedC10LocalStack
import Conjectures.Goldbach.FctCube7.SmoothUnits
import Conjectures.Goldbach.FctCube7.Smooth10A
import Conjectures.Goldbach.FctCube7.ReductionRank
import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.Prod
import Conjectures.Goldbach.FctCube7.ReductionIndex
import Conjectures.Goldbach.FctCube7.PackedJointOddBase
import Conjectures.Goldbach.FctCube7.PackedJointOddLift
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Conjectures.Goldbach.FctCube7.PackedGridMarkedRelation

section JoinC10SmoothUnitsDraft

/-! Use just the C10 class certificates to restrict supported classes
of the actual paired global model. -/
namespace FctCubeSeven.GridFrames

open Matrix NumberField Octic Octic.Flex Cyclic Cyclic.Special KleinTensor
open C5.Realization
open scoped Classical

noncomputable section

variable {K k L:Type} [Field K] [NumberField K] [Field k] [CharZero k] [IsAlgClosed k]
    [Field L] [CharZero L] [Algebra ℚ_[2] L] [IsAlgClosed L]
variable {θ:𝓞 K} {ζ:k} {φ:k→ₐ[ℚ]L}

variable [IsAlgClosure ℚ k]

theorem C10Pair.supported_classes (m:C10Pair θ ζ φ) (hz:IsPrimitiveRoot ζ 7)
    (hθ:θ^8=C5.Octic.Row.value θ (Smooth.original 3))
    (P:PowerBasis ℚ K) (hp:P.gen=(θ:K)) (hd:P.dim=8)
    (X:fixedPeriods m.s) :
    ∃ (W:Period k) (x:K) (q:ℚ) (e:Fin 4→Bool) (z:K),
      effective ζ W ∧ x≠0 ∧ q≠0 ∧ e 0=false ∧
      x=(q:K)*(∏ j, if e j then Smooth.unitVal 3 θ hθ j else 1)*z^2 ∧
      SquareLift (fun g:Gal(k/ℚ)=>g) (fun g=>(m.s g).label) X.val W
        (fun i l=>m.lab.symm l x/m.lab.symm i x) := by
  obtain ⟨W,x,hW,hx,hn,hvs,hLift⟩ := global_supported hz m.globalRep.unit record10.anchor
    (m.globalRep.above record10_registered)
    m.s X.property.1 X.property.2 m.lab (m.global_action hz) (P.finrank.trans hd)
    (Smooth.outside 3 θ hθ P hp hd)
  have hCovered : Smooth.Covered (Smooth.cfg 3) 5 (Smooth.cfg 3).bound := Smooth.field10_covered
  obtain ⟨q,hq,e,he,z,hex⟩ := Smooth.global_of_class 3 θ hθ P hp hd
    (Smooth.smooth_class 3 θ hθ P hp hd hCovered) x hx hn hvs
  exact ⟨W,x,q,e,z,hW,hx,hq,he rfl,hex,hLift⟩

end
end FctCubeSeven.GridFrames

end JoinC10SmoothUnitsDraft

section JoinDyadicParityKernelDraft

/-! A square ratio on every global embedding leaves at most the sign of
    the product of the eight correction masks. This argument does not
    require transitivity of the representation at two. -/
namespace FctCubeSeven.GridFrames

open Cyclic Cyclic.Special Cyclic.Seven Octic Octic.Flex NumberField
open scoped Classical

noncomputable section

variable {k:Type} [Field k] [CharZero k] [IsAlgClosure ℚ k]
    {ζ j:k} {N:Pull.M k} {w:Pull.V k}
    (s:∀ g:Gal(k/ℚ), Motion ζ g (Passport.move N g))

omit [IsAlgClosure ℚ k] in
/-- Killing the supported square class modulo rational scales supplies
equivariant sign masks. This assertion is about the global square lift
alone; no local transitivity or sign parity is assumed. -/
theorem square_twist_mask {K : Type} [Field K] [NumberField K]
    (lab : (K →ₐ[ℚ] k) ≃ Idx) {o : Gal(k/ℚ) → Idx → Idx}
    (hl : ∀ g ρ, o g (lab ρ) = lab (g.toAlgHom.comp ρ))
    {X W : Period k} {x : K} (hx : x ≠ 0) {q : ℚ} (hq : q ≠ 0)
    (hSq : IsSquare (x * (q : K)))
    (hL : SquareLift (fun g : Gal(k/ℚ) => g) o X W
      (fun i j => lab.symm j x / lab.symm i x)) :
    ∃ m : Idx → k, (∀ i, m i ^ 2 = 1) ∧ Coboundary (fun g : Gal(k/ℚ) => g) o W m := by
  obtain ⟨y, hy⟩ := hSq
  rw [← sq] at hy
  have hqK : (q : K) ≠ 0 := by exact_mod_cast hq
  have hqk : (q : k) ≠ 0 := by exact_mod_cast hq
  have hyn : y ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hx hqK (hy.trans (zero_pow (by decide)))
  apply hL.mask (r := fun i => lab.symm i y)
  · exact fun i => (map_ne_zero _).mpr hyn
  · intro g i
    obtain ⟨ρ,rfl⟩ := lab.surjective i
    rw [hl,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    rfl
  intro i j
  rw [div_pow,←map_pow,←map_pow,←hy,map_mul,map_mul,map_ratCast,map_ratCast,
    mul_div_mul_right _ _ hqk]


private theorem join_masks
    {X Y W V:Period k}
    (hx:Preserved (fun g:Gal(k/ℚ)=>g) (fun g => (s g).label) X)
    (hy:Preserved (fun g:Gal(k/ℚ)=>g) (fun g => (s g).label) Y)
    (hW:(2:ℕ) • W=X) (hV:(2:ℕ) • V=Y) {m n:Idx→k}
    (hm:Coboundary (fun g:Gal(k/ℚ)=>g) (fun g => (s g).label) W m)
    (hn:Coboundary (fun g:Gal(k/ℚ)=>g) (fun g => (s g).label) V n) :
    Coboundary (fun g:Gal(k/ℚ)=>g) (fun g => (s g).label) (W+V) (fun i=>m i*n i) := by
  let : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  intro g i l
  simp only [Pi.add_apply,map_add]
  rw [add_sub_add_comm,character_add _ _ (hx.delta hW g i l) (hy.delta hV g i l),hm,hn]
  ring

omit [CharZero k] [IsAlgClosure ℚ k] in
private theorem prod_sign {m:Idx→k} (h:∀ i,m i^2=1) :
    (∏ i,m i)=1 ∨ (∏ i,m i)= -1 := by
  apply sq_eq_one_iff.mp
  rw [←Finset.prod_pow]
  exact Finset.prod_eq_one fun i _=>h i

theorem two_parities {A:Type} [AddCommGroup A]
    (hz:IsPrimitiveRoot ζ 7) (hv:Above w j)
    (f:ModN (fixedPeriods s) 2 →+ A)
    (hmask:∀ X:fixedPeriods s, f (ModN.mkQ 2 X)=0 →
      ∃ (W:Period k) (m:Idx→k),
        effective ζ W ∧ (2:ℕ) • W=X.val ∧ (∀ i,m i^2=1) ∧
        Coboundary (fun g:Gal(k/ℚ)=>g) (fun g=>(s g).label) W m) :
    Finite f.ker ∧ Nat.card f.ker≤2 := by
  let : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  let G := fixedPeriods s
  have hsurj : Function.Surjective (ModN.mkQ (G:=G) 2) :=
    (LinearMap.range (LinearMap.lsmul ℤ G 2)).mkQ_surjective
  have rep (x:f.ker) : ∃ T:G, ModN.mkQ 2 T=x.val := hsurj x.val
  choose X hX using rep
  have hx (m:f.ker) : f (ModN.mkQ 2 (X m))=0 := by
    rw [hX]
    exact m.property
  choose W m hW hhalf hsign hcb using (fun x:f.ker => hmask (X x) (hx x))
  let bit (x:f.ker) : Bool := decide ((∏ i,m x i)=1)
  have hinj : Function.Injective bit := by
    intro a b he
    have hh : (∏ i,m a i)=1 ↔ (∏ i,m b i)=1 := by
      have h := congrArg (fun x:Bool=>x=true) he
      simpa only [bit,decide_eq_true_eq] using Iff.of_eq h
    have hprod : (∏ i,m a i)*(∏ i,m b i)=1 := by
      rcases prod_sign (hsign a) with hA | hA
      · rw [hA,hh.mp hA,one_mul]
      rcases prod_sign (hsign b) with hB | hB
      · have bad : (-1:k)=1 := hA.symm.trans (hh.mpr hB)
        norm_num at bad
      rw [hA,hB,neg_mul_neg,one_mul]
    have hc := join_masks s (X a).property.2 (X b).property.2
      (hhalf a) (hhalf b) (hcb a) (hcb b)
    have hab : (2:ℕ) • (W a+W b)=(X a).val+(X b).val := by rw [smul_add,hhalf,hhalf]
    obtain ⟨Z,hZ,hZ2,hZf⟩ := hc.adjust hz hv s ((hW a).add (hW b))
      ((X a).property.2.add (X b).property.2) hab
      (fun i => by rw [mul_pow,hsign,hsign,one_mul]) (by rwa [Finset.prod_mul_distrib])
    let ZG:G := ⟨Z,hZ,hZf⟩
    have hZeq : (2:ℕ) • ZG=X a+X b := Subtype.ext hZ2
    have h := congrArg (ModN.mkQ (G:=G) 2) hZeq
    rw [map_nsmul,map_add,hX,hX,←Nat.cast_smul_eq_nsmul (ZMod 2),ZMod.natCast_self,zero_smul] at h
    have hb : b.val= -b.val := by
      apply eq_neg_of_add_eq_zero_left
      rw [←two_nsmul,←Nat.cast_smul_eq_nsmul (ZMod 2),ZMod.natCast_self,zero_smul]
    exact Subtype.ext ((eq_neg_of_add_eq_zero_left h.symm).trans hb.symm)
  exact ⟨Finite.of_injective bit hinj,
    (Nat.card_le_card_of_injective bit hinj).trans (by rw [Nat.card_eq_fintype_card]; decide)⟩

end
end FctCubeSeven.GridFrames

end JoinDyadicParityKernelDraft

section JoinDyadicIndexCountDraft

/-! The C10 cardinality comparison: two outside classes give four
disjoint cosets, while the possible odd square-lift sign contributes
one factor two in the kernel. -/
namespace FctCubeSeven.GridFrames

noncomputable section

variable {G A:Type*} [AddCommGroup G] [AddCommGroup A]

private def pick (t:Bool) (a:A) := if t then a else 0

private theorem pick_sub (h₂:∀ x:A, x+x=0) (b c:Bool) (a:A) :
    pick (b ^^ c) a=pick b a-pick c a := by
  have he : a= -a := eq_neg_of_add_eq_zero_left (h₂ a)
  cases b <;> cases c <;> simp [pick,he.symm]

theorem count_with_binary_kernel [Finite A] (f:G→+A)
    [Finite f.ker] (hker:Nat.card f.ker≤2)
    (u v:A) (hA:Nat.card A≤8) (h₂:∀ a:A,a+a=0)
    (h : ∀ x:G, ∀ b c:Bool,
      f x+(if b then u else 0)+(if c then v else 0)=0 → b=false ∧ c=false) :
    Finite G ∧ Nat.card G≤4 := by
  let inject (y:f.range × Bool × Bool) : A := y.1.val+pick y.2.1 u+pick y.2.2 v
  have hinj : Function.Injective inject := by
    rintro ⟨x,b,c⟩ ⟨y,d,e⟩ he
    change x.val+pick b u+pick c v=y.val+pick d u+pick e v at he
    have hxy : (x-y:f.range).val ∈ f.range := (x-y).property
    obtain ⟨w,hw⟩ := hxy
    have hh : f w+pick (b ^^ d) u+pick (c ^^ e) v=0 := by
      rw [hw,show (x-y:f.range).val=x.val-y.val from rfl,
        pick_sub h₂,pick_sub h₂,sub_add_sub_comm,sub_add_sub_comm,he,sub_self]
    have hb := h w (b ^^ d) (c ^^ e) hh
    have bit : ∀ b c:Bool, (b ^^ c)=false → b=c := by decide
    rw [bit _ _ hb.1,bit _ _ hb.2] at he ⊢
    have he' := add_right_cancel (add_right_cancel he)
    exact congrArg (fun z:f.range => (z,d,e)) (Subtype.ext he')
  have hc := (Nat.card_le_card_of_injective inject hinj).trans hA
  rw [Nat.card_prod,Nat.card_prod,show Nat.card Bool=2 by rw [Nat.card_eq_fintype_card];decide] at hc
  have hI : Nat.card f.range≤2 := by omega
  refine ⟨(f.finite_iff_finite_ker_range).mpr ⟨inferInstance,inferInstance⟩,?_⟩
  rw [←AddSubgroup.card_ker_mul_card_range f]
  exact (Nat.mul_le_mul hker hI).trans (by decide)

end
end FctCubeSeven.GridFrames

end JoinDyadicIndexCountDraft

section JoinDyadicRankMergeDraft

/-! The counting seam of the C10 dyadic bound, independent of the
number-field class computations and of the construction of the local
divisors. Its hypotheses concern the actual reduction homomorphism:
four separated image cosets, and global square-lift masks on its kernel. -/
namespace FctCubeSeven.GridFrames

open Octic Octic.Flex Cyclic Cyclic.Family Cyclic.Special
open scoped Classical

noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosure ℚ k]
    {ζ j : k} {N : Pull.M k} {w : Pull.V k}
variable (s : ∀ g : Gal(k/ℚ), Motion ζ g (Passport.move N g))

theorem four_from_cosets_and_masks {A : Type} [AddCommGroup A] [Finite A]
    (hz : IsPrimitiveRoot ζ 7) (hv : Above w j)
    (f : ModN (fixedPeriods s) 2 →+ A) (U V : A)
    (hA : Nat.card A ≤ 8) (h₂ : ∀ a : A, a + a = 0)
    (hMask : ∀ X : fixedPeriods s, f (ModN.mkQ 2 X) = 0 →
      ∃ (W : Period k) (m : Idx → k),
        effective ζ W ∧ (2 : ℕ) • W = X.val ∧ (∀ i, m i ^ 2 = 1) ∧
        Coboundary (fun g : Gal(k/ℚ) => g) (fun g => (s g).label) W m)
    (hApart : ∀ (X : fixedPeriods s) (b c : Bool),
      f (ModN.mkQ 2 X) + (if b then U else 0) + (if c then V else 0) = 0 →
        b = false ∧ c = false) :
    Finite ((fixedPeriods s) ⧸ (nsmulAddMonoidHom (α := fixedPeriods s) 2).range) ∧
      Nat.card (ModN (fixedPeriods s) 2) ≤ 4 := by
  let G := fixedPeriods s
  obtain ⟨finKer, capKer⟩ := two_parities s hz hv f hMask
  letI : Finite f.ker := finKer
  have hsurj : Function.Surjective (ModN.mkQ (G := G) 2) :=
    (LinearMap.range (LinearMap.lsmul ℤ G 2)).mkQ_surjective
  obtain ⟨fin, cap⟩ := count_with_binary_kernel f capKer U V hA h₂ (by
    intro X b c he
    obtain ⟨x, rfl⟩ := hsurj X
    exact hApart x b c he)
  have hquot : (nsmulAddMonoidHom (α := G) 2).range =
      (LinearMap.range (LinearMap.lsmul ℤ G ((2 : ℕ) : ℤ))).toAddSubgroup := by
    ext x
    change (∃ z : G, (2 : ℕ) • z = x) ↔ ∃ z : G, ((2 : ℕ) : ℤ) • z = x
    simp only [natCast_zsmul]
  rw [hquot]
  exact ⟨fin, cap⟩

end
end FctCubeSeven.GridFrames

end JoinDyadicRankMergeDraft

section JoinC10RankInterfaceDraft

/-! Reduce C10's rank bound to two explicit local facts, with the
odd sign kernel retained. These local facts are hypotheses here,
not consequences asserted from the existing bound eight. -/
namespace FctCubeSeven.GridFrames

open NumberField Octic Octic.Flex Cyclic Cyclic.Special KleinDiv.Fibre KleinTensor
open C5.Realization
open scoped Classical

noncomputable section

variable {K k L:Type} [Field K] [NumberField K] [Field k] [CharZero k]
    [IsAlgClosed k] [IsAlgClosure ℚ k] [NormedField L] [CharZero L]
    [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L]
    [IsAlgClosure ℚ_[2] L] [IsAlgClosed L]
    {θ:𝓞 K} {ζ:k} {φ:k→ₐ[ℚ]L}

theorem c10_rank_of_separation (m:C10Pair θ ζ φ) (hz:IsPrimitiveRoot ζ 7)
    (hθ:θ^8=C5.Octic.Row.value θ (Smooth.original 3))
    (P:PowerBasis ℚ K) (hp:P.gen=(θ:K)) (hd:P.dim=8)
    (hOrb:∃ a:Idx, (∀ g,(m.u g).label a=a) ∧
      ∀ i l:Idx, i≠a → l≠a → ∃ g,(m.u g).label i=l)
    (U V:Divisor L) (hU:Away U) (hV:Away V) (wU:weight U=0) (wV:weight V=0)
    (iU:∀ g,push (Cyclic.Passport.move (m.N.map φ) (restrictionQ g)) U=U)
    (iV:∀ g,push (Cyclic.Passport.move (m.N.map φ) (restrictionQ g)) V=V)
    (hSep:∀ (x:K) (q:ℚ) (e:Fin 4→Bool) (z:K), x≠0 → q≠0 → e 0=false →
      x=(q:K)*(∏ j, if e j then Smooth.unitVal 3 θ hθ j else 1)*z^2 →
      ∀ b c:Bool, ProductLift (φ ζ) m.loc U V x b c → b=false ∧ c=false ∧ ∀ j,e j=false) :
    Finite ((fixedPeriods m.s) ⧸ (nsmulAddMonoidHom (α:=fixedPeriods m.s) 2).range) ∧
      Nat.card (ModN (fixedPeriods m.s) 2)≤4 := by
  let G := fixedPeriods m.s
  let H := localGroup m.u
  have hG := m.globalRep.above record10_registered
  have hH := m.localRep.above record10_registered
  have hζ := hz.map_of_injective φ.injective
  obtain ⟨F⟩ := m.restrict hz
  obtain ⟨finH,capH⟩ := KleinTangent.Deep.seven_index hζ m.localRep.unit
    record10.anchor hH m.u hOrb H (fun _=>Iff.rfl)
  letI : Finite (ModN H 2) := finH
  let g : G→+ModN H 2 := (ModN.mkQ 2).comp (F.transport hz)
  let g₂ : ModN G 2→+ModN H 2 := (ModN.liftEquiv (G:=G) (n:=2) (M:=ModN H 2)).symm
    ⟨g,fun x=>by rw [two_nsmul,two_zero]⟩
  have hg (X:G) : g₂ (ModN.mkQ 2 X)=g X := rfl
  let A := located (φ ζ) restrictionQ (fun g=>(m.u g).label) U
  let B := located (φ ζ) restrictionQ (fun g=>(m.u g).label) V
  have hUL : periods (φ ζ) U∈H := ⟨effective.periods hU.valid wU _,Preserved.location m.u hζ hH hU.valid iU⟩
  have hVL : periods (φ ζ) V∈H := ⟨effective.periods hV.valid wV _,Preserved.location m.u hζ hH hV.valid iV⟩
  have sep (X:G) (b c:Bool)
      (h:g X+(if b then A else 0)+(if c then B else 0)=0) :
      ∃ (W:Period k) (x:K) (q:ℚ), effective ζ W ∧ x≠0 ∧ q≠0 ∧
        IsSquare (x*(q:K)) ∧ b=false ∧ c=false ∧
        SquareLift (fun g:Gal(k/ℚ)=>g) (fun g=>(m.s g).label) X.val W
          (fun i l=>m.lab.symm l x/m.lab.symm i x) := by
    obtain ⟨R,hR,hRf,he⟩ := two_locations F hz hUL hVL X b c h
    obtain ⟨W,x,q,e,z,hW,hx,hq,he0,hxe,hWf⟩ := m.supported_classes hz hθ P hp hd X
    have hpL : ProductLift (φ ζ) m.loc U V x b c := by
      apply products m.labelAgreement (m.local_action hz) b c
      exact Restriction.three_roots m.u F hz hH hW X.property.2 hWf hU wU iU hV wV iV
        b c hR hRf he
    obtain ⟨hb,hc,heZ⟩ := hSep x q e z hx hq he0 hxe b c hpL
    have hs : IsSquare (x*(q:K)) := by
      refine ⟨(q:K)*z,?_⟩
      simp [heZ] at hxe
      rw [hxe]
      ring
    exact ⟨W,x,q,hW,hx,hq,hs,hb,hc,hWf⟩
  have hk : ∀ X:G, g₂ (ModN.mkQ 2 X)=0 →
      ∃ (W:Period k) (d:Idx→k), effective ζ W ∧ (2:ℕ) • W=X.val ∧
        (∀ i,d i^2=1) ∧ Coboundary (fun g:Gal(k/ℚ)=>g) (fun g=>(m.s g).label) W d := by
    intro X hX
    have h : g X+(if (false:Bool) then A else 0)+(if (false:Bool) then B else 0)=0 := by
      simpa [hg] using hX
    obtain ⟨W,x,q,hW,hx,hq,hs,_,_,hf⟩ := sep X false false h
    obtain ⟨d,hd,hd'⟩ := square_twist_mask m.lab (m.global_action hz) hx hq hs hf
    exact ⟨W,d,hW,hf.1,hd,hd'⟩
  apply four_from_cosets_and_masks m.s hz hG g₂ A B capH two_zero hk
  intro X b c he
  rw [hg] at he
  obtain ⟨_,_,_,_,_,_,_,hb,hc,_⟩ := sep X b c he
  exact ⟨hb,hc⟩

end
end FctCubeSeven.GridFrames

end JoinC10RankInterfaceDraft

section JoinC10DyadicFinishDraft

/-! The exact C10 arithmetic and local divisors force the C10 period
quotient to have order at most four, retaining the odd sign ambiguity. -/
namespace FctCubeSeven.GridFrames.C10Dyadic

open NumberField Polynomial IntermediateField Octic Octic.Pull
open Cyclic Cyclic.Special KleinDiv.Fibre KleinTensor C5.Realization
open scoped Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {K k L:Type} [Field K] [NumberField K] [Field k] [CharZero k]
    [IsAlgClosed k] [IsAlgClosure ℚ k] [NormedField L] [CharZero L]
    [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L] [IsAlgClosure ℚ_[2] L] [IsAlgClosed L]
    {θ:𝓞 K} {ζ:k} {φ:k→ₐ[ℚ]L}

def divisorAt (m:C10Pair θ ζ φ) (b:Bool) (z:ℤ_[2]) : Divisor L :=
  relativeSource (m.N.map φ) (sourcePoint b z) base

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

theorem c10_sep (m:C10Pair θ ζ φ) (hz:IsPrimitiveRoot ζ 7)
    (hθ:θ^8=C5.Octic.Row.value θ (Smooth.original 3))
    (P:PowerBasis ℚ K) (hp:P.gen=(θ:K))
    (z₁ z₂:ℤ_[2]) (hz₁:(f 1).aeval z₁=0) (hz₂:(f 2).aeval z₂=0)
    (hM₁:modData z₁=pointSeed false) (hM₂:modData z₂=pointSeed true)
    (x:K) (q:ℚ) (e:Fin 4→Bool) (z:K) (hx:x≠0) (hq:q≠0) (he0:e 0=false)
    (hxe:x=(q:K)*(∏ j,if e j then Smooth.unitVal 3 θ hθ j else 1)*z^2)
    (b c:Bool) (hLift:ProductLift (φ ζ) m.loc (divisorAt m false z₁) (divisorAt m true z₂) x b c) :
    b=false ∧ c=false ∧ ∀ j,e j=false := by
  obtain ⟨α,hMα,⟨s,hs⟩,hSplit,hNewton⟩ := c10_split (L:=L) hθ P hp
  have ha : s (θ:K)=ambient α := hs
  obtain ⟨a,ha'⟩ := exists_ne (m.loc s)
  let t := m.loc.symm a
  have hst : s≠t := by
    intro he
    exact ha' ((m.loc.apply_symm_apply a).symm.trans (congrArg m.loc he).symm)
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
  have hDC (i:Fin 7) : rowAtRoot (α:ℚ_[2]) i=(D i:ℚ_[2]) :=
    (congrFun (row_map (algebraMap ℤ_[2] ℚ_[2]) α) i).symm
  have hRoot : u^7+eval7 ambient u D=0 := by
    simpa only [septicPoly,eval7,map_add,map_pow,aeval_X,map_sum,map_mul,aeval_C,hDC,
      ambient,RingHom.comp_apply,PadicInt.algebraMap_apply] using hu
  let F : Fin 5→Fin 8→ℤ_[2] := ![unitPoly 0,unitPoly 1,unitPoly 2,pointPoly false z₁,pointPoly true z₂]
  have hF (j:Fin 5) : modData ∘ F j=poly j := by
    fin_cases j
    · exact unit_poly_mod 0
    · exact unit_poly_mod 1
    · exact unit_poly_mod 2
    · exact point_poly_mod false hM₁
    · exact point_poly_mod true hM₂
  let Y (j:Fin 5) : L := eval8 ambient u (F j)/eval8 ambient (ambient α) (F j)
  let X (j:Fin 5) : L := normalFactor u j*Y j
  have hX (i:Fin 5) : ResidueRep u (X i) (generators i) :=
    generator_rep huN D hD hRoot α hMα (F i) i (hF i)
  obtain ⟨_,_,_,_,hOne⟩ := local_source m hz false z₁ hz₁
  obtain ⟨_,_,_,_,hTwo⟩ := local_source m hz true z₂ hz₂
  have hY3 : dpair (φ ζ) (m.loc s) (m.loc t) (divisorAt m false z₁)=Y 3 := by
    change _ = eval8 ambient u (pointPoly false z₁)/eval8 ambient (ambient α) (pointPoly false z₁)
    rw [point_eval,point_eval,←ha]
    exact hOne s t hst
  have hY4 : dpair (φ ζ) (m.loc s) (m.loc t) (divisorAt m true z₂)=Y 4 := by
    change _ = eval8 ambient u (pointPoly true z₂)/eval8 ambient (ambient α) (pointPoly true z₂)
    rw [point_eval,point_eval,←ha]
    exact hTwo s t hst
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
    simp only [Bool.false_eq_true,ite_false,one_mul,map_mul,map_ratCast,map_pow,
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
  obtain ⟨Z,_,_,heZ,hG⟩ := hLift
  have hSqZ := heZ s t hst
  rw [hRatio,hY3,hY4] at hSqZ
  have hSqY : product5 (e 1) (e 2) (e 3) b c Y=(Z s t/r)^2 := by
    rw [div_pow,eq_div_iff (pow_ne_zero _ hr)]
    change (pick (e 1) (Y 0)*pick (e 2) (Y 1)*pick (e 3) (Y 2)*
      pick b (Y 3)*pick c (Y 4))*r^2=(Z s t)^2
    rw [←hSqZ]
    unfold pick
    ring
  let y := product5 (e 1) (e 2) (e 3) b c (normalSquare u)*(Z s t/r)
  have hSq : product5 (e 1) (e 2) (e 3) b c X=y^2 := by
    simp only [X,normalFactor_square,product5_mul,product5_square,hSqY,y,mul_pow]
  have hy : y∈ℚ_[2]⟮u⟯ := by
    apply in_septic
    intro g hg
    have hgs : translate g s=s := by
      apply P.algHom_ext
      rw [hp,show translate g s (θ:K)=g (s (θ:K)) from rfl,hs,g.commutes]
    have hgt : translate g t=t := by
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

theorem c10_rank (m:C10Pair θ ζ φ) (hz:IsPrimitiveRoot ζ 7)
    (hθ:θ^8=C5.Octic.Row.value θ (Smooth.original 3))
    (P:PowerBasis ℚ K) (hp:P.gen=(θ:K)) (hd:P.dim=8) :
    Finite ((fixedPeriods m.s) ⧸ (nsmulAddMonoidHom (α:=fixedPeriods m.s) 2).range) ∧
      Nat.card (ModN (fixedPeriods m.s) 2)≤4 := by
  obtain ⟨z₁,hz₁,hm₁⟩ := exact_root 1
  obtain ⟨z₂,hz₂,hm₂⟩ := exact_root 2
  have h₁ : modData z₁=pointSeed false := hm₁.trans (by decide +kernel)
  have h₂ : modData z₂=pointSeed true := hm₂.trans (by decide +kernel)
  have ho := c10_orbits hθ P hp m.loc (m.local_action hz)
  obtain ⟨hU,wU,iU,_,_⟩ := local_source m hz false z₁ hz₁
  obtain ⟨hV,wV,iV,_,_⟩ := local_source m hz true z₂ hz₂
  exact c10_rank_of_separation m hz hθ P hp hd ho (divisorAt m false z₁) (divisorAt m true z₂)
    hU hV wU wV iU iV (c10_sep m hz hθ P hp z₁ z₂ hz₁ hz₂ h₁ h₂)

end
end FctCubeSeven.GridFrames.C10Dyadic

end JoinC10DyadicFinishDraft

section JoinC10OddAnchor

/-!
Exact anchors and one fixed odd frame for the two protected C10 disks.
The finite normalization uses the already certified 251-squared seed.
A common integral relation is carried in this frame independently of
the particular radius of any proposed neighboring point.
-/

open scoped Classical
noncomputable section

namespace FctCubeSeven.Smooth.C10Odd

open Matrix Octic Cyclic
open OddFrame

abbrev frame10 : Pull.M ℤ := GridSeeds.frame10_251

theorem seed10 : Good.Seeds.Matches KleinTensor.record10 251 35929 21531 19180 45270 frame10 :=
  GridSeeds.matches10_251

def origin10 : Pull.V ℚ := ![1,0,0]

def next10 : Pull.V ℚ := ![1,1,0]

theorem origin_curve : Pull.fi 9 origin10 = 0 := by decide +kernel

theorem next_curve : Pull.fi 9 next10 = 0 := by decide +kernel

variable {K : Type} [Field K] [CharZero K]

theorem actual_frame [IsAlgClosed K] {F : Type} [Field F] [CharP F 251]
    {V : ValuationSubring K} (ρ : V →+* F) [IsLocalHom ρ]
    {ζ : K} (hz : IsPrimitiveRoot ζ 7)
    {t : K} {N : Pull.M K} (hN : KleinTensor.record10.Represents t N) :
    Nonempty (ActualFrame V ζ N 9 frame10) :=
  realize ρ hz KleinTensor.record10_ok KleinTensor.record10_registered hN seed10

def SameRelation {V : ValuationSubring K} {ζ : K} {N : Pull.M K}
    (M : ActualFrame V ζ N 9 frame10) (q : Pull.V ℚ) (a h k : ℤ) : Prop :=
  ∀ i : Fin 3,
    a • (M.proj q i - M.proj origin10 i) =
      h • (M.proj next10 i - M.proj origin10 i) +
        k • (-((4 : ℕ) • M.proj origin10 i))

end FctCubeSeven.Smooth.C10Odd

end
end JoinC10OddAnchor

section JoinC10OddRankBridge

/-!
Use precisely the original global coefficient relation in the normalized
odd frame. The relation is supplied here, not derived from a claimed
rank value. All fields and local frames are constructed in the proof.
-/
open scoped Classical
noncomputable section

namespace FctCubeSeven.Smooth.C10Odd

open Matrix Octic Octic.Flex Cyclic Cyclic.Family Cyclic.Special
open OddFrame

variable {k : Type} [Field k] [CharZero k]

def Global245 (ζ : k) (N : Pull.M k) (q : Pull.V ℚ) (a h b : ℤ) : Prop :=
  ∀ i j : Idx,
    let P (r : Pull.V ℚ) := projection ζ (N *ᵥ Pull.incl r) i j
    a • (P q - P origin10) =
      h • (P next10 - P origin10) + b • (-((4 : ℕ) • P origin10))

theorem same_relation_of_embedding
    {L : Type} [NormedField L] [CharZero L] [IsUltrametricDist L]
    (φ : k →ₐ[ℚ] L) {ζ : k} (hz : IsPrimitiveRoot ζ 7)
    {t : k} {N : Pull.M k} (hN : KleinTensor.record10.Represents t N)
    {V : ValuationSubring L} (M : ActualFrame V (φ ζ) (N.map φ) 9 frame10)
    {q : Pull.V ℚ} (hq : Pull.fi 9 q = 0) {a h b : ℤ}
    (hglobal : Global245 ζ N q a h b) : SameRelation M q a h b := by
  intro j
  let IJ := M.J (direction j).1 (direction j).2
  have hcl (r : Pull.V ℚ) (hr : Pull.fi 9 r = 0) : Clean (N *ᵥ Pull.incl r) := by
    have he := hN.compatible KleinTensor.record10_registered r
    rw [hr, Rat.cast_zero, one_mul] at he
    exact he.symm
  have he (r : Pull.V ℚ) (hr : Pull.fi 9 r = 0) :
      pointMap φ (projection ζ (N *ᵥ Pull.incl r) IJ.1 IJ.2) = M.proj r j :=
    OddEmbedding.projection_of_embedding φ hz (hcl r hr) IJ.1 IJ.2
  have hloc := congrArg (pointMap φ) (hglobal IJ.1 IJ.2)
  dsimp only at hloc
  simpa only [map_zsmul, map_add, map_sub, map_neg, map_nsmul,
    he q hq, he origin10 origin_curve, he next10 next_curve] using hloc

theorem with_rank_and_frame [IsAlgClosure ℚ k]
    {ζ : k} (hz : IsPrimitiveRoot ζ 7)
    {t : k} {N : Pull.M k} (hN : KleinTensor.record10.Represents t N)
    {q : Pull.V ℚ} (hq : Pull.fi 9 q = 0) {a h b : ℤ}
    (hglobal : Global245 ζ N q a h b) {P : Prop}
    (body : ∀ {L : Type} [NormedField L] [CharZero L] [IsAlgClosed L] [IsUltrametricDist L],
      ∀ (φ : k →ₐ[ℚ] L), ‖(251 : L)‖ = 1 / 251 →
      ∀ (M : ActualFrame (NormResidue.integers L) (φ ζ) (N.map φ) 9 frame10),
        SameRelation M q a h b → P) : P := by
  apply OddEmbedding.with_odd_image (k:=k)
  intro L _ _ _ _ φ hf hn
  let V := NormResidue.integers L
  let _ : CharP (IsLocalRing.ResidueField V) 251 :=
    NormResidue.residue_char L (by norm_num) (by rw [Nat.cast_ofNat, hn]; norm_num)
  let ρ := IsLocalRing.residue V
  have hn' := OddEmbedding.represents_of_surjective φ.toRingHom hf hN
  obtain ⟨M⟩ := actual_frame ρ (hz.map_of_injective φ.injective) hn'
  exact body φ hn M (same_relation_of_embedding φ hz hN M hq hglobal)

end FctCubeSeven.Smooth.C10Odd

end
end JoinC10OddRankBridge

section JoinC10OddFinite

/-! C10 in the common normalized Klein chart. Both trials use
the derivative of that chart, not the original plane coordinates.
Their last-column scales therefore differ from plane-chart trials. -/
namespace FctCubeSeven.GridFrames.C10Odd

open Matrix Octic Smooth.Grid251 Smooth.OddFrame Smooth.C10Odd

noncomputable section

def mark (b : Bool) : Fin 3 := if b then 1 else 0

def markZ (b : Bool) : Pull.V ℤ := Marks.point 3 (mark b)

def chosen (b : Bool) : Pull.V ℚ := if b then next10 else origin10

theorem mark_cast (b : Bool) : castVec ℚ (markZ b) = chosen b := by
  cases b <;> funext j <;> fin_cases j <;>
    norm_num [castVec,markZ,mark,Marks.point,chosen,origin10,next10]

theorem chosen_curve (b : Bool) : Pull.fi 9 (chosen b) = 0 := by
  cases b
  · exact origin_curve
  · exact next_curve

def rawMark251 (b : Bool) : Triple R :=
  if b then (25850,48586,3984) else (28665,2810,49737)

def normMark251 (b : Bool) : Triple R :=
  if b then (1,36,41593) else (1,2132,12536)

def anchorDigits251 (b : Bool) : Triple S :=
  if b then (⟨68,10⟩,⟨68,241⟩,⟨231,130⟩) else (⟨176,53⟩,⟨176,198⟩,⟨181,47⟩)

def tangentDigits251 (b : Bool) : Triple S :=
  if b then (⟨90,101⟩,⟨90,150⟩,⟨84,30⟩) else (⟨182,228⟩,⟨182,23⟩,⟨106,110⟩)

def trial251 (b : Bool) : Triple R :=
  let (x,y,z) := normMark251 b
  (x,y+251*(y^3+3*z^2),z-251*(1+3*y^2*z))

def dyInverse251 (b : Bool) : R := if b then ⟨48958,0⟩ else ⟨52812,0⟩

theorem dy_check (b : Bool) :
    unitInv (1+3*(normMark251 b).2.1^2*(normMark251 b).2.2) = some (dyInverse251 b) := by
  cases b <;> decide +kernel

theorem frame_mul_mark (b : Bool) :
    coordsTriple (castVec R (frame10 *ᵥ markZ b)) = rawMark251 b := by
  cases b <;> decide +kernel

theorem normalize_marks (b : Bool) : normalize (rawMark251 b) = some (normMark251 b) := by
  cases b <;> decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem anchor_certificate251 (b : Bool) :
    vectorAnchor 252 (if b then 126 else 252) (normMark251 b) = some (anchorDigits251 b) := by
  cases b <;> decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem tangent_certificate251 (b : Bool) :
    vectorTangent (trial251 b) (normMark251 b) = some (tangentDigits251 b) := by
  cases b <;> decide +kernel

def leadingMatrix251 (b : Bool) : Matrix (Fin 3) (Fin 3) S :=
  fun i j => ![tripleAt (anchorDigits251 true) i - tripleAt (anchorDigits251 false) i,
    (-4 : S)*tripleAt (anchorDigits251 false) i, tripleAt (tangentDigits251 b) i] j

theorem finite_matrix_det (b : Bool) :
    (leadingMatrix251 b).det = (if b then ⟨131,77⟩ else ⟨201,53⟩) := by
  rw [Matrix.det_fin_three]
  cases b <;> decide +kernel

theorem finite_matrix_unit (b : Bool) : IsUnit (leadingMatrix251 b).det := by
  rw [finite_matrix_det]
  cases b
  · exact IsUnit.of_mul_eq_one (⟨144,243⟩ : S) (by decide +kernel)
  · exact IsUnit.of_mul_eq_one (⟨60,164⟩ : S) (by decide +kernel)

end
end FctCubeSeven.GridFrames.C10Odd

end JoinC10OddFinite

section JoinGridKnownMarksDraft

/-! The protected rows are indexed by actual entries of the archived
point list. No congruence is promoted to a rational equality here. -/
namespace FctCubeSeven.GridFrames

open Octic Grid Grid.Sieve
open scoped Classical

noncomputable section

local instance : Fact (Nat.Prime 251) := ⟨Marks.prime251⟩

def markRatio : Fin 4→Fin 3→ℤ×ℕ :=
  ![![(-1,8),(2827145944,4902227890625),(-443688652450511,410338673)],
    ![(-8,1),(47115753283486929654647,61177882701934324623816),(-8,1)],
    ![(8,9),(2136119224668486943257,126521958545506730696),(8,9)],
    ![(-4913,128),(-389017,294912),(-4913,128)]]

theorem mark_in_points (i:Fin 4) (j:Fin 3) :
    (Marks.curve i,(Marks.point i j 0:ℚ),(Marks.point i j 1:ℚ),
      (Marks.point i j 2:ℚ),markRatio i j)∈PointTable := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem known_of_mark (i:Fin 4) (j:Fin 3) (w:Fin 3→ℤ) {c₀:ℚ} (hc₀:c₀≠0)
    (hw:toRat w=c₀ • toRat (Marks.point i j)) : KnownPoint (Marks.curve i) (w 0) (w 1) (w 2) := by
  refine ⟨_,_,_,markRatio i j,mark_in_points i j,c₀,hc₀,?_,?_,?_⟩
  · exact congrFun hw 0
  · exact congrFun hw 1
  · exact congrFun hw 2

def UniqueMarkedRows (i:Fin 4) : Prop :=
  ∀ (w:Fin 3→ℤ), PrimitiveRep (w 0) (w 1) (w 2) →
    Quartic (Marks.curve i) (w 0) (w 1) (w 2)=0 →
    ∀ j:Fin 3, j.val<2 ∨ i=0 →
      RowAt (ZMod 251) (Marks.mainFrame i) (main i).g (Marks.label (main i) j) w →
      ∃ s:ℚ, s≠0 ∧ toRat w=s • toRat (Marks.point i j)

theorem known_of_protected_row {i:Fin 4} (hUni:UniqueMarkedRows i)
    (w:Fin 3→ℤ) (hp:PrimitiveRep (w 0) (w 1) (w 2))
    (hq:Quartic (Marks.curve i) (w 0) (w 1) (w 2)=0)
    {r:ℕ} (hr:anchor i r)
    (hw:RowAt (ZMod 251) (Marks.mainFrame i) (main i).g r w) :
    KnownPoint (Marks.curve i) (w 0) (w 1) (w 2) := by
  rcases hr with hr|hr|⟨hi,hr⟩ <;> subst r
  · obtain ⟨s,hs,he⟩ := hUni w hp hq 0 (Or.inl (by decide)) hw
    exact known_of_mark i 0 w hs he
  · obtain ⟨s,hs,he⟩ := hUni w hp hq 1 (Or.inl (by decide)) hw
    exact known_of_mark i 1 w hs he
  · obtain ⟨s,hs,he⟩ := hUni w hp hq 2 (Or.inr hi) hw
    exact known_of_mark i 2 w hs he

theorem listed_of_protected_rows (i:Fin 4) (hUni:UniqueMarkedRows i)
    (hRows:∀ w:Fin 3→ℤ, PrimitiveRep (w 0) (w 1) (w 2) →
      Quartic (Marks.curve i) (w 0) (w 1) (w 2)=0 →
      ∃ r:ℕ, anchor i r ∧ RowAt (ZMod 251) (Marks.mainFrame i) (main i).g r w) :
    ∀ a b c:ℤ, PrimitiveRep a b c → Quartic (Marks.curve i) a b c=0 →
      IsListed (TwistJ (Marks.curve i) a b c) := by
  intro a b c hp hq
  let w : Fin 3→ℤ := ![a,b,c]
  obtain ⟨r,hr,hw⟩ := hRows w hp hq
  exact listed_of_known (known_of_protected_row hUni w hp hq hr hw)

end
end FctCubeSeven.GridFrames

end JoinGridKnownMarksDraft

section JoinC10OddRadius

/-! The main finite row supplies the true radius, using the integer
cross numerator and the square-precision frame. Equal chart points
have a rational proportionality factor given by the first coordinate. -/
open scoped Classical
noncomputable section

namespace FctCubeSeven.GridFrames.C10Odd

open Matrix Octic Grid Grid.Sieve Smooth.OddFrame Smooth.NormResidue Smooth.C10Odd

local instance : Fact (Nat.Prime 251) := ⟨Marks.prime251⟩

theorem toRat_cast (w : Pull.V ℤ) : toRat w = castVec ℚ w := by
  funext j
  fin_cases j <;> rfl

private theorem coords_cast (w : Pull.V ℤ) :
    coordinates (ZMod 251) frame10 (w 0) (w 1) (w 2) =
      castVec (ZMod 251) (frame10 *ᵥ w) := by
  let f := Int.castRingHom (ZMod 251)
  have hv : f ∘ w = vint (ZMod 251) (w 0) (w 1) (w 2) := by
    funext j
    fin_cases j <;> rfl
  funext j
  change (frame10.map f *ᵥ vint (ZMod 251) (w 0) (w 1) (w 2)) j =
      f ((frame10 *ᵥ w) j)
  rw [← hv]
  exact (RingHom.map_mulVec f frame10 w j).symm

private theorem seed_ray {b : Bool} {w : Pull.V ℤ}
    (hw : RowAt (ZMod 251) frame10 (main 3).g (Marks.label (main 3) (mark b)) w) :
    ∃ d : ZMod 251, d ≠ 0 ∧ ∀ j : Fin 3,
      ((frame10 *ᵥ w) j : ZMod 251) =
        d * rowPoint (ZMod 251) (main 3).g (Marks.label (main 3) (mark b)) j := by
  obtain ⟨d, hd, hv⟩ := hw
  rw [coords_cast] at hv
  exact ⟨d, hd, fun j => congrFun hv j⟩

private theorem row_first (b : Bool) :
    rowPoint (ZMod 251) (main 3).g (Marks.label (main 3) (mark b)) 0 = 1 := by
  cases b <;> decide +kernel

variable {L : Type} [NormedField L] [IsUltrametricDist L] [CharZero L]
    {ζ : L} {N : Pull.M L}
variable (M : ActualFrame (integers L) ζ N 9 frame10)

omit [CharZero L] in
theorem two_unit (hr : ‖(251 : L)‖ < 1) : ‖(2 : L)‖ = 1 := by
  let V := integers L
  let F := IsLocalRing.ResidueField V
  let _ : CharP F 251 := residue_char L Marks.prime251 hr
  have h2F : (2 : F) ≠ 0 := by
    have hh : ((2 : ℕ) : F) ≠ 0 :=
      mt (CharP.cast_eq_zero_iff F 251 2).mp (by decide)
    simpa only [Nat.cast_ofNat] using hh
  have hf : IsLocalRing.residue V (2 : V) ≠ 0 := by
    rw [map_ofNat]
    exact h2F
  have hh := (norm_one_iff L (2 : V)).mpr hf
  change ‖V.subtype (2 : V)‖ = 1 at hh
  rwa [map_ofNat] at hh

theorem actual_row_disk (hr : ‖(251 : L)‖ < 1) (b : Bool) (w : Pull.V ℤ)
    (hw : RowAt (ZMod 251) frame10 (main 3).g (Marks.label (main 3) (mark b)) w) :
    M.raw (toRat w) 0 ≠ 0 ∧
      ∀ j : Fin 3, ‖M.chart (toRat w) j - M.chart (chosen b) j‖ ≤ ‖(251 : L)‖ := by
  obtain ⟨a, ha, hRow⟩ := seed_ray hw
  obtain ⟨c, hc, hMark⟩ := seed_ray (b:=b) (w:=markZ b) (Marks.mark_main 3 (mark b))
  have hw0 := hRow 0
  have hm0 := hMark 0
  rw [row_first, mul_one] at hw0 hm0
  have hW : ((frame10 *ᵥ w) 0 : ZMod 251) ≠ 0 := hw0.trans_ne ha
  have hM : ((frame10 *ᵥ markZ b) 0 : ZMod 251) ≠ 0 := hm0.trans_ne hc
  rw [toRat_cast, ← mark_cast b]
  have h1 := M.first_unit hr w hW
  refine ⟨norm_pos_iff.mp (by rw [h1]; exact zero_lt_one), ?_⟩
  intro j
  apply M.chart_close_of_cross hr w (markZ b) hW hM j
  rw [hRow j, hMark j, hw0, hm0]
  ring

theorem known_of_chart (b : Bool) (w : Pull.V ℤ)
    (hw : M.raw (toRat w) 0 ≠ 0) (ho : M.raw (chosen b) 0 ≠ 0)
    (he : M.chart (toRat w) = M.chart (chosen b)) : KnownPoint 9 (w 0) (w 1) (w 2) := by
  let u := (M.raw (toRat w) 0)⁻¹
  let v := (M.raw (chosen b) 0)⁻¹
  have h (j : Fin 3) : u * (toRat w j : L) = v * (chosen b j : L) :=
    congrFun (M.chart_eq_projective he) j
  have hp : chosen b 0 = 1 := by cases b <;> rfl
  have hs := h 0
  rw [hp, Rat.cast_one, mul_one] at hs
  have h0 : toRat w 0 ≠ 0 := by
    intro hz
    rw [hz, Rat.cast_zero, mul_zero] at hs
    exact inv_ne_zero ho hs.symm
  have ho' : toRat (Marks.point 3 (mark b)) = chosen b :=
    (toRat_cast (markZ b)).trans (mark_cast b)
  apply known_of_mark 3 (mark b) w h0
  rw [ho']
  funext j
  have heq : (toRat w j : L) = (toRat w 0 : L) * (chosen b j : L) := by
    apply mul_left_cancel₀ (inv_ne_zero hw)
    rw [← mul_assoc, hs]
    exact h j
  change toRat w j = toRat w 0 * chosen b j
  exact_mod_cast heq

end FctCubeSeven.GridFrames.C10Odd

end
end JoinC10OddRadius

section JoinC10OddExclusionDraft

/-! For both marked C10 rows the actual leading matrix rules out
every new point, using the very same integer tuple and exact frame.
The scale of the unknown point is allowed to be arbitrarily small. -/
open scoped Classical
noncomputable section

namespace FctCubeSeven.GridFrames.C10Odd

open Matrix Octic C5.Formal Grid Grid.Sieve
open Smooth Smooth.Grid251 Smooth.OddFrame Smooth.NormResidue Smooth.C10Odd

local instance : Fact (Nat.Prime 251) := ⟨Marks.prime251⟩

variable {L : Type} [NormedField L] [IsUltrametricDist L] [CharZero L]
    {ζ : L} {N : Pull.M L}
variable (M : ActualFrame (integers L) ζ N 9 frame10)

theorem mark_chart_match (hr : ‖(251 : L)‖ < 1) (b : Bool) :
    M.raw (chosen b) 0 ≠ 0 ∧
    MatchTriple q251 M.coefficients (coordsTriple (M.chart (chosen b))) (normMark251 b) := by
  have hN : normalize (coordsTriple (castVec R (frame10 *ᵥ markZ b))) = some (normMark251 b) := by
    rw [frame_mul_mark]
    exact normalize_marks b
  rw [← mark_cast b]
  exact M.chart_match hr (markZ b) hN

theorem fitted_anchor (hr : 0 < ‖(251 : L)‖) (hr' : ‖(251 : L)‖ ≤ 1 / 4)
    (h₂ : ‖(2 : L)‖ = 1) (b : Bool) (j : Fin 3) :
    M.AnchorFit ((252 : ℕ) • M.proj (chosen b) j) (tripleAt (anchorDigits251 b) j) := by
  obtain ⟨h0,hM⟩ := mark_chart_match M (hr'.trans_lt (by norm_num)) b
  exact M.anchor_vector_sound hr hr' h₂ (chosen_curve b) h0 hM (anchor_certificate251 b) j

def centeredCoeff (b : Bool) (a h : ℤ) : ℤ := if b then h-a else h

theorem relation_centered {q : Pull.V ℚ} {a h k : ℤ}
    (hR : SameRelation M q a h k) (b : Bool) (i : Fin 3) :
    a • (M.proj q i - M.proj (chosen b) i) =
      centeredCoeff b a h • (M.proj next10 i - M.proj origin10 i) +
        k • (-((4 : ℕ) • M.proj origin10 i)) := by
  cases b
  · exact hR i
  change a • (M.proj q i - M.proj next10 i) =
    (h-a) • (M.proj next10 i - M.proj origin10 i) +
      k • (-((4 : ℕ) • M.proj origin10 i))
  rw [show M.proj q i - M.proj next10 i =
      (M.proj q i - M.proj origin10 i) - (M.proj next10 i - M.proj origin10 i) by abel,
    smul_sub,hR i,sub_zsmul]
  abel

def oddColumns (q : Pull.V ℚ) (b : Bool) (i j : Fin 3) : (Cyclic.E L).Point :=
  (252 : ℕ) • (![M.proj next10 i - M.proj origin10 i,
    -((4 : ℕ) • M.proj origin10 i),
    M.proj q i - M.proj (chosen b) i] : Fin 3 → (Cyclic.E L).Point) j

private theorem columns_relation {q : Pull.V ℚ} {a h k : ℤ}
    (hR : SameRelation M q a h k) (b : Bool) (i : Fin 3) :
    ∑ j, (![centeredCoeff b a h,k,-a] : Fin 3 → ℤ) j • oddColumns M q b i j = 0 := by
  let f : (Cyclic.E L).Point →+ (Cyclic.E L).Point := nsmulAddMonoidHom (252 : ℕ)
  have hZ : centeredCoeff b a h • (M.proj next10 i - M.proj origin10 i) +
      k • (-((4 : ℕ) • M.proj origin10 i)) + (-a) • (M.proj q i - M.proj (chosen b) i) = 0 := by
    rw [←relation_centered M hR b i,neg_zsmul,add_neg_cancel]
  have he := congrArg f hZ
  rw [Fin.sum_univ_three]
  change centeredCoeff b a h • f (M.proj next10 i - M.proj origin10 i) +
    k • f (-((4 : ℕ) • M.proj origin10 i)) + (-a) • f (M.proj q i - M.proj (chosen b) i) = 0
  simpa only [map_add,map_zsmul,map_zero] using he

private theorem column_U (hr : 0 < ‖(251 : L)‖) (hr' : ‖(251 : L)‖ ≤ 1 / 4)
    (h₂ : ‖(2 : L)‖ = 1) (q : Pull.V ℚ) (b : Bool) (i : Fin 3) :
    M.AnchorFit (oddColumns M q b i 0) (leadingMatrix251 b i 0) := by
  change M.AnchorFit ((252 : ℕ) • (M.proj next10 i - M.proj origin10 i))
    (tripleAt (anchorDigits251 true) i - tripleAt (anchorDigits251 false) i)
  rw [smul_sub]
  exact M.anchor_fit_sub hr hr' (fitted_anchor M hr hr' h₂ true i)
    (fitted_anchor M hr hr' h₂ false i)

private theorem column_V (hr : 0 < ‖(251 : L)‖) (hr' : ‖(251 : L)‖ ≤ 1 / 4)
    (h₂ : ‖(2 : L)‖ = 1) (q : Pull.V ℚ) (b : Bool) (i : Fin 3) :
    M.AnchorFit (oddColumns M q b i 1) (leadingMatrix251 b i 1) := by
  let f : (Cyclic.E L).Point →+ (Cyclic.E L).Point := nsmulAddMonoidHom (252 : ℕ)
  have hV : f (-((4 : ℕ) • M.proj origin10 i)) = (-4 : ℤ) • f (M.proj origin10 i) := by
    rw [map_neg, map_nsmul, show (-4 : ℤ) = -((4 : ℕ) : ℤ) by rfl, neg_zsmul, natCast_zsmul]
  have hD : ((-4 : ℤ) : S) = -4 := by rw [Int.cast_neg, Int.cast_ofNat]
  change M.AnchorFit (f (-((4 : ℕ) • M.proj origin10 i)))
    ((-4 : S) * tripleAt (anchorDigits251 false) i)
  rw [hV, ← hD]
  exact M.anchor_fit_zsmul hr hr' (fitted_anchor M hr hr' h₂ false i) (-4)

theorem known_of_row_and_relation
    (hr : 0 < ‖(251 : L)‖) (hr' : ‖(251 : L)‖ ≤ 1 / 4)
    (b : Bool) (w : Fin 3 → ℤ) (hq : Quartic 9 (w 0) (w 1) (w 2) = 0)
    (hRow : RowAt (ZMod 251) (Marks.mainFrame 3) (main 3).g
      (Marks.label (main 3) (mark b)) w)
    {a h k : ℤ} (ha : a ≠ 0) (hR : SameRelation M (toRat w) a h k) :
    KnownPoint 9 (w 0) (w 1) (w 2) := by
  have hr₁ : ‖(251 : L)‖ < 1 := hr'.trans_lt (by norm_num)
  let _ : IsLocalHom (q251 (K:=L)) := q251_local hr₁
  have h₂ := two_unit hr₁
  obtain ⟨hq0,hnear⟩ := actual_row_disk M hr₁ b w hRow
  obtain ⟨ho0,hm⟩ := mark_chart_match M hr₁ b
  by_cases he : M.chart (toRat w) = M.chart (chosen b)
  · exact known_of_chart M b w hq0 ho0 he
  exfalso
  have hdy : ‖KleinJet.dy (M.chart (chosen b) 1) (M.chart (chosen b) 2)‖ = 1 :=
    M.dy_unit_of_inverse hm (dy_check b)
  have hT : vectorTangent (trialSource (normMark251 b)) (normMark251 b) =
      some (tangentDigits251 b) := tangent_certificate251 b
  have hq' : Pull.fi 9 (toRat w) = 0 := hq
  obtain ⟨d,hd,hdepth,hfit⟩ := M.tangent_vector_of_disk hr hr' h₂ hq' (chosen_curve b)
    hq0 ho0 he (hnear 1) (hnear 2) hm (Or.inl hdy) hT
  let scale : Fin 3 → L := ![251,251,d]
  have hn (j : Fin 3) : scale j ≠ 0 := by
    fin_cases j
    · exact norm_pos_iff.mp hr
    · exact norm_pos_iff.mp hr
    · exact hd
  have hSmall (j : Fin 3) : ‖scale j‖ ≤ ‖(251 : L)‖ := by
    fin_cases j
    · exact le_rfl
    · exact le_rfl
    · exact hdepth
  let D := M.digits (leadingMatrix251 b)
  have hFit (i j : Fin 3) : Near ‖scale j‖ (oddColumns M (toRat w) b i j) ∧
      ‖t (oddColumns M (toRat w) b i j) / scale j - D i j‖ < 1 := by
    fin_cases j
    · exact column_U M hr hr' h₂ (toRat w) b i
    · exact column_V M hr hr' h₂ (toRat w) b i
    · exact hfit i
  have hdD : ‖D.det‖ = 1 := M.digit_det_norm hr₁ _ (finite_matrix_unit b)
  have hInd := Anchor.independent_of_unit_det D (M.digit_entry_norm (leadingMatrix251 b)) hdD
  let coeff : Fin 3 → ℤ := ![centeredCoeff b a h,k,-a]
  have hCoeff : ∃ j : Fin 3, (coeff j : L) ≠ 0 := by
    refine ⟨2, ?_⟩
    change ((-a : ℤ) : L) ≠ 0
    exact_mod_cast (neg_ne_zero.mpr ha)
  exact Leading.excludes_relation 251 hr hr' (oddColumns M (toRat w) b) scale D hn hSmall
    (fun i j => (hFit i j).1) (fun i j => (hFit i j).2) hInd coeff hCoeff
    (columns_relation M hR b)

end FctCubeSeven.GridFrames.C10Odd

end
end JoinC10OddExclusionDraft

section JoinC10OddMarked

/-! The same primitive integer tuple goes through the two residue
filters and through the odd local frame. No new relation is chosen
during field transport or after a surviving row has been selected. -/
open scoped Classical
noncomputable section

namespace FctCubeSeven.GridFrames.C10Odd

open Matrix Octic Grid Grid.Sieve Smooth.OddFrame Smooth.C10Odd

local instance : Fact (Nat.Prime 251) := ⟨Marks.prime251⟩

variable {k : Type} [Field k] [CharZero k] [IsAlgClosure ℚ k]
    {ζ t₀ : k} {N : Pull.M k}

theorem known_of_marked (hz : IsPrimitiveRoot ζ 7) (hN : KleinTensor.record10.Represents t₀ N)
    (w : Pull.V ℤ) (hp : PrimitiveRep (w 0) (w 1) (w 2))
    (hq : Quartic 9 (w 0) (w 1) (w 2) = 0)
    {a h b : ℤ} (h3 : ¬3∣a ∨ ¬3∣h ∨ ¬3∣b) (h7 : ¬7∣a ∨ ¬7∣h ∨ ¬7∣b)
    (hrel : GlobalRelation ζ N 3 (castVec ℚ w) (castVec ℚ (Marks.point 3 0))
      (castVec ℚ (Marks.point 3 1)) (castVec ℚ (Marks.point 3 2)) a h b) :
    KnownPoint 9 (w 0) (w 1) (w 2) := by
  let _ : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  have hR : GlobalRelation ζ N 3 (toRat w) (toRat (Marks.point 3 0))
      (toRat (Marks.point 3 1)) (toRat (Marks.point 3 2)) a h b := by
    simpa only [toRat_cast] using hrel
  obtain ⟨ha,r,hr,hrow⟩ := two_lane_filter hz 3 hN w hp hq h3 h7 hR
  have hO : toRat (Marks.point 3 0) = origin10 :=
    (toRat_cast (markZ false)).trans (mark_cast false)
  have hA : toRat (Marks.point 3 1) = next10 :=
    (toRat_cast (markZ true)).trans (mark_cast true)
  have hi : (3 : Fin 4) ≠ 0 := by decide
  have hG : Global245 ζ N (toRat w) a h b := by
    rw [hO, hA] at hR
    unfold GlobalRelation at hR
    rw [ite_eq_right hi] at hR
    intro i j
    exact congrFun (congrFun hR i) j
  have hq' : Pull.fi 9 (toRat w) = 0 := hq
  apply with_rank_and_frame hz hN hq' hG
  intro L _ _ _ _ φ h251 M hLoc
  have hp₀ : 0 < ‖(251 : L)‖ := by rw [h251]; norm_num
  have hp₁ : ‖(251 : L)‖ ≤ 1 / 4 := by rw [h251]; norm_num
  rcases hr with hO' | hA' | ⟨hi',_⟩
  · subst r
    exact known_of_row_and_relation M hp₀ hp₁ false w hq hrow ha hLoc
  · subst r
    exact known_of_row_and_relation M hp₀ hp₁ true w hq hrow ha hLoc
  · exact (hi hi').elim

end FctCubeSeven.GridFrames.C10Odd

end
end JoinC10OddMarked

section JoinC10GridGlueDraft

/-! C10 uses one primitive relation in both odd residue lanes and in
the first-order 251-adic exclusion. Its index is supplied at 2. -/
namespace FctCubeSeven.GridFrames
open Matrix Octic
open scoped Classical
noncomputable section

theorem c10_known (w:Fin 3→ℤ) (hprim:PrimitiveRep (w 0) (w 1) (w 2))
    (hq:Quartic 9 (w 0) (w 1) (w 2)=0) :
    KnownPoint 9 (w 0) (w 1) (w 2) := by
  apply Smooth.with_field 3
  intro K _ _ θ hθ P hp hd
  apply C5.Realization.with_dyadic
  intro k L _ _ _ _ _ _ _ _ ζ hz φ
  let _ : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  let _ : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ_[2]
  obtain ⟨m⟩ := c10_pair θ hθ P hp hd hz φ
  obtain ⟨hFin,hRank⟩ := C10Dyadic.c10_rank m hz hθ P hp hd
  obtain ⟨a,h,j,h3,h7,hrel⟩ := relation_at_marks 3 hz m.globalRep m.s m.lab
    (m.global_action hz) θ hθ P hp hFin hRank w hprim hq
  exact C10Odd.known_of_marked hz m.globalRep w hprim hq h3 h7 hrel

theorem c10_onCurve :
    ∀ (a b c : ℤ), PrimitiveRep a b c → Quartic 9 a b c = 0 → IsListed (TwistJ 9 a b c) := by
  intro a b c hp hq
  exact listed_of_known (c10_known (![a,b,c] : Fin 3 → ℤ) hp hq)

end
end FctCubeSeven.GridFrames

end JoinC10GridGlueDraft
