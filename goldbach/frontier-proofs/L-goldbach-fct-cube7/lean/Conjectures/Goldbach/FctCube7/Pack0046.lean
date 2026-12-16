import Conjectures.Goldbach.FctCube7.Pack0027
import Conjectures.Goldbach.FctCube7.SmoothUnits
import Conjectures.Goldbach.FctCube7.Smooth10A
import Conjectures.Goldbach.FctCube7.Pack0029
import Conjectures.Goldbach.FctCube7.Pack0001

section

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
    (P:PowerBasis ℚ K) (hp:P.gen=(θ:K)) (hd:P.dim=8) (X:fixedPeriods m.s) :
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

end

section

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

set_option maxHeartbeats 1800000 in
theorem c10_rank_of_separation (m:C10Pair θ ζ φ) (hz:IsPrimitiveRoot ζ 7)
    (hθ:θ^8=C5.Octic.Row.value θ (Smooth.original 3))
    (P:PowerBasis ℚ K) (hp:P.gen=(θ:K)) (hd:P.dim=8)
    (hOrb:∃ a:Idx, (∀ g,(m.u g).label a=a) ∧
      ∀ i l:Idx, i≠a → l≠a → ∃ g,(m.u g).label i=l)
    (U V:Divisor L) (hU:Away U) (hV:Away V) (wU:KleinDiv.Fibre.weight U=0) (wV:KleinDiv.Fibre.weight V=0)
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
      simp only [heZ,Bool.false_eq_true,ite_false,Finset.prod_const_one,mul_one] at hxe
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
  obtain ⟨finKer,capKer⟩ := two_parities m.s hz hG g₂ hk
  letI : Finite g₂.ker := finKer
  have hsurj : Function.Surjective (ModN.mkQ (G:=G) 2) :=
    (LinearMap.range (LinearMap.lsmul ℤ G 2)).mkQ_surjective
  obtain ⟨fin,cap⟩ := count_with_binary_kernel g₂ capKer A B capH two_zero (by
    intro X b c he
    obtain ⟨x,rfl⟩ := hsurj X
    rw [hg] at he
    obtain ⟨_,_,_,_,_,_,_,hb,hc,_⟩ := sep x b c he
    exact ⟨hb,hc⟩)
  have hquot : (nsmulAddMonoidHom (α:=G) 2).range =
      (LinearMap.range (LinearMap.lsmul ℤ G ((2:ℕ):ℤ))).toAddSubgroup := by
    ext x
    change (∃ z:G, (2:ℕ) • z=x) ↔ ∃ z:G, ((2:ℕ):ℤ) • z=x
    simp only [natCast_zsmul]
  rw [hquot]
  exact ⟨fin,cap⟩

end
end FctCubeSeven.GridFrames

end
