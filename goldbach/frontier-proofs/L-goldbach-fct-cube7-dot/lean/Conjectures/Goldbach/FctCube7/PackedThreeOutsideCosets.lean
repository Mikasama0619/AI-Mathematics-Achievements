import Conjectures.Goldbach.FctCube7.ReductionRank

section JoinThreeOutsideCosets

/-! Three outside dyadic classes strengthen the order-32 bound to
order four once the actual separation and vanishing kernel are given.
No rank or local test is assumed for any particular curve here. -/
namespace FctCubeSeven.GridFrames

open scoped Classical

noncomputable section

variable {A G : Type} [AddCommGroup A] [AddCommGroup G]

private def chooseBit (b : Bool) (a : A) := if b then a else 0

private theorem subtractBit (h₂ : ∀ x : A, x+x=0) (b c : Bool) (a : A) :
    chooseBit (b ^^ c) a=chooseBit b a-chooseBit c a := by
  have he : a= -a := eq_neg_of_add_eq_zero_left (h₂ a)
  cases b <;> cases c <;> simp [chooseBit,he.symm]

theorem eight_cosets [Finite A] (f : G →+ A) (u v w : A)
    (hA : Nat.card A≤32) (h₂ : ∀ a : A, a+a=0)
    (h : ∀ y : G, ∀ b c d : Bool,
      f y+(if b then u else 0)+(if c then v else 0)+(if d then w else 0)=0 →
      b=false ∧ c=false ∧ d=false ∧ ∃ z:G,(2:ℕ) • z=y) :
    Finite (G ⧸ (nsmulAddMonoidHom (α:=G) 2).range) ∧ Nat.card (ModN G 2)≤4 := by
  let g : ModN G 2 →+ A := (ModN.liftEquiv (G:=G) (n:=2) (M:=A)).symm
    ⟨f,fun x => by rw [two_nsmul,h₂]⟩
  have hsurj : Function.Surjective (ModN.mkQ (G:=G) 2) :=
    (LinearMap.range (LinearMap.lsmul ℤ G 2)).mkQ_surjective
  have ker (x : ModN G 2) (b c d : Bool)
      (he : g x+chooseBit b u+chooseBit c v+chooseBit d w=0) :
      b=false ∧ c=false ∧ d=false ∧ x=0 := by
    obtain ⟨y,rfl⟩ := hsurj x
    have hy : g (ModN.mkQ 2 y)=f y := rfl
    rw [hy] at he
    obtain ⟨hb,hc,hd,z,hz⟩ := h y b c d he
    refine ⟨hb,hc,hd,?_⟩
    rw [←hz,map_nsmul,←Nat.cast_smul_eq_nsmul (ZMod 2),ZMod.natCast_self,zero_smul]
  let t (q : ModN G 2 × Bool × Bool × Bool) :=
    g q.1+chooseBit q.2.1 u+chooseBit q.2.2.1 v+chooseBit q.2.2.2 w
  have hi : Function.Injective t := by
    rintro ⟨x,b,c,d⟩ ⟨y,e,f,g'⟩ he
    change g x+chooseBit b u+chooseBit c v+chooseBit d w =
      g y+chooseBit e u+chooseBit f v+chooseBit g' w at he
    have hx : g (x-y)+chooseBit (b ^^ e) u+chooseBit (c ^^ f) v+chooseBit (d ^^ g') w=0 := by
      simp only [map_sub,subtractBit h₂]
      rw [sub_add_sub_comm,sub_add_sub_comm,sub_add_sub_comm,he,sub_self]
    obtain ⟨hb,hc,hd,hxy⟩ := ker _ _ _ _ hx
    have bit : ∀ b c : Bool, (b ^^ c)=false → b=c := by decide
    rw [bit _ _ hb,bit _ _ hc,bit _ _ hd,sub_eq_zero.mp hxy]
  let hfin : Finite (ModN G 2) := Finite.of_injective (fun x => t (x,false,false,false))
    (fun _ _ he => (Prod.mk.inj (hi he)).1)
  have hc := (Nat.card_le_card_of_injective t hi).trans hA
  rw [Nat.card_prod,Nat.card_prod,Nat.card_prod,
    show Nat.card Bool=2 by rw [Nat.card_eq_fintype_card];decide] at hc
  have hd : (nsmulAddMonoidHom (α:=G) 2).range =
      (LinearMap.range (LinearMap.lsmul ℤ G ((2:ℕ):ℤ))).toAddSubgroup := by
    ext x
    change (∃ z:G, (2:ℕ) • z=x) ↔ ∃ z:G, ((2:ℕ):ℤ) • z=x
    simp only [natCast_zsmul]
  rw [hd]
  exact ⟨hfin,by omega⟩

end
end FctCubeSeven.GridFrames

namespace FctCubeSeven.C5.Realization

open FctCubeSeven.Octic FctCubeSeven.Octic.Flex
open Cyclic Cyclic.Special KleinDiv.Fibre
open scoped Classical

noncomputable section

variable {k L Γ Δ : Type} [Field k] [CharZero k] [Field L] [CharZero L]
    {ζ : k} {U V W₀ : Divisor L} {φ : k→ₐ[ℚ]L}
    {ρ : Γ→Gal(k/ℚ)} {o : Γ→Idx→Idx} {τ : Δ→Gal(L/ℚ)} {p : Δ→Idx→Idx}

theorem three_locations (r : Restriction φ ρ o τ p) (hz : IsPrimitiveRoot ζ 7)
    (hu : periods (φ ζ) U∈descent (φ ζ) τ p)
    (hv : periods (φ ζ) V∈descent (φ ζ) τ p)
    (hw : periods (φ ζ) W₀∈descent (φ ζ) τ p)
    (y : descent ζ ρ o) (b c d : Bool)
    (he : ((ModN.mkQ 2).comp (r.transport hz)) y+
      (if b then located (φ ζ) τ p U else 0)+(if c then located (φ ζ) τ p V else 0)+
      (if d then located (φ ζ) τ p W₀ else 0)=0) :
    ∃ R : Period L,effective (φ ζ) R ∧ Preserved τ p R ∧
      (2:ℕ) • R=embedPeriod φ y+(if b then periods (φ ζ) U else 0)+
        (if c then periods (φ ζ) V else 0)+(if d then periods (φ ζ) W₀ else 0) := by
  let u : descent (φ ζ) τ p := ⟨_,hu⟩
  let v : descent (φ ζ) τ p := ⟨_,hv⟩
  let w : descent (φ ζ) τ p := ⟨_,hw⟩
  have h : ModN.mkQ 2 (r.transport hz y+(if b then u else 0)+
      (if c then v else 0)+(if d then w else 0))=0 := by
    simp only [map_add,apply_ite (ModN.mkQ 2),map_zero]
    simpa only [located,dite_eq_left hu,dite_eq_left hv,dite_eq_left hw,
      AddMonoidHom.comp_apply] using he
  obtain ⟨R,hr⟩ := divided h
  refine ⟨R,R.property.1,R.property.2,?_⟩
  cases b <;> cases c <;> cases d <;> exact congrArg Subtype.val hr

end
end FctCubeSeven.C5.Realization

namespace FctCubeSeven.Cyclic.Special

open Octic Octic.Flex KleinDiv.Fibre Seven
open FctCubeSeven.Cyclic.Norm (Vec)
open scoped Classical

noncomputable section

variable {k L Γ Δ : Type} [Field k] [Field L] [CharZero k] [CharZero L] [IsAlgClosed L]
    {ζ : k} {w : Vec L} {a : L} {ρ : Γ→Gal(k/ℚ)} {o : Γ→Idx→Idx}
    {τ : Δ→Gal(L/ℚ)} {X W : Period k} {δ : Idx→Idx→k} {φ : k→ₐ[ℚ]L}
    {U V S : Divisor L} {R : Period L} {f : Δ→Vec L→Vec L}

theorem Restriction.four_roots (s : ∀ g, Motion (φ ζ) (τ g) (f g))
    (r : Restriction φ ρ o τ (fun g => (s g).label))
    (hz : IsPrimitiveRoot ζ 7) (hv : Above w a)
    (hw : effective ζ W) (hp : Preserved ρ o X) (hl : SquareLift ρ o X W δ)
    (hu : Away U) (wu : weight U=0) (iu : ∀ g,push (f g) U=U)
    (hy : Away V) (wy : weight V=0) (iy : ∀ g,push (f g) V=V)
    (hs : Away S) (ws : weight S=0) (iz : ∀ g,push (f g) S=S)
    (b c d : Bool) (hr : effective (φ ζ) R)
    (hh : Preserved τ (fun g => (s g).label) R)
    (he : (2:ℕ) • R=embedPeriod φ X+
      (if b then periods (φ ζ) U else 0)+(if c then periods (φ ζ) V else 0)+
      (if d then periods (φ ζ) S else 0)) :
    Roots τ (fun g => (s g).label) (fun i l =>
      φ (δ i l)*(if b then dpair (φ ζ) i l U else 1)*
        (if c then dpair (φ ζ) i l V else 1)*(if d then dpair (φ ζ) i l S else 1)) := by
  have hz' := hz.map_of_injective φ.injective
  obtain ⟨Y,hY,ly⟩ := local_lift hz' hv hu wu s iu
  obtain ⟨Z,hZ,lz⟩ := local_lift hz' hv hy wy s iy
  obtain ⟨T,hT,lt⟩ := local_lift hz' hv hs ws s iz
  have pu := (Preserved.location s hz' hv hu.valid iu).bit b
  have pv := (Preserved.location s hz' hv hy.valid iy).bit c
  have ps := (Preserved.location s hz' hv hs.valid iz).bit d
  have px := hp.extend r
  have q := (((hl.extend r).add (ly.bit b) px pu).add (lz.bit c) (px.add pu) pv).add
    (lt.bit d) ((px.add pu).add pv) ps
  exact q.fixed hz' hv ((((hw.extend φ hz).add (hY.bit b)).add (hZ.bit c)).add (hT.bit d)) hr he hh

end
end FctCubeSeven.Cyclic.Special

end JoinThreeOutsideCosets
