import Conjectures.Goldbach.FctCube7.Pack0001
import Conjectures.Goldbach.FctCube7.RegularSeven
import Conjectures.Goldbach.FctCube7.Pack0032

/-! The characteristic-two specialization of the five marked points. -/
namespace FctCubeSeven.C5

open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Matrix
open FctCubeSeven.Octic.Flex FctCubeSeven.Octic.Pull FctCubeSeven.Octic
open Realization KleinTensor
open Cyclic Cyclic.Family Cyclic.Special TripleTrace KleinDiv.Fibre
open scoped Classical

noncomputable section

def origin : V0 := ![1,0,0]
def markA : V0 := ![0,1,0]
def markB : V0 := ![0,0,1]
def markC : V0 := ![1,1,1]
def intPoint (x y z : ℤ) : V0 := ![(x:ℚ),(y:ℚ),(z:ℚ)]

theorem five_mark (q : V0) (hq : q=origin ∨ q=markA ∨ q=markB ∨ q=markC) :
    Two.F (q 0) (q 1) (q 2)=0 ∧ q≠0 := by
  rcases hq with rfl|rfl|rfl|rfl <;> constructor
  · norm_num [origin,Two.F,Two.A,Two.B,Two.D]
  · intro h
    have e := congrFun h 0
    norm_num [origin] at e
  · norm_num [markA,Two.F,Two.A,Two.B,Two.D]
  · intro h
    have e := congrFun h 1
    norm_num [markA] at e
  · norm_num [markB,Two.F,Two.A,Two.B,Two.D]
  · intro h
    have e := congrFun h 2
    norm_num [markB] at e
  · norm_num [markC,Two.F,Two.A,Two.B,Two.D]
  · intro h
    have e := congrFun h 0
    norm_num [markC] at e

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

private theorem incl_vec (a b c : ℚ) :
    (incl (![a,b,c] : V0) : Fin 3→k) = ![(a:k),(b:k),(c:k)] := by
  funext i; fin_cases i <;> rfl

private theorem clean_of {N : M k} (hN : Compatible 4 N 1) (q : V0)
    (hq : Two.F (q 0) (q 1) (q 2)=0) : Clean (N *ᵥ incl q) := by
  have h := hN q
  have he : fi 4 q=0 := by unfold fi; rwa [← Two.original]
  rw [he,Rat.cast_zero,one_mul] at h
  exact h.symm

private theorem configuration_exists (V : ValuationSubring k) [CharP (ResidueField V) 2] :
    ∃ t : V, Nonempty (First.Configuration V t) := by
  have hd : 0 < (C5.Octic.poly k).natDegree := by rw [C5.Octic.degree]; decide
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_aeval_eq_zero k (C5.Octic.poly k)
    (Polynomial.natDegree_pos_iff_degree_pos.mp hd).ne'
  obtain ⟨t,_,ht⟩ := First.root_in_ring V ((C5.Octic.poly_root (R:=k) a).mp ha)
  exact ⟨t,First.configuration V t ht⟩

/-- The common period relation forces the fourth coefficient modulo four
after adding the first coefficient if the point reduces in the other chart. -/
theorem five_residue_divides {ζ : k} {N : M k} (hz : IsPrimitiveRoot ζ 7)
    (hN : Compatible 4 N 1) (hb : Above (N *ᵥ incl record5.anchor) (97336/81:k))
    {x y z m a b c : ℤ} (hq : Quartic 4 x y z=0)
    (hX : (x:ZMod 2)=1) (hYZ : (y:ZMod 2)=(z:ZMod 2))
    (hr : periods ζ (push (fun q => N *ᵥ incl q)
      (marks origin (intPoint x y z) markA markB markC m a b c))=0) :
    (4:ℤ) ∣ (if (y:ZMod 2)=0 then c else m+c) := by
  obtain ⟨V,hV⟩ := Good.over_prime k 2 Nat.prime_two
  letI := hV
  obtain ⟨t,⟨g⟩⟩ := configuration_exists V
  have hNg := g.model.compatible record5_base.1
  obtain ⟨i,l,hl⟩ := g.transport hz hN hb
  let f (q : V0) := First.dyadicProjection V (projection ζ (N *ᵥ incl q) i l)
  have hf (q : V0) (h : Two.F (q 0) (q 1) (q 2)=0) :
      f q = First.dyadicProjection V (value (diagonalM (g.ζ:k) *ᵥ (g.N *ᵥ incl q))) :=
    congrArg (First.dyadicProjection V) (hl q h)
  have h0 := (five_mark origin (.inl rfl)).1
  have hA := (five_mark markA (.inr (.inl rfl))).1
  have hB := (five_mark markB (.inr (.inr (.inl rfl)))).1
  have hC := (five_mark markC (.inr (.inr (.inr rfl)))).1
  have hp : Two.F ((intPoint x y z) 0) ((intPoint x y z) 1) ((intPoint x y z) 2)=0 := by
    change Two.F (x:ℚ) (y:ℚ) (z:ℚ) = 0
    rwa [Two.original]
  have hm₀ : First.Matches V g.Q0 (g.N *ᵥ incl origin) := by
    simpa only [origin,incl_vec,Rat.cast_zero,Rat.cast_one] using g.mat0
  have hm₁ : First.Matches V g.Q1 (g.N *ᵥ incl markA) := by
    simpa only [markA,incl_vec,Rat.cast_zero,Rat.cast_one] using g.mat1
  have hm₂ : First.Matches V g.Q2 (g.N *ᵥ incl markB) := by
    simpa only [markB,incl_vec,Rat.cast_zero,Rat.cast_one] using g.mat2
  have hm₃ : First.Matches V g.Q3 (g.N *ᵥ incl markC) := by
    simpa only [markC,incl_vec,Rat.cast_one] using g.mat3
  obtain ⟨p0,e0⟩ := First.small_image V g hm₀ g.small0 (clean_of hNg origin h0)
  obtain ⟨pA,eA⟩ := First.small_image V g hm₁ g.small1 (clean_of hNg markA hA)
  obtain ⟨pB,eB⟩ := First.small_image V g hm₂ g.small2 (clean_of hNg markB hB)
  obtain ⟨pC,eC⟩ := First.big_image V g hm₃ g.big (clean_of hNg markC hC)
  let P := Point.some (residue V t) (residue V t+1) p0
  let Q := Point.some (residue V t+1) (residue V t) pC
  have hf₀ : f origin=P := (hf origin h0).trans e0
  have hfA : f markA=P := (hf markA hA).trans eA
  have hfB : f markB=P := (hf markB hB).trans eB
  have hfC : f markC=Q := (hf markC hC).trans eC
  have ht : (residue V t)^2+residue V t+1=0 := by
    simpa only [First.pi,map_pow,map_add,map_one] using First.res_pi V g.layer.rel
  have hd : addOrderOf (Q-P)=4 := Minimal.order_four ht p0 pC
  have hrel : m • (f (intPoint x y z)-f origin)+a • (f markA-f origin)+
      b • (f markB-f origin)+c • (f markC-f origin)=0 := by
    have H := congrFun (congrFun hr i) l
    have he : total (fun q : V0 => projection ζ (N *ᵥ incl q) i l)
        (marks origin (intPoint x y z) markA markB markC m a b c)=0 := by
      simpa only [periods,total_push,Pi.zero_apply] using H
    have hw := congrArg (First.dyadicProjection V) he
    rw [map_zero,total_map] at hw
    change signedSum ((marks origin (intPoint x y z) markA markB markC m a b c).map
      (fun u => (f u.1,u.2)))=0 at hw
    rwa [marks_sum] at hw
  obtain ⟨v,hv,hc⟩ := g.close x y z hX hYZ
  have hm : First.Matches V v (g.N *ᵥ incl (intPoint x y z)) := by
    simpa only [intPoint,incl_vec,Rat.cast_intCast] using hv
  simp only [hf₀,hfA,hfB,hfC,sub_self,zsmul_zero,add_zero] at hrel
  have hdiv : ∀ j : ℤ, j • (Q-P)=0 → (4:ℤ)∣j := by
    intro j hj
    have he := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hj
    rwa [hd] at he
  by_cases hy : (y:ZMod 2)=0
  · have hc' : First.Diff t 0 v g.Q0 := by simpa only [ite_eq_left hy] using hc
    obtain ⟨_,ex⟩ :=
      First.small_image V g hm (hc'.small V g.small0) (clean_of hNg _ hp)
    have hfp : f (intPoint x y z)=P := (hf _ hp).trans ex
    rw [hfp,sub_self,zsmul_zero,zero_add] at hrel
    rw [ite_eq_left hy]
    exact hdiv c hrel
  · have hc' : First.Diff t 0 v g.Q3 := by simpa only [ite_eq_right hy] using hc
    obtain ⟨_,ex⟩ :=
      First.big_image V g hm (hc'.big V g.big) (clean_of hNg _ hp)
    have hfp : f (intPoint x y z)=Q := (hf _ hp).trans ex
    rw [hfp,←add_zsmul] at hrel
    rw [ite_eq_right hy]
    exact hdiv (m+c) hrel


private theorem mark_hom {J : Type} [AddCommGroup J] {ζ : k} (N : M k)
    {x y z m a b c : ℤ} (i l : Idx) (e : (Cyclic.E k).Point →+ J)
    (hr : periods ζ (push (fun q => N *ᵥ incl q)
      (marks origin (intPoint x y z) markA markB markC m a b c))=0) :
    let f (q : V0) := e (projection ζ (N *ᵥ incl q) i l)
    m • (f (intPoint x y z)-f origin)+a • (f markA-f origin)+
      b • (f markB-f origin)+c • (f markC-f origin)=0 := by
  dsimp only
  have hp := congrFun (congrFun hr i) l
  change total (fun P => projection ζ P i l)
    (push (fun q => N *ᵥ incl q) (marks origin (intPoint x y z) markA markB markC m a b c))=0 at hp
  rw [total_push] at hp
  change signedSum ((marks origin (intPoint x y z) markA markB markC m a b c).map
    (fun p => (projection ζ (N *ᵥ incl p.1) i l,p.2)))=0 at hp
  have hs := marks_sum (fun q : V0 => projection ζ (N *ᵥ incl q) i l)
    origin (intPoint x y z) markA markB markC m a b c
  simpa only [map_zero,map_add,map_sub,map_zsmul] using congrArg e (hs.symm.trans hp)

private theorem cut_unit (V : ValuationSubring k) {t u v : V}
    (hπ : residue V (First.pi t)=0) (hu : First.cut t u=First.cut t v) (hv : IsUnit v) :
    IsUnit u := by
  apply (residue_ne_zero_iff_isUnit _).mp
  rw [First.res_congr V hπ (First.cut_eq.mp hu)]
  exact (hv.map (residue V)).ne_zero

private theorem near_without_jet (V : ValuationSubring k) {π x y u v : V}
    (hp : residue V π=0) (h2 : π^2∣(2:V)) (hU : IsUnit u)
    (hx : π^2∣x-u) (hy : π^2∣y-v) (p : (Minimal.model k).Nonsingular (x:k) (y:k))
    (q : (Minimal.model k).Nonsingular (u:k) (v:k)) :
    ∃ P : Minimal.nearGroup V π hp,
      P.val=Point.some (x:k) (y:k) p-Point.some (u:k) (v:k) q ∧
      Minimal.jetHom V hp P=0 := by
  have hy' : π∣y-v := (dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans hy
  have hx' : π^2∣x-u-π*(0:V) := by simpa only [mul_zero,sub_zero] using hx
  obtain ⟨P,hP,hpP⟩ := Minimal.difference_in_near V hp h2 hU hy' hx' p q
  exact ⟨P,hP,by simpa [Minimal.quotient] using hpP⟩

set_option maxHeartbeats 5000000 in
/-- The two tangents of the fifth curve supply the common nonzero jet
for A and B, so the actual period relation has even sum a+b. -/
theorem five_jet_divides {ζ : k} {N : M k} (hz : IsPrimitiveRoot ζ 7)
    (hN : Compatible 4 N 1) (hb : Above (N *ᵥ incl record5.anchor) (97336/81:k))
    {x y z m a b c : ℤ} (hq : Quartic 4 x y z=0)
    (hX : (x:ZMod 2)=1) (hYZ : (y:ZMod 2)=(z:ZMod 2))
    (hr : periods ζ (push (fun q => N *ᵥ incl q)
      (marks origin (intPoint x y z) markA markB markC m a b c))=0) : (2:ℤ)∣a+b := by
  have hc := five_residue_divides hz hN hb hq hX hYZ hr
  obtain ⟨V,hV⟩ := Good.over_prime k 2 Nat.prime_two
  letI := hV
  obtain ⟨t,⟨g⟩⟩ := configuration_exists V
  let π := First.pi t
  let κ := g.kappa V
  have hπ : residue V π=0 := First.res_pi V g.layer.rel
  have hπ' : π≠0 := First.pi_ne V g.layer.rel
  have h2 : π^2∣(2:V) := by
    apply (g.layer.etaUnit V).dvd_mul_right.mp
    rw [←First.ram g.layer.rel]
    exact pow_dvd_pow _ (by decide : (2:ℕ)≤4)
  have hT : IsUnit t := (residue_ne_zero_iff_isUnit _).mp (First.res_nonzero V hπ)
  have hT' : IsUnit (t+1) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_add,map_one,add_comm,First.sum_eq V hπ]
    exact pow_ne_zero _ (First.res_nonzero V hπ)
  have ht : First.cut t t^2+First.cut t t+1=0 := by
    simpa only [First.pi,map_add,map_pow,map_one] using First.cut_pi t
  have ht2 := First.cut_two g.layer.rel (g.layer.etaUnit V)
  have h7 := g.cut_seven V
  have hNg := g.model.compatible record5_base.1
  obtain ⟨i,l,hl⟩ := g.transport hz hN hb
  let f (q : V0) := Minimal.hom (projection ζ (N *ᵥ incl q) i l)
  have hf (q : V0) (h : Two.F (q 0) (q 1) (q 2)=0) :
      f q=Minimal.hom (value (diagonalM (g.ζ:k) *ᵥ (g.N *ᵥ incl q))) := congrArg Minimal.hom (hl q h)
  have local_project (q : V0) (h : Two.F (q 0) (q 1) (q 2)=0) (s : First.Screen V)
      (hm : First.Matches V s (g.N *ᵥ incl q)) (hs : First.Small t s ∨ First.Big t s) :
      ∃ u v : V, ∃ p : (Minimal.model k).Nonsingular (u:k) (v:k),
        First.Coord g.ζ s u v ∧ f q=Point.some (u:k) (v:k) p := by
    obtain ⟨u,v,p,hxy,e⟩ := First.projected_coordinates V g.primitive hm
      (First.pair_unit V g.layer.rel hs) (clean_of hNg q h)
    exact ⟨u,v,p,hxy,(hf q h).trans e⟩
  have h0 := (five_mark origin (.inl rfl)).1
  have hA := (five_mark markA (.inr (.inl rfl))).1
  have hB := (five_mark markB (.inr (.inr (.inl rfl)))).1
  have hC := (five_mark markC (.inr (.inr (.inr rfl)))).1
  have hq' : Two.F ((intPoint x y z) 0) ((intPoint x y z) 1) ((intPoint x y z) 2)=0 := by
    change Two.F (x:ℚ) (y:ℚ) (z:ℚ) = 0
    rwa [Two.original]
  have hm₀ : First.Matches V g.Q0 (g.N *ᵥ incl origin) := by
    simpa only [origin,incl_vec,Rat.cast_zero,Rat.cast_one] using g.mat0
  have hm₁ : First.Matches V g.Q1 (g.N *ᵥ incl markA) := by
    simpa only [markA,incl_vec,Rat.cast_zero,Rat.cast_one] using g.mat1
  have hm₂ : First.Matches V g.Q2 (g.N *ᵥ incl markB) := by
    simpa only [markB,incl_vec,Rat.cast_zero,Rat.cast_one] using g.mat2
  have hm₃ : First.Matches V g.Q3 (g.N *ᵥ incl markC) := by
    simpa only [markC,incl_vec,Rat.cast_one] using g.mat3
  obtain ⟨u₀,v₀,p₀,q₀,e₀⟩ := local_project origin h0 g.Q0 hm₀ (.inl g.small0)
  obtain ⟨u₁,v₁,p₁,q₁,e₁⟩ := local_project markA hA g.Q1 hm₁ (.inl g.small1)
  obtain ⟨u₂,v₂,p₂,q₂,e₂⟩ := local_project markB hB g.Q2 hm₂ (.inl g.small2)
  obtain ⟨u₃,v₃,p₃,q₃,e₃⟩ := local_project markC hC g.Q3 hm₃ (.inr g.big)
  obtain ⟨hu₀,hv₀,he₀⟩ := First.small_coord g.small0 q₀ ht2 h7
  obtain ⟨_,hv₁,_⟩ := First.small_coord g.small1 q₁ ht2 h7
  obtain ⟨_,hv₂,_⟩ := First.small_coord g.small2 q₂ ht2 h7
  obtain ⟨hu₃,hv₃⟩ := First.big_coord g.big q₃ ht2 h7
  have hU₀ := cut_unit V hπ hu₀ hT
  have hu₃' : First.cut t u₃=First.cut t (t+1) := by simpa only [map_add,map_one] using hu₃
  have hU₃ := cut_unit V hπ hu₃' hT'
  have hx₁ : π^2∣u₁-u₀-π*κ := First.jet_coord
    (First.pair_unit V g.layer.rel (.inl g.small1)) q₁ q₀ g.diff1 he₀
  have hx₂ : π^2∣u₂-u₀-π*κ := First.jet_coord
    (First.pair_unit V g.layer.rel (.inl g.small2)) q₂ q₀ g.diff2 he₀
  obtain ⟨A,hAA,hAJ⟩ := Minimal.difference_in_near V hπ h2 hU₀
    (First.cut_eq.mp (hv₁.trans hv₀.symm)) hx₁ p₁ p₀
  obtain ⟨B,hBB,hBJ⟩ := Minimal.difference_in_near V hπ h2 hU₀
    (First.cut_eq.mp (hv₂.trans hv₀.symm)) hx₂ p₂ p₀
  let D := f markC-f origin
  have hDD : D=Point.some (u₃:k) (v₃:k) p₃-Point.some (u₀:k) (v₀:k) p₀ := by
    change f markC-f origin=_
    rw [e₃,e₀]
  obtain ⟨s,w,hf₄,ht₄,hw₄,hs,hw⟩ := Minimal.four_near V hπ h2 ht hu₀ hv₀ hu₃ hv₃ p₀ p₃
  obtain ⟨E,hED,hEJ⟩ := Minimal.fourth_zero V hπ hf₄ ht₄ hw₄ hs hw
  have hED' : E.val=(4:ℤ) • D := by rw [hDD]; exact hED
  obtain ⟨v,hv,hvv⟩ := g.close x y z hX hYZ
  have hm : First.Matches V v (g.N *ᵥ incl (intPoint x y z)) := by
    simpa only [intPoint,incl_vec,Rat.cast_intCast] using hv
  have hP : ∃ P : Minimal.nearGroup V π hπ,
      P.val=f (intPoint x y z)-(if (y:ZMod 2)=0 then f origin else f markC) ∧
      Minimal.jetHom V hπ P=0 := by
    by_cases hy : (y:ZMod 2)=0
    · have hv' : First.Diff t 0 v g.Q0 := by simpa only [ite_eq_left hy] using hvv
      have hsm := hv'.small V g.small0
      obtain ⟨U,V',p,q,e⟩ := local_project _ hq' v hm (.inl hsm)
      obtain ⟨hx,hy'⟩ := First.near_coord (First.pair_unit V g.layer.rel (.inl hsm)) q q₀ hv'
      obtain ⟨P,hPP,hPJ⟩ := near_without_jet V hπ h2 hU₀ hx hy' p p₀
      exact ⟨P,by rw [ite_eq_left hy,e,e₀]; exact hPP,hPJ⟩
    · have hv' : First.Diff t 0 v g.Q3 := by simpa only [ite_eq_right hy] using hvv
      have hbg := hv'.big V g.big
      obtain ⟨U,V',p,q,e⟩ := local_project _ hq' v hm (.inr hbg)
      obtain ⟨hx,hy'⟩ := First.near_coord (First.pair_unit V g.layer.rel (.inr hbg)) q q₃ hv'
      obtain ⟨P,hPP,hPJ⟩ := near_without_jet V hπ h2 hU₃ hx hy' p p₃
      exact ⟨P,by rw [ite_eq_right hy,e,e₃]; exact hPP,hPJ⟩
  obtain ⟨P,hPP,hPJ⟩ := hP
  have hAA' : A.val=f markA-f origin := by rw [e₁,e₀]; exact hAA
  have hBB' : B.val=f markB-f origin := by rw [e₂,e₀]; exact hBB
  have hn := mark_hom N i l Minimal.hom hr
  change m • (f (intPoint x y z)-f origin)+a • (f markA-f origin)+
    b • (f markB-f origin)+c • (f markC-f origin)=0 at hn
  have hs' : m • P.val+a • A.val+b • B.val+(if (y:ZMod 2)=0 then c else m+c) • D=0 := by
    by_cases hy : (y:ZMod 2)=0
    · simpa only [hPP,hAA',hBB',ite_eq_left hy,D] using hn
    · rw [hPP,hAA',hBB',ite_eq_right hy,ite_eq_right hy]
      unfold D
      simp only [add_zsmul,smul_sub]
      calc
        _ = m • f (intPoint x y z)-m • f origin+(a • f markA-a • f origin)+
          (b • f markB-b • f origin)+(c • f markC-c • f origin) := by abel
        _ = 0 := by simpa only [smul_sub] using hn
  exact Minimal.relation_jet_even V hπ hπ' (Minimal.quotient_isUnit V (g.kappa_unit V) hU₀)
    P A B E D hPJ hAJ hBJ hEJ hED' hc hs'

/-- Both dyadic rows refer to the original, unchanged signed coefficients. -/
theorem five_dyadic_characters {ζ : k} {N : M k} (hz : IsPrimitiveRoot ζ 7)
    (hN : Compatible 4 N 1) (hb : Above (N *ᵥ incl record5.anchor) (97336/81:k))
    {x y z m a b c : ℤ} (hq : Quartic 4 x y z=0)
    (hX : (x:ZMod 2)=1) (hYZ : (y:ZMod 2)=(z:ZMod 2))
    (hr : periods ζ (push (fun q => N *ᵥ incl q)
      (marks origin (intPoint x y z) markA markB markC m a b c))=0) :
    let r : RelationCoeffs 2 := ⟨m,a,b,c⟩
    r.vanishes 0 1 1 0 ∧ ∃ v, r.vanishes v 0 0 1 := by
  dsimp only
  have ha := (CharP.intCast_eq_zero_iff (ZMod 2) 2 (a+b)).mpr
    (five_jet_divides hz hN hb hq hX hYZ hr)
  have hc := (show (2:ℤ)∣4 by decide).trans (five_residue_divides hz hN hb hq hX hYZ hr)
  refine ⟨by simpa only [RelationCoeffs.vanishes,mul_zero,mul_one,zero_add,add_zero,Int.cast_add] using ha,?_⟩
  by_cases hy : (y:ZMod 2)=0
  · rw [ite_eq_left hy] at hc
    refine ⟨0,?_⟩
    simpa only [RelationCoeffs.vanishes,mul_zero,mul_one,zero_add] using
      (CharP.intCast_eq_zero_iff (ZMod 2) 2 c).mpr hc
  · rw [ite_eq_right hy] at hc
    refine ⟨1,?_⟩
    simpa only [RelationCoeffs.vanishes,mul_zero,mul_one,add_zero,Int.cast_add] using
      (CharP.intCast_eq_zero_iff (ZMod 2) 2 (m+c)).mpr hc

end

end FctCubeSeven.C5
