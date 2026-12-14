import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.StripGeometry

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

theorem strip_anchor (P : Finset Point) :
    ∃ z : FactorRow → Node, ∀ p ∈ P, (p.1,z p.1) ∈ P ∧ |p.2.2| ≤ |(z p.1).2| := by
  have hh : ∀ b ∈ P.image Prod.fst, ∃ y : Node, (b,y) ∈ P ∧
      ∀ h : Node, (b,h) ∈ P → |h.2| ≤ |y.2| := by
    intro b hb
    let I := (P.filter fun p => p.1 = b).image Prod.snd
    have hn : I.Nonempty := by
      obtain ⟨p,hp,he⟩ := mem_image.mp hb
      exact ⟨p.2,mem_image_of_mem _ (mem_filter.mpr ⟨hp,he⟩)⟩
    obtain ⟨y,hy,h⟩ := exists_max_image I (fun v => |v.2|) hn
    obtain ⟨⟨c,t⟩,hc,rfl⟩ := mem_image.mp hy
    obtain ⟨hm,hc⟩ := mem_filter.mp hc
    change c = b at hc
    subst c
    exact ⟨t,hm,fun v hv => h v (mem_image.mpr ⟨(b,v),mem_filter.mpr ⟨hv,rfl⟩,rfl⟩)⟩
  choose! z hz hz' using hh
  exact ⟨z,fun p hp => ⟨hz _ (mem_image_of_mem _ hp),hz' _ (mem_image_of_mem _ hp) _ hp⟩⟩

def stripKey (p : Point) := (p.1.n,p.1.m,p.1.j,p.1.q)

theorem strip_recover {v y : Point} {z : FactorRow → Node}
    (hy : (z y.1).2 ≠ 0) (hm : |v.2.2| ≤ |(z v.1).2|) (hn : |y.2.2| ≤ |(z y.1).2|)
    (ht : stripKey v = stripKey y) (he : v.1.k = y.1.k)
    (he' : stripCode (z v.1) v.2 = stripCode (z y.1) y.2) : v = y := by
  have hb : v.1 = y.1 := by
    rcases v with ⟨⟨_,_,_,_,_⟩,_⟩
    rcases y with ⟨⟨_,_,_,_,_⟩,_⟩
    simp only [stripKey,Prod.mk.injEq] at ht
    simp only [FactorRow.mk.injEq]
    exact ⟨ht.1,he,ht.2.1,ht.2.2.1,ht.2.2.2⟩
  rw [hb] at he' hm
  exact Prod.ext hb (strip_injective hy hm hn he')

end FactorRow
end MaynardReduction
