import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PacketOuter

namespace MaynardReduction
namespace FactorRow
open Finset Real Filter

def label (a : ℤ) (p : Point) := phase a p.1 p.2
def defect (a : ℤ) (p : Point) := a*initialProd p*p.1.m-label a p
def residueTail (a : ℤ) (p : Point) := a*initialProd p*p.1.v-label a p
def phaseIndex (a : ℤ) (p : Point) := ((label a p,outerKey p),p.1.j)

theorem defect_dvd (a : ℤ) (p : Point) : p.1.j ∣ defect a p := by
  refine ⟨a*(p.2.2*p.1.n*p.1.u-initialProd p*p.1.q),?_⟩
  unfold defect label phase initialProd v
  ring

theorem tail_identity (a : ℤ) (p : Point) :
    residueTail a p = a*(p.2.2*p.1.j*p.1.n*p.1.u) := by
  unfold residueTail label phase initialProd
  ring

theorem phase_recover {a : ℤ} (ha : a ≠ 0) {p z : Point}
    (hp : p.1.Good) (hz : z.1.Good) (he : phaseIndex a p = phaseIndex a z)
    (hn : p.1.n.natAbs = z.1.n.natAbs) : p = z := by
  have h : p.1.n = z.1.n := by
    have := hp.n
    have := hz.n
    omega
  unfold phaseIndex at he
  obtain ⟨he',hj⟩ := Prod.mk.inj he
  obtain ⟨hl,ho⟩ := Prod.mk.inj he'
  have hi : innerKey p = innerKey z := Prod.ext ho hj
  have hs : residueTail a p = residueTail a z := by
    rw [residueTail,residueTail,initialProd_eq ho,v_eq hi,hl]
  rw [tail_identity,tail_identity] at hs
  simp only [outerKey,Prod.mk.injEq] at ho
  have hu : p.1.u = z.1.u := by simp only [u,h,ho.2.2.1,ho.1]
  rw [h,hu,hj] at hs
  have hy := mul_right_cancel₀ hz.j (mul_right_cancel₀ hz.n.ne'
    (mul_right_cancel₀ hz.u.ne' (mul_left_cancel₀ ha hs)))
  rcases p with ⟨⟨n,k,m,j,q⟩,x,y⟩
  rcases z with ⟨⟨n',k',m',j',q'⟩,x',y'⟩
  dsimp only at ho h hy hj
  obtain ⟨rfl,rfl,rfl,rfl⟩ := ho
  subst_vars
  rfl

end FactorRow
end MaynardReduction
