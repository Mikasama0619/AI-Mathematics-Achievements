import Conjectures.Goldbach.Anon16Fermat5p17.Sel117
import Conjectures.Goldbach.Anon16Fermat5p17.Crt089
import Conjectures.Goldbach.Anon16Fermat5p17.Crt099

/- Source: adapted from Conjectures.Goldbach.Anon16Fermat5p13.A118 and Stoll section 8. -/

/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part118. -/
namespace F517Half.COverlap
open Polynomial CLocalTwo Fermat517.C17 Fermat517.NormCert Fermat517.UnitCert
open LocalTwo (B up upP down)
open NumberField IsDedekindDomain
noncomputable section
local instance : Fact (Irreducible c17f) := ⟨F517C17.irreducible_twisted⟩

theorem all_frontier (hclass : NumberField.classNumber T = 1) (L : Ideal Rational) (hL : Good L) (hhalf : ¬HasHalf L) : Frontier L := by
  obtain ⟨a,u,v,p,ha,hu,hdiv,hI,hp,hpin,heq⟩ := hL.normal
  obtain ⟨b,hb,hθ⟩ := pure_exists
  have hprime := prime_root cd hb
  let _ : (Ideal.span {b}).IsPrime := (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
  let D := RingAt b
  let φ := algebraMap (𝓞 T) D
  obtain ⟨alg,ι,ht,hcl,hd,hl,he,hunit,hn⟩ := dyadic_at_prime hb hprime
  have hθ' : (algebraMap D T (φ b))^2*θ= -5 := by
    unfold φ
    rw [←IsScalarTower.algebraMap_apply (𝓞 T) D T]
    exact hθ
  have hz : signed p ≠ 0 := by
    rw [signed_eval,←he]
    exact signed_ne hd hl hθ' hp
  have hns : ¬IsSquare (signed p) := fun hs =>
    hhalf (halve_of_square F517C17.irreducible_twisted ha hu hdiv hI heq hz hs)
  obtain ⟨hv,hnm⟩ := signed_support ha hu hdiv heq
  obtain ⟨c,r,hg,hbc,hr,hword,x,hx⟩ := global_bad cd hb hns (square_classes hclass cd hb _ hz hv hnm)
  apply hpin.frontier hp hd hl hθ' hunit
  refine ⟨φ c,r,mapped_gap hg φ hn,hn _ hbc,hr,fun h => (hword h).map φ,x,?_⟩
  rw [he,←signed_eval]
  unfold φ
  rw [←IsScalarTower.algebraMap_apply (𝓞 T) D T]
  exact hx

theorem c17_of_class_one (hclass : NumberField.classNumber T = 1) {x y : ℚ} (hy : 5*y^2=4*x^17+1) : x=1 :=
  c17_of_frontier (all_frontier hclass) hy

end
end F517Half.COverlap
