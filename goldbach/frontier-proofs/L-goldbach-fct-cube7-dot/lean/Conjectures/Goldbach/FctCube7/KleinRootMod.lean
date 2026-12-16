import Conjectures.Goldbach.FctCube7.KleinNearRoot
import Mathlib.RingTheory.Valuation.ValuationSubring
noncomputable section
namespace FctCubeSeven.Cyclic.Local
open Polynomial
variable {k : Type} [Field k] [IsAlgClosed k] (V : ValuationSubring k)

theorem root_mod (f : V[X]) (hf : f.Monic) (a c : V) (hd : f.derivative.eval a ≠ 0)
    (hm : c * f.derivative.eval a ∣ f.eval a) :
    ∃ x : V, f.eval x = 0 ∧ c ∣ a-x := by
  let φ : V →+* k := V.subtype
  have he (F : V[X]) (u : V) : (F.map φ).eval (φ u) = φ (F.eval u) := by
    rw [eval_map,eval₂_at_apply]
  have hd' : (f.map φ).derivative.eval (φ a) = φ (f.derivative.eval a) := by
    rw [derivative_map,he]
  obtain ⟨x,hx,hax⟩ := close_root V.valuation (f.map φ) (hf.map φ) (φ a)
    (V.valuation (φ c)) (by
      rw [hd']
      exact (V.valuation.pos_iff).2 (show φ (f.derivative.eval a) ≠ 0 from fun eq =>
        hd (Subtype.ext eq))) (by
      rw [hd',he,← map_mul,← map_mul,V.valuation_le_iff]
      obtain ⟨r,hr⟩ := hm
      refine ⟨r,?_⟩
      rw [hr,map_mul,mul_comm]; rfl)
  obtain ⟨r,hr⟩ := (V.valuation_le_iff _ _).mp hax
  have hx' : φ (a-c*r) = x := by
    rw [map_sub,map_mul,mul_comm,show φ r * φ c = φ a-x from hr,sub_sub_cancel]
  refine ⟨a-c*r,?_,r,by rw [sub_sub_cancel]⟩
  apply Subtype.ext
  change φ (f.eval (a-c*r)) = 0
  rw [← he,hx',hx]

end FctCubeSeven.Cyclic.Local
