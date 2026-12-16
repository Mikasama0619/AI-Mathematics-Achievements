import Conjectures.Goldbach.FctCube7.SepticField
import Conjectures.Goldbach.FctCube7.SepticSmall
import Conjectures.Goldbach.FctCube7.SepticNorm
import Conjectures.Goldbach.FctCube7.SepticFactor
import Conjectures.Goldbach.FctCube7.SepticUnits
import Conjectures.Goldbach.FctCube7.SepticEval

/- Source: the second diagonal septic arising from the reducible branch
   in Poonen, Schaefer, Stoll, Corollary 10.1. The proof uses pure septic
   descent and the split prime 631, not the cited rational point theorem. -/

namespace FctCubeSeven.Septic631

open NumberField

set_option maxHeartbeats 1200000 in
theorem no_second_septic {x y z : ℤ}
    (hxy : IsCoprime x y) (hxz : IsCoprime x z) (hyz : IsCoprime y z)
    (he : x ^ 7 + 2 * y ^ 7 + 81 * z ^ 7 = 0) : False := by
  apply with_septic_field
  intro K instK instN θ hθ P hP hd
  let : IsPrincipalIdealRing (𝓞 K) :=
    septic_pid θ hθ P hP hd (norm_cert θ hθ P hP hd)
  obtain ⟨u, δ, hδ⟩ := factor_septic θ hθ hxy hxz hyz he
  obtain ⟨a, b, c, γ, hγ⟩ := units_mod_seven θ hθ P hP (septic_eval θ hθ P hP hd) u
  rw [hγ] at hδ
  apply no_unit_images hxy a b c
  intro r hr
  obtain ⟨f, hf⟩ := septic_eval θ hθ P hP hd r hr
  refine ⟨f γ * f δ, ?_⟩
  have h := congrArg f hδ
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_intCast, hf] at h
  rw [h, mul_pow]
  ring

end FctCubeSeven.Septic631
