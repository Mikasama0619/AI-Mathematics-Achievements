import Conjectures.Goldbach.Anon16Fermat5p17.Sel119
import Conjectures.Goldbach.Anon16Fermat5p17.BConclusion

/- Signature (5,5,17). Dahmen and Siksek, arXiv:1309.4030, section 3;
   Stoll, arXiv:1506.04286, Theorem 8.8. Adapted from the public Goldbach
   Anon16Fermat5p11 and Anon16Fermat5p13 at f3ac09af5d4b.
   The ramified branch uses descent in the real octic field of conductor 17.
   On the other branch the 17th root field has a dyadic obstruction and
   a class number certificate via Zimmert, adapted under Apache 2.0 from
   mt0-svg/furio-lombardo-quartic at 3de560554b6c666e290e57d13402f3fac6395e1f.
   Each finite certificate is checked by the kernel.

   The analytic modules adapt the Zimmert development from The plane quartic
   of Furio and Lombardo has exactly four rational points. Its upstream
   notice is at https://github.com/mt0-svg/furio-lombardo-quartic/blob/3de560554b6c666e290e57d13402f3fac6395e1f/NOTICE
   and credits EllipticCurves by Michael Stoll, the Tau Ceti contributors,
   AINTLIB by Chris Birkbeck, the FLT Project and the respective Mathlib
   authors. License: Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
   Adaptations include module decomposition, proofs of Fourier substitution
   and contour integration steps, and calculations specific to degree 17. -/

theorem Conjectures.Goldbach.Anon16Fermat5p17 : (by
  classical
  exact
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^17) := by
  exact Fermat517.from_Cprime_and_branch F517Half.COverlap.c17 F517Real.noRamified
