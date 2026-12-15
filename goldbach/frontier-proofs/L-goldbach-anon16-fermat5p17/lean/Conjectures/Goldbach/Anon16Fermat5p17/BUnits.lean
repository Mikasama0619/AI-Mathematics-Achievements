import Conjectures.Goldbach.Anon16Fermat5p17.BDigits

/- Source: the cyclotomic-unit construction, adapted from Goldbach
Anon16Fermat5p13 at f3ac09af5d4b. The seven pairs below are checked
by the conductor 17 defining equation, with no reliance on a CAS. -/
noncomputable section
namespace F517Real.Digits

theorem unit1 : ∃ u : Rˣ, Digit 1 (u:R) := by
  let x : R := 18-129*lam+314*lam^2-367*lam^3+230*lam^4-79*lam^5+14*lam^6-lam^7
  let y : R := -16+180*lam-520*lam^2+595*lam^3-339*lam^4+103*lam^5-16*lam^6+lam^7
  have he : x*y=1 := by
    unfold x y
    linear_combination (-17+108*lam-202*lam^2+164*lam^3-66*lam^4+13*lam^5-lam^6) * lam_eq
  refine ⟨⟨x,y,he,by rw [mul_comm,he]⟩,?_⟩
  change Digit 1 x
  refine mk_digit (by decide) _ 7 (by decide) (1-8*lam) (314-367*lam+230*lam^2-79*lam^3+14*lam^4-lam^5) ?_
  unfold x
  norm_num; ring

theorem unit2 : ∃ u : Rˣ, Digit 2 (u:R) := by
  let x : R := 18-187*lam+585*lam^2-808*lam^3+568*lam^4-212*lam^5+40*lam^6-3*lam^7
  let y : R := 1-24*lam^2+26*lam^3-9*lam^4+lam^5
  have he : x*y=1 := by
    unfold x y
    linear_combination (1+lam-21*lam^2+16*lam^3-3*lam^4) * lam_eq
  refine ⟨⟨x,y,he,by rw [mul_comm,he]⟩,?_⟩
  change Digit 2 x
  refine mk_digit (by decide) _ 7 (by decide) (1-11*lam+34*lam^2) (-808+568*lam-212*lam^2+40*lam^3-3*lam^4) ?_
  unfold x
  norm_num; ring

theorem unit3 : ∃ u : Rˣ, Digit 3 (u:R) := by
  let x : R := -16+187*lam-595*lam^2+793*lam^3-520*lam^4+177*lam^5-30*lam^6+2*lam^7
  let y : R := 35-289*lam+578*lam^2-555*lam^3+299*lam^4-92*lam^5+15*lam^6-lam^7
  have he : x*y=1 := by
    unfold x y
    linear_combination (-33+261*lam-430*lam^2+328*lam^3-131*lam^4+26*lam^5-2*lam^6) * lam_eq
  refine ⟨⟨x,y,he,by rw [mul_comm,he]⟩,?_⟩
  change Digit 3 x
  refine mk_digit (by decide) _ 11 (by decide) (-1+11*lam-35*lam^2+46*lam^3) (-520+177*lam-30*lam^2+2*lam^3) ?_
  unfold x
  norm_num; ring

theorem unit4 : ∃ u : Rˣ, Digit 4 (u:R) := by
  let x : R := 1+153*lam-238*lam^2+17*lam^3+144*lam^4-94*lam^5+23*lam^6-2*lam^7
  let y : R := -509+5814*lam-18020*lam^2+23222*lam^3-14696*lam^4+4854*lam^5-805*lam^6+53*lam^7
  have he : x*y=1 := by
    unfold x y
    linear_combination (-30-4599*lam+4464*lam^2+2027*lam^3-3132*lam^4+1027*lam^5-106*lam^6) * lam_eq
  refine ⟨⟨x,y,he,by rw [mul_comm,he]⟩,?_⟩
  change Digit 4 x
  refine mk_digit (by decide) _ 8 (by decide) (9*lam-14*lam^2+lam^3+8*lam^4) (-94+23*lam-2*lam^2) ?_
  unfold x
  norm_num; ring

theorem unit5 : ∃ u : Rˣ, Digit 5 (u:R) := by
  let x : R := 868-10183*lam+33779*lam^2-48467*lam^3+35122*lam^4-13440*lam^5+2587*lam^6-197*lam^7
  let y : R := 1+357*lam-3400*lam^2+6596*lam^3-5270*lam^4+2033*lam^5-377*lam^6+27*lam^7
  have he : x*y=1 := by
    unfold x y
    linear_combination (51+18241*lam-168706*lam^2+292664*lam^3-192904*lam^4+53695*lam^5-5319*lam^6) * lam_eq
  refine ⟨⟨x,y,he,by rw [mul_comm,he]⟩,?_⟩
  change Digit 5 x
  refine mk_digit (by decide) _ 7 (by decide) (51-599*lam+1987*lam^2-2851*lam^3+2066*lam^4-791*lam^5) (2587-197*lam) ?_
  unfold x
  norm_num; ring

theorem unit6 : ∃ u : Rˣ, Digit 6 (u:R) := by
  let x : R := -2566+29342*lam-89182*lam^2+112200*lam^3-70584*lam^4+23443*lam^5-3930*lam^6+262*lam^7
  let y : R := 256-3043*lam+10285*lam^2-14518*lam^3+10030*lam^4-3553*lam^5+615*lam^6-41*lam^7
  have he : x*y=1 := by
    unfold x y
    linear_combination (-38641+437478*lam-1274966*lam^2+1372478*lam^3-656719*lam^4+139646*lam^5-10742*lam^6) * lam_eq
  refine ⟨⟨x,y,he,by rw [mul_comm,he]⟩,?_⟩
  change Digit 6 x
  refine mk_digit (by decide) _ 14 (by decide) (-151+1726*lam-5246*lam^2+6600*lam^3-4152*lam^4+1379*lam^5-232*lam^6) (262) ?_
  unfold x
  norm_num; ring

theorem unit7 : ∃ u : Rˣ, Digit 7 (u:R) := by
  let x : R := -27930+332962*lam-1112004*lam^2+1604375*lam^3-1169753*lam^4+450959*lam^5-87601*lam^6+6746*lam^7
  let y : R := -354993+3595415*lam-8203622*lam^2+8308325*lam^3-4442338*lam^4+1305583*lam^5-199529*lam^6+12396*lam^7
  have he : x*y=1 := by
    unfold x y
    linear_combination (583232617-5861156844*lam+12289016644*lam^2-10881840199*lam^3+4749752621*lam^4-1010326558*lam^5+83623416*lam^6) * lam_eq
  refine ⟨⟨x,y,he,by rw [mul_comm,he]⟩,?_⟩
  change Digit 7 x
  refine mk_digit (by decide) _ 14 (by decide) (-1643+19586*lam-65412*lam^2+94375*lam^3-68809*lam^4+26527*lam^5-5153*lam^6+396*lam^7) (0) ?_
  unfold x
  norm_num; ring

end F517Real.Digits
