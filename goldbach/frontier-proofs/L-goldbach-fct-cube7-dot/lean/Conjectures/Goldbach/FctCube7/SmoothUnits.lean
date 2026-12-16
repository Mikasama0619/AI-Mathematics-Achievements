import Conjectures.Goldbach.FctCube7.SmoothPrepared
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Ideal.Int
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Rat.Sqrt

/-!
A bound for the square classes supported over two, three and seven.
Instead of assuming vanishing of the class group or computing a set
of generators for the localized units, take a basis of the image of
the valuation lattice. The kernel consists of ordinary units.
-/
noncomputable section
namespace FctCubeSeven.Smooth
open NumberField IsDedekindDomain WithZero

private theorem lattice_cover {A S : Type} [AddCommGroup A] [Fintype S]
    (v : A →+ S → ℤ) :
    ∃ n ≤ Fintype.card S, ∃ q : (Fin n → Fin 2) → A,
      ∀ x : A, ∃ c y, v x = v (q c + y + y) := by
  classical
  let L := v.toIntLinearMap
  let n := Module.finrank ℤ (LinearMap.range L)
  let e := (Module.finBasis ℤ (LinearMap.range L)).equivFun
  have hs : ∀ w : Fin n → ℤ, ∃ a : A, e (L.rangeRestrict a)=w := by
    intro w
    obtain ⟨a,ha⟩ := (e.symm w).property
    exact ⟨a,by rw [show L.rangeRestrict a=e.symm w from Subtype.ext ha,e.apply_symm_apply]⟩
  choose s h using hs
  refine ⟨n,(Submodule.finrank_le _).trans (Module.finrank_pi ℤ).le,
    fun c => s (fun i => ((c i).val:ℤ)),?_⟩
  intro x
  let z := e (L.rangeRestrict x)
  let c : Fin n → Fin 2 := fun i => ⟨(z i % 2).toNat,by omega⟩
  let y : Fin n → ℤ := fun i => z i / 2
  refine ⟨c,s y,?_⟩
  change (L.rangeRestrict x).val=(L.rangeRestrict (s (fun i => ((c i).val:ℤ)) + s y + s y)).val
  apply congrArg Subtype.val
  apply e.injective
  rw [map_add,map_add,map_add,map_add,h,h]
  change z=_
  funext i
  simp only [Pi.add_apply,c,y]
  omega

variable {K : Type} [Field K] [NumberField K]

private theorem ordinary {x : K} (hx : x ≠ 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K x = 1) :
    ∃ u : (𝓞 K)ˣ, ((u:𝓞 K):K)=x := by
  obtain ⟨a,ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x
    (fun v => (h v).le)
  obtain ⟨b,hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x⁻¹
    (fun v : HeightOneSpectrum (𝓞 K) => by rw [map_inv₀,h,inv_one])
  have h1 : a*b=1 := by
    apply IsFractionRing.injective (𝓞 K) K
    rw [map_mul,ha,hb,map_one,mul_inv_cancel₀ hx]
  exact ⟨⟨a,b,h1,(mul_comm b a).trans h1⟩,ha⟩

variable (S : Set (HeightOneSpectrum (𝓞 K)))

private def evalUnit (x : Additive (S.unit K)) : K := x.toMul.val.val

private theorem eval_ne (x : Additive (S.unit K)) : evalUnit S x≠0 := x.toMul.val.ne_zero

private def coord : Additive (S.unit K) →+ S → ℤ where
  toFun x v := log (v.val.valuation K (evalUnit S x))
  map_zero' := by
    funext v
    change log (v.val.valuation K 1)=0
    rw [map_one,log_one]
  map_add' x y := by
    funext v
    change log (v.val.valuation K (evalUnit S x*evalUnit S y))=_
    rw [map_mul,log_mul ((map_ne_zero _).mpr (eval_ne S x))
      ((map_ne_zero _).mpr (eval_ne S y))]
    rfl

private theorem equal_vals {x y : Additive (S.unit K)}
    (h : coord S x=coord S y) (v : HeightOneSpectrum (𝓞 K)) :
    v.valuation K (evalUnit S x)=v.valuation K (evalUnit S y) := by
  by_cases hv : v∈S
  · have e := congrArg WithZero.exp (congrFun h ⟨v,hv⟩)
    change exp (log (v.valuation K (evalUnit S x)))=exp (log (v.valuation K (evalUnit S y))) at e
    rwa [exp_log ((map_ne_zero _).mpr (eval_ne S x)),
      exp_log ((map_ne_zero _).mpr (eval_ne S y))] at e
  · exact (x.toMul.property v hv).trans (y.toMul.property v hv).symm

def FreeCover (K : Type) [Field K] : Prop :=
  ∃ f : Fin 16 → (𝓞 K)ˣ, ∀ u : (𝓞 K)ˣ, ∃ i : Fin 16, ∃ y : (𝓞 K)ˣ,
    u=f i*y^2 ∨ u= -f i*y^2

private def signed (f : Fin 16 → (𝓞 K)ˣ) (i : Fin 16 × Bool) : K :=
  if i.2 then -((f i.1:𝓞 K):K) else ((f i.1:𝓞 K):K)

omit [NumberField K] in
private theorem signed_cover (hF : FreeCover K) :
    ∃ f : Fin 16 × Bool → K, ∀ u : (𝓞 K)ˣ, ∃ i z, ((u:𝓞 K):K)=f i*z^2 := by
  obtain ⟨f,hf⟩ := hF
  refine ⟨signed f,?_⟩
  intro u
  obtain ⟨i,y,h|h⟩ := hf u
  · refine ⟨(i,false),((y:𝓞 K):K),?_⟩
    rw [h,Units.val_mul,Units.val_pow_eq_pow_val]
    simp [signed]
  · refine ⟨(i,true),((y:𝓞 K):K),?_⟩
    rw [h,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_neg]
    simp [signed]

private theorem raw_cover [Fintype S] (hF : FreeCover K) :
    ∃ n ≤ Fintype.card S, ∃ f : (Fin n → Fin 2) × Fin 16 × Bool → K,
      ∀ x : K, x≠0 → (∀ v : HeightOneSpectrum (𝓞 K), v∉S → v.valuation K x=1) →
        ∃ i z, x=f i*z^2 := by
  obtain ⟨n,hn,Q,hQ⟩ := lattice_cover (coord S)
  obtain ⟨g,hg⟩ := signed_cover hF
  refine ⟨n,hn,fun i => evalUnit S (Q i.1)*g i.2,?_⟩
  intro x hx hv
  let X : Additive (S.unit K) := Additive.ofMul ⟨Units.mk0 x hx,hv⟩
  obtain ⟨c,y,he⟩ := hQ X
  let w := evalUnit S (Q c+y+y)
  have hw : w ≠ 0 := eval_ne S _
  have h1 (v : HeightOneSpectrum (𝓞 K)) : v.valuation K (x/w)=1 := by
    have h2 : v.valuation K x = v.valuation K w := equal_vals S he v
    rw [map_div₀,h2,div_self ((map_ne_zero _).mpr hw)]
  obtain ⟨u,hu⟩ := ordinary (div_ne_zero hx hw) h1
  obtain ⟨i,z,hz⟩ := hg u
  refine ⟨(c,i),evalUnit S y*z,?_⟩
  have h := (div_eq_iff hw).mp (hu.symm.trans hz)
  change x=g i*z^2*(evalUnit S (Q c)*evalUnit S y*evalUnit S y) at h
  rw [h]
  dsimp only
  ring

omit [NumberField K] in
private theorem pair_square {x y t r s : K} (hx : x=t*r^2) (hy : y=t*s^2) (h : y≠0) :
    IsSquare (x/y) := by
  rw [hx,hy,mul_div_mul_left _ _ (left_ne_zero_of_mul (hy.symm.trans_ne h)),← div_pow]
  exact IsSquare.sq _

theorem saturated [Fintype S] (hF : FreeCover K) {A : Type} [Finite A]
    (hsize : 2^Fintype.card S*32 ≤ Nat.card A) (g : A → K)
    (hg : ∀ i, g i≠0)
    (hs : ∀ i, ∀ v : HeightOneSpectrum (𝓞 K), v∉S → v.valuation K (g i)=1)
    (hi : ∀ i j, IsSquare (g i/g j) → i=j)
    (x : K) (hx : x≠0) (hv : ∀ v : HeightOneSpectrum (𝓞 K), v∉S → v.valuation K x=1) :
    ∃ i, IsSquare (x/g i) := by
  classical
  obtain ⟨n,hn,f,hf⟩ := raw_cover S hF
  choose c z hz using fun i => hf (g i) (hg i) (hs i)
  have hc : Function.Injective c := by
    intro i j he
    exact hi i j (pair_square ((hz i).trans (congrArg (fun a => f a*z i^2) he))
      (hz j) (hg j))
  have hb : Nat.card ((Fin n → Fin 2) × Fin 16 × Bool) ≤ Nat.card A := by
    apply le_trans _ hsize
    rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,Fintype.card_bool]
    exact Nat.mul_le_mul_right 32 (Nat.pow_le_pow_right (by decide) hn)
  obtain ⟨t,r,hr⟩ := hf x hx hv
  obtain ⟨i,rfl⟩ := (hc.bijective_of_nat_card_le hb).2 t
  exact ⟨i,pair_square hr (hz i) (hg i)⟩

end FctCubeSeven.Smooth
end

/-!
Uniform signatures of the last four Poonen, Schaefer and Stoll fields.
For each field we give a primitive element whose polynomial excludes a
central interval by a coefficient bound. At each end of the interval
the translated polynomial is strictly increasing in the outward distance.
-/
noncomputable section
namespace FctCubeSeven.Smooth
open C5.Octic C5.Octic.Row NumberField NumberField.InfinitePlace

private def data : Fin 4 → Datum :=
  ![⟨⟨5737,-6932,3005,1399,-883,7,52,-9⟩,108,⟨6934816503,828552192,-429697156,4671870,-1070139,5810,-1554,6⟩,⟨-29823286920403194015417977487405,29044522492842275485390243076598,-284023968898288152937620094941,63687444565159681525742930041,-372995545261052291293954588,96466871597247971606648967,-525926967252035683511758,60499639528957416125623⟩,42452201891261016161328830644563⟩,
    ⟨⟨-807,-2454,7961,-6540,2257,26,33,40⟩,24,⟨1146665852,16004696,5584208,-216944,-102074,-3920,-700,-10⟩,⟨-7363050206298557181867334,-851355220215355700472878,-148154690747071028171452,13613941945903365917200,297902500294744254006,139536339529521365849,2363073036635002004,241733963879368868⟩,9980867437100927785682358⟩,
    ⟨⟨928,728,-525,-1120,-392,168,49,-16⟩,42,⟨10993719,-1090392,-688590,-174720,-29379,-672,-406,8⟩,⟨-41737991010008204867,31707447954050386060,5155676244823521211,695475177296024693,32685861460085857,9258383646101759,-151249840399060,23277220488553⟩,88642028827195493048⟩,
    ⟨⟨-2136,-9282,20986,-5194,-3584,721,539,-338⟩,126,⟨4969979432,594509572,-86919196,-2787820,-324632,-2002,-1162,-2⟩,⟨566503336158803275421984342972236,-101121824974936074167549666356688,494795378782831028300056439532,-68198116320645076162185625040,-13324296079440645868720320746,538402257449262136213041044,-8219172177192975525458260,605095439961722939970063⟩,1491530084822943565078930993957612⟩]
private def threshold : Fin 4 → ℤ := ![2,6,2,3]
private def outward : Fin 4 → Bool → Row :=
  ![fun h => if h then ⟨-6893471975,868250344,427255192,3903914,1104719,12782,1582,10⟩ else ⟨-3504139911,2638414584,484255296,13719174,1224279,25410,1750,22⟩,
    fun h => if h then ⟨-1196957612,92172904,45383296,7990976,763994,48776,2128,58⟩ else ⟨-1165183628,19987352,17372992,3827488,377594,25816,1288,38⟩,
    fun h => if h then ⟨-4144031,7010672,2589622,498904,59339,5320,406,8⟩ else ⟨-11342079,536256,396214,104664,50379,5320,630,24⟩,
    fun h => if h then ⟨-5868324533,39869708,131522692,7510342,519092,24808,1456,26⟩ else ⟨-2452791101,1076704540,80240440,1563002,455252,20048,1372,22⟩]

private theorem valid_data (i : Fin 4) : Valid (cfg i).f (data i)=true := by
  revert i
  decide +kernel

private theorem exclude_interval (i : Fin 4) (x : ℝ) (hx : x^8=value x (data i).rel) :
    (threshold i:ℝ) < |x| := by
  by_contra! h
  let u := (data i).rel
  let a := (threshold i:ℝ)
  change |x| ≤ a at h
  have h1 : (u.a:ℝ)>a^8+ |(u.b:ℝ)| * a+ |(u.c:ℝ)| * a^2+ |(u.d:ℝ)| * a^3+
      |(u.e:ℝ)| * a^4+ |(u.f:ℝ)| * a^5+ |(u.g:ℝ)| * a^6+ |(u.h:ℝ)| * a^7 := by
    fin_cases i <;> norm_num [u,a,data,threshold]
  have h2 (j : ℤ) (k : ℕ) : -(j:ℝ)*x^k≤ |(j:ℝ)| * a^k := by
    calc
      _ ≤ |-(j:ℝ)*x^k| := le_abs_self _
      _ = |(j:ℝ)| * |x| ^k := by rw [abs_mul,abs_neg,abs_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h _) (abs_nonneg _)
  have h3 : x^8 ≤ a^8 := by
    calc
      _ ≤ |x^8| := le_abs_self _
      _ ≤ _ := by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) h _
  change x^8=value x u at hx
  unfold value at hx
  linarith only [h1,h2 u.b 1,h2 u.c 2,h2 u.d 3,h2 u.e 4,h2 u.f 5,h2 u.g 6,h2 u.h 7,h3,hx]

private def stretch (i : Fin 4) (b : Bool) (x : ℝ) :=
  (if b then x else -x) - (threshold i:ℝ)

set_option maxHeartbeats 1500000 in
private theorem stretched_eq (i : Fin 4) (b : Bool) (x : ℝ) :
    (stretch i b x)^8 + value (stretch i b x) (outward i b) = x^8-value x (data i).rel := by
  fin_cases i <;> cases b <;> norm_num [stretch,threshold,outward,data,value] <;> ring

private theorem increasing (i : Fin 4) (b : Bool) (x y : ℝ)
    (hx : 0<x) (hxy : x<y) :
    x^8+value x (outward i b)<y^8+value y (outward i b) := by
  apply add_lt_add_of_lt_of_le (by gcongr)
  fin_cases i <;> cases b <;> norm_num [value,outward] <;> gcongr

private theorem classify (i : Fin 4) (x y : ℝ)
    (hx : x^8=value x (data i).rel) (hy : y^8=value y (data i).rel)
    (he : decide (0≤x)=decide (0≤y)) : x=y := by
  have habs (z:ℝ) : (if 0≤z then z else -z)=|z| := by
    split
    · exact (abs_of_nonneg ‹0≤z›).symm
    · exact (abs_of_neg (lt_of_not_ge ‹¬0≤z›)).symm
  let b := decide (0≤x)
  have hp : 0<stretch i b x := by
    unfold stretch b
    simp only [decide_eq_true_eq,habs]
    exact sub_pos.mpr (exclude_interval i x hx)
  have hq : 0<stretch i b y := by
    unfold stretch b
    simp only [he,decide_eq_true_eq,habs]
    exact sub_pos.mpr (exclude_interval i y hy)
  have hs := (stretched_eq i b x).trans ((sub_eq_zero.mpr hx).trans
    ((sub_eq_zero.mpr hy).symm.trans (stretched_eq i b y).symm))
  have hh : stretch i b x=stretch i b y := by
    rcases lt_trichotomy (stretch i b x) (stretch i b y) with h|h|h
    · exact absurd hs (increasing i b _ _ hp h).ne
    · exact h
    · exact absurd hs (increasing i b _ _ hq h).ne'
  unfold stretch at hh
  split at hh <;> linarith

variable {K : Type} [Field K] [NumberField K]

theorem signature_bound (i : Fin 4) (ξ : 𝓞 K) (hξ : ξ^8=value ξ (cfg i).f)
    (Q : PowerBasis ℚ K) (hq : Q.gen=(ξ:K)) (h8 : Q.dim=8) :
    nrRealPlaces K = 2 ∧ nrComplexPlaces K = 3 ∧ NumberField.Units.rank K = 4 := by
  have he : (ξ:K)^8=value (ξ:K) (cfg i).f := by
    simpa only [map_pow,value_map] using congrArg (algebraMap (𝓞 K) K) hξ
  obtain ⟨hh,hb⟩ := Bool.and_eq_true_iff.mp (valid_data i)
  obtain ⟨P,hp,hd⟩ := recovery Q hq h8 he (by simpa using (Bool.and_eq_true_iff.mp hh).1) hb
  have hx := root_eq he hh
  rw [← hp] at hx
  have mapped (φ : K →+* ℝ) : (φ P.gen)^8=value (φ P.gen) (data i).rel := by
    rw [← map_pow,hx,value_map]
  have hreal : nrRealPlaces K ≤ 2 := by
    classical
    let key := fun v : {w : InfinitePlace K // w.IsReal} =>
      decide (0 ≤ embedding_of_isReal v.2 P.gen)
    have hinj : Function.Injective key := by
      intro v w hv
      let f := embedding_of_isReal v.2
      let g := embedding_of_isReal w.2
      have hgen' : f P.gen = g P.gen := classify i _ _ (mapped f) (mapped g) hv
      have hfg : f = g := by
        have he : f.toRatAlgHom = g.toRatAlgHom := P.algHom_ext hgen'
        exact congrArg AlgHom.toRingHom he
      apply Subtype.ext
      apply InfinitePlace.ext
      intro k
      rw [← norm_embedding_of_isReal v.2, ← norm_embedding_of_isReal w.2]
      change ‖f k‖ = ‖g k‖
      rw [hfg]
    simpa only [Fintype.card_bool] using Fintype.card_le_of_injective key hinj
  have hf := P.finrank.trans hd
  have hcard := card_add_two_mul_card_eq_rank K
  obtain ⟨n, hn⟩ := field_discriminant i ξ hξ Q hq h8
  have hneg : NumberField.discr K < 0 := by
    by_contra! h
    have h' := mul_nonneg h (sq_nonneg n)
    rw [← hn] at h'
    exact (not_le.mpr (by fin_cases i <;> decide : discValue i<0)) h'
  have hne : nrComplexPlaces K ≠ 4 := by
    intro h4
    have hs := sign_discr K
    rw [Int.sign_eq_neg_one_of_neg hneg,h4] at hs
    norm_num at hs
  rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

omit [NumberField K] in
private theorem torsion_sign (f : 𝓞 K →+* ℝ) (hf : Function.Injective f)
    (z : NumberField.Units.torsion K) : (z : (𝓞 K)ˣ) = 1 ∨ (z : (𝓞 K)ˣ) = -1 := by
  have h := (CommGroup.mem_torsion _).mp z.2
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have hz : f ((z:(𝓞 K)ˣ):𝓞 K)^n = 1 := by
    rw [←map_pow,←Units.val_pow_eq_pow_val,he,Units.val_one,map_one]
  have ha : |f ((z:(𝓞 K)ˣ):𝓞 K)| = 1 := by
    apply (pow_left_inj₀ (abs_nonneg _) zero_le_one hn.ne').mp
    rw [←abs_pow,hz,abs_one,one_pow]
  rcases eq_or_eq_neg_of_abs_eq ha with hh|hh
  · left
    apply Units.ext
    exact hf (by rw [hh,Units.val_one,map_one])
  · right
    apply Units.ext
    exact hf (by rw [hh,Units.val_neg,Units.val_one,map_neg,map_one])


theorem ordinary_cover (i : Fin 4) (ξ : 𝓞 K) (hξ : ξ^8=value ξ (cfg i).f)
    (P : PowerBasis ℚ K) (hp : P.gen=(ξ:K)) (hd : P.dim=8) : FreeCover K := by
  classical
  obtain ⟨hr,_,h4⟩ := signature_bound i ξ hξ P hp hd
  have hh : 0 < nrRealPlaces K := by rw [hr]; decide
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hh
  let ρ := (embedding_of_isReal v.2).comp (algebraMap (𝓞 K) K)
  have hρ : Function.Injective ρ :=
    (embedding_of_isReal v.2).injective.comp (IsFractionRing.injective (𝓞 K) K)
  let I := Fin (NumberField.Units.rank K) → Fin 2
  let e : I ≃ Fin 16 := Fintype.equivFinOfCardEq (by
    dsimp only [I];rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,h4];rfl)
  let g := NumberField.Units.fundSystem K
  refine ⟨fun i => ∏ j, g j ^ (e.symm i j).val, ?_⟩
  intro u
  obtain ⟨p,hu,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  let a : I := fun i => ⟨(p.2 i % 2).toNat, by omega⟩
  let w := fun i => p.2 i / 2
  have he (i : Fin (NumberField.Units.rank K)) :
      g i ^ (p.2 i) = g i ^ (a i).val * (g i ^ (w i))^2 := by
    have hi : p.2 i = ((a i).val : ℤ) + w i * (2 : ℕ) := by
      dsimp only [a,w]
      omega
    rw [hi, zpow_add, zpow_mul, zpow_natCast, zpow_natCast]
  refine ⟨e a,∏ i, g i ^ w i,?_⟩
  simp only [e.symm_apply_apply,hu, ← Finset.prod_pow]
  change (p.1 : (𝓞 K)ˣ) * (∏ i, g i ^ (p.2 i)) = _ ∨
    (p.1 : (𝓞 K)ˣ) * (∏ i, g i ^ (p.2 i)) = _
  simp_rw [he]
  rw [Finset.prod_mul_distrib]
  rcases torsion_sign ρ hρ p.1 with h|h
  · left;rw [h,one_mul]
  · right;rw [h,neg_one_mul,neg_mul]

end FctCubeSeven.Smooth
end

/-!
Counting places above the three bad primes by small norms. No assertion
of principality of the individual bad primes is made here.
-/
noncomputable section
namespace FctCubeSeven.Smooth
open C5.Octic C5.Octic.Row NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

def over (K : Type) [Field K] [NumberField K] (p : ℕ) :
    Set (HeightOneSpectrum (𝓞 K)) := {v | (p:𝓞 K)∈v.asIdeal}

def bad (K : Type) [Field K] [NumberField K] : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | (42:𝓞 K)∈v.asIdeal}

private theorem rational_dvd {p : ℕ} (hp : p.Prime)
    (v : HeightOneSpectrum (𝓞 K)) (h : (p:𝓞 K)∈v.asIdeal) : p∣v.asIdeal.absNorm := by
  have : NeZero v.asIdeal := ⟨v.ne_bot⟩
  have hd : ((v.asIdeal.under ℤ).absNorm:ℤ)∣(p:ℤ) := Int.cast_mem_ideal_iff.mp
    (by simpa using h)
  have he := (Nat.prime_dvd_prime_iff_eq (Nat.absNorm_under_prime _) hp).mp
    (Int.natCast_dvd_natCast.mp hd)
  exact he ▸ Int.absNorm_under_dvd_absNorm v.asIdeal

private theorem product_dvd (x : 𝓞 K) (v w : HeightOneSpectrum (𝓞 K))
    (hne : v≠w) (hv : x∈v.asIdeal) (hw : x∈w.asIdeal) :
    v.asIdeal.absNorm*w.asIdeal.absNorm∣(Algebra.norm ℤ x).natAbs := by
  have hc : IsCoprime v.asIdeal w.asIdeal := Ideal.isCoprime_iff_sup_eq.mpr
    (v.isMaximal.coprime_of_ne w.isMaximal (fun e => hne (HeightOneSpectrum.ext e)))
  have hh : v.asIdeal*w.asIdeal∣Ideal.span {x} := hc.mul_dvd
    (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hv))
    (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hw))
  rw [← Ideal.absNorm_span_singleton,← map_mul]
  exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hh)

private theorem one_place {p : ℕ} (hp : p.Prime) (x : 𝓞 K)
    (hn : ¬p^2∣(Algebra.norm ℤ x).natAbs) :
    {v : HeightOneSpectrum (𝓞 K) | (p:𝓞 K)∈v.asIdeal ∧ x∈v.asIdeal}.encard ≤ 1 := by
  apply Set.encard_le_one_iff.mpr
  intro v w hv hw
  by_contra hne
  apply hn
  rw [pow_two]
  exact dvd_trans (mul_dvd_mul (rational_dvd hp v hv.1) (rational_dvd hp w hw.1))
    (product_dvd x v w hne hv.2 hw.2)

theorem two_places {p : ℕ} (hp : p.Prime) (x y : 𝓞 K)
    (hn : ¬p^2∣(Algebra.norm ℤ x).natAbs)
    (hm : ¬p^2∣(Algebra.norm ℤ y).natAbs)
    (he : (p:𝓞 K)∣(x*y)^8) :
    (over K p).encard ≤ 2 := by
  refine le_trans (Set.encard_mono ?_) ((Set.encard_union_le _ _).trans
    ((add_le_add (one_place hp x hn) (one_place hp y hm)).trans (by norm_num)))
  intro v hv
  have hx : (x*y)^8∈v.asIdeal := v.asIdeal.mem_of_dvd he hv
  rcases v.isPrime.mem_or_mem (v.isPrime.mem_of_pow_mem _ hx) with h|h
  · exact Or.inl ⟨hv,h⟩
  · exact Or.inr ⟨hv,h⟩

def OddAtZeroOne (u : Row) : Prop := ¬ (2:ℤ)∣u.a ∧ ¬ (2:ℤ)∣1-value (1:ℤ) u

private theorem no_linear_two {f : Row} (t : 𝓞 K) (ht : t^8=value t f)
    (ho : OddAtZeroOne f) (v : HeightOneSpectrum (𝓞 K)) (_hv : v∈over K 2) :
    v.asIdeal.absNorm≠2 := by
  intro h2
  let L := (𝓞 K) ⧸ v.asIdeal
  let : Field L := Ideal.Quotient.field _
  let A := Ideal.Quotient.mk v.asIdeal
  have hn : Nat.card L=2 := (Ideal.absNorm_apply v.asIdeal).symm.trans h2
  have : Finite L := Nat.finite_of_card_ne_zero (hn.trans_ne (by decide))
  have : Fintype L := Fintype.ofFinite L
  have hc : Fintype.card L=2 := by rw [← Nat.card_eq_fintype_card,hn]
  have h : A t^2=A t := by rw [← hc];exact FiniteField.pow_card _
  have hd : A t=0 ∨ A t=1 := by
    apply or_iff_not_imp_left.mpr
    intro h0
    apply mul_left_cancel₀ h0
    rw [mul_one,← pow_two,h]
  have he : (v.asIdeal.under ℤ).absNorm=2 := by
    have : NeZero v.asIdeal := ⟨v.ne_bot⟩
    exact (Nat.prime_dvd_prime_iff_eq (Nat.absNorm_under_prime _) Nat.prime_two).mp
      ((Int.absNorm_under_dvd_absNorm v.asIdeal).trans (dvd_of_eq h2))
  have hm (z : ℤ) (hz : (z:L)=0) : (2:ℤ)∣z := by
    have hh : (z:𝓞 K)∈v.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_intCast];exact hz)
    have hvz := Int.cast_mem_ideal_iff.mp hh
    rw [he] at hvz
    exact hvz
  have ht' := congrArg A ht
  rw [map_pow,value_map] at ht'
  rcases hd with hd|hd
  · apply ho.1
    apply hm
    simpa [hd,value] using ht'.symm
  · apply ho.2
    apply hm
    rw [Int.cast_sub,Int.cast_one]
    rw [hd,one_pow] at ht'
    simp only [value,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_one]
    exact sub_eq_zero.mpr ht'

theorem one_two {f : Row} (t : 𝓞 K) (ht : t^8=value t f)
    (ho : OddAtZeroOne f) (x : 𝓞 K) (hn : (Algebra.norm ℤ x).natAbs=4)
    (he : (2:𝓞 K)∣x^8) : (over K 2).encard≤1 := by
  have h1 (v : HeightOneSpectrum (𝓞 K)) (hv : v∈over K 2) :
      x∈v.asIdeal ∧ 3≤v.asIdeal.absNorm := by
    have h2 : (2:𝓞 K)∈v.asIdeal := by simpa only [Nat.cast_ofNat] using
      (show ((2:ℕ):𝓞 K)∈v.asIdeal from hv)
    have hh := Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors
      ⟨v.asIdeal,mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot⟩)
      (rational_dvd Nat.prime_two v (show ((2:ℕ):𝓞 K)∈v.asIdeal from hv))
    exact ⟨v.isPrime.mem_of_pow_mem _ (v.asIdeal.mem_of_dvd he h2),
      Nat.succ_le_of_lt (lt_of_le_of_ne hh (no_linear_two t ht ho v hv).symm)⟩
  apply Set.encard_le_one_iff.mpr
  intro v w hv hw
  by_contra h
  have hn' := product_dvd x v w h (h1 v hv).1 (h1 w hw).1
  rw [hn] at hn'
  exact (by decide : ¬3*3≤(4:ℕ)) ((Nat.mul_le_mul (h1 v hv).2 (h1 w hw).2).trans
    (Nat.le_of_dvd (by decide) hn'))

theorem bad_count {n : ℕ} (h2 : (over K 2).encard ≤ n)
    (h3 : (over K 3).encard ≤ 2) (h7 : (over K 7).encard ≤ 2) :
    ∃ t : Fintype (bad K), @Fintype.card (bad K) t ≤ n+4 := by
  have hs : bad K ⊆ over K 2 ∪ (over K 3 ∪ over K 7) := by
    intro v hv
    change (42:𝓞 K)∈v.asIdeal at hv
    rw [show (42:𝓞 K)=2*(3*7) by norm_num] at hv
    rcases v.isPrime.mem_or_mem hv with h|h
    · left
      change ((2:ℕ):𝓞 K)∈v.asIdeal
      simpa using h
    right
    rcases v.isPrime.mem_or_mem h with u|u
    · left
      change ((3:ℕ):𝓞 K)∈v.asIdeal
      simpa using u
    · right
      change ((7:ℕ):𝓞 K)∈v.asIdeal
      simpa using u
  have ht : (bad K).encard ≤ ↑(n+4) :=
    (Set.encard_mono hs).trans ((Set.encard_union_le _ _).trans
      ((add_le_add h2 ((Set.encard_union_le _ _).trans (add_le_add h3 h7))).trans
        (by norm_num)))
  let t := (Set.finite_of_encard_le_coe ht).fintype
  refine ⟨t,?_⟩
  rw [Set.encard,ENat.card_eq_coe_fintype_card] at ht
  exact ENat.natCast_le_natCast.mp ht

end FctCubeSeven.Smooth
end

/-!
Algebraic generators at the bad places, certified by exact identities
in each octic algebra. The witnesses were found with PARI/GP; no
assumption about a computed integral basis or unit basis is used.
-/
noncomputable section
namespace FctCubeSeven.Smooth
open C5.Octic C5.Octic.Row NumberField IsDedekindDomain

def markers : Fin 4 → Fin 9 → Datum :=
  ![![⟨⟨526,-595,-231,234,57,-18,-1,1⟩,108,⟨-4,424,-4984,18592,-4018,-224,308,22⟩,⟨-5031439060,-1732941956,37189244088,-8461696202,-368533219,638321022,44602160,-2043830⟩,1720312038⟩,
    ⟨⟨-223,62,15,-8,1,0,0,0⟩,18,⟨3,-888,-868,-5208,-4242,-1400,-252,-24⟩,⟨-71301,-19935,-936983,-819889,-276287,-50357,-4837,-203⟩,24336⟩,
    ⟨⟨8945,-9465,2204,1795,-832,-17,51,-8⟩,324,⟨-21,42,126,-546,609,-126,-112,-4⟩,⟨-448725589,1057624665,3039798063,-6821234544,2267015022,1430509550,56313811,12549347⟩,91046303⟩,
    ⟨⟨1781,-1195,-86,377,-26,-19,5,0⟩,108,⟨-1,110,-2758,-14266,-64267,14630,812,-4⟩,⟨277596593759689,-13685366009833979,-69951966513447939,-295171225864367768,67466416974091900,3741321211278090,-18497195208089,-4607863029515⟩,13396394316033⟩,
    ⟨⟨4735,-5235,1366,953,-458,-7,27,-4⟩,324,⟨-1,1772,-10192,18256,-26978,1876,-616,8⟩,⟨1084218654670693,-11923579370593261,21195913045844019,-41678714266461979,2763034071047089,-960810938901765,12230240252755,-1563285476455⟩,386390027484552⟩,
    ⟨⟨-92251,103179,-26794,-17843,8906,37,-507,82⟩,324,⟨-1,122,34790,1552166,-790615,931574,-18424,-16⟩,⟨-1148057166494733642111269,-3188745747127271310346570917,-203289163293878360929831031451,103994164123100853838046072386,-121600856527924304682254279988,2404605085529946582414576120,2087383814433122752005883,130515572401185458651085⟩,5338823046027027010335219⟩,
    ⟨⟨-16127,15663,-2414,-3547,1306,101,-99,14⟩,324,⟨-21,-228,-1008,-1260,-798,-420,-112,-28⟩,⟨-1832177,-605820,3831051,2286876,1613991,361208,102771,3764⟩,621256⟩,
    ⟨⟨526,-595,-231,234,57,-18,-1,1⟩,108,⟨-4,424,-4984,18592,-4018,-224,308,22⟩,⟨-5031439060,-1732941956,37189244088,-8461696202,-368533219,638321022,44602160,-2043830⟩,1720312038⟩,
    ⟨⟨526,-595,-231,234,57,-18,-1,1⟩,108,⟨-4,424,-4984,18592,-4018,-224,308,22⟩,⟨-5031439060,-1732941956,37189244088,-8461696202,-368533219,638321022,44602160,-2043830⟩,1720312038⟩],
  ![⟨⟨48,231,-646,517,-168,-1,-2,-3⟩,24,⟨-4,-208,-112,-112,-154,-112,-28,2⟩,⟨-50270,-31234,-32886,-42224,-31990,-8127,595,-289⟩,10206⟩,
    ⟨⟨564,-3531,4259,-2306,434,-13,-11,8⟩,72,⟨3,-222,33516,15876,8337,2688,308,2⟩,⟨487780720043691,-100350636919011570,-47650127320521831,-24984346820177955,-8054344482346953,-923428922435670,-6023732582518,2998917192724⟩,244495707762789⟩,
    ⟨⟨0,1,0,0,0,0,0,0⟩,1,⟨-21,-24,224,-336,210,-56,0,0⟩,⟨0,1,0,0,0,0,0,0⟩,1⟩,
    ⟨⟨-39,-48,89,232,-235,-16,-11,-4⟩,72,⟨-1,38,-658,-3850,-4102,1778,-322,26⟩,⟨347191554,-4106372012,44084941245,134086319649,-52047758198,9012715440,-713922033,26989573⟩,296149866⟩,
    ⟨⟨-174,492,-505,253,-52,2,1,-1⟩,72,⟨-1,44,-658,3892,-10451,-4340,-238,32⟩,⟨817948420,-19074181167,131806771242,-418607404175,-170746325728,-9274652053,1253527208,-39234422⟩,90874328⟩,
    ⟨⟨1917,5331,-12194,9024,-2545,13,-12,-46⟩,24,⟨-1,-93334,-893998,-5091478,-4591027,460082,-15652,212⟩,⟨-415341491255654127684,-23610621670857923689078,-47697387867287419701855,-7521658970689034056500,983571189770955932648,-35850842857654883934,499457468532215964,-2390769631286875⟩,1850938741764024570351⟩,
    ⟨⟨-96,-207,646,-517,168,1,2,3⟩,24,⟨-21,42,98,-462,-714,-434,-126,-18⟩,⟨1116,885,-9549,-14072,-8552,-2499,-359,-20⟩,1098⟩,
    ⟨⟨48,231,-646,517,-168,-1,-2,-3⟩,24,⟨-4,-208,-112,-112,-154,-112,-28,2⟩,⟨-50270,-31234,-32886,-42224,-31990,-8127,595,-289⟩,10206⟩,
    ⟨⟨48,231,-646,517,-168,-1,-2,-3⟩,24,⟨-4,-208,-112,-112,-154,-112,-28,2⟩,⟨-50270,-31234,-32886,-42224,-31990,-8127,595,-289⟩,10206⟩],
  ![⟨⟨740,763,-21,-980,-574,147,77,-20⟩,126,⟨-4,-32,-112,112,140,112,-28,-8⟩,⟨-96,-428,206,310,364,-76,-23,-3⟩,72⟩,
    ⟨⟨352,-217,-357,77,28,-21,7,-1⟩,126,⟨3,6,0,0,21,0,-28,10⟩,⟨65,463,-84,-868,545,-168,28,-2⟩,127⟩,
    ⟨⟨478,-217,-357,77,28,-21,7,-1⟩,126,⟨-21,168,-532,882,-819,434,-126,18⟩,⟨1129,-5175,7932,-5358,1875,-378,42,-2⟩,127⟩,
    ⟨⟨-419,-49,588,182,-203,-21,28,-4⟩,126,⟨-1,170,-238,-854,-686,-266,-70,-10⟩,⟨-19357,66123,90842,44624,13727,2483,294,14⟩,10386⟩,
    ⟨⟨-18544,-17276,5082,28483,15260,-4074,-2170,571⟩,126,⟨-1,-136,-6076,-53270,-6587,2086,-70,-82⟩,⟨-18048158933787907,-338454118197115617,-532216774127148780,-50566150849904620,19131737938404604,-1085234798718505,-770927016716079,-9337314559388⟩,8419216662057239⟩,
    ⟨⟨-6019,-5537,2121,8848,4655,-1239,-679,178⟩,126,⟨-1,-130,-1834,-21182,6937,-854,140,-16⟩,⟨4961036562877,-537059161016040,-4311650741923502,1421805157185277,-174802463315561,28712411339182,-3299799977745,-205824334979⟩,10003064104647⟩,
    ⟨⟨-404,-469,-357,77,28,-21,7,-1⟩,126,⟨-21,-942,-19684,-32424,-18879,-5096,-672,-42⟩,⟨172456761451,19162408279239,31048592036304,17993257873068,4850678013745,639338234976,39949567560,951062970⟩,538910990353⟩,
    ⟨⟨740,763,-21,-980,-574,147,77,-20⟩,126,⟨-4,-32,-112,112,140,112,-28,-8⟩,⟨-96,-428,206,310,364,-76,-23,-3⟩,72⟩,
    ⟨⟨740,763,-21,-980,-574,147,77,-20⟩,126,⟨-4,-32,-112,112,140,112,-28,-8⟩,⟨-96,-428,206,310,364,-76,-23,-3⟩,72⟩],
  ![⟨⟨120,-294,-28,238,35,-49,-14,2⟩,126,⟨2,80,896,1316,-9394,10640,-3472,-31⟩,⟨46457596287088,1022314587964306,2418614519607717,-12908974253591648,13987746485341072,-4480701330130425,-39954178921745,-1291165964978⟩,134151081459⟩,
    ⟨⟨78,-1134,1036,-28,-168,7,35,-12⟩,42,⟨3,24,14,-126,210,-140,42,6⟩,⟨-663,-1077,5957,-8567,5399,-1411,-221,35⟩,108⟩,
    ⟨⟨-618,966,-70,-266,-7,35,-14,-4⟩,126,⟨-3,6,0,-84,-42,-42,-28,-10⟩,⟨-151183,-662307,-271303,-335745,-151309,-11639,15063,2177⟩,142174⟩,
    ⟨⟨-786,168,1708,-658,-308,91,35,-32⟩,126,⟨-7,-26,-490,-938,-448,-182,-70,-14⟩,⟨149243,-2460401,-5041233,-2388233,-974587,-376959,-75223,-5351⟩,155352⟩,
    ⟨⟨138,-168,98,-56,-7,14,7,-4⟩,126,⟨-1,-38,-1498,4186,644,-1316,-406,-26⟩,⟨45018203247,160102007131,-480218708565,-408018269295,245866020203,128631546579,8543523033,353845129⟩,27820618638⟩,
    ⟨⟨30,84,-260,90,50,-11,-6,5⟩,6,⟨-1,-64,-364,-1540,-2422,-616,-196,20⟩,⟨94645,1478609,8854701,14500177,3695063,1185339,-120833,6035⟩,99144⟩,
    ⟨⟨474,1554,-2408,308,385,-56,-70,31⟩,126,⟨-1,242,-280,182,14,-28,14,2⟩,⟨-720015,9559537,-2559219,313101,1053973,-252603,-71679,16495⟩,3026766⟩,
    ⟨⟨-654,-2436,3962,-644,-679,98,112,-55⟩,126,⟨2,-89,1085,-1939,1225,-427,-7,13⟩,⟨-32172011,653258446,-1222082625,779964319,-276110588,-4170304,8374934,-646359⟩,2210017⟩,
    ⟨⟨-150,462,-490,112,77,-7,-14,8⟩,126,⟨-7,-56,224,-266,98,28,-28,4⟩,⟨2959,19253,-44235,25277,1921,-6135,775,-241⟩,1194⟩]]

def markerNorm (i : Fin 4) : Fin 9 → ℤ :=
  if i=3 then ![-2,-3,3,7,1,1,1,-2,7] else ![4,-3,21,1,1,1,21,4,4]

def pairRel : Fin 4 → Fin 3 → Row :=
  ![![⟨-4,424,-4984,18592,-4018,-224,308,22⟩,
    ⟨63,60858,314790,1267182,79905,-4914,-3360,96⟩,
    ⟨-441,756,-1008,798,-483,210,-70,14⟩],
  ![⟨-4,-208,-112,-112,-154,-112,-28,2⟩,
    ⟨63,-3492,48594,43596,17241,3444,294,0⟩,
    ⟨-441,6006,-16786,2814,19026,7994,-546,42⟩],
  ![⟨-4,-32,-112,112,140,112,-28,-8⟩,
    ⟨63,630,1974,1890,546,1890,-1050,54⟩,
    ⟨-441,-4578,-17794,-23814,-14910,-4718,-714,-42⟩],
  ![⟨-4,-3074,-592060,1556744,-1566152,854924,-242956,-494⟩,
    ⟨9,270,3192,882,1092,-462,42,-60⟩,
    ⟨-49,518,728,76706,-34930,8372,-490,14⟩]]

def DividesAll (p : ℤ) (u : Row) : Prop :=
  p∣u.a ∧ p∣u.b ∧ p∣u.c ∧ p∣u.d ∧ p∣u.e ∧ p∣u.f ∧ p∣u.g ∧ p∣u.h

theorem markers_ok : ∀ i j, Valid (cfg i).f (markers i j)=true := by decide +kernel

theorem markers_norm : ∀ i j, -(markers i j).rel.a=markerNorm i j ∧
    markerNorm i j ∣ (42:ℤ)^2 := by decide +kernel

private theorem two_test : ∀ i : Fin 4, i≠3 →
    (¬ (2:ℤ)∣(markers i 5).rel.a ∧ ¬ (2:ℤ)∣1-value (1:ℤ) (markers i 5).rel) ∧
    ((2:ℤ)∣(markers i 0).rel.a ∧ (2:ℤ)∣(markers i 0).rel.b ∧
     (2:ℤ)∣(markers i 0).rel.c ∧ (2:ℤ)∣(markers i 0).rel.d ∧
     (2:ℤ)∣(markers i 0).rel.e ∧ (2:ℤ)∣(markers i 0).rel.f ∧
     (2:ℤ)∣(markers i 0).rel.g ∧ (2:ℤ)∣(markers i 0).rel.h) := by decide +kernel

def wire (i : Fin 4) : Fin 3 → Fin 9 × Fin 9 :=
  if i=3 then ![(0,7),(1,2),(3,8)] else ![(0,0),(1,2),(2,6)]

def basePrime : Fin 3 → ℕ := ![2,3,7]

private theorem pair_test : ∀ (i : Fin 4) (a : Fin 3), (a ≠ 0 ∨ i = 3) →
    let d := markers i (wire i a).1
    let e := markers i (wire i a).2
    let f := (cfg i).f
    let g := pairRel i a
    let p := basePrime a
    IntegralData f (product f d.num e.num) (d.den*e.den) g=true ∧
      (¬p^2∣(markerNorm i (wire i a).1).natAbs) ∧
      (¬p^2∣(markerNorm i (wire i a).2).natAbs) ∧
      ((p:ℤ)∣g.a ∧ (p:ℤ)∣g.b ∧ (p:ℤ)∣g.c ∧ (p:ℤ)∣g.d ∧
       (p:ℤ)∣g.e ∧ (p:ℤ)∣g.f ∧ (p:ℤ)∣g.g ∧ (p:ℤ)∣g.h) := by decide +kernel

variable {K : Type} [Field K] [NumberField K]
variable (i : Fin 4) (ξ : 𝓞 K) (hξ : ξ^8=value ξ (cfg i).f)

omit [NumberField K] in
include hξ in
theorem cast_root : (ξ:K)^8=value (ξ:K) (cfg i).f := by
  simpa only [map_pow,value_map] using congrArg (algebraMap (𝓞 K) K) hξ

def mark (j : Fin 9) : 𝓞 K :=
  ⟨value (ξ:K) (markers i j).num/((markers i j).den:K),
    integral (cast_root i ξ hξ) (Bool.and_eq_true_iff.mp (markers_ok i j)).1⟩

theorem mark_root (j : Fin 9) :
    (mark i ξ hξ j)^8=value (mark i ξ hξ j) (markers i j).rel := by
  apply IsFractionRing.injective (𝓞 K) K
  rw [map_pow,value_map]
  exact root_eq (cast_root i ξ hξ) (Bool.and_eq_true_iff.mp (markers_ok i j)).1

theorem mark_norm (P : PowerBasis ℚ K) (hp : P.gen=(ξ:K)) (hd : P.dim=8) (j : Fin 9) :
    Algebra.norm ℤ (mark i ξ hξ j)=markerNorm i j := by
  apply (Int.cast_injective (α := ℚ))
  rw [Algebra.coe_norm_int,← (markers_norm i j).1,Int.cast_neg]
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp (markers_ok i j)
  exact norm_eq P hp hd (cast_root i ξ hξ) hu hv

theorem mark_val (P : PowerBasis ℚ K) (hp : P.gen=(ξ:K)) (hd : P.dim=8) (j : Fin 9)
    (v : HeightOneSpectrum (𝓞 K)) (hv : v∉bad K) : v.valuation K (mark i ξ hξ j:K)=1 := by
  change v.valuation K (algebraMap (𝓞 K) K (mark i ξ hξ j))=1
  rw [v.valuation_of_algebraMap,v.intValuation_eq_one_iff_mem_primeCompl]
  intro hx
  have ha := Ideal.absNorm_dvd_norm_of_mem hx
  rw [mark_norm i ξ hξ P hp hd] at ha
  have hs : ((v.asIdeal.absNorm : ℕ) : ℤ)∣(42:ℤ)^2 := ha.trans (markers_norm i j).2
  have he := v.asIdeal.mem_of_dvd (map_dvd (Int.castRingHom (𝓞 K)) hs)
    (by simpa using v.asIdeal.absNorm_mem)
  apply hv
  exact v.isPrime.mem_of_pow_mem 2 (by norm_num;simpa using he)

omit [NumberField K] in
private theorem div_value {p : ℤ} {r : Row} (x : 𝓞 K) (h : DividesAll p r) :
    (p:𝓞 K)∣value x r := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh⟩ := h
  have hm {n : ℤ} (hn : p∣n) : (p:𝓞 K)∣(n:𝓞 K) := map_dvd (Int.castRingHom (𝓞 K)) hn
  unfold value
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add
    (hm ha) (dvd_mul_of_dvd_left (hm hb) _)) (dvd_mul_of_dvd_left (hm hc) _))
    (dvd_mul_of_dvd_left (hm hd) _)) (dvd_mul_of_dvd_left (hm he) _))
    (dvd_mul_of_dvd_left (hm hf) _)) (dvd_mul_of_dvd_left (hm hg) _))
    (dvd_mul_of_dvd_left (hm hh) _)

variable (P : PowerBasis ℚ K) (hp : P.gen=(ξ:K)) (hd : P.dim=8)
include hp hd hξ

private theorem pair_count (a : Fin 3) (h : a ≠ 0 ∨ i = 3) :
    (over K (basePrime a)).encard ≤ 2 := by
  obtain ⟨hI,hx,hy,hg⟩ := pair_test i a h
  have hprime : ∀ b, (basePrime b).Prime := by decide
  let x := mark i ξ hξ (wire i a).1
  let y := mark i ξ hξ (wire i a).2
  apply two_places (hprime a) x y
  · rw [show x=mark i ξ hξ (wire i a).1 by rfl,mark_norm i ξ hξ P hp hd]
    exact hx
  · rw [show y=mark i ξ hξ (wire i a).2 by rfl,mark_norm i ξ hξ P hp hd]
    exact hy
  have he : (x*y)^8=value (x*y) (pairRel i a) := by
    apply IsFractionRing.injective (𝓞 K) K
    rw [map_pow,value_map,map_mul]
    have hu := root_eq (cast_root i ξ hξ) hI
    rw [product_value (cast_root i ξ hξ),Int.cast_mul,← div_mul_div_comm] at hu
    exact hu
  rw [he]
  simpa only [Int.cast_natCast] using div_value (p:=↑(basePrime a)) (r:=pairRel i a)
    (x*y) hg

theorem bad_bound :
    ∃ t : Fintype (bad K), @Fintype.card (bad K) t ≤ if i=3 then 6 else 5 := by
  have h3 : (over K 3).encard ≤ 2 := pair_count i ξ hξ P hp hd 1 (Or.inl (by decide))
  have h7 : (over K 7).encard ≤ 2 := pair_count i ξ hξ P hp hd 2 (Or.inl (by decide))
  by_cases hi : i=3
  · rw [ite_eq_left hi]
    exact bad_count (n:=2) (pair_count i ξ hξ P hp hd 0 (Or.inr hi)) h3 h7
  rw [ite_eq_right hi]
  refine bad_count (n:=1) ?_ h3 h7
  obtain ⟨ho,hdv⟩ := two_test i hi
  apply one_two _ (mark_root i ξ hξ 5) ho (mark i ξ hξ 0)
  · rw [mark_norm i ξ hξ P hp hd,markerNorm,ite_eq_right hi]
    rfl
  · rw [mark_root]
    simpa only [Int.cast_ofNat] using div_value (p:=2) (r:=(markers i 0).rel)
      (mark i ξ hξ 0) hdv

omit hp hd hξ

def markIndex (i : Fin 4) : Fin 4 → Fin 9 :=
  if i=3 then ![0,4,5,6] else ![0,3,4,5]

def unitVal (i : Fin 4) (θ : 𝓞 K) (hθ : θ^8=value θ (original i)) (j : Fin 4) : K :=
  if i=3 ∧ j=0 then 1 else
    (mark i (generator i θ hθ) (generator_eq i θ hθ) (markIndex i j) : K)

end FctCubeSeven.Smooth
end

/-!
Evaluation at simple split primes extends through the discriminant
multiple of the power order. This also controls squares in the field,
since the ring of integers is integrally closed.
-/
noncomputable section
namespace FctCubeSeven.Smooth
open NumberField Polynomial C5.Octic C5.Octic.Row

variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 1200000 in
def split_eval (i : Fin 4) (θ : 𝓞 K) (hθ : θ^8=value θ (cfg i).f)
    (P : PowerBasis ℚ K) (hP : P.gen = (θ : K)) (hd : P.dim=8)
    (p : ℕ) [Fact p.Prime] (r : ZMod p) (hr : r^8=value r (cfg i).f)
    (hu : (powerValue i : ZMod p) ≠ 0) : {f : 𝓞 K →+* ZMod p // f θ = r} := by
  have ht : P.gen ^ 8=value P.gen (cfg i).f := by
    rw [hP]
    simpa only [map_pow,value_map] using congrArg (algebraMap (𝓞 K) K) hθ
  have hint : IsIntegral ℤ P.gen := by
    rw [hP]
    exact θ.2
  let A := Algebra.adjoin ℤ ({P.gen} : Set K)
  let B : PowerBasis ℤ A := Algebra.adjoin.powerBasis' hint
  have hB : (B.gen : K) = P.gen := by
    dsimp only [B]
    rw [Algebra.adjoin.powerBasis'_gen]
  have hm : minpoly ℤ B.gen = form ℤ (cfg i).f := by
    have hinj : Function.Injective (algebraMap A K) := Subtype.val_injective
    rw [← minpoly.algebraMap_eq hinj]
    change minpoly ℤ (B.gen : K) = form ℤ (cfg i).f
    rw [hB]
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, minimal_eq P hd ht]
    simp only [form,value,Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_add, Polynomial.map_mul,Polynomial.map_intCast]
  have hroot : aeval r (minpoly ℤ B.gen) = 0 := by
    rw [hm, form_eval,hr,sub_self]
  let φ : A →ₐ[ℤ] ZMod p := B.lift r hroot
  have hφ : φ B.gen = r := B.lift_gen r hroot
  let d := ((powerValue i : ZMod p)⁻¹).val
  let M : A := (d:A) * (powerValue i:A)
  have hM : φ M=1 := by
    dsimp only [M,d]
    rw [map_mul,map_natCast,map_intCast,ZMod.natCast_zmod_val,inv_mul_cancel₀ hu]
  have hmem (x : 𝓞 K) : (M : K) * (x : K) ∈ A := by
    have hh := Algebra.discr_mul_isIntegral_mem_adjoin ℚ hint (show IsIntegral ℤ (x : K) from x.2)
    rw [power_disc i θ hθ P hP hd, Algebra.smul_def, map_intCast] at hh
    have hm' : (M : K) = (d:K) * (powerValue i:K) := by
      change algebraMap A K M = _
      dsimp only [M]
      rw [map_mul, map_natCast, map_intCast]
    rw [hm', mul_assoc]
    exact A.mul_mem (A.natCast_mem d) hh
  let s : 𝓞 K → A := fun x => ⟨(M : K) * (x : K), hmem x⟩
  have hs (x : 𝓞 K) : (s x : K) = (M : K) * (x : K) := rfl
  have hs0 : s 0 = 0 := by
    apply Subtype.ext
    rw [hs]
    simp
  have hs1 : s 1 = M := by
    apply Subtype.ext
    rw [hs]
    simp
  have hsa (x y : 𝓞 K) : s (x+y) = s x + s y := by
    apply Subtype.ext
    change (s (x+y) : K) = (s x : K) + (s y : K)
    rw [hs, hs, hs]
    change (M : K) * ((x : K) + (y : K)) = _
    rw [mul_add]
  have hsm (x y : 𝓞 K) : M * s (x*y) = s x * s y := by
    apply Subtype.ext
    change (M : K) * (s (x*y) : K) = (s x : K) * (s y : K)
    rw [hs, hs, hs]
    change (M : K) * ((M : K) * ((x : K) * (y : K))) = _
    ring
  have hst : s θ = M * B.gen := by
    apply Subtype.ext
    change (s θ : K) = (M : K) * (B.gen : K)
    rw [hs, hB, hP]
  let f : 𝓞 K →+* ZMod p :=
    { toFun := fun x => φ (s x)
      map_zero' := by rw [hs0, map_zero]
      map_one' := by rw [hs1,hM]
      map_add' := fun x y => by rw [hsa,map_add]
      map_mul' := fun x y => by
        have h := congrArg φ (hsm x y)
        rwa [map_mul,hM,one_mul,map_mul] at h }
  refine ⟨f, ?_⟩
  change φ (s θ) = r
  rw [hst, map_mul, hM, one_mul, hφ]

private theorem product_square {x y : 𝓞 K} (hy : (y:K)≠0) (h : IsSquare ((x:K)/(y:K))) :
    ∃ z : 𝓞 K, x*y=z^2 := by
  obtain ⟨u,hu⟩ := h
  have hh : (u*(y:K))^2 = algebraMap (𝓞 K) K (x*y) := by
    change (u*(y:K))^2 = (x:K)*(y:K)
    rw [(div_eq_iff hy).mp hu]
    ring
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R:=𝓞 K) (x:=u*(y:K)) (n:=2) (by decide) (by rw [hh];exact isIntegral_algebraMap)
  refine ⟨z,IsFractionRing.injective (𝓞 K) K ?_⟩
  rw [map_pow,hz,hh]

theorem same_sign {x y : 𝓞 K} (hy : (y:K)≠0) (h : IsSquare ((x:K)/(y:K)))
    (p : ℕ) [Fact p.Prime] (hp : 2*(p/2)=p-1) (hp2 : (2:ZMod p)≠0)
    (χ : 𝓞 K →+* ZMod p) {a b : ℤ} (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1)
    (hxχ : χ x^(p/2)=(a:ZMod p)) (hyχ : χ y^(p/2)=(b:ZMod p)) : a=b := by
  obtain ⟨z,hz⟩ := product_square hy h
  have hne : (a:ZMod p) * (b:ZMod p) ≠ 0 := by
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp
  have he : (a:ZMod p)*(b:ZMod p)=(χ z)^(p-1) := by
    rw [←hxχ,←hyχ,←mul_pow,←map_mul,hz,map_pow,←pow_mul,hp]
  have h1 : 0 < p-1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have hn : χ z≠0 := by
    intro h0
    apply hne
    rw [he,h0,zero_pow h1.ne']
  rw [ZMod.pow_card_sub_one_eq_one hn] at he
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · rfl
  · norm_num at he
    exact False.elim (hp2 (by linear_combination -he))
  · norm_num at he
    exact False.elim (hp2 (by linear_combination -he))
  · rfl

end FctCubeSeven.Smooth
end

/-!
An elementary Legendre certificate of independence for the global
classes. Each split prime of the power order is checked before use.
The first three tables have ten columns; the eleventh, unused column
is completed to an invertible sign matrix to share the inverse proof.
-/
noncomputable section
namespace FctCubeSeven.Smooth
open C5.Octic C5.Octic.Row NumberField IsDedekindDomain

def width (i : Fin 4) : ℕ := if i=3 then 11 else 10
abbrev Choice (i : Fin 4) := Fin (width i) → Bool
def expand (i : Fin 4) (e : Choice i) (j : Fin 11) : Bool :=
  if hj : j.val<width i then e ⟨j.val,hj⟩ else false

private def testP : Fin 4 → Fin 11 → ℕ :=
  ![![5,5,11,13,13,17,17,19,23,43,5],
    ![23,29,29,31,31,43,47,47,53,67,23],
    ![11,11,23,29,29,53,59,59,79,83,11],
    ![11,17,17,23,29,29,47,47,53,53,61]]

private def testR : Fin 4 → Fin 11 → ℤ :=
  ![![1,3,5,3,4,2,3,8,5,7,1],
    ![22,11,25,16,21,8,6,45,48,50,22],
    ![2,4,4,16,25,8,0,48,37,41,2],
    ![10,5,14,9,4,23,14,32,37,46,57]]

private def minusMask : Fin 4 → Fin 11 → ℕ :=
  ![![334,542,139,522,554,476,1004,743,857,879,1358],
    ![841,70,54,645,725,623,769,705,1014,639,1865],
    ![987,811,393,358,214,454,419,723,29,835,2011],
    ![923,1036,268,1001,1462,358,369,2017,1206,1654,1626]]

private def invMask : Fin 4 → Fin 11 → ℕ :=
  ![![839,786,300,580,294,24,682,533,721,350,1025],
    ![897,138,688,633,544,30,568,253,517,452,1025],
    ![565,271,900,979,866,664,841,688,850,289,1025],
    ![1170,1483,138,414,435,1812,869,1008,272,917,278]]

private def sign (i : Fin 4) (l j : Fin 11) : ℤ :=
  if (minusMask i l).testBit j.val then -1 else 1

private def decode (i : Fin 4) (j l : Fin 11) := (invMask i j).testBit l.val

private theorem inverse_check : ∀ i j k,
    (∏ l, if decode i j l then sign i l k else 1) = if j=k then (-1:ℤ) else 1 := by
  decide +kernel

private theorem place_check : ∀ i l,
    let p := testP i l
    let r := testR i l
    p.Prime ∧ 2*(p/2)=p-1 ∧ ¬(p:ℤ)∣2 ∧ ¬(p:ℤ)∣powerValue i ∧
      (p:ℤ)∣r^8-value r (cfg i).f := by decide +kernel

def small : Fin 4 → ℤ := ![-1,2,3,7]
def markId (j : Fin 11) : Fin 9 := ⟨j.val-4,by omega⟩

private def marker_residue (i : Fin 4) (j : Fin 11) (r : ℤ) : ℤ :=
  if hj : j.val<4 then small ⟨j.val,hj⟩ else value r (markers i (markId j)).num

private def denom (i : Fin 4) (j : Fin 11) : ℤ :=
  if j.val<4 then 1 else (markers i (markId j)).den

private theorem residue_check : ∀ i l (j : Fin 11), j.val<width i →
    let p := testP i l
    ¬ (p:ℤ)∣denom i j ∧
    (p:ℤ)∣marker_residue i j (testR i l) ^ (p/2) - sign i l j * denom i j ^ (p/2) := by
  decide +kernel

def codeSign (i : Fin 4) (e : Choice i) (l : Fin 11) : ℤ :=
  ∏ j : Fin 11, if expand i e j then sign i l j else 1

private theorem sign_sq (i : Fin 4) (e : Choice i) (l : Fin 11) :
    codeSign i e l=1 ∨ codeSign i e l= -1 := by
  have he : codeSign i e l^2=1 := by
    rw [codeSign, ←Finset.prod_pow]
    refine Finset.prod_eq_one fun j _ => ?_
    unfold sign
    split_ifs <;> norm_num
  exact sq_eq_one_iff.mp he

private theorem recover_sign (i : Fin 4) (e : Choice i) (k : Fin 11) :
    (∏ l, if decode i k l then codeSign i e l else 1) =
      if expand i e k then (-1:ℤ) else 1 := by
  calc
    _ = ∏ l, ∏ j, if expand i e j then (if decode i k l then sign i l j else 1) else 1 := by
      refine Finset.prod_congr rfl fun l _ => ?_
      cases h : decode i k l <;> simp [codeSign]
    _ = ∏ j, if j=k then (if expand i e j then (-1:ℤ) else 1) else 1 := by
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun j _ => ?_
      cases h : expand i e j
      · simp
      · simp only [ite_true]
        simpa only [eq_comm] using inverse_check i k j
    _ = _ := by simp

private theorem recover_choice (i : Fin 4) : Function.Injective (codeSign i) := by
  intro e d he
  funext j
  have hj : j.val<11 := by
    have hw : width i≤11 := by unfold width;split <;> decide
    exact lt_of_lt_of_le j.isLt hw
  have h := recover_sign i e ⟨j.val,hj⟩
  rw [he,recover_sign] at h
  simp only [expand,dite_eq_left j.isLt] at h
  cases hu : e j <;> cases hv : d j <;> norm_num [hu,hv] at h <;> rfl
variable {K : Type} [Field K] [NumberField K]
variable (i : Fin 4) (ξ : 𝓞 K) (hξ : ξ^8=value ξ (cfg i).f)

def token (j : Fin 11) : 𝓞 K :=
  if hj : j.val<4 then (small ⟨j.val,hj⟩ : 𝓞 K) else mark i ξ hξ (markId j)

def combo (e : Choice i) : 𝓞 K :=
  ∏ j : Fin 11, if expand i e j then token i ξ hξ j else 1

theorem token_ne (P : PowerBasis ℚ K) (hp : P.gen=(ξ:K)) (hd : P.dim=8) (j : Fin 11) :
    token i ξ hξ j ≠ 0 := by
  unfold token
  split
  · exact Int.cast_ne_zero.mpr ((show ∀ j, small j≠0 by decide) _)
  · intro hh
    have hu := mark_norm i ξ hξ P hp hd (markId j)
    rw [hh,Algebra.norm_zero] at hu
    exact (show ∀ a b, markerNorm a b≠0 by decide) i (markId j) hu.symm

theorem combo_ne (P : PowerBasis ℚ K) (hp : P.gen=(ξ:K)) (hd : P.dim=8) (e : Choice i) :
    (combo i ξ hξ e:K) ≠ 0 := by
  change algebraMap (𝓞 K) K (combo i ξ hξ e)≠0
  apply (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  split
  · exact token_ne i ξ hξ P hp hd j
  · exact one_ne_zero

theorem token_val (P : PowerBasis ℚ K) (hp : P.gen=(ξ:K)) (hd : P.dim=8) (j : Fin 11)
    (v : HeightOneSpectrum (𝓞 K)) (hv : v∉bad K) :
    v.valuation K (token i ξ hξ j:K) = 1 := by
  unfold token
  split
  next hj =>
    change v.valuation K (algebraMap (𝓞 K) K (small ⟨j.val,hj⟩ : 𝓞 K))=1
    rw [v.valuation_of_algebraMap,v.intValuation_eq_one_iff_mem_primeCompl]
    intro hh
    have hdv : ∀ t, small t∣(42:ℤ) := by decide
    have hf : (small ⟨j.val,hj⟩:𝓞 K)∣42 := by
      simpa using map_dvd (Int.castRingHom (𝓞 K)) (hdv ⟨j.val,hj⟩)
    exact hv (v.asIdeal.mem_of_dvd hf hh)
  · exact mark_val i ξ hξ P hp hd (markId j) v hv

theorem combo_val (P : PowerBasis ℚ K) (hp : P.gen=(ξ:K)) (hd : P.dim=8)
    (e : Choice i) (v : HeightOneSpectrum (𝓞 K)) (hv : v∉bad K) :
    v.valuation K (combo i ξ hξ e:K)=1 := by
  change v.valuation K (algebraMap (𝓞 K) K (combo i ξ hξ e))=1
  rw [combo,map_prod,map_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  split
  · exact token_val i ξ hξ P hp hd j v hv
  · rw [map_one,map_one]

private theorem token_clear (j : Fin 11) :
    token i ξ hξ j * (denom i j : 𝓞 K) =
    if hj : j.val<4 then (small ⟨j.val,hj⟩:𝓞 K) else value ξ (markers i (markId j)).num := by
  unfold token denom
  by_cases hj : j.val<4
  · simp [hj]
  rw [dite_eq_right hj,ite_eq_right hj,dite_eq_right hj]
  have hdv : (markers i (markId j)).den ≠ 0 := by
    simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (markers_ok i (markId j))).1).1
  apply IsFractionRing.injective (𝓞 K) K
  rw [map_mul,map_intCast,value_map]
  exact div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hdv)

private theorem evaluate_token (l j : Fin 11) (hj : j.val<width i)
    (χ : 𝓞 K →+* ZMod (testP i l)) (hχ : χ ξ=(testR i l:ZMod (testP i l))) :
    χ (token i ξ hξ j)^(testP i l/2) = (sign i l j : ZMod (testP i l)) := by
  let p := testP i l
  have : Fact p.Prime := ⟨(place_check i l).1⟩
  obtain ⟨hden,hres⟩ := residue_check i l j hj
  have hdx : (denom i j:ZMod p) ≠ 0 :=
    mt (CharP.intCast_eq_zero_iff _ p _).mp hden
  have hy := (CharP.intCast_eq_zero_iff (ZMod p) p _).mpr hres
  rw [Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_pow,sub_eq_zero] at hy
  have hclear : χ (token i ξ hξ j) * (denom i j:ZMod p) =
      (marker_residue i j (testR i l) : ZMod p) := by
    have h := congrArg χ (token_clear i ξ hξ j)
    rw [map_mul,map_intCast] at h
    unfold marker_residue
    by_cases h0 : j.val<4
    · rw [dite_eq_left h0,map_intCast] at h
      rw [dite_eq_left h0]
      exact h
    rw [dite_eq_right h0,value_map,hχ] at h
    rw [dite_eq_right h0]
    have hh := value_map (Int.castRingHom (ZMod p)) (testR i l) (markers i (markId j)).num
    exact h.trans hh.symm
  apply mul_right_cancel₀ (pow_ne_zero (testP i l/2) hdx)
  rw [←mul_pow,hclear]
  exact hy

private theorem evaluate_combo (l : Fin 11) (e : Choice i)
    (χ : 𝓞 K →+* ZMod (testP i l)) (hχ : χ ξ=(testR i l:ZMod (testP i l))) :
    χ (combo i ξ hξ e)^(testP i l/2) = (codeSign i e l : ZMod (testP i l)) := by
  rw [combo,map_prod,←Finset.prod_pow,codeSign,Int.cast_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  split
  next he =>
    have hj : j.val<width i := by
      by_contra hn
      simp [expand,hn] at he
    exact evaluate_token i ξ hξ l j hj χ hχ
  · rw [map_one,one_pow,Int.cast_one]

theorem combo_distinct (P : PowerBasis ℚ K) (hp : P.gen=(ξ:K)) (hd : P.dim=8)
    (e d : Choice i) (h : IsSquare ((combo i ξ hξ e:K)/(combo i ξ hξ d:K))) :
    e=d := by
  apply recover_choice i
  funext l
  obtain ⟨hpp,ho,h2,hdv,hf⟩ := place_check i l
  let p := testP i l
  have : Fact p.Prime := ⟨hpp⟩
  have hr := (CharP.intCast_eq_zero_iff (ZMod p) p _).mpr hf
  rw [Int.cast_sub,Int.cast_pow,sub_eq_zero] at hr
  have ht := value_map (Int.castRingHom (ZMod p)) (testR i l) (cfg i).f
  obtain ⟨χ,hχ⟩ := split_eval i ξ hξ P hp hd p (testR i l:ZMod p) (hr.trans ht)
    (mt (CharP.intCast_eq_zero_iff _ p _).mp hdv)
  have h2' : (2:ZMod p)≠0 := by
    simpa only [Int.cast_ofNat] using mt (CharP.intCast_eq_zero_iff (ZMod p) p 2).mp h2
  exact same_sign (combo_ne i ξ hξ P hp hd d) h p ho h2' χ (sign_sq i e l) (sign_sq i d l)
    (evaluate_combo i ξ hξ l e χ hχ) (evaluate_combo i ξ hξ l d χ hχ)

end FctCubeSeven.Smooth
end

/-!
A rational scalar removes the four rational columns. The requirement
on the rational norm removes the remaining non-unit columns, apart
from the uniformizer of norm four on the first three twists.
-/
noncomputable section
namespace FctCubeSeven.Smooth
open C5.Octic C5.Octic.Row NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

private theorem unit_valuation (u : 𝓞 K) {m : ℕ} (h : u∣42^m)
    (v : HeightOneSpectrum (𝓞 K)) (hv : v∉bad K) :
    v.valuation K (u:K)=1 := by
  change v.valuation K (algebraMap (𝓞 K) K u)=1
  rw [v.valuation_of_algebraMap,v.intValuation_eq_one_iff_mem_primeCompl]
  exact fun h' => hv (v.isPrime.mem_of_pow_mem m (v.asIdeal.mem_of_dvd h h'))

private theorem enough (i : Fin 4) (t : Fintype (bad K))
    (ht : @Fintype.card (bad K) t ≤ if i=3 then 6 else 5) :
    2^(@Fintype.card (bad K) t)*32 ≤ Nat.card (Choice i) := by
  have h : Nat.card Bool=2 := by simp
  rw [Choice,Nat.card_fun,Nat.card_fin,h]
  refine (Nat.mul_le_mul_right 32 (Nat.pow_le_pow_right (by decide : 0<2) ht)).trans ?_
  unfold width
  split <;> decide

private theorem all_classes (i : Fin 4) (ξ : 𝓞 K) (hξ : ξ^8=value ξ (cfg i).f)
    (P : PowerBasis ℚ K) (hp : P.gen=(ξ:K)) (hd : P.dim=8) (hk : SmallClass K)
    (x : K) (hx : x≠0) (hv : ∀ v : HeightOneSpectrum (𝓞 K), (42:𝓞 K)∉v.asIdeal →
      IsSquare (v.valuation K x)) :
    ∃ (e : Choice i) (y : K), x=(combo i ξ hξ e:K)*y^2 := by
  obtain ⟨u,m,z,hu,hz⟩ := extract_unit hk x hx hv
  have hn : (u:K) ≠ 0 := left_ne_zero_of_mul (hu.symm.trans_ne hx)
  obtain ⟨t,ht⟩ := bad_bound i ξ hξ P hp hd
  let : Fintype (bad K) := t
  obtain ⟨e,y,he⟩ := saturated (bad K) (ordinary_cover i ξ hξ P hp hd) (enough i t ht)
    (fun a => (combo i ξ hξ a:K)) (combo_ne i ξ hξ P hp hd) (combo_val i ξ hξ P hp hd)
    (combo_distinct i ξ hξ P hp hd) (u:K) hn (unit_valuation u hz)
  refine ⟨e,y*z,?_⟩
  rw [hu,(div_eq_iff (combo_ne i ξ hξ P hp hd e)).mp he]
  ring

def scalarTerm (i : Fin 4) (e : Choice i) : ℚ :=
  ∏ j : Fin 4, if expand i e (Fin.castAdd 7 j) then (small j : ℚ) else 1

def rightTerm (i : Fin 4) (e : Choice i) (j : Fin 7) : Bool :=
  expand i e (Fin.natAdd 4 j)

def lastSeven (i : Fin 4) (ξ : 𝓞 K) (hξ : ξ^8=value ξ (cfg i).f) (a : Fin 7 → Bool) : K :=
  ∏ j : Fin 7, if a j then (mark i ξ hξ (Fin.castAdd 2 j):K) else 1

private theorem split_combo (i : Fin 4) (ξ : 𝓞 K) (hξ : ξ^8=value ξ (cfg i).f)
    (e : Choice i) :
    (combo i ξ hξ e:K) = algebraMap ℚ K (scalarTerm i e) *
      lastSeven i ξ hξ (rightTerm i e) := by
  change algebraMap (𝓞 K) K (combo i ξ hξ e)=_
  rw [combo,map_prod,Fin.prod_univ_add (a:=4) (b:=7),scalarTerm,map_prod,lastSeven]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    have hj : token i ξ hξ (Fin.castAdd 7 j) = (small j : 𝓞 K) := by
      rw [token,dite_eq_left (show (Fin.castAdd 7 j).val<4 from j.isLt)]
      rfl
    split <;> simp only [hj,map_intCast,map_one]
  · refine Finset.prod_congr rfl fun j _ => ?_
    have hj : token i ξ hξ (Fin.natAdd 4 j) = mark i ξ hξ (Fin.castAdd 2 j) := by
      rw [token,dite_eq_right (show ¬(Fin.natAdd 4 j).val<4 by simp)]
      congr 1
      ext
      simp [markId]
    unfold rightTerm
    split
    · rw [hj]
    · rw [map_one]

def lastNorm (i : Fin 4) (a : Fin 7 → Bool) : ℚ :=
  ∏ j : Fin 7, if a j then (markerNorm i (Fin.castAdd 2 j):ℚ) else 1

theorem last_norm (i : Fin 4) (ξ : 𝓞 K) (hξ : ξ^8=value ξ (cfg i).f)
    (P : PowerBasis ℚ K) (hp : P.gen=(ξ:K)) (hd : P.dim=8) (a : Fin 7 → Bool) :
    Algebra.norm ℚ (lastSeven i ξ hξ a) = lastNorm i a := by
  rw [lastSeven,map_prod,lastNorm]
  refine Finset.prod_congr rfl fun j _ => ?_
  split
  · rw [←mark_norm i ξ hξ P hp hd,Algebra.coe_norm_int]
  · rw [map_one]

private theorem norm_good (i : Fin 4) {a : Fin 7 → Bool} (q : ℚ) (u y : K) (hd : Module.finrank ℚ K=8)
    (hn : IsSquare (Algebra.norm ℚ (algebraMap ℚ K q*u*y^2)))
    (hx : algebraMap ℚ K q*u*y^2≠0) (h : Algebra.norm ℚ u=lastNorm i a) :
    IsSquare (lastNorm i a) := by
  rw [map_mul,map_mul,map_pow,Algebra.norm_algebraMap,h,hd] at hn
  have hq : q ≠ 0 := by intro h'; simp [h'] at hx
  have hy : y ≠ 0 := by intro h'; simp [h'] at hx
  have hny : Algebra.norm ℚ y≠0 := Algebra.norm_ne_zero_iff.mpr hy
  have hdiv : IsSquare ((q^8*lastNorm i a*(Algebra.norm ℚ y)^2)/(q^4*Algebra.norm ℚ y)^2) :=
    hn.div (IsSquare.sq _)
  have he : (q^8*lastNorm i a*(Algebra.norm ℚ y)^2)/(q^4*Algebra.norm ℚ y)^2=lastNorm i a := by
    field_simp
  rwa [he] at hdiv

private theorem norm_filter (i : Fin 4) (a : Fin 7 → Bool)
    (h6 : i≠3 → a 6=false) (h : IsSquare (lastNorm i a)) :
    a 1=false ∧ a 2=false ∧ (i=3 → a 0=false ∧ a 3=false) := by
  rw [lastNorm,Fin.prod_univ_seven] at h
  by_cases hi : i=3
  · simp only [markerNorm,ite_eq_left hi] at h
    change IsSquare ((if a 0 then ((-2:ℤ):ℚ) else 1) * (if a 1 then ((-3:ℤ):ℚ) else 1) *
      (if a 2 then ((3:ℤ):ℚ) else 1) * (if a 3 then ((7:ℤ):ℚ) else 1) *
      (if a 4 then ((1:ℤ):ℚ) else 1) * (if a 5 then ((1:ℤ):ℚ) else 1) *
      (if a 6 then ((1:ℤ):ℚ) else 1)) at h
    simp only [Int.cast_one,ite_self,mul_one] at h
    have hc : ∀ w x y z : Bool, IsSquare ((if w then ((-2:ℤ):ℚ) else 1) *
        (if x then ((-3:ℤ):ℚ) else 1) * (if y then ((3:ℤ):ℚ) else 1) *
        (if z then ((7:ℤ):ℚ) else 1)) → x=false ∧ y=false ∧ w=false ∧ z=false := by
      decide +kernel
    obtain ⟨h1,h2,h0,h3⟩ := hc _ _ _ _ h
    exact ⟨h1,h2,fun _ => ⟨h0,h3⟩⟩
  simp only [markerNorm,ite_eq_right hi,h6 hi,Bool.false_eq_true,ite_false,mul_one] at h
  change IsSquare ((if a 0 then ((4:ℤ):ℚ) else 1) * (if a 1 then ((-3:ℤ):ℚ) else 1) *
    (if a 2 then ((21:ℤ):ℚ) else 1) * (if a 3 then ((1:ℤ):ℚ) else 1) *
    (if a 4 then ((1:ℤ):ℚ) else 1) * (if a 5 then ((1:ℤ):ℚ) else 1)) at h
  simp only [Int.cast_one,ite_self,mul_one] at h
  have hc : ∀ w x y : Bool, IsSquare ((if w then ((4:ℤ):ℚ) else 1) *
      (if x then ((-3:ℤ):ℚ) else 1) * (if y then ((21:ℤ):ℚ) else 1)) →
      x=false ∧ y=false := by decide +kernel
  obtain ⟨h1,h2⟩ := hc _ _ _ h
  exact ⟨h1,h2,fun h3 => False.elim (hi h3)⟩

private theorem peel (i : Fin 4) (θ : 𝓞 K) (hθ : θ^8=value θ (original i)) (a : Fin 7 → Bool)
    (h6 : i≠3 → a 6=false) (hn : IsSquare (lastNorm i a)) :
    ∃ e : Fin 4 → Bool, (i=3 → e 0=false) ∧
      lastSeven i (generator i θ hθ) (generator_eq i θ hθ) a =
      ∏ j, if e j then unitVal i θ hθ j else 1 := by
  obtain ⟨h1,h2,h3⟩ := norm_filter i a h6 hn
  by_cases hi : i=3
  · obtain ⟨h0,h3'⟩ := h3 hi
    refine ⟨![false,a 4,a 5,a 6],fun _ => rfl,?_⟩
    rw [lastSeven,Fin.prod_univ_seven,Fin.prod_univ_four]
    simp only [h1,h2,h0,h3',Bool.false_eq_true,ite_false,one_mul,unitVal,markIndex,
      hi,true_and,Matrix.cons_val_zero,show (1:Fin 4)≠0 by decide,
      show (2:Fin 4)≠0 by decide,show (3:Fin 4)≠0 by decide]
    rfl
  refine ⟨![a 0,a 3,a 4,a 5],fun h => False.elim (hi h),?_⟩
  rw [lastSeven,Fin.prod_univ_seven,Fin.prod_univ_four]
  simp only [h1,h2,h6 hi,Bool.false_eq_true,ite_false,mul_one,unitVal,markIndex,hi,false_and]
  rfl

theorem global_of_class (i : Fin 4) (θ : 𝓞 K) (hθ : θ^8=value θ (original i))
    (P : PowerBasis ℚ K) (hp : P.gen=(θ:K)) (hd : P.dim=8) (hK : SmallClass K)
    (x : K) (hx : x≠0) (hn : IsSquare (Algebra.norm ℚ x))
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), (42:𝓞 K)∉v.asIdeal →
      IsSquare (v.valuation K x)) :
    ∃ q : ℚ, q≠0 ∧ ∃ e : Fin 4 → Bool, (i=3 → e 0=false) ∧
      ∃ z : K, x=(q:K)*(∏ j, if e j then unitVal i θ hθ j else 1)*z^2 := by
  obtain ⟨Q,hq,h8⟩ := basis_generator i θ hθ P hp hd
  obtain ⟨e,y,h⟩ := all_classes i _ (generator_eq i θ hθ) Q hq h8 hK x hx hv
  rw [split_combo] at h
  have h6 : i≠3 → rightTerm i e 6=false := by
    intro hi
    exact dite_eq_right (show ¬(Fin.natAdd 4 (6:Fin 7)).val < width i by
      rw [width, ite_eq_right hi]
      decide)
  have hs := norm_good i (scalarTerm i e) _ y (P.finrank.trans hd)
    (h ▸ hn) (h.symm.trans_ne hx) (last_norm i _ (generator_eq i θ hθ) Q hq h8 (rightTerm i e))
  obtain ⟨d,h0,he⟩ := peel i θ hθ _ h6 hs
  refine ⟨scalarTerm i e,?_,d,h0,y,?_⟩
  · intro hz
    rw [hz,map_zero,zero_mul,zero_mul] at h
    exact hx h
  · rw [he] at h
    exact h

end FctCubeSeven.Smooth
end
