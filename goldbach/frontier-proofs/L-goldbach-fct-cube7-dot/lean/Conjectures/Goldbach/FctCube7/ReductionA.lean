import Conjectures.Goldbach.FctCube7.ReductionWalk

/-!
Explicit small prime-lattice certificate data for the bounded
noncritical Halberstadt and Kraus candidates. Coefficients at each
step are checked by the kernel, not assumed as data.
-/
namespace FctCubeSeven.HK.PrimeFilter

structure Reject where
  triple : ℤ × ℤ × ℤ
  root : ℤ
  p : ℕ
  steps : List CutStep
  fault : Fault

def Reject.check (r : Reject) : Bool :=
  decide (r.p.Prime ∧ r.root^2 = relation r.triple.1 r.triple.2.1 r.triple.2.2) &&
  walk r.p r.fault (original r.triple.1 r.triple.2.1 r.triple.2.2) (7*r.root) r.steps

theorem Reject.sound (r : Reject) (hr : r.check = true)
    {a b c : ℤ} (s : Candidate a b c) (hs : (s.f,s.g,s.h) = r.triple) : False := by
  obtain ⟨hp,hc⟩ := Bool.and_eq_true_iff.mp hr
  obtain ⟨hPrime,hSquare⟩ := of_decide_eq_true hp
  rw [← hs] at hSquare hc
  obtain ⟨B,hB,hQ⟩ := s.integral_source
  have hd : B.det^2 = (7*r.root)^2 := by rw [hB,← hSquare]; ring
  exact walk_sound s.t c s.p s.q r.p hPrime r.fault r.steps _ _ B hd hQ hc

theorem Reject.check_via (r : Reject)
    (h0 : decide (r.p.Prime ∧ r.root^2=relation r.triple.1 r.triple.2.1 r.triple.2.2) = true)
    (h1 : walk r.p r.fault (original r.triple.1 r.triple.2.1 r.triple.2.2)
      (7*r.root) r.steps = true) : r.check = true := by
  rw [Reject.check]
  exact Bool.and_eq_true_iff.mpr ⟨h0,h1⟩

private def partABlock0 : List Reject := [
  ⟨(-3,-48,-14048),1345600,5,
    [⟨2,2,2,![-3,-1,1],.fourth 3⟩,
      ⟨1,2,1,![-3,1,0],.grid 1⟩],
    .value ![0,0,1]⟩,
  ⟨(-3,-24,-10112),352304,97,
    [⟨1,1,2,![-43,-69,1],.fourth 77⟩],
    .value ![0,1,0]⟩,
  ⟨(-2,-64,6481),3051175,5,
    [⟨2,2,2,![-1,-1,1],.fourth 1⟩,
      ⟨1,2,1,![-1,1,0],.grid 1⟩],
    .value ![0,0,1]⟩,
  ⟨(-2,-59,3921),2276340,5,
    [⟨1,1,2,![-1,-1,1],.fourth 1⟩],
    .value ![0,1,0]⟩,
  ⟨(-2,-58,-3015),1087653,151,
    [⟨1,1,2,![-47,-30,1],.fourth 145⟩],
    .value ![0,1,0]⟩,
  ⟨(-2,-23,604),224273,199,
    [⟨1,1,2,![-128,-140,1],.fourth 45⟩],
    .value ![0,1,0]⟩]

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem ok0 : partABlock0.all Reject.check = true := by decide +kernel

private def partABlock1 : List Reject := [
  ⟨(-2,-14,-639),42135,5,
    [⟨1,1,2,![-1,-1,1],.fourth 1⟩],
    .value ![0,1,0]⟩,
  ⟨(-2,-7,-599),20086,83,
    [⟨1,1,2,![-12,-23,1],.fourth 41⟩],
    .value ![0,1,0]⟩,
  ⟨(-2,-6,-71),3925,5,
    [⟨2,2,2,![-4,-1,1],.fourth 3⟩,
      ⟨1,2,1,![-4,1,0],.grid 1⟩],
    .value ![0,0,1]⟩,
  ⟨(-2,-2,25825),4190921,7,
    [⟨3,3,2,![-1,-5,1],.fourth 1⟩,
      ⟨2,3,2,![-6,0,1],.fourth 1⟩,
      ⟨1,2,1,![-4,1,0],.grid 1⟩],
    .value ![0,0,1]⟩,
  ⟨(-2,-2,-215),11501,31,
    [⟨1,1,2,![-9,-6,1],.fourth 16⟩],
    .value ![0,1,0]⟩,
  ⟨(-2,4,-71),605,5,
    [⟨1,1,2,![-4,-1,1],.fourth 4⟩],
    .value ![0,1,0]⟩]

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem ok1 : partABlock1.all Reject.check = true := by decide +kernel

private def partABlock2 : List Reject := [
  ⟨(-1,-2,18356),2495872,2,
    [⟨7,8,2,![0,0,1],.fourth 1⟩,
      ⟨6,8,2,![0,-1,1],.fourth 1⟩,
      ⟨5,8,2,![0,0,1],.fourth 1⟩,
      ⟨4,8,2,![-1,0,1],.fourth 1⟩,
      ⟨3,7,1,![-1,1,0],.fourth 1⟩,
      ⟨2,4,2,![-1,0,1],.fourth 1⟩,
      ⟨1,2,0,![1,0,0],.fourth 1⟩],
    .value ![0,1,0]⟩,
  ⟨(-1,2,8604),791936,2,
    [⟨7,10,2,![0,0,1],.fourth 1⟩,
      ⟨6,10,2,![0,-1,1],.fourth 1⟩,
      ⟨5,10,2,![-1,-1,1],.fourth 1⟩,
      ⟨4,8,1,![-1,1,0],.fourth 1⟩,
      ⟨3,6,2,![0,0,1],.fourth 1⟩,
      ⟨2,4,1,![0,1,0],.fourth 1⟩,
      ⟨1,1,0,![1,0,0],.fourth 1⟩],
    .value ![0,0,1]⟩,
  ⟨(-1,2,2844),148096,2,
    [⟨7,10,2,![0,0,1],.fourth 1⟩,
      ⟨6,10,2,![0,-1,1],.fourth 1⟩,
      ⟨5,10,2,![-1,-1,1],.fourth 1⟩,
      ⟨4,8,1,![-1,1,0],.fourth 1⟩,
      ⟨3,6,2,![0,0,1],.fourth 1⟩,
      ⟨2,4,1,![0,1,0],.fourth 1⟩,
      ⟨1,1,0,![1,0,0],.fourth 1⟩],
    .value ![0,0,1]⟩,
  ⟨(-1,2,4764),324224,2,
    [⟨7,10,2,![0,0,1],.fourth 1⟩,
      ⟨6,10,2,![0,-1,1],.fourth 1⟩,
      ⟨5,10,2,![-1,-1,1],.fourth 1⟩,
      ⟨4,8,1,![-1,1,0],.fourth 1⟩,
      ⟨3,6,2,![0,0,1],.fourth 1⟩,
      ⟨2,4,1,![0,1,0],.fourth 1⟩,
      ⟨1,1,0,![1,0,0],.fourth 1⟩],
    .value ![0,0,1]⟩,
  ⟨(-1,2,1740),69760,2,
    [⟨7,8,2,![0,0,1],.fourth 1⟩,
      ⟨6,8,2,![0,-1,1],.fourth 1⟩,
      ⟨5,8,2,![0,0,1],.fourth 1⟩,
      ⟨4,8,2,![-1,0,1],.fourth 1⟩,
      ⟨3,6,1,![-1,1,0],.fourth 1⟩,
      ⟨2,4,2,![0,0,1],.fourth 1⟩,
      ⟨1,2,1,![-1,1,0],.fourth 1⟩],
    .value ![1,0,0]⟩,
  ⟨(-1,2,17564),2318976,2,
    [⟨7,10,2,![0,0,1],.fourth 1⟩,
      ⟨6,10,2,![0,-1,1],.fourth 1⟩,
      ⟨5,10,2,![-1,-1,1],.fourth 1⟩,
      ⟨4,8,1,![-1,1,0],.fourth 1⟩,
      ⟨3,6,2,![0,0,1],.fourth 1⟩,
      ⟨2,4,1,![0,1,0],.fourth 1⟩,
      ⟨1,1,0,![1,0,0],.fourth 1⟩],
    .value ![0,0,1]⟩]

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem ok2 : partABlock2.all Reject.check = true := by decide +kernel

private def partABlock3 : List Reject := [
  ⟨(-1,2,11804),1275264,2,
    [⟨7,10,2,![0,0,1],.fourth 1⟩,
      ⟨6,10,2,![0,-1,1],.fourth 1⟩,
      ⟨5,10,2,![-1,-1,1],.fourth 1⟩,
      ⟨4,8,1,![-1,1,0],.fourth 1⟩,
      ⟨3,6,2,![0,0,1],.fourth 1⟩,
      ⟨2,4,1,![0,1,0],.fourth 1⟩,
      ⟨1,1,0,![1,0,0],.fourth 1⟩],
    .value ![0,0,1]⟩,
  ⟨(-1,2,5324),383616,2,
    [⟨7,8,2,![0,0,1],.fourth 1⟩,
      ⟨6,8,2,![0,-1,1],.fourth 1⟩,
      ⟨5,8,2,![0,0,1],.fourth 1⟩,
      ⟨4,8,2,![-1,0,1],.fourth 1⟩,
      ⟨3,6,1,![-1,1,0],.fourth 1⟩,
      ⟨2,4,2,![0,0,1],.fourth 1⟩,
      ⟨1,2,1,![-1,1,0],.fourth 1⟩],
    .value ![1,0,0]⟩,
  ⟨(-1,2,284),3456,2,
    [⟨7,10,2,![0,0,1],.fourth 1⟩,
      ⟨6,10,2,![0,-1,1],.fourth 1⟩,
      ⟨5,10,2,![-1,-1,1],.fourth 1⟩,
      ⟨4,8,1,![-1,1,0],.fourth 1⟩,
      ⟨3,6,2,![0,0,1],.fourth 1⟩,
      ⟨2,4,1,![0,1,0],.fourth 1⟩,
      ⟨1,1,0,![1,0,0],.fourth 1⟩],
    .value ![0,0,1]⟩,
  ⟨(-1,2,14540),1745280,2,
    [⟨7,8,2,![0,0,1],.fourth 1⟩,
      ⟨6,8,2,![0,-1,1],.fourth 1⟩,
      ⟨5,8,2,![0,0,1],.fourth 1⟩,
      ⟨4,8,2,![-1,0,1],.fourth 1⟩,
      ⟨3,6,1,![-1,1,0],.fourth 1⟩,
      ⟨2,4,2,![0,0,1],.fourth 1⟩,
      ⟨1,2,1,![-1,1,0],.fourth 1⟩],
    .value ![1,0,0]⟩,
  ⟨(-1,2,32540),5857920,2,
    [⟨7,10,2,![0,0,1],.fourth 1⟩,
      ⟨6,10,2,![0,-1,1],.fourth 1⟩,
      ⟨5,10,2,![-1,-1,1],.fourth 1⟩,
      ⟨4,8,1,![-1,1,0],.fourth 1⟩,
      ⟨3,6,2,![0,0,1],.fourth 1⟩,
      ⟨2,4,1,![0,1,0],.fourth 1⟩,
      ⟨1,1,0,![1,0,0],.fourth 1⟩],
    .value ![0,0,1]⟩,
  ⟨(-1,2,29724),5113216,2,
    [⟨7,10,2,![0,0,1],.fourth 1⟩,
      ⟨6,10,2,![0,-1,1],.fourth 1⟩,
      ⟨5,10,2,![-1,-1,1],.fourth 1⟩,
      ⟨4,8,1,![-1,1,0],.fourth 1⟩,
      ⟨3,6,2,![0,0,1],.fourth 1⟩,
      ⟨2,4,1,![0,1,0],.fourth 1⟩,
      ⟨1,1,0,![1,0,0],.fourth 1⟩],
    .value ![0,0,1]⟩]

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem ok3 : partABlock3.all Reject.check = true := by decide +kernel

private def partABlock4 : List Reject := [
  ⟨(-1,2,23244),3533696,2,
    [⟨7,8,2,![0,0,1],.fourth 1⟩,
      ⟨6,8,2,![0,-1,1],.fourth 1⟩,
      ⟨5,8,2,![0,0,1],.fourth 1⟩,
      ⟨4,8,2,![-1,0,1],.fourth 1⟩,
      ⟨3,6,1,![-1,1,0],.fourth 1⟩,
      ⟨2,4,2,![0,0,1],.fourth 1⟩,
      ⟨1,2,1,![-1,1,0],.fourth 1⟩],
    .value ![1,0,0]⟩]

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem ok4 : partABlock4.all Reject.check = true := by decide +kernel

private def trace6 : List ReplayStep := [
  ⟨⟨2,2,2,![-1,-5,1],.fourth 1⟩,![44843526,-2176001016,-135849874188,-15057321085842,785919845261460,-24317456086,1348196524122,-97930001398194,-4711567093460808,-668021306610,1053014614524432,31592043071020530,-1445664190055442,-186256939664324886,188027242738635972],none⟩,
  ⟨⟨1,2,2,![0,0,1],.grid 1⟩,0,some ![5,6,0]⟩]

private def row6 : Reject :=
  ⟨(-2,-16,-383),64001,7,trace6.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row6_checked : row6.check = true :=
  Reject.check_via row6 (by decide +kernel)
    (linearReplay_sound row6.p (by decide +kernel) row6.fault trace6
      (original row6.triple.1 row6.triple.2.1 row6.triple.2.2)
      (7*row6.root) (by decide +kernel))

private def trace10 : List ReplayStep := [
  ⟨⟨1,2,2,![-5,-14,1],.grid 1⟩,0,some ![6,16,1]⟩]

private def row10 : Reject :=
  ⟨(-2,-3,-551),17848,23,trace10.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row10_checked : row10.check = true :=
  Reject.check_via row10 (by decide +kernel)
    (linearReplay_sound row10.p (by decide +kernel) row10.fault trace10
      (original row10.triple.1 row10.triple.2.1 row10.triple.2.2)
      (7*row10.root) (by decide +kernel))

private def trace14 : List ReplayStep := [
  ⟨⟨1,2,2,![-1,-4,1],.grid 1⟩,0,some ![11,6,1]⟩]

private def row14 : Reject :=
  ⟨(-1,-66,8836),539648,17,trace14.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row14_checked : row14.check = true :=
  Reject.check_via row14 (by decide +kernel)
    (linearReplay_sound row14.p (by decide +kernel) row14.fault trace14
      (original row14.triple.1 row14.triple.2.1 row14.triple.2.2)
      (7*row14.root) (by decide +kernel))

private def trace15 : List ReplayStep := [
  ⟨⟨2,3,2,![-4,-3,1],.grid 1⟩,![7088212992,4517361537024,1005612877989888,87749701566320640,2302220493647907840,-30339480371200,-16221680370008064,-2655999566545403904,-136899507834181894144,59945566971494400,23883571979650596864,2179769359975372161024,-67398445652175224832,-14082229217158559170560,30385870202311777714176],some ![6,6,0]⟩,
  ⟨⟨1,2,2,![-1,-5,1],.grid 1⟩,0,some ![6,6,1]⟩]

private def row15 : Reject :=
  ⟨(-1,-58,7284),861056,7,trace15.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row15_checked : row15.check = true :=
  Reject.check_via row15 (by decide +kernel)
    (linearReplay_sound row15.p (by decide +kernel) row15.fault trace15
      (original row15.triple.1 row15.triple.2.1 row15.triple.2.2)
      (7*row15.root) (by decide +kernel))

private def trace16 : List ReplayStep := [
  ⟨⟨1,2,2,![-3,-3,1],.grid 1⟩,0,some ![2,2,2]⟩]

private def row16 : Reject :=
  ⟨(-1,-22,2364),189440,5,trace16.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row16_checked : row16.check = true :=
  Reject.check_via row16 (by decide +kernel)
    (linearReplay_sound row16.p (by decide +kernel) row16.fault trace16
      (original row16.triple.1 row16.triple.2.1 row16.triple.2.2)
      (7*row16.root) (by decide +kernel))

private def trace17 : List ReplayStep := [
  ⟨⟨1,2,2,![-3,-3,1],.grid 1⟩,0,some ![3,3,3]⟩]

private def row17 : Reject :=
  ⟨(-1,-2,21764),3220480,5,trace17.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row17_checked : row17.check = true :=
  Reject.check_via row17 (by decide +kernel)
    (linearReplay_sound row17.p (by decide +kernel) row17.fault trace17
      (original row17.triple.1 row17.triple.2.1 row17.triple.2.2)
      (7*row17.root) (by decide +kernel))

private def trace18 : List ReplayStep := [
  ⟨⟨1,2,2,![-3,-3,1],.grid 1⟩,0,some ![2,2,2]⟩]

private def row18 : Reject :=
  ⟨(-1,-2,884),28160,5,trace18.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row18_checked : row18.check = true :=
  Reject.check_via row18 (by decide +kernel)
    (linearReplay_sound row18.p (by decide +kernel) row18.fault trace18
      (original row18.triple.1 row18.triple.2.1 row18.triple.2.2)
      (7*row18.root) (by decide +kernel))

private def trace19 : List ReplayStep := [
  ⟨⟨1,2,2,![-3,-3,1],.grid 1⟩,0,some ![2,2,2]⟩]

private def row19 : Reject :=
  ⟨(-1,-2,4484),304640,5,trace19.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row19_checked : row19.check = true :=
  Reject.check_via row19 (by decide +kernel)
    (linearReplay_sound row19.p (by decide +kernel) row19.fault trace19
      (original row19.triple.1 row19.triple.2.1 row19.triple.2.2)
      (7*row19.root) (by decide +kernel))

private def trace20 : List ReplayStep := [
  ⟨⟨1,2,2,![0,-12,1],.grid 1⟩,0,some ![7,7,6]⟩]

private def row20 : Reject :=
  ⟨(-1,-2,1460),58240,13,trace20.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row20_checked : row20.check = true :=
  Reject.check_via row20 (by decide +kernel)
    (linearReplay_sound row20.p (by decide +kernel) row20.fault trace20
      (original row20.triple.1 row20.triple.2.1 row20.triple.2.2)
      (7*row20.root) (by decide +kernel))

private def trace21 : List ReplayStep := [
  ⟨⟨8,8,2,![0,0,1],.fourth 1⟩,![2851836672,-695848147968,10885135467643392,233321189714445075456,-8934826754849441316096,204024197963776,-110922392689680384,7272710533016985600,-12044046620512351215616,-128350719477153792,-6292649516270327955456,288608867976605728112640,-2320000304478818402304,-151253044005419156990066688,234903436447238944980992],none⟩,
  ⟨⟨7,8,2,![0,-1,1],.fourth 1⟩,![2851836672,-342220400640,2720766258554880,29167869738655408128,-543843417543282806784,102012098981888,-27577580023947264,881434727528939520,-752305289271739121664,-32087679869288448,-786613277213660282880,17644755631850995187712,-290000038059852300288,-9453460250357727238029312,14681464777952434061312],none⟩,
  ⟨⟨6,8,2,![0,0,1],.fourth 1⟩,![2851836672,-171110200320,680191564638720,3645983717331926016,-33990213596455175424,51006049490944,-6894395005986816,110179340941117440,-47019080579483695104,-8021919967322112,-98326659651707535360,1102797226990687199232,-36250004757481537536,-590841265647357952376832,917591548622027128832],none⟩,
  ⟨⟨5,8,2,![0,-1,1],.fourth 1⟩,![2851836672,-79851426816,169923836264448,455917949817243648,-1896471865988560896,25503024745472,-1685344214378496,12067946134702080,-2932234039218692096,-2005479991830528,-12292837936455272448,62778909088688271360,-4531250594685192192,-36929844728257214619648,57349471788876695552],none⟩,
  ⟨⟨4,8,2,![0,0,1],.fourth 1⟩,![2851836672,-39925713408,42480959066112,56989743727155456,-118529491624285056,12751512372736,-421336053594624,1508493266837760,-183264627451168256,-501369997957632,-1536604742056909056,3923681818043016960,-566406324335649024,-2308115295516075913728,3584341986804793472],none⟩,
  ⟨⟨3,7,1,![-1,1,0],.fourth 1⟩,![178239792,-4990714176,10620239766528,28494871863577728,-118529491624285056,794474166208,-42046766932800,43119431112076032,-328691296974154240,-55014068280384,-170327315542720896,665677746485950464,-127782051837410304,-287661480466105065600,-143806816614393972288],none⟩,
  ⟨⟨2,4,2,![0,0,1],.fourth 1⟩,![178239792,-2495357088,2655059941632,3561858982947216,-7408093226517816,397237083104,-10511691733200,5389928889009504,-20543206060884640,-13753517070096,-21290914442840112,41604859155371904,-15972756479676288,-17978842529131566600,-8987926038399623268],none⟩,
  ⟨⟨1,2,0,![1,0,0],.fourth 1⟩,0,none⟩]

private def row21 : Reject :=
  ⟨(-1,-2,30836),5426432,2,trace21.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row21_checked : row21.check = true :=
  Reject.check_via row21 (by decide +kernel)
    (linearReplay_sound row21.p (by decide +kernel) row21.fault trace21
      (original row21.triple.1 row21.triple.2.1 row21.triple.2.2)
      (7*row21.root) (by decide +kernel))

private def trace22 : List ReplayStep := [
  ⟨⟨1,2,2,![-3,-5,1],.grid 1⟩,0,some ![3,3,2]⟩]

private def row22 : Reject :=
  ⟨(-1,-2,5636),428032,11,trace22.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row22_checked : row22.check = true :=
  Reject.check_via row22 (by decide +kernel)
    (linearReplay_sound row22.p (by decide +kernel) row22.fault trace22
      (original row22.triple.1 row22.triple.2.1 row22.triple.2.2)
      (7*row22.root) (by decide +kernel))

private def trace23 : List ReplayStep := [
  ⟨⟨1,2,2,![-17,-15,1],.grid 1⟩,0,some ![8,8,3]⟩]

private def row23 : Reject :=
  ⟨(-1,-2,10676),1109888,23,trace23.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row23_checked : row23.check = true :=
  Reject.check_via row23 (by decide +kernel)
    (linearReplay_sound row23.p (by decide +kernel) row23.fault trace23
      (original row23.triple.1 row23.triple.2.1 row23.triple.2.2)
      (7*row23.root) (by decide +kernel))

private def trace24 : List ReplayStep := [
  ⟨⟨9,14,2,![0,0,1],.fourth 1⟩,![49152,-11993088,1193705472,-55300521984,997753012224,-34340864,5629280256,-338877480960,7464669937664,8836743168,-866139242496,22772744847360,-999548780544,44146325716992,41430407708672],none⟩,
  ⟨⟨8,14,2,![0,-1,1],.fourth 1⟩,![49152,-5898240,289505280,-6618611712,58977140736,-17170432,1381564416,-40965242880,445711712256,2209185792,-106058219520,1369715146752,-124943597568,2696673558528,2589400481792],none⟩,
  ⟨⟨7,14,2,![-1,-1,1],.fourth 1⟩,![49152,-2850816,68026368,-757137408,3290136576,-8486912,328237056,-4713676800,25003360256,539492352,-12374605824,76742787072,-15072067584,154463404032,154165559296],none⟩,
  ⟨⟨6,14,2,![-1,0,1],.fourth 1⟩,![49152,-1425408,17006592,-94642176,205633536,-4145152,79921152,-572203008,1515388928,128581632,-1465835520,4506071040,-1752293376,8900886528,8726534144],none⟩,
  ⟨⟨5,11,1,![-1,1,0],.fourth 1⟩,![3072,-178176,4251648,-47321088,205633536,-348160,14241792,-214032384,1168961536,14094336,-361771008,2571509760,-242810880,2910216192,1490907136],none⟩,
  ⟨⟨4,10,2,![0,0,1],.fourth 1⟩,![3072,-89088,1062912,-5915136,12852096,-174080,3560448,-26754048,73060096,3523584,-45221376,160719360,-30351360,181888512,93181696],none⟩,
  ⟨⟨3,7,1,![0,1,0],.fourth 1⟩,![192,-11136,265728,-2957568,12852096,-10880,445056,-6688512,36530048,220224,-5652672,40179840,-1896960,22736064,5823856],none⟩,
  ⟨⟨2,4,0,![1,0,0],.fourth 1⟩,![12,-696,16608,-184848,803256,-1360,55632,-836064,4566256,55056,-1413168,10044960,-948480,11368032,5823856],none⟩,
  ⟨⟨1,2,2,![0,0,1],.fourth 1⟩,0,none⟩]

private def row24 : Reject :=
  ⟨(-1,-2,-124),512,2,trace24.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row24_checked : row24.check = true :=
  Reject.check_via row24 (by decide +kernel)
    (linearReplay_sound row24.p (by decide +kernel) row24.fault trace24
      (original row24.triple.1 row24.triple.2.1 row24.triple.2.2)
      (7*row24.root) (by decide +kernel))

private def trace25 : List ReplayStep := [
  ⟨⟨3,4,2,![-4,-3,1],.fourth 5⟩,![3409496832,-231845784576,1160231314948608,7776812630433960960,-81735445099831031040,76245441155072,-11737888381513728,212934205756059648,-110027996443892617216,-13565651443212288,-209757848462665531392,2658438377248874078208,-77370857761465368576,-1574734032960467951222784,2192890436210925961216],none⟩,
  ⟨⟨2,4,2,![-6,-5,1],.grid 1⟩,![3409496832,-23379406848,23617654136832,22706703381626880,-17835236574167040,10903895582720,-216268419784704,335746095218688,-26037836895092736,-248826470430720,-612305111175217152,670536983578312704,-226021598033043456,-656551699169483980800,719780674562338816],some ![6,6,3]⟩,
  ⟨⟨1,2,1,![-1,1,0],.grid 1⟩,0,none⟩]

private def row25 : Reject :=
  ⟨(-1,-2,33716),6203008,7,trace25.map ReplayStep.cut,.value ![1,0,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row25_checked : row25.check = true :=
  Reject.check_via row25 (by decide +kernel)
    (linearReplay_sound row25.p (by decide +kernel) row25.fault trace25
      (original row25.triple.1 row25.triple.2.1 row25.triple.2.2)
      (7*row25.root) (by decide +kernel))

private def trace26 : List ReplayStep := [
  ⟨⟨1,2,2,![-3,-3,1],.grid 1⟩,0,some ![2,2,2]⟩]

private def row26 : Reject :=
  ⟨(-1,-2,17284),2280960,5,trace26.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row26_checked : row26.check = true :=
  Reject.check_via row26 (by decide +kernel)
    (linearReplay_sound row26.p (by decide +kernel) row26.fault trace26
      (original row26.triple.1 row26.triple.2.1 row26.triple.2.2)
      (7*row26.root) (by decide +kernel))

private def trace27 : List ReplayStep := [
  ⟨⟨1,2,2,![-3,-3,1],.grid 1⟩,0,some ![3,3,3]⟩]

private def row27 : Reject :=
  ⟨(-1,-2,2164),103680,5,trace27.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row27_checked : row27.check = true :=
  Reject.check_via row27 (by decide +kernel)
    (linearReplay_sound row27.p (by decide +kernel) row27.fault trace27
      (original row27.triple.1 row27.triple.2.1 row27.triple.2.2)
      (7*row27.root) (by decide +kernel))

private def trace28 : List ReplayStep := [
  ⟨⟨1,2,2,![-3,-3,1],.grid 1⟩,0,some ![2,2,2]⟩]

private def row28 : Reject :=
  ⟨(-1,-2,11524),1244160,5,trace28.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row28_checked : row28.check = true :=
  Reject.check_via row28 (by decide +kernel)
    (linearReplay_sound row28.p (by decide +kernel) row28.fault trace28
      (original row28.triple.1 row28.triple.2.1 row28.triple.2.2)
      (7*row28.root) (by decide +kernel))

private def trace29 : List ReplayStep := [
  ⟨⟨1,2,2,![-3,-3,1],.grid 1⟩,0,some ![3,3,3]⟩]

private def row29 : Reject :=
  ⟨(-1,-2,5044),362880,5,trace29.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row29_checked : row29.check = true :=
  Reject.check_via row29 (by decide +kernel)
    (linearReplay_sound row29.p (by decide +kernel) row29.fault trace29
      (original row29.triple.1 row29.triple.2.1 row29.triple.2.2)
      (7*row29.root) (by decide +kernel))

private def trace30 : List ReplayStep := [
  ⟨⟨1,2,2,![-3,-5,1],.grid 1⟩,0,some ![5,5,7]⟩]

private def row30 : Reject :=
  ⟨(-1,-2,14260),1710720,11,trace30.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row30_checked : row30.check = true :=
  Reject.check_via row30 (by decide +kernel)
    (linearReplay_sound row30.p (by decide +kernel) row30.fault trace30
      (original row30.triple.1 row30.triple.2.1 row30.triple.2.2)
      (7*row30.root) (by decide +kernel))

private def trace31 : List ReplayStep := [
  ⟨⟨4,7,2,![-2,-2,1],.fourth 1⟩,![35831808,-5733089280,7367019724800,11227682045952000,-281672409415680000,183172202496,-69737298001920,2986136882380800,-412878744059904000,-80073198010368,-300506364468264960,9031858056540979200,-106888382721294336,-549636882380787548160,7353196352757301248],none⟩,
  ⟨⟨3,7,2,![0,0,1],.grid 1⟩,![35831808,-1911029760,818557747200,415840075776000,-3477437153280000,61057400832,-7748588666880,110597662310400,-5097268445184000,-8897022001152,-11129865350676480,111504420451123200,-3958828989677568,-6785640523219599360,90780201885892608],some ![2,2,0]⟩,
  ⟨⟨2,4,1,![-1,1,0],.grid 1⟩,![442368,-70778880,90950860800,138613358592000,-3477437153280000,730202112,-226350858240,150901987737600,-6335672352768000,-195395715072,-357820362915840,8371999132876800,-179780945707008,-244141971713556480,-81381859339272192],some ![1,0,0]⟩,
  ⟨⟨1,2,2,![-1,0,1],.grid 1⟩,0,some ![2,0,0]⟩]

private def row31 : Reject :=
  ⟨(-1,-2,3460),207360,3,trace31.map ReplayStep.cut,.value ![1,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row31_checked : row31.check = true :=
  Reject.check_via row31 (by decide +kernel)
    (linearReplay_sound row31.p (by decide +kernel) row31.fault trace31
      (original row31.triple.1 row31.triple.2.1 row31.triple.2.2)
      (7*row31.root) (by decide +kernel))

private def trace32 : List ReplayStep := [
  ⟨⟨2,2,2,![-4,-3,1],.fourth 5⟩,![3121348608,-212251705344,1016729367478272,6518887712459587584,-68517473912999903232,66771889422336,-10282321613684736,186530744040947712,-92274155607627399168,-11882899238289408,-175820791475211337728,2228382155940758028288,-64840925887233785856,-1263067501918988531662848,1838031237247483772928],none⟩,
  ⟨⟨1,2,2,![-6,-5,1],.grid 1⟩,0,some ![6,6,3]⟩]

private def row32 : Reject :=
  ⟨(-1,-2,32260),5806080,7,trace32.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row32_checked : row32.check = true :=
  Reject.check_via row32 (by decide +kernel)
    (linearReplay_sound row32.p (by decide +kernel) row32.fault trace32
      (original row32.triple.1 row32.triple.2.1 row32.triple.2.2)
      (7*row32.root) (by decide +kernel))

private def trace33 : List ReplayStep := [
  ⟨⟨9,14,2,![0,0,1],.fourth 1⟩,![3981312,-971440128,720959864832,492689064001536,-19526120568078336,9109241856,-5965088292864,393451406622720,-33116319305957376,-6721951629312,-13080473365118976,609506581148467200,-4284902774145024,-12452858172143566848,478038311751647232],none⟩,
  ⟨⟨8,14,2,![0,-1,1],.fourth 1⟩,![3981312,-477757440,179517358080,61766010667008,-1189544469479424,4554620928,-1484440141824,47693569720320,-2045551492399104,-1680487907328,-1636739658547200,37276211614482432,-535612846768128,-778571442182356992,29877394484477952],none⟩,
  ⟨⟨7,14,2,![-1,-1,1],.fourth 1⟩,![3981312,-230916096,44526993408,7765453504512,-70474963451904,2285273088,-368040443904,5636821155840,-121075886260224,-416700039168,-205380446552064,2230169245581312,-67370017849344,-48796789181349888,1833756606775296],none⟩,
  ⟨⟨6,14,2,![-1,0,1],.fourth 1⟩,![3981312,-115458048,11131748352,970681688064,-4404685215744,1150599168,-92183298048,715734392832,-7081902047232,-102455083008,-25764652523520,139740662108160,-8524568272896,-3062658618703872,110373261133824],none⟩,
  ⟨⟨5,11,1,![-1,1,0],.fourth 1⟩,![248832,-14432256,2782937088,485340844032,-4404685215744,64696320,-8739975168,906944864256,-12350321455104,-11469164544,-2677642334208,23016711168000,-2037675294720,-352755217686528,-176501955170304],none⟩,
  ⟨⟨4,10,2,![0,0,1],.fourth 1⟩,![248832,-7216128,695734272,60667605504,-275292825984,32348160,-2184993792,113368108032,-771895090944,-2867291136,-334705291776,1438544448000,-254709411840,-22047201105408,-11031372198144],none⟩,
  ⟨⟨3,7,1,![0,1,0],.fourth 1⟩,![15552,-902016,173933568,30333802752,-275292825984,2021760,-273124224,28342027008,-385947545472,-179205696,-41838161472,359636112000,-15919338240,-2755900138176,-689460762384],none⟩,
  ⟨⟨2,4,0,![1,0,0],.fourth 1⟩,![972,-56376,10870848,1895862672,-17205801624,252720,-34140528,3542753376,-48243443184,-44801424,-10459540368,89909028000,-7959669120,-1377950069088,-689460762384],none⟩,
  ⟨⟨1,2,2,![0,0,1],.fourth 1⟩,0,none⟩]

private def row33 : Reject :=
  ⟨(-1,-2,1156),41472,2,trace33.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row33_checked : row33.check = true :=
  Reject.check_via row33 (by decide +kernel)
    (linearReplay_sound row33.p (by decide +kernel) row33.fault trace33
      (original row33.triple.1 row33.triple.2.1 row33.triple.2.2)
      (7*row33.root) (by decide +kernel))

private def trace34 : List ReplayStep := [
  ⟨⟨1,2,2,![-3,-5,1],.grid 1⟩,0,some ![5,5,7]⟩]

private def row34 : Reject :=
  ⟨(-1,-2,20596),2965248,11,trace34.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row34_checked : row34.check = true :=
  Reject.check_via row34 (by decide +kernel)
    (linearReplay_sound row34.p (by decide +kernel) row34.fault trace34
      (original row34.triple.1 row34.triple.2.1 row34.triple.2.2)
      (7*row34.root) (by decide +kernel))

private def trace35 : List ReplayStep := [
  ⟨⟨4,7,2,![-2,-2,1],.fourth 1⟩,![559872,-89579520,22932357120,3171544989696,-87674987741184,228427776,-146802917376,6363729100800,-191599843737600,-158183995392,-85639669383168,2651590483771392,-22864222937088,-22339231625576448,1989647287824384],none⟩,
  ⟨⟨3,7,2,![0,0,1],.grid 1⟩,![559872,-29859840,2548039680,117464629248,-1082407256064,76142592,-16311435264,235693670400,-2365430169600,-17575999488,-3171839606784,32735684984832,-846823071744,-275792983031808,24563546763264],some ![2,2,0]⟩,
  ⟨⟨2,4,1,![-1,1,0],.grid 1⟩,![6912,-1105920,283115520,39154876416,-1082407256064,571392,-415383552,65343062016,-2231686397952,-386906112,-86965125120,2127216771072,-45253140480,-8212871577600,-2740019613696],some ![2,0,0]⟩,
  ⟨⟨1,2,2,![-1,0,1],.grid 1⟩,0,some ![2,0,0]⟩]

private def row35 : Reject :=
  ⟨(-1,-2,436),10368,3,trace35.map ReplayStep.cut,.value ![1,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row35_checked : row35.check = true :=
  Reject.check_via row35 (by decide +kernel)
    (linearReplay_sound row35.p (by decide +kernel) row35.fault trace35
      (original row35.triple.1 row35.triple.2.1 row35.triple.2.2)
      (7*row35.root) (by decide +kernel))

private def trace36 : List ReplayStep := [
  ⟨⟨2,2,2,![-4,-3,1],.fourth 3⟩,![246903552,-16789441536,23182762111488,41162826894013440,-433787323247873280,1465619484672,-229478086914048,4165081201225728,-598866512951218176,-264498886729728,-1107331048290926592,14055460150881558528,-403933452584288256,-2249911546753128136704,11550794014846550016],none⟩,
  ⟨⟨1,2,2,![-6,-5,1],.grid 1⟩,0,some ![3,3,5]⟩]

private def row36 : Reject :=
  ⟨(-1,-2,9076),870912,7,trace36.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row36_checked : row36.check = true :=
  Reject.check_via row36 (by decide +kernel)
    (linearReplay_sound row36.p (by decide +kernel) row36.fault trace36
      (original row36.triple.1 row36.triple.2.1 row36.triple.2.2)
      (7*row36.root) (by decide +kernel))

private def trace37 : List ReplayStep := [
  ⟨⟨2,2,2,![-4,-3,1],.fourth 5⟩,![1755758592,-119391584256,430325896347648,2065102011231436800,-21712841904923688960,28120229609472,-4339645304537088,78730434544140288,-29337711749512298496,-5013435221803008,-55678300039667515392,705814654634183098368,-20504342368056508416,-300208176689193097887744,581895145500406972416],none⟩,
  ⟨⟨1,2,2,![-6,-5,1],.grid 1⟩,0,some ![6,6,3]⟩]

private def row37 : Reject :=
  ⟨(-1,-2,24196),3773952,7,trace37.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row37_checked : row37.check = true :=
  Reject.check_via row37 (by decide +kernel)
    (linearReplay_sound row37.p (by decide +kernel) row37.fault trace37
      (original row37.triple.1 row37.triple.2.1 row37.triple.2.2)
      (7*row37.root) (by decide +kernel))

private def trace38 : List ReplayStep := [
  ⟨⟨1,2,2,![-3,-3,1],.grid 1⟩,0,some ![2,2,2]⟩]

private def row38 : Reject :=
  ⟨(-1,-2,-76),640,5,trace38.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row38_checked : row38.check = true :=
  Reject.check_via row38 (by decide +kernel)
    (linearReplay_sound row38.p (by decide +kernel) row38.fault trace38
      (original row38.triple.1 row38.triple.2.1 row38.triple.2.2)
      (7*row38.root) (by decide +kernel))

private def trace39 : List ReplayStep := [
  ⟨⟨1,2,2,![-3,-3,1],.grid 1⟩,0,some ![3,3,3]⟩]

private def row39 : Reject :=
  ⟨(-1,-2,29444),5063680,5,trace39.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row39_checked : row39.check = true :=
  Reject.check_via row39 (by decide +kernel)
    (linearReplay_sound row39.p (by decide +kernel) row39.fault trace39
      (original row39.triple.1 row39.triple.2.1 row39.triple.2.2)
      (7*row39.root) (by decide +kernel))

private def trace40 : List ReplayStep := [
  ⟨⟨1,2,2,![-3,-3,1],.grid 1⟩,0,some ![3,3,3]⟩]

private def row40 : Reject :=
  ⟨(-1,-2,22964),3489920,5,trace40.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row40_checked : row40.check = true :=
  Reject.check_via row40 (by decide +kernel)
    (linearReplay_sound row40.p (by decide +kernel) row40.fault trace40
      (original row40.triple.1 row40.triple.2.1 row40.triple.2.2)
      (7*row40.root) (by decide +kernel))

private def trace41 : List ReplayStep := [
  ⟨⟨1,2,2,![-16,-4,1],.grid 1⟩,0,some ![14,14,8]⟩]

private def row41 : Reject :=
  ⟨(-1,-2,6260),500480,17,trace41.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row41_checked : row41.check = true :=
  Reject.check_via row41 (by decide +kernel)
    (linearReplay_sound row41.p (by decide +kernel) row41.fault trace41
      (original row41.triple.1 row41.triple.2.1 row41.triple.2.2)
      (7*row41.root) (by decide +kernel))

private def trace42 : List ReplayStep := [
  ⟨⟨1,2,2,![-3,-5,1],.grid 1⟩,0,some ![3,3,2]⟩]

private def row42 : Reject :=
  ⟨(-1,-2,9860),985600,11,trace42.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row42_checked : row42.check = true :=
  Reject.check_via row42 (by decide +kernel)
    (linearReplay_sound row42.p (by decide +kernel) row42.fault trace42
      (original row42.triple.1 row42.triple.2.1 row42.triple.2.2)
      (7*row42.root) (by decide +kernel))

private def trace43 : List ReplayStep := [
  ⟨⟨1,2,2,![0,-12,1],.grid 1⟩,0,some ![7,7,6]⟩]

private def row43 : Reject :=
  ⟨(-1,-2,3956),252928,13,trace43.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row43_checked : row43.check = true :=
  Reject.check_via row43 (by decide +kernel)
    (linearReplay_sound row43.p (by decide +kernel) row43.fault trace43
      (original row43.triple.1 row43.triple.2.1 row43.triple.2.2)
      (7*row43.root) (by decide +kernel))

private def trace44 : List ReplayStep := [
  ⟨⟨1,2,2,![0,-12,1],.grid 1⟩,0,some ![5,5,8]⟩]

private def row44 : Reject :=
  ⟨(-1,-2,13316),1544192,13,trace44.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row44_checked : row44.check = true :=
  Reject.check_via row44 (by decide +kernel)
    (linearReplay_sound row44.p (by decide +kernel) row44.fault trace44
      (original row44.triple.1 row44.triple.2.1 row44.triple.2.2)
      (7*row44.root) (by decide +kernel))

private def trace46 : List ReplayStep := [
  ⟨⟨2,2,2,![-4,-3,1],.fourth 6⟩,![9633792,-655097856,203215208448,65686083993600,-703569846927360,10430185472,-1800208908288,32767069913088,-1099057878532096,-2044521873408,-1748438605627392,22369286454509568,-599565287817216,-723925912931794944,18017296807100416],none⟩,
  ⟨⟨1,2,2,![-6,-5,1],.grid 1⟩,0,some ![5,5,6]⟩]

private def row46 : Reject :=
  ⟨(-1,-2,1796),78848,7,trace46.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row46_checked : row46.check = true :=
  Reject.check_via row46 (by decide +kernel)
    (linearReplay_sound row46.p (by decide +kernel) row46.fault trace46
      (original row46.triple.1 row46.triple.2.1 row46.triple.2.2)
      (7*row46.root) (by decide +kernel))

private def trace47 : List ReplayStep := [
  ⟨⟨1,2,2,![-3,-3,1],.grid 1⟩,0,some ![2,2,2]⟩]

private def row47 : Reject :=
  ⟨(-1,-2,8324),765440,5,trace47.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row47_checked : row47.check = true :=
  Reject.check_via row47 (by decide +kernel)
    (linearReplay_sound row47.p (by decide +kernel) row47.fault trace47
      (original row47.triple.1 row47.triple.2.1 row47.triple.2.2)
      (7*row47.root) (by decide +kernel))

private def trace48 : List ReplayStep := [
  ⟨⟨1,2,2,![-3,-3,1],.grid 1⟩,0,some ![3,3,3]⟩]

private def row48 : Reject :=
  ⟨(-1,-2,2564),133120,5,trace48.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row48_checked : row48.check = true :=
  Reject.check_via row48 (by decide +kernel)
    (linearReplay_sound row48.p (by decide +kernel) row48.fault trace48
      (original row48.triple.1 row48.triple.2.1 row48.triple.2.2)
      (7*row48.root) (by decide +kernel))

private def trace49 : List ReplayStep := [
  ⟨⟨1,2,2,![-5,0,1],.grid 1⟩,0,some ![14,14,13]⟩]

private def row49 : Reject :=
  ⟨(-1,-2,7604),668800,19,trace49.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row49_checked : row49.check = true :=
  Reject.check_via row49 (by decide +kernel)
    (linearReplay_sound row49.p (by decide +kernel) row49.fault trace49
      (original row49.triple.1 row49.triple.2.1 row49.triple.2.2)
      (7*row49.root) (by decide +kernel))

private def trace50 : List ReplayStep := [
  ⟨⟨1,2,2,![-3,-3,1],.grid 1⟩,0,some ![3,3,3]⟩]

private def row50 : Reject :=
  ⟨(-1,-2,16244),2078720,5,trace50.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row50_checked : row50.check = true :=
  Reject.check_via row50 (by decide +kernel)
    (linearReplay_sound row50.p (by decide +kernel) row50.fault trace50
      (original row50.triple.1 row50.triple.2.1 row50.triple.2.2)
      (7*row50.root) (by decide +kernel))

private def trace51 : List ReplayStep := [
  ⟨⟨9,8,2,![0,0,1],.fourth 1⟩,![1944023808,-474341809152,6139860937425408,108503006238410769408,-4156044785879079689472,114692220608512,-62444595272196096,4094434576980320256,-5615112625386579484672,-72240049122803712,-2925641494819399335936,134202061300213195112448,-1077598554812255305728,-58088995192720266918100992,109194341018071165042688],none⟩,
  ⟨⟨8,8,2,![0,-1,1],.fourth 1⟩,![1944023808,-233282856960,1534612394035200,13564410568129536000,-252970977515758080000,57346110304256,-15525129652592640,496236182887219200,-350692532544540672000,-18060012280700928,-365723246864705617920,8204771722834042060800,-134699819351531913216,-3630629549454692448337920,6824646313629447815168],none⟩,
  ⟨⟨7,8,2,![0,0,1],.fourth 1⟩,![1944023808,-116641428480,383653098508800,1695551321016192000,-15810686094734880000,28673055152128,-3881282413148160,62029522860902400,-21918283284033792000,-4515003070175232,-45715405858088202240,512798232677127628800,-16837477418941489152,-226914346840918278021120,426540394601840488448],none⟩,
  ⟨⟨6,8,2,![0,-1,1],.fourth 1⟩,![1944023808,-54432666624,95828709591552,212039785633127424,-882171952207348992,14336527576064,-948815811922944,6794122150007808,-1366256648158180352,-1128750767543808,-5715554483028569088,29192394488498078208,-2104684677367686144,-14183199019896076219392,26658774662615030528],none⟩,
  ⟨⟨5,8,2,![-1,-1,1],.fourth 1⟩,![1944023808,-23328285696,23919268933632,26528910941300736,-41877274397079552,7172151835648,-226486549727232,641356782544896,-71760357360132096,-271432380168192,-714952967123970048,1467546651992911872,-263362395192993792,-886938901400680833024,1534560973309462528],none⟩,
  ⟨⟨4,8,2,![0,0,1],.fourth 1⟩,![1944023808,-11664142848,5979817233408,3316113867662592,-2617329649817472,3586075917824,-56621637431808,80169597818112,-4485022335008256,-67858095042048,-89369120890496256,91721665749556992,-32920299399124224,-55433681337542552064,95910060831841408],none⟩,
  ⟨⟨3,7,1,![-1,1,0],.fourth 1⟩,![121501488,-1458017856,1494954308352,1658056933831296,-2617329649817472,223400735936,-5582750370624,2507127800201472,-7477170467139072,-7406244702528,-9907555011484032,15640655211406848,-7430821051508736,-6909270298955966592,-3453321997684123712],none⟩,
  ⟨⟨2,4,2,![0,0,1],.fourth 1⟩,![121501488,-729008928,373738577088,207257116728912,-163583103113592,111700367968,-1395687592656,313390975025184,-467323154196192,-1851561175632,-1238444376435504,977540950712928,-928852631438592,-431829393684747912,-215832624855257732],none⟩,
  ⟨⟨1,2,0,![1,0,0],.fourth 1⟩,0,none⟩]

private def row51 : Reject :=
  ⟨(-1,-2,25460),4072960,2,trace51.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row51_checked : row51.check = true :=
  Reject.check_via row51 (by decide +kernel)
    (linearReplay_sound row51.p (by decide +kernel) row51.fault trace51
      (original row51.triple.1 row51.triple.2.1 row51.triple.2.2)
      (7*row51.root) (by decide +kernel))

private def trace52 : List ReplayStep := [
  ⟨⟨10,16,2,![0,0,1],.fourth 1⟩,![196608,-47972352,14023262208,1343634014208,-64608369180672,38797312,-72609693696,4880052781056,-173879351836672,-74841587712,-39593192718336,1915221374926848,-8272559996928,-10083496982740992,1346676995391488],none⟩,
  ⟨⟨9,16,2,![0,-1,1],.fourth 1⟩,![196608,-23592960,3470131200,171442176000,-3953172480000,19398656,-18123325440,591868723200,-10566991872000,-18710396928,-4967859486720,117222083788800,-1034069999616,-630735596421120,84167312211968],none⟩,
  ⟨⟨8,16,2,![-1,-1,1],.fourth 1⟩,![196608,-11403264,850132992,22289055744,-236142723072,10092544,-4533387264,70310166528,-613432164352,-4662755328,-630184869888,7049662169088,-133928976384,-39799564664832,5194659463168],none⟩,
  ⟨⟨7,16,2,![-1,0,1],.fourth 1⟩,![196608,-5701632,212533248,2786131968,-14758920192,5439488,-1141899264,9001304064,-36946444288,-1157824512,-79910731776,445051404288,-17902927872,-2527143395328,316004876288],none⟩,
  ⟨⟨6,14,1,![-1,1,0],.fourth 1⟩,![12288,-712704,53133312,1393065984,-14758920192,-16384,-89604096,4339924992,-47991062528,-130449408,-6693715968,61414637568,-5376638976,-225864450048,-113612029952],none⟩,
  ⟨⟨5,12,2,![0,0,1],.fourth 1⟩,![12288,-356352,13283328,174133248,-922432512,-8192,-22401024,542490624,-2999441408,-32612352,-836714496,3838414848,-672079872,-14116528128,-7100751872],none⟩,
  ⟨⟨4,10,1,![0,1,0],.fourth 1⟩,![768,-44544,3320832,87066624,-922432512,-512,-2800128,135622656,-1499720704,-2038272,-104589312,959603712,-42004992,-1764566016,-443796992],none⟩,
  ⟨⟨3,8,2,![0,0,1],.fourth 1⟩,![768,-22272,830208,10883328,-57652032,-256,-700032,16952832,-93732544,-509568,-13073664,59975232,-5250624,-110285376,-27737312],none⟩,
  ⟨⟨2,5,0,![1,0,0],.fourth 1⟩,![48,-1392,51888,680208,-3603252,-32,-87504,2119104,-11716568,-127392,-3268416,14993808,-2625312,-55142688,-27737312],none⟩,
  ⟨⟨1,2,1,![0,1,0],.fourth 1⟩,0,none⟩]

private def row52 : Reject :=
  ⟨(-1,-2,260),5120,2,trace52.map ReplayStep.cut,.additive ![0,0,1]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row52_checked : row52.check = true :=
  Reject.check_via row52 (by decide +kernel)
    (linearReplay_sound row52.p (by decide +kernel) row52.fault trace52
      (original row52.triple.1 row52.triple.2.1 row52.triple.2.2)
      (7*row52.root) (by decide +kernel))

private def trace53 : List ReplayStep := [
  ⟨⟨1,2,2,![-3,-5,1],.grid 1⟩,0,some ![9,9,6]⟩]

private def row53 : Reject :=
  ⟨(-1,-2,26756),4387328,11,trace53.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row53_checked : row53.check = true :=
  Reject.check_via row53 (by decide +kernel)
    (linearReplay_sound row53.p (by decide +kernel) row53.fault trace53
      (original row53.triple.1 row53.triple.2.1 row53.triple.2.2)
      (7*row53.root) (by decide +kernel))

private def trace54 : List ReplayStep := [
  ⟨⟨1,2,2,![-16,-4,1],.grid 1⟩,0,some ![12,12,2]⟩]

private def row54 : Reject :=
  ⟨(-1,-2,15236),1888768,17,trace54.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row54_checked : row54.check = true :=
  Reject.check_via row54 (by decide +kernel)
    (linearReplay_sound row54.p (by decide +kernel) row54.fault trace54
      (original row54.triple.1 row54.triple.2.1 row54.triple.2.2)
      (7*row54.root) (by decide +kernel))

private def trace55 : List ReplayStep := [
  ⟨⟨2,2,2,![-4,-3,1],.fourth 5⟩,![37632,-2558976,161591808,917468160,-20806544640,-1404928,-583446528,11036110848,-81150447616,-526245888,-47155003392,637115179008,-4364107776,-1884629827584,400826761216],none⟩,
  ⟨⟨1,2,2,![-6,-5,1],.grid 1⟩,0,some ![6,6,3]⟩]

private def row55 : Reject :=
  ⟨(-1,-2,116),1792,7,trace55.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row55_checked : row55.check = true :=
  Reject.check_via row55 (by decide +kernel)
    (linearReplay_sound row55.p (by decide +kernel) row55.fault trace55
      (original row55.triple.1 row55.triple.2.1 row55.triple.2.2)
      (7*row55.root) (by decide +kernel))

private def trace58 : List ReplayStep := [
  ⟨⟨1,2,2,![-1,-4,1],.grid 1⟩,0,some ![5,12,2]⟩]

private def row58 : Reject :=
  ⟨(-1,2,7884),694144,17,trace58.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row58_checked : row58.check = true :=
  Reject.check_via row58 (by decide +kernel)
    (linearReplay_sound row58.p (by decide +kernel) row58.fault trace58
      (original row58.triple.1 row58.triple.2.1 row58.triple.2.2)
      (7*row58.root) (by decide +kernel))

private def trace59 : List ReplayStep := [
  ⟨⟨11,8,2,![0,0,1],.fourth 1⟩,![819524352,-199963941888,-1626521454755328,19064014210223932416,-727660481489137310976,31933039550464,-17028509694713856,1115716581052047360,950124793395152347136,19763308350701568,-515857559020336644096,23613239822581423964160,192690848043794694144,-6602510320658523728904192,19303221912006921551872],none⟩,
  ⟨⟨10,8,2,![0,-1,1],.fourth 1⟩,![819524352,-98342922240,-406779107358720,2382595071337586688,-44287380874969534464,15966519775232,-4233177644015616,135219420097658880,59451469587471826944,4940827087675392,-64477254050454405120,1443587626679339876352,24086356005474336768,-412644851863154995888128,1206451369500432596992],none⟩,
  ⟨⟨9,8,2,![0,0,1],.fourth 1⟩,![819524352,-49171461120,-101694776839680,297824383917198336,-2767961304685595904,7983259887616,-1058294411003904,16902427512207360,3715716849216989184,1235206771918848,-8059656756306800640,90224226667458742272,3010794500684292096,-25790303241447187243008,75403210593777037312],none⟩,
  ⟨⟨8,8,2,![0,-1,1],.fourth 1⟩,![819524352,-22946681856,-25459343519232,37202606265904128,-154389916493573376,3991629943808,-258586157835264,1851223558732800,233223060348630016,308801692979712,-1007148292845370368,5135362819870241280,376349312585536512,-1611705777934156434432,4712700662111064832],none⟩,
  ⟨⟨7,8,2,![-1,-1,1],.fourth 1⟩,![819524352,-9834292224,-6380816604672,4643952752114688,-7325799481146624,1997454020608,-61667568439296,161872450007040,16998206962274304,80195374989312,-125877996375146496,258115239474020352,47122361767428096,-100771012871372931072,318085173052440576],none⟩,
  ⟨⟨6,8,2,![0,-1,1],.fourth 1⟩,![819524352,-3278097408,-1601350583808,578895611765760,-168014785025280,998727010304,-13918801594368,5566209398784,1068775581116416,20048843747328,-15714700703145984,8269839904616448,5890295220928512,-6295243156850343936,19880323315777536],none⟩,
  ⟨⟨5,8,2,![0,-1,1],.fourth 1⟩,![819524352,0,-401566932480,71960794300416,25579813598976,499363505152,-2730655140864,-2409401594880,66338857245696,5012210936832,-1959325376956416,-464050747173888,736286902616064,-393084553851838464,1242520207236096],none⟩,
  ⟨⟨4,8,2,![0,-1,1],.fourth 1⟩,![819524352,1639048704,-99162446592,8895117316608,6071241280704,249681752576,-308141156352,-796577670144,3856135250944,1253052734208,-243662619385344,-151147744574592,92035862827008,-24521766684326400,77657512952256],none⟩,
  ⟨⟨3,6,1,![-1,1,0],.fourth 1⟩,![51220272,204881088,-24790611648,4447558658304,6071241280704,15707550080,-63308256192,6472193569920,14070550186880,52859320704,-27321302846976,-25787972784384,-8970513556992,-3098526100324992,-1536583096213568],none⟩,
  ⟨⟨2,4,2,![0,0,1],.fourth 1⟩,![51220272,102440544,-6197652912,555944832288,379452580044,7853775040,-15827064048,809024196240,879409386680,13214830176,-3415162855872,-1611748299024,-1121314194624,-193657881270312,-96036443513348],none⟩,
  ⟨⟨1,2,1,![-1,1,0],.fourth 1⟩,0,none⟩]

private def row59 : Reject :=
  ⟨(-1,2,16524),2115584,2,trace59.map ReplayStep.cut,.value ![1,0,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row59_checked : row59.check = true :=
  Reject.check_via row59 (by decide +kernel)
    (linearReplay_sound row59.p (by decide +kernel) row59.fault trace59
      (original row59.triple.1 row59.triple.2.1 row59.triple.2.2)
      (7*row59.root) (by decide +kernel))

private def trace60 : List ReplayStep := [
  ⟨⟨9,8,2,![0,0,1],.fourth 1⟩,![1988260608,-485135588352,-6190795360353792,112493407392060638208,-4297018984435723836672,120228793458688,-64401129016418304,4220275540482514944,5653370660264109596672,74691666055692288,-3041547350304476430336,139290076315370293198848,1132669878314614652928,-60730864024983179855659008,113749863579645654335488],none⟩,
  ⟨⟨8,8,2,![0,-1,1],.fourth 1⟩,![1988260608,-238591272960,-1548059709388800,14060128044235776000,-261533235520135680000,60114396729344,-16010110659010560,511479246103756800,353595415931523072000,18672916513923072,-380174745871545630720,8515537728545742028800,141583734789326831616,-3795608209694054077562880,7109366473727853395968],none⟩,
  ⟨⟨7,8,2,![0,0,1],.fourth 1⟩,![1988260608,-119295636480,-387014927347200,1757516005529472000,-16345827220008480000,30057198364672,-4002527664752640,63934905762969600,22099713495720192000,4668229128480768,-47521843233943203840,532221108034108876800,17697966848665853952,-237225513105878379847680,444335404607990837248],none⟩,
  ⟨⟨6,8,2,![0,-1,1],.fourth 1⟩,![1988260608,-55671297024,-96840221173248,219592703217613824,-911793646669608192,15028599182336,-978089017414656,7002502753569792,1384979745688548352,1167057282120192,-5939063346960780288,30293995814330884608,2212245856083231744,-14825488446189357124608,27770962787999427328],none⟩,
  ⟨⟨5,8,2,![-1,-1,1],.fourth 1⟩,![1988260608,-23859127296,-24248826375168,27424857964302336,-43268614834762752,7518276112384,-233286593657856,612177488160768,100651128233644032,303038752307712,-742324422748879872,1522568371241438208,276828133049757696,-926825866413538034688,1874024420747013888],none⟩,
  ⟨⟨4,8,2,![-1,0,1],.fourth 1⟩,![1988260608,-11929563648,-6062206593792,3428107245537792,-2704288427172672,3763114577408,-58339542759936,70459979426304,8004749137371648,81401377552128,-92848883439197184,95197268743951488,34682096666969088,-57973026509171231232,134447694550840768],none⟩,
  ⟨⟨3,6,1,![-1,1,0],.fourth 1⟩,![124266288,-1491195456,-1515551648448,1714053622768896,-2704288427172672,234449063360,-8807994493440,2588695429009920,-1406202285659520,1062476762400,-10302955217966400,25746446398257600,-3416763721704000,-7221179359747488000,-3608630067822890000],none⟩,
  ⟨⟨2,4,2,![-1,0,1],.fourth 1⟩,![124266288,-745597728,-378887912112,214256702846112,-169018026698292,117473064256,-2203117019952,323208040714128,19240708569336,441642387552,-1290071960067456,1770851642226192,-426741865490496,-451968195278196456,-225752845905906372],none⟩,
  ⟨⟨1,2,1,![-1,1,0],.fourth 1⟩,0,none⟩]

private def row60 : Reject :=
  ⟨(-1,2,25740),4119040,2,trace60.map ReplayStep.cut,.value ![1,0,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row60_checked : row60.check = true :=
  Reject.check_via row60 (by decide +kernel)
    (linearReplay_sound row60.p (by decide +kernel) row60.fault trace60
      (original row60.triple.1 row60.triple.2.1 row60.triple.2.2)
      (7*row60.root) (by decide +kernel))

private def trace61 : List ReplayStep := [
  ⟨⟨1,2,2,![-1,-4,1],.grid 1⟩,0,some ![10,7,4]⟩]

private def row61 : Reject :=
  ⟨(-1,2,540),10880,17,trace61.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row61_checked : row61.check = true :=
  Reject.check_via row61 (by decide +kernel)
    (linearReplay_sound row61.p (by decide +kernel) row61.fault trace61
      (original row61.triple.1 row61.triple.2.1 row61.triple.2.2)
      (7*row61.root) (by decide +kernel))

private def trace62 : List ReplayStep := [
  ⟨⟨1,2,2,![-2,-3,1],.grid 1⟩,0,some ![2,3,3]⟩]

private def row62 : Reject :=
  ⟨(-1,2,27036),4434560,5,trace62.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row62_checked : row62.check = true :=
  Reject.check_via row62 (by decide +kernel)
    (linearReplay_sound row62.p (by decide +kernel) row62.fault trace62
      (original row62.triple.1 row62.triple.2.1 row62.triple.2.2)
      (7*row62.root) (by decide +kernel))

private def trace63 : List ReplayStep := [
  ⟨⟨2,4,2,![-2,-3,1],.grid 1⟩,![480000,-45696000,-777100800,261395635200,-3748003257600,256768000,-34710681600,859447142400,-664021657600,44603443200,-9208199884800,152423290521600,4887530496000,-944894847590400,149681815040000],some ![3,2,2]⟩,
  ⟨⟨1,2,1,![-4,1,0],.grid 1⟩,0,some ![1,4,3]⟩]

private def row63 : Reject :=
  ⟨(-1,2,396),6400,5,trace63.map ReplayStep.cut,.value ![1,0,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row63_checked : row63.check = true :=
  Reject.check_via row63 (by decide +kernel)
    (linearReplay_sound row63.p (by decide +kernel) row63.fault trace63
      (original row63.triple.1 row63.triple.2.1 row63.triple.2.2)
      (7*row63.root) (by decide +kernel))

private def trace64 : List ReplayStep := [
  ⟨⟨1,2,2,![-2,-3,1],.grid 1⟩,0,some ![3,2,2]⟩]

private def row64 : Reject :=
  ⟨(-1,2,15516),1924480,5,trace64.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row64_checked : row64.check = true :=
  Reject.check_via row64 (by decide +kernel)
    (linearReplay_sound row64.p (by decide +kernel) row64.fault trace64
      (original row64.triple.1 row64.triple.2.1 row64.triple.2.2)
      (7*row64.root) (by decide +kernel))

private def trace65 : List ReplayStep := [
  ⟨⟨1,2,2,![0,-12,1],.grid 1⟩,0,some ![2,11,2]⟩]

private def row65 : Reject :=
  ⟨(-1,2,22044),3263104,13,trace65.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row65_checked : row65.check = true :=
  Reject.check_via row65 (by decide +kernel)
    (linearReplay_sound row65.p (by decide +kernel) row65.fault trace65
      (original row65.triple.1 row65.triple.2.1 row65.triple.2.2)
      (7*row65.root) (by decide +kernel))

private def trace66 : List ReplayStep := [
  ⟨⟨9,8,2,![0,0,1],.fourth 1⟩,![4092672,-998611968,-422011780608,426911314707456,-15929416690212096,12790964224,-5831762927616,379763946086400,14398787859439616,6947981918208,-12068191451283456,542231454993776640,5039628030050304,-10288221910964109312,461155721509076992],none⟩,
  ⟨⟨8,8,2,![0,-1,1],.fourth 1⟩,![4092672,-491120640,-106245765120,53258038960128,-968933023862784,6395482112,-1448347508736,46017349140480,923295802097664,1736995479552,-1506786935930880,33135638220275712,629953503756288,-642698892683378688,28822232594317312],none⟩,
  ⟨⟨7,8,2,![0,0,1],.fourth 1⟩,![4092672,-245560320,-26561441280,6657254870016,-60558313991424,3197741056,-362086877184,5752168642560,57705987631104,434248869888,-188348366991360,2070977388767232,78744187969536,-40168680792711168,1801389537144832],none⟩,
  ⟨⟨6,8,2,![0,-1,1],.fourth 1⟩,![4092672,-114594816,-6818391552,825426459648,-3370491376896,1598870528,-88123413504,629698513920,3943704196096,108562217472,-23434983656448,117691454415360,9843023496192,-2505621037796352,112586846071552],none⟩,
  ⟨⟨5,8,2,![-1,-1,1],.fourth 1⟩,![4092672,-49112064,-1784404992,101432782848,-159499613184,807620608,-20905368576,55496632320,331146276864,28345846272,-2923100937216,5926008978432,1258120114176,-157442456159232,7658752171776],none⟩,
  ⟨⟨4,8,2,![-1,0,1],.fourth 1⟩,![4092672,-24556032,-446101248,12679097856,-9968725824,411995648,-5263176192,6490977792,27036191232,7698316032,-370632376320,373732575360,164656379904,-10024156973568,559126865344],none⟩,
  ⟨⟨3,6,1,![-1,1,0],.fourth 1⟩,![255792,-3069504,-111525312,6339548928,-9968725824,24214976,-769422336,11132067840,-6419356032,124314912,-39951640896,98757198528,-11675370048,-1154432269056,-567139379216],none⟩,
  ⟨⟨2,4,2,![-1,0,1],.fourth 1⟩,![255792,-1534752,-27881328,792443616,-623045364,12619072,-194657712,1363627152,-4987944,49623648,-5187461760,6861108816,-1419134016,-74697275112,-36166622724],none⟩,
  ⟨⟨1,2,1,![-1,1,0],.fourth 1⟩,0,none⟩]

private def row66 : Reject :=
  ⟨(-1,2,1164),37376,2,trace66.map ReplayStep.cut,.value ![1,0,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row66_checked : row66.check = true :=
  Reject.check_via row66 (by decide +kernel)
    (linearReplay_sound row66.p (by decide +kernel) row66.fault trace66
      (original row66.triple.1 row66.triple.2.1 row66.triple.2.2)
      (7*row66.root) (by decide +kernel))

private def trace69 : List ReplayStep := [
  ⟨⟨1,2,2,![-2,-3,1],.grid 1⟩,0,some ![2,3,3]⟩]

private def row69 : Reject :=
  ⟨(-1,2,10956),1139840,5,trace69.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row69_checked : row69.check = true :=
  Reject.check_via row69 (by decide +kernel)
    (linearReplay_sound row69.p (by decide +kernel) row69.fault trace69
      (original row69.triple.1 row69.triple.2.1 row69.triple.2.2)
      (7*row69.root) (by decide +kernel))

private def trace70 : List ReplayStep := [
  ⟨⟨1,2,2,![-2,-3,1],.grid 1⟩,0,some ![3,2,2]⟩]

private def row70 : Reject :=
  ⟨(-1,2,31116),5477120,5,trace70.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row70_checked : row70.check = true :=
  Reject.check_via row70 (by decide +kernel)
    (linearReplay_sound row70.p (by decide +kernel) row70.fault trace70
      (original row70.triple.1 row70.triple.2.1 row70.triple.2.2)
      (7*row70.root) (by decide +kernel))

private def trace71 : List ReplayStep := [
  ⟨⟨1,2,2,![-2,-3,1],.grid 1⟩,0,some ![3,2,2]⟩]

private def row71 : Reject :=
  ⟨(-1,2,5916),449920,5,trace71.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row71_checked : row71.check = true :=
  Reject.check_via row71 (by decide +kernel)
    (linearReplay_sound row71.p (by decide +kernel) row71.fault trace71
      (original row71.triple.1 row71.triple.2.1 row71.triple.2.2)
      (7*row71.root) (by decide +kernel))

private def trace72 : List ReplayStep := [
  ⟨⟨1,2,2,![-2,-3,1],.grid 1⟩,0,some ![2,3,3]⟩]

private def row72 : Reject :=
  ⟨(-1,2,156),640,5,trace72.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row72_checked : row72.check = true :=
  Reject.check_via row72 (by decide +kernel)
    (linearReplay_sound row72.p (by decide +kernel) row72.fault trace72
      (original row72.triple.1 row72.triple.2.1 row72.triple.2.2)
      (7*row72.root) (by decide +kernel))

private def trace73 : List ReplayStep := [
  ⟨⟨1,2,2,![-1,-4,1],.grid 1⟩,0,some ![3,14,8]⟩]

private def row73 : Reject :=
  ⟨(-1,2,33996),6256000,17,trace73.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row73_checked : row73.check = true :=
  Reject.check_via row73 (by decide +kernel)
    (linearReplay_sound row73.p (by decide +kernel) row73.fault trace73
      (original row73.triple.1 row73.triple.2.1 row73.triple.2.2)
      (7*row73.root) (by decide +kernel))

private def trace74 : List ReplayStep := [
  ⟨⟨1,2,2,![-1,-4,1],.grid 1⟩,0,some ![7,10,13]⟩]

private def row74 : Reject :=
  ⟨(-1,2,2444),117504,17,trace74.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row74_checked : row74.check = true :=
  Reject.check_via row74 (by decide +kernel)
    (linearReplay_sound row74.p (by decide +kernel) row74.fault trace74
      (original row74.triple.1 row74.triple.2.1 row74.triple.2.2)
      (7*row74.root) (by decide +kernel))

private def trace80 : List ReplayStep := [
  ⟨⟨1,2,2,![0,-12,1],.grid 1⟩,0,some ![5,8,5]⟩]

private def row80 : Reject :=
  ⟨(-1,2,3740),224640,13,trace80.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row80_checked : row80.check = true :=
  Reject.check_via row80 (by decide +kernel)
    (linearReplay_sound row80.p (by decide +kernel) row80.fault trace80
      (original row80.triple.1 row80.triple.2.1 row80.triple.2.2)
      (7*row80.root) (by decide +kernel))

private def trace82 : List ReplayStep := [
  ⟨⟨1,2,2,![-2,-3,1],.grid 1⟩,0,some ![2,3,3]⟩]

private def row82 : Reject :=
  ⟨(-1,2,1436),51840,5,trace82.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row82_checked : row82.check = true :=
  Reject.check_via row82 (by decide +kernel)
    (linearReplay_sound row82.p (by decide +kernel) row82.fault trace82
      (original row82.triple.1 row82.triple.2.1 row82.triple.2.2)
      (7*row82.root) (by decide +kernel))

private def trace83 : List ReplayStep := [
  ⟨⟨1,2,2,![-2,-3,1],.grid 1⟩,0,some ![3,2,2]⟩]

private def row83 : Reject :=
  ⟨(-1,2,716),17280,5,trace83.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row83_checked : row83.check = true :=
  Reject.check_via row83 (by decide +kernel)
    (linearReplay_sound row83.p (by decide +kernel) row83.fault trace83
      (original row83.triple.1 row83.triple.2.1 row83.triple.2.2)
      (7*row83.root) (by decide +kernel))

private def trace84 : List ReplayStep := [
  ⟨⟨1,2,2,![-2,-3,1],.grid 1⟩,0,some ![3,2,2]⟩]

private def row84 : Reject :=
  ⟨(-1,2,20876),3006720,5,trace84.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row84_checked : row84.check = true :=
  Reject.check_via row84 (by decide +kernel)
    (linearReplay_sound row84.p (by decide +kernel) row84.fault trace84
      (original row84.triple.1 row84.triple.2.1 row84.triple.2.2)
      (7*row84.root) (by decide +kernel))

private def trace85 : List ReplayStep := [
  ⟨⟨1,2,2,![-2,-3,1],.grid 1⟩,0,some ![3,2,2]⟩]

private def row85 : Reject :=
  ⟨(-1,2,24476),3818880,5,trace85.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row85_checked : row85.check = true :=
  Reject.check_via row85 (by decide +kernel)
    (linearReplay_sound row85.p (by decide +kernel) row85.fault trace85
      (original row85.triple.1 row85.triple.2.1 row85.triple.2.2)
      (7*row85.root) (by decide +kernel))

private def trace86 : List ReplayStep := [
  ⟨⟨1,2,2,![-2,-3,1],.grid 1⟩,0,some ![2,3,3]⟩]

private def row86 : Reject :=
  ⟨(-1,2,9356),898560,5,trace86.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row86_checked : row86.check = true :=
  Reject.check_via row86 (by decide +kernel)
    (linearReplay_sound row86.p (by decide +kernel) row86.fault trace86
      (original row86.triple.1 row86.triple.2.1 row86.triple.2.2)
      (7*row86.root) (by decide +kernel))

private def trace87 : List ReplayStep := [
  ⟨⟨1,2,2,![0,-12,1],.grid 1⟩,0,some ![8,5,8]⟩]

private def row87 : Reject :=
  ⟨(-1,2,204),1664,13,trace87.map ReplayStep.cut,.value ![0,1,0]⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 300000 in
private theorem row87_checked : row87.check = true :=
  Reject.check_via row87 (by decide +kernel)
    (linearReplay_sound row87.p (by decide +kernel) row87.fault trace87
      (original row87.triple.1 row87.triple.2.1 row87.triple.2.2)
      (7*row87.root) (by decide +kernel))

private def partADeep : List Reject :=
  [row6,row10,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,row30,row31,row32,row33,row34,row35,row36,row37,row38,row39,row40,row41,row42,row43,row44,row46,row47,row48,row49,row50,row51,row52,row53,row54,row55,row58,row59,row60,row61,row62,row63,row64,row65,row66,row69,row70,row71,row72,row73,row74,row80,row82,row83,row84,row85,row86,row87]

private theorem checkedDeep : partADeep.all Reject.check = true := by
  simp only [partADeep,List.all_cons,List.all_nil,
    row6_checked,row10_checked,row14_checked,row15_checked,row16_checked,row17_checked,
    row18_checked,row19_checked,row20_checked,row21_checked,row22_checked,row23_checked,
    row24_checked,row25_checked,row26_checked,row27_checked,row28_checked,row29_checked,
    row30_checked,row31_checked,row32_checked,row33_checked,row34_checked,row35_checked,
    row36_checked,row37_checked,row38_checked,row39_checked,row40_checked,row41_checked,
    row42_checked,row43_checked,row44_checked,row46_checked,row47_checked,row48_checked,
    row49_checked,row50_checked,row51_checked,row52_checked,row53_checked,row54_checked,
    row55_checked,row58_checked,row59_checked,row60_checked,row61_checked,row62_checked,
    row63_checked,row64_checked,row65_checked,row66_checked,row69_checked,row70_checked,
    row71_checked,row72_checked,row73_checked,row74_checked,row80_checked,row82_checked,
    row83_checked,row84_checked,row85_checked,row86_checked,row87_checked,Bool.true_and]

def partA : List Reject :=
  partABlock0 ++ partABlock1 ++ partABlock2 ++ partABlock3 ++ partABlock4 ++ partADeep

theorem checked_partA : partA.all Reject.check = true := by
  simp only [partA,List.all_append,
    ok0,ok1,ok2,ok3,ok4,checkedDeep,Bool.true_and]

end FctCubeSeven.HK.PrimeFilter
