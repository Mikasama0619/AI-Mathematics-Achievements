import Conjectures.Goldbach.FctCube7.ReductionArithmetic
import Conjectures.Goldbach.FctCube7.GoodModel
import Conjectures.Goldbach.FctCube7.PackedJointGrid
import Conjectures.Goldbach.FctCube7.PackedJointModels
import Mathlib.Tactic.NormNum.Prime
import Conjectures.Goldbach.FctCube7.KleinDyadic
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

section JoinKleinMore10

/-!
An independently reconstructed cyclic Klein frame and contact cubic.
Reference: Poonen–Schaefer–Stoll, sections 11.1–11.2.
The coefficient data are validated by exact kernel decisions.
-/

namespace FctCubeSeven.KleinTensor
open C5.Octic

def record10 : Entry where
  T := ⟨12,24,-112,84,0,-14,0,3⟩
  A := ⟨⟨-624456,2296728,-2790648,444528,444528,-49392,-74088,47628⟩,
    ⟨24444,74088,-150528,36456,25872,-5880,-4116,2436⟩,
    ⟨-210,-1470,1750,-154,-294,28,56,-21⟩⟩
  W := 5206846111072704
  u := ⟨⟨⟨20533515758594447616,70620967330843894272,-96054381376222804416,11154122545457340288,15902271346076829504,-1993405086778648032,-2838406495511373696,1234148353398898560⟩,⟨-1832006354472379008,-6161417817733515456,8515204592046483744,-1024726151369344032,-1410869374361985888,182074662994605696,250570780644252096,-110245684076815392⟩,⟨-3423563540966016,-11810566505148768,16140977349362208,-1899507664317312,-2672231989184352,339664714963560,476623604395008,-207999198499176⟩⟩,
    ⟨⟨247773360518233837056,832852221481754643456,-1153742288797643299776,139624015384436655744,191261450475071238528,-24741625561797973248,-33932013951379182912,14953710787859507328⟩,⟨-12953848511957484096,-43845414561356486400,60400199405560861728,-7227354274624034208,-10007253666555421248,1285603917458638176,1779264592652911392,-781057960075970640⟩,⟨-25943505598277568,-87216900711319008,120666401867519424,-14596319120199264,-20007263114461728,2586058503614208,3549618230793264,-1564186859855424⟩⟩,
    ⟨⟨-28823286500299303488,-89755884031118171328,124049090641537660032,-14541859086389381376,-20612970069437180736,2625949745406013824,3681501632132304960,-1575979178886692496⟩,⟨-7425439336783917792,-25102590357408006240,34638290251213614336,-4165019754060975264,-5740382145545431776,739829912435904528,1019911341511233360,-448438864417866504⟩,⟨-14131091081767968,-48113471808497088,66234646765034496,-7915769140876128,-10972586610540576,1408128072318072,1951455762724104,-856408716575496⟩⟩⟩
  v := ⟨⟨⟨167248052723808,8911152117701568,-13388341239044352,2427521544268128,2325767246055792,-344858025122352,-379410107692896,202512337163136⟩,⟨-46598350843296,-83109429635904,106070049421056,-3722935780368,-16290073958256,1666607263272,3283813240848,-1053011929032⟩,⟨120548658888,-616143813264,457778712888,-17381933856,-78659785260,130691232,16238385576,-5958119916⟩⟩,
    ⟨⟨2562568192265760,3440453739726528,-5736222055043424,522632668473216,898411781667456,-134116257117024,-165267884522160,63962314654896⟩,⟨-58274697583872,-213158314230624,263915390767392,-22952386237536,-42937950817440,4566874411008,8081913114072,-3196086751368⟩,⟨-308211932952,-548511100704,1278552322656,-285494996304,-219920670648,43128106560,33064881696,-19557009360⟩⟩,
    ⟨⟨5459657190621984,5923016549807616,-8689603818450240,957314581312320,1434156374719152,-189272792596608,-251633682240192,104224362497136⟩,⟨-145611465810048,-603650777014656,829466798446944,-104668974068400,-138460825742400,17756331562872,24365125782648,-10983160446048⟩,⟨-423957689064,-444611571264,650286897624,-25256080584,-98492179716,12137948172,19587348396,-6116816412⟩⟩⟩
  w := ⟨⟨⟨-274399441398432,-7441290963745632,11896694118096480,-2228796639008352,-2063672841569472,318403636632144,332956432043424,-181348003016208⟩,⟨20982607988832,51323819064336,-61017449124240,2089948836528,9353310091776,-877558950072,-1913613691752,624573397728⟩,⟨-49835367288,422459407440,-468201338640,78284047968,82923586704,-8690966928,-13951289016,7169347584⟩⟩,
    ⟨⟨1322842927724640,2076755948731296,-3587364929838816,398660142019104,567818377789824,-92792081632320,-103281621295104,43300226912544⟩,⟨-53214594463296,-239723855613648,278674024869072,-23936295177648,-45889677637776,4566874411008,8573867584128,-3406924381392⟩,⟨-308211932952,-548511100704,1278552322656,-285494996304,-219920670648,43128106560,33064881696,-19557009360⟩⟩,
    ⟨⟨-2746390376340576,369151107363360,3428753868564192,-813400402532256,-540499466799936,175296345518448,69882235390800,-43003819198368⟩,⟨55268276482944,307420084112400,-378703394855856,39220504068816,62898814754496,-6931960963704,-11485798924320,4847305122072⟩,⟨450562689864,-128796209136,-354303929952,112263768288,56916031536,-21041288352,-6240506328,4910256288⟩⟩⟩
  a := ⟨⟨40873460544,-87470145000,41410450368,6775063596,-6556269384,-1231342560,1841877072,-410114124⟩,
    ⟨245691936,-428359176,62037528,93238572,-6854316,-12803700,6040524,842520⟩,
    ⟨-4713120,10794882,-5920740,-679903,961744,125958,-255766,65305⟩⟩
  b := ⟨⟨-17187027500421960048,-75649821313522231440,56484377805070753776,27109416266771043744,-9014857297386681888,-6662870366290636680,437415922018217016,4454757850056444⟩,
    ⟨2035259398928311416,7195347854714113416,-9772170133400418744,1183741739188663536,1575732197158855344,-222209277132812508,-280685146749917868,131818611332309202⟩,
    ⟨4320103492795608,12958767948445704,-17923951791551736,1988107105881456,3007373840009280,-343990415042316,-530931055276692,222323838525306⟩⟩
  c := ⟨⟨-22126020742024416,45237523031755488,-21535082562528864,-2771832038474016,3601082020167072,365260756114800,-1059558775607808,221200431864552⟩,
    ⟨-130378814609904,484589561713488,-387203160511440,-20781474182784,73472062151376,8408510502840,-14297555435184,3048323977188⟩,
    ⟨1861873966512,-4726056331584,3325177015776,60085293912,-563801974848,-24406587576,124189343208,-39816484092⟩⟩
  F := ⟨0,1,-1,0,0,3,0,3,3,3,-1,1,3,-12,3⟩
  S := ⟨⟨141164088011184138526112690705503380960137969664,0,0,0,0,0,0,0⟩,
    ⟨-14418903275428094149452939122062131055214092615680,-49125102627892080207087216365515176574128013443072,69217457821483955923970589342598491130787651125248,-8846282848700872680969728617544878540168646098944,-11528400520913371312965869740949442778411267522560,1529277620121161500699554149309619960401494671360,2023351928160305985540948566778881793761977565184,-910844472643592893823250932885509910480890232832⟩,
    ⟨19057151881509858701025213245242956429618625904640,64653152309122335444959612343120548479743190106112,-89356867711079559687029333216583640147767334797312,10634361296842538435633822699814588032330393714688,14775174545170606499066461627176020540494440824832,-1905715188150985870102521324524295642961862590464,-2635062976208770585820770226502729777922575433728,1152840052091337131296586974094944277841126752256⟩,
    ⟨-49346931909052512424771107736623824744208230252544,-165020818885074257937025735434733452342401286537216,229909244674215233612862202262363173123744706592768,-28044598818221915520521054553493338350747409973248,-38114303763019717402050426490485912859237251809280,4964270428393308871501629623143535563764851933184,6752348876534974626165723705413245055926599548928,-2984612146522178928837811174916357197442917072896⟩,
    ⟨-53037364495630612046239482365067698846451837173760,-179843048126248592482267567958811307343215773351936,245578458443456672989260710930674048410320021225472,-29032747434300204490203843388431862017468375760896,-40655257347221031895520454923184973716519735263232,5176016560410085079290798659201790635205058887680,7246423184574119111007118122882506889287082442752,-3166108831107987106942813205823432972963094462464⟩,
    ⟨142999221155329532326952155684674924912619763269632,486733775462562909638036557552575657550555719401472,-671470511973199218922542698789177748767056275701760,81028186518419695513988684464958940671119194587136,111331410744820557250927542069740333117228812075008,-14351682281137054083488123555059510397614026915840,-19762972321565779393655776698770473334419315752960,8705118760689688542443615926839375159208508129280⟩,
    ⟨3771097779727347700626153308847018891363685761024,12845932009017756605876254854200807667372555239424,-16327979513293632022853701224936557731055958491136,1552804968123025523787239597760537190561517666304,2682117672212498631996141123404564238242621423616,-305855524024232300139910829861923992080298934272,-494074308039144484841394417469261833360482893824,201662982873120197894446701007861972800197099520⟩,
    ⟨30592274501852334020587564542892661273789899997184,98673697519817712829752770803146863291136440795136,-141540525579213962895515657880718056642698337583104,18680714313480034331622246070028280747058257985536,23621457393871479180036190244720899080663086923776,-3199719328253507139925220989324743301763127312384,-4117285900326204040344953478910515278004024115200,1872104691005465837120113541022985314161829740544⟩,
    ⟨14539901065151966268189607142666848238894210875392,57030291556518391964549527045023365907895739744256,-75569841781987242157645660424346143273993859760128,8328681192659864173040648751624699476648140210176,12469494440987932236473287678986131984812187320320,-1529277620121161500699554149309619960401494671360,-2258625408178946216417803051288054095362207514624,964621268076424946595103386487606436560942792704⟩,
    ⟨-71045868866200245718213572765069773017509438160896,-241108262323102508602600475724999774679915652186112,320771862657414090777503404179805516001753513066496,-34914584434766210262125205501161169557474124496896,-52889478308190323901116888117661933399731692634112,6470020700512606349113498324002238294006323609600,9552103288756793373600292071072395444969335947264,-4056787005464267980976619468608156686163964985344⟩⟩
  N := ⟨⟨5206846111072704,0,0,0,0,0,0,0⟩,
    ⟨76721283514173312,297534063489868800,-401423040658414656,46117779840929664,66325301652949920,-8306159272425504,-11901362539594752,5171425389228672⟩,
    ⟨-106262165532096,-11157527380870080,30001351401895104,-13141087804135872,-6446571375613824,1363697790995232,619862632270560,-708414436880640⟩,
    ⟨-37510544432829888,-136121834046614976,193893031374231168,-23306834973373056,-31612994245798560,4215065899439808,5702736216889152,-2497160890004256⟩,
    ⟨138990912515981568,459690128091847296,-630772214598521856,75871186189916544,104384867274362304,-13389032857044096,-18595878968116800,8217607467815424⟩,
    ⟨447682503386720448,1687018139987556096,-2253324640829939712,260094360500726976,374149084838510016,-46365724893837888,-66821191758766368,29168964438560352⟩,
    ⟨-44417585192416128,-161412229443253824,207530009284183488,-22810944867556608,-34712307407151360,4091093372985696,6198626322705600,-2674264499224416⟩,
    ⟨-7332089421714624,10413692222145408,-8182186745971392,6198626322705600,3099313161352800,-371917579362336,-123972526454112,336496857518304⟩,
    ⟨124964306665744896,288608041585172736,-351834030076769856,19091769073933248,55167774272079840,-5578763690435040,-11033554854415968,3843148320077472⟩,
    ⟨-396676663931314368,-1165589693721561024,1346589582344564544,-82813647671346816,-219183426770870016,20703411917836704,42150658994398080,-15425724363075936⟩⟩
  d := ⟨27111246424392941400313573871616,1659872230064873963284504522752,-94612717113697815907216757796864,36517189061427227192259099500544,109551567184281681576777298501632,263919684580314960162236219117568,-65288307715885042555857177894912,106231822724151933650208289456128,58095528052270588714957658296320,-516220263550175802581480906575872⟩
  q := ⟨⟨503463432447463531720437515619764407601787631270920210548665684702057626228228096,1769229548836479044451031741206779919484283807562656625713368769759697385870589952,-2466679227801992569699702782986584900105045460997173200353362824340492801582039040,307628706060566195615300945525035486618198503004302058529477388066993117773955072,410050111751347120932717492554105358347717198909762814983011921297828504141824000,-53671003515898545384304578469859568014845651146188955116665338143204664208785408,-72351064162348803115683930908435478784019434652078150021446992335661296064135168,32296327849368006572510225365928107747958297476035604570566748467933730754789376⟩,
    ⟨2640700404026335249439575061980816515630953306981652949561890214686108201856794624,8824434614455371508041959570237701256541292298518632830935362455632620962847916032,-12245372048354006999871623893197976550266584012953236917483794229263863489021083648,1486646443252407828539684714909493598245799840771128651502218839996736713873424384,2030724362959052408428696153601283679436313746981682512296820943570198306226176000,-263317259063690462292920934583633117100242015858624832427821115682935713707327488,-359906840942896673001516610607489045955482067157368962179375034921979761349623808,158820497705270065832824511265717977434596098211743235604576644564715399400128512⟩,
    ⟨2905364040781218343549073263977643157808037714005859044021673691507454926162755584,9764191365806268376434808497935033765425051029429540676625952824595568117483044864,-13395829469825770677769773307704221736300061809945205744866925263564164680736833536,1593467751729600034075363436938032917947430549795049720065729818605307529904783360,2218540331605034511946704026063843428967769738914065302600785895966549723932786688,-283910886898313673255319635320794852875038479626092920469190158841448878582005760,-394923818740075204916088358384331694017556964461091564474749703756619719322370048,172942586361232560328802092392501995989210902785533434321043730870092767474745344⟩,
    ⟨-726664587154237621710589371974929675313018511461148655471663520719520521380691968,-2463112442702949105854129303845003158257830397108243834915097895247298991736487936,3289747433065934657392841247088520569870425240446902827837358943699829330467094528,-366962306357792867907724003653975557200703105944959166805431938456691604182794240,-544025849851184091365718395200672099557707846883708176627620133805677741114130432,67065973833109218001440016559960343054204412977241207072777060905600395344084992,97761153627067202482689154574010515593376386152772023508648239014180700511272960,-41923672196473331039941873705849211784992909443182280730054515889969368695570432⟩,
    ⟨-2327924220825960759807304674190974844741070081952034684810766672432482933064859648,-7590535249608174971566707961214890503936104430256455125963624868458698161241718784,10814570525082973112563728322512518253205282800224104535069737965215307228568879104,-1389405988179945511289925995246662898980484047886813469663390298660394525748363264,-1799169715726259945344531748599619358347767920498925021728001386235411848077770752,241291710203903816939963537840726886423278920602900429794447903910366639770566656,315699533656941916725722686648322639703137698665383104411682702073490059760238592,-142042846420822656648901712091916895606872267968823144372029100102361618155831296⟩,
    ⟨230476057369682343673094218399934701551848883283811175681335897859263825348395008,293673984797155271372765289905416409026174603409658701778309490300920985823477760,-461390989235388804899658374796435248294491695179607403627234112332705825422311424,40952941319674223569978705764292554201965660564130597331319222361998999175561216,73782985187512237506242626914179973686186066140334464613451160949717205126217728,-9828185218167208771561958948519033192143697942122886517846793669201921289748480,-13407987781075794747958698962880270447560276662763672997857215204341693944954880,5223722285304009354648541662514657376865023182483100894726895632315647474532352⟩⟩
  p := ⟨1,0,0⟩
  h := 2058
  L := ⟨-300,378,168,-147,-35,21,0,-5⟩
  j := 21286964605120704
  J := ⟨15410517000629184,-8475065012736,-1722379746528,-17605975968,-135581040,-566244,-1176,-1⟩
  l := 86436
  I := ⟨-2018388,-6824412,9408504,-1127868,-1558963,200508,277095,-121711⟩

set_option maxHeartbeats 8000000 in
theorem record10_ok : record10.Checked :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem record10_registered : record10.Registered 9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v
    norm_num [Entry.form, Form4.val, Octic.Pull.fi, Quartic, record10] <;> ring
  all_goals decide +kernel

theorem record10_scale_anchor : record10.scale record10.anchor ≠ (0 : ℚ) := by
  decide +kernel

end FctCubeSeven.KleinTensor

end JoinKleinMore10

section JoinGridSeedsDraft

/-! Finite seed identities for the main and auxiliary reductions. -/

namespace FctCubeSeven.GridSeeds
open Good.Seeds KleinTensor

def frame7_251 : Octic.Pull.M ℤ := !![1812, 6581, 32706; 39339, 7205, 46830; 5861, 17077, 27069]

set_option maxHeartbeats 8000000 in
theorem matches7_251 : Matches record7 251 23673 28632 29272 54923 frame7_251 := by
  decide +kernel

def frame7_13 : Octic.Pull.M ℤ := !![101, 127, 64; 90, 23, 19; 54, 70, 35]

set_option maxHeartbeats 8000000 in
theorem matches7_13 : Matches record7 13 133 137 100 85 frame7_13 := by
  decide +kernel

def frame8_251 : Octic.Pull.M ℤ := !![45295, 55680, 37313; 28832, 43066, 29556; 7942, 2494, 31149]

set_option maxHeartbeats 8000000 in
theorem matches8_251 : Matches record8 251 17349 22111 47002 11188 frame8_251 := by
  decide +kernel

def frame8_503 : Octic.Pull.M ℤ := !![245825, 245701, 45572; 211402, 184594, 30384; 2464, 184258, 168080]

set_option maxHeartbeats 8000000 in
theorem matches8_503 : Matches record8 503 252116 220204 10193 59620 frame8_503 := by
  decide +kernel

def frame9_251 : Octic.Pull.M ℤ := !![12205, 48529, 40952; 61860, 48446, 47559; 5613, 36145, 61193]

set_option maxHeartbeats 8000000 in
theorem matches9_251 : Matches record9 251 17394 60180 21783 48377 frame9_251 := by
  decide +kernel

def frame9_167 : Octic.Pull.M ℤ := !![13894, 2253, 12363; 12669, 21858, 12680; 18053, 22012, 23067]

set_option maxHeartbeats 8000000 in
theorem matches9_167 : Matches record9 167 11451 17309 19032 10135 frame9_167 := by
  decide +kernel

def frame10_251 : Octic.Pull.M ℤ := !![28665, 60186, 2621; 2810, 45776, 61119; 49737, 17248, 57864]

set_option maxHeartbeats 8000000 in
theorem matches10_251 : Matches record10 251 35929 21531 19180 45270 frame10_251 := by
  decide +kernel

def frame10_461 : Octic.Pull.M ℤ := !![158722, 144641, 95292; 65408, 88475, 169120; 109990, 206813, 163342]

set_option maxHeartbeats 8000000 in
theorem matches10_461 : Matches record10 461 135614 121934 100542 94580 frame10_461 := by
  decide +kernel

end FctCubeSeven.GridSeeds

end JoinGridSeedsDraft

section JoinGridAnchorRowsDraft

/-! Exact mark certificates for the eight recovered prime frames. -/
namespace FctCubeSeven.GridFrames.Marks
open Octic Grid Grid.Sieve GridSeeds KleinTensor
open scoped Classical

def curve (i:Fin 4) : Fin 10 := ⟨6+i.val,by omega⟩

def entry : Fin 4→KleinTensor.Entry := ![record7,record8,record9,record10]

def point : Fin 4→Fin 3→Fin 3→ℤ :=
  ![![![0,1,0],![0,0,1],![0,1,1]],![![0,0,1],![2,-1,0],![0,0,1]],![![0,0,1],![1,1,0],![0,0,1]],![![1,0,0],![1,1,0],![1,0,0]]]

def label (l:Lane) : Fin 3 → ℕ := ![l.o,l.A,l.B]

def mainFrame : Fin 4→Pull.M ℤ := ![frame7_251,frame8_251,frame9_251,frame10_251]

def auxFrame : Fin 4→Pull.M ℤ := ![frame7_13,frame8_503,frame9_167,frame10_461]

def mainScale : Fin 4→Fin 3→ℕ := ![![55,76,131],![165,21,165],![39,243,39],![51,248,51]]

def auxScale : Fin 4→Fin 3→ℕ := ![![10,12,9],![302,485,302],![5,115,5],![138,25,138]]

theorem entry_checked (i:Fin 4) : (entry i).Checked := by
  fin_cases i
  · exact record7_ok
  · exact record8_ok
  · exact record9_ok
  · exact record10_ok

theorem entry_registered (i:Fin 4) : (entry i).Registered (curve i) := by
  fin_cases i
  · exact record7_registered
  · exact record8_registered
  · exact record9_registered
  · exact record10_registered

theorem mark_primitive (i:Fin 4) (j:Fin 3) :
    PrimitiveRep (point i j 0) (point i j 1) (point i j 2) := by
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  fin_cases i <;> fin_cases j <;> simp [point]

theorem mark_quartic (i:Fin 4) (j:Fin 3) :
    Quartic (curve i) (point i j 0) (point i j 1) (point i j 2)=0 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem aux_prime (i:Fin 4) : (aux i).g.p.Prime := by fin_cases i <;> decide +kernel

theorem main_seed (i:Fin 4) :
    ∃ t r l b:ℤ, Good.Seeds.Matches (entry i) 251 t r l b (mainFrame i) := by
  fin_cases i
  · exact ⟨_,_,_,_,matches7_251⟩
  · exact ⟨_,_,_,_,matches8_251⟩
  · exact ⟨_,_,_,_,matches9_251⟩
  · exact ⟨_,_,_,_,matches10_251⟩

theorem aux_seed (i:Fin 4) :
    ∃ t r l b:ℤ, Good.Seeds.Matches (entry i) (aux i).g.p t r l b (auxFrame i) := by
  fin_cases i
  · exact ⟨_,_,_,_,matches7_13⟩
  · exact ⟨_,_,_,_,matches8_503⟩
  · exact ⟨_,_,_,_,matches9_167⟩
  · exact ⟨_,_,_,_,matches10_461⟩

theorem prime251 : Nat.Prime 251 := by norm_num

set_option maxHeartbeats 4000000 in
theorem mark_main (i:Fin 4) (j:Fin 3) :
    letI : Fact (Nat.Prime 251) := ⟨prime251⟩
    RowAt (ZMod 251) (mainFrame i) (main i).g (label (main i) j) (point i j) := by
  letI : Fact (Nat.Prime 251) := ⟨prime251⟩
  refine ⟨(mainScale i j:ZMod 251),?_,?_⟩
  all_goals fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 4000000 in
theorem mark_aux (i:Fin 4) (j:Fin 3) :
    letI : Fact (Nat.Prime (aux i).g.p) := ⟨aux_prime i⟩
    RowAt (ZMod (aux i).g.p) (auxFrame i) (aux i).g (label (aux i) j) (point i j) := by
  letI : Fact (Nat.Prime (aux i).g.p) := ⟨aux_prime i⟩
  refine ⟨(auxScale i j:ZMod (aux i).g.p),?_,?_⟩
  all_goals fin_cases i <;> fin_cases j <;> decide +kernel

end FctCubeSeven.GridFrames.Marks

end JoinGridAnchorRowsDraft

section JoinGridTransportDraft

/-! Exact projective transport before reduction, for retaining the full
second-order information at the main prime. The supplied root is arbitrary;
in particular it can be the already prescribed lift modulo 251 squared. -/
namespace FctCubeSeven.GridFrames

open Matrix Octic Octic.Flex Cyclic Cyclic.Family Cyclic.Special TripleTrace
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [CharZero K]

def exactView (ξ:K) (e s:Bool) (v:Pull.V K) : Pull.V K :=
  diagonalM (Good.sign ξ e) *ᵥ (if s then rawM (ξ+ξ^6) *ᵥ v else v)

theorem exactView_smul (ξ d:K) (e s:Bool) (v:Pull.V K) :
    exactView ξ e s (d • v)=d • exactView ξ e s v := by
  cases s <;> simp only [exactView,Bool.false_eq_true,ite_false,ite_true,mulVec_smul]

private theorem selected_value {ξ:K} (hξ:IsPrimitiveRoot ξ 7)
    (e s:Bool) (v:Pull.V K) :
    value (TripleTrace.mat ξ (Good.selected e s) *ᵥ v)=value (exactView ξ e s v) := by
  have hd : gen ξ (if e then Step.e else Step.d)=diagonalM (Good.sign ξ e) := by
    cases e
    · change diagonalM (ξ^1)=diagonalM ξ
      rw [pow_one]
    · rfl
  cases s
  · simp only [Good.selected,Bool.false_eq_true,ite_false,TripleTrace.mat,hd,Matrix.mul_one,exactView]
  simp only [Good.selected,ite_true,TripleTrace.mat,hd,Matrix.mul_one,exactView]
  change value ((diagonalM (Good.sign ξ e)*reflectionM (ξ+ξ^6)) *ᵥ v)=_
  have hn := d_ne _ (row_parameter ξ hξ.pow_eq_one (hξ.ne_one (by decide)))
  rw [←mulVec_mulVec,reflectionM,smul_mulVec,mulVec_smul,value_invariant _ (inv_ne_zero hn)]

theorem transport_exact {ζ ξ:K} (hz:IsPrimitiveRoot ζ 7) (hξ:IsPrimitiveRoot ξ 7)
    {i:Fin 10} {N M:Pull.M K} (hN:Pull.Compatible i N 1) (hM:Pull.Compatible i M 1)
    (hd:M.det≠0) (p:Pull.V ℚ) {j:K}
    (hv:Above (N *ᵥ Pull.incl p) j) (hw:Above (M *ᵥ Pull.incl p) j) :
    ∃ J:Bool → Bool → Idx × Idx, ∀ e s:Bool, ∀ q:Pull.V ℚ, Pull.fi i q=0 →
      projection ζ (N *ᵥ Pull.incl q) (J e s).1 (J e s).2 =
        value (exactView ξ e s (M *ᵥ Pull.incl q)) := by
  obtain ⟨n,hn,hcop,he⟩ := hz.isPrimitiveRoot_iff.mp hξ
  let r : ZMod 7 := n
  have hrn : r.val=n := ZMod.val_natCast_of_lt hn
  have hr : r≠0 := by
    intro h
    have h0 : n=0 := hrn.symm.trans (by rw [h,ZMod.val_zero])
    apply hξ.ne_one (by decide)
    rw [←he,h0,pow_zero]
  have hrξ : ζ^r.val=ξ := by rw [hrn]; exact he
  obtain ⟨a,c,hc,hm⟩ := Passport.transport_word hξ hN hM hd p hv hw
  refine ⟨fun e s=>(act (changeWord r (Good.entry e s a)) none,
    act (changeWord r (Good.entry e s a)) (some 0)),?_⟩
  intro e s q hq
  have hclean : Clean (N *ᵥ Pull.incl q) := by
    have hf := hN q
    rw [hq,Rat.cast_zero,one_mul] at hf
    exact hf.symm
  have hMv : TripleTrace.mat ξ a *ᵥ (N *ᵥ Pull.incl q)=c⁻¹ • (M *ᵥ Pull.incl q) := by
    rw [hm,smul_mulVec,←mulVec_mulVec,smul_smul,inv_mul_cancel₀ hc,one_smul]
  change projection ζ (N *ᵥ Pull.incl q) (act (changeWord r (Good.entry e s a)) none)
    (act (changeWord r (Good.entry e s a)) (some 0)) = _
  rw [recorded hz hv hclean,change_mat ζ hz r hr,hrξ,Good.entry,mat_append,
    ←mulVec_mulVec,hMv,mulVec_smul,value_invariant _ (inv_ne_zero hc)]
  exact selected_value hξ e s _

variable {F:Type} [Field F] {R:ValuationSubring K} {p:ℕ} [CharP F p]

theorem transport_lift [IsAlgClosed K] (ρ:R→+*F) [IsLocalHom ρ]
    {ζ ξ:K} (hz:IsPrimitiveRoot ζ 7) (hξ:IsPrimitiveRoot ξ 7)
    {i:Fin 10} {E:KleinTensor.Entry} (he:E.Checked) (hr:E.Registered i)
    {t₀:K} {N:Pull.M K} (hN:E.Represents t₀ N)
    {t r l b:ℤ} {D:Pull.M ℤ} (hSeed:Good.Seeds.Matches E p t r l b D) :
    ∃ A:Pull.M R,
      (∀ i j, (p:R)^2 ∣ A i j - (D i j:R)) ∧
      ∃ J:Bool → Bool → Idx × Idx, ∀ e s:Bool, ∀ q:Pull.V ℚ, Pull.fi i q=0 →
        projection ζ (N *ᵥ Pull.incl q) (J e s).1 (J e s).2 =
          value (exactView ξ e s (A.map R.subtype *ᵥ Pull.incl q)) := by
  obtain ⟨v,A,c,hc,hm,hd⟩ := Good.Seeds.lift_model ρ hSeed he
  obtain ⟨J,hJ⟩ := transport_exact hz hξ (hN.compatible hr) (hm.compatible hr)
    hm.unit E.anchor (hN.above hr) (hm.above hr)
  refine ⟨A,hd,J,?_⟩
  intro e s q hq
  rw [hJ e s q hq,smul_mulVec,exactView_smul,value_invariant _ hc]

end
end FctCubeSeven.GridFrames

end JoinGridTransportDraft

section JoinGridRoot251Draft

/-! Choose the actual seventh root with the prescribed sign and two digits. -/
namespace FctCubeSeven.GridFrames

open Polynomial Octic
open scoped Classical

noncomputable section

variable {K F:Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [CharP F 251]
    {V:ValuationSubring K} (ρ:V→+*F) [IsLocalHom ρ]

theorem root251_exact :
    ∃ I ξ:V, I^2= -1 ∧ IsPrimitiveRoot (V.subtype ξ) 7 ∧
      ρ ξ=53+63*ρ I ∧ (251:V)^2∣ξ-(32432+52271*I) := by
  obtain ⟨I,hI⟩ := Good.Seeds.quadratic V (-1)
  have hI' : I^2= -1 := by simpa only [Int.cast_neg,Int.cast_one] using hI
  have hρI : (ρ I)^2= -1 := by
    simpa only [map_pow,map_neg,map_one] using congrArg ρ hI'
  have hη := Good.Seeds.root251 hρI
  let f : V[X] := X^7-C 1
  have hfm : f.Monic := by
    apply monic_X_pow_sub
    simp
  have hfr : (f.map ρ).eval (53+63*ρ I)=0 := by
    simp [f,hη.pow_eq_one]
  obtain ⟨ξ,hξ,hξr⟩ := Good.Seeds.lift_any f hfm _ hfr
  have hξ' : ξ^7=1 := by simpa [f,sub_eq_zero] using hξ
  have hx : IsPrimitiveRoot (V.subtype ξ) 7 := by
    apply isPrimitiveRoot_of_mem_nthRootsFinset (by decide)
    · rw [mem_nthRootsFinset (by decide),←map_pow,hξ',map_one]
    intro h
    have hh : ξ=1 := V.subtype_injective (by simpa only [map_one] using h)
    exact hη.ne_one (by decide) (by rw [←hξr,hh,map_one])
  exact ⟨I,ξ,hI',hx,hξr,Good.Seeds.root_lift hI' hx hξr⟩

end
end FctCubeSeven.GridFrames

end JoinGridRoot251Draft

section JoinSmoothKleinJet

/-!
The tangent direction of two distinct Klein points in the affine x = 1
disk, at their actual distance. The depth need not be discrete.
-/
noncomputable section

namespace FctCubeSeven.Smooth.KleinJet
open C5.Formal

variable {L : Type} [NormedField L] [IsUltrametricDist L]

def f (y z : L) : L := y + y ^ 3 * z + z ^ 3

def dy (y z : L) : L := 1 + 3 * y ^ 2 * z

def dz (y z : L) : L := y ^ 3 + 3 * z ^ 2

private theorem normalize_second {Y Z a b : L} {r : ℝ}
    (hr : 0 < r) (hr' : r < 1) (hYZ : r = max ‖Y‖ ‖Z‖)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ = 1) (hLin : ‖a * Y + b * Z‖ ≤ r ^ 2) :
    ∃ d : L, d ≠ 0 ∧ ‖d‖ = r ∧ ‖Y / d - b‖ < 1 ∧ ‖Z / d + a‖ < 1 := by
  have hrr : r ^ 2 < r := by
    rw [sq]
    exact mul_lt_of_lt_one_left hr hr'
  have hZ : ‖Z‖ ≤ max (r ^ 2) ‖Y‖ := by
    have h : ‖b * Z‖ ≤ max (r ^ 2) ‖Y‖ := by
      rw [show b * Z = (a * Y + b * Z) + -(a * Y) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le_max hLin (by rw [norm_neg]; exact times ha le_rfl))
    simpa only [norm_mul, hb, one_mul] using h
  have hY : ‖Y‖ = r := by
    apply le_antisymm (by rw [hYZ]; exact le_max_left _ _)
    by_contra! h
    have h' := hZ.trans_lt (max_lt hrr h)
    exact (not_lt_of_ge hYZ.le) (max_lt h h')
  have hY₀ : Y ≠ 0 := norm_pos_iff.mp (by rw [hY]; exact hr)
  have hb₀ : b ≠ 0 := norm_pos_iff.mp (by rw [hb]; norm_num)
  let d := Y / b
  have hd : d ≠ 0 := div_ne_zero hY₀ hb₀
  have hd' : ‖d‖ = r := by rw [show d = Y / b by rfl, norm_div, hY, hb, div_one]
  have hA : Y / d = b := by dsimp only [d]; field_simp [hY₀, hb₀]
  have hB : Z + a * d = (a * Y + b * Z) / b := by
    dsimp only [d]
    field_simp [hb₀]
    ring
  refine ⟨d, hd, hd', by rw [hA, sub_self, norm_zero]; norm_num, ?_⟩
  rw [show Z / d + a = (Z + a * d) / d by field_simp [hd],
    norm_div, hd', div_lt_one₀ hr, hB, norm_div, hb, div_one]
  exact hLin.trans_lt hrr

/-- Every nonzero separation in a smooth (x=1) Klein disk is, after
rescaling by its own radius, proportional modulo norm (<1) to the
explicit tangent ((f_z,-f_y)). -/
theorem tangent {y z u v : L} {r : ℝ}
    (hp : f y z = 0) (hq : f u v = 0)
    (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (hr : 0 < r) (hr' : r < 1) (hR : r = max ‖u - y‖ ‖v - z‖)
    (hsmooth : ‖dy y z‖ = 1 ∨ ‖dz y z‖ = 1) :
    ∃ d : L, d ≠ 0 ∧ ‖d‖ = r ∧
      ‖(u - y) / d - dz y z‖ < 1 ∧ ‖(v - z) / d + dy y z‖ < 1 := by
  let Y := u - y
  let Z := v - z
  change r = max ‖Y‖ ‖Z‖ at hR
  have hY : ‖Y‖ ≤ r := by rw [hR]; exact le_max_left _ _
  have hZ : ‖Z‖ ≤ r := by rw [hR]; exact le_max_right _ _
  have hY₁ := hY.trans hr'.le
  have hZ₁ := hZ.trans hr'.le
  have h3 := IsUltrametricDist.norm_natCast_le_one L 3
  have hY₂ : ‖Y ^ 2‖ ≤ r ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hY 2
  have hZ₂ : ‖Z ^ 2‖ ≤ r ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hZ 2
  have hy₂ : ‖y ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy
  have hy₃ : ‖y ^ 3‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy
  have hz₂ : ‖z ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
  have hsmall : ‖Y * Z‖ ≤ r ^ 2 := by
    rw [norm_mul, sq]
    exact mul_le_mul hY hZ (norm_nonneg _) hr.le
  have ha : ‖dy y z‖ ≤ 1 := sum norm_one.le (times (times h3 hy₂) hz)
  have hb : ‖dz y z‖ ≤ 1 := sum hy₃ (times h3 hz₂)
  have hAlg :
      f u v - f y z - (dy y z * Y + dz y z * Z) =
        (3 * y * z + z * Y + 3 * y * Z + Y * Z) * Y ^ 2 +
        (3 * y ^ 2) * (Y * Z) + (3 * z + Z) * Z ^ 2 := by
    dsimp only [f, dy, dz, Y, Z]
    ring
  rw [hq, hp, sub_self, zero_sub] at hAlg
  have hLin : ‖dy y z * Y + dz y z * Z‖ ≤ r ^ 2 := by
    rw [← norm_neg, hAlg]
    exact sum (sum (times (sum (sum (sum (times (times h3 hy) hz) (times hz hY₁))
      (times (times h3 hy) hZ₁)) (times hY₁ hZ₁)) hY₂) (times (times h3 hy₂) hsmall))
      (times (sum (times h3 hz) hZ₁) hZ₂)
  rcases hsmooth with ha₁ | hb₁
  · obtain ⟨d, hd, hn, h₁, h₂⟩ := normalize_second hr hr'
      (hR.trans (max_comm _ _)) hb ha₁ (by simpa only [add_comm] using hLin)
    refine ⟨-d, neg_ne_zero.mpr hd, by rwa [norm_neg], ?_, ?_⟩
    · change ‖Y / (-d) - dz y z‖ < 1
      rw [div_neg, show -(Y / d) - dz y z = -(Y / d + dz y z) by ring, norm_neg]
      exact h₂
    · change ‖Z / (-d) + dy y z‖ < 1
      rw [div_neg, show -(Z / d) + dy y z = -(Z / d - dy y z) by ring, norm_neg]
      exact h₁
  · exact normalize_second hr hr' hR ha hb₁ hLin

end FctCubeSeven.Smooth.KleinJet

end
end JoinSmoothKleinJet

section JoinSmoothOddFrame

/-!
One actual, invertible 251-adic chart, with the same projection labels
for every rational point. Exact second-order matrix and root data are
retained alongside the equality in the elliptic group.
-/
noncomputable section

namespace FctCubeSeven.Smooth.OddFrame

open Matrix Octic Octic.Flex Cyclic Cyclic.Family Cyclic.Special TripleTrace

variable {K : Type} [Field K] [CharZero K]

structure ActualFrame (V : ValuationSubring K) (ζ : K) (N : Pull.M K)
    (i : Fin 10) (D : Pull.M ℤ) where
  I : V
  ξ : V
  A : Pull.M V
  J : Bool → Bool → Idx × Idx
  I_sq : I ^ 2 = -1
  primitive : IsPrimitiveRoot (V.subtype ξ) 7
  root_lift : (251 : V) ^ 2 ∣ ξ - (32432 + 52271 * I)
  entries : ∀ a b, (251 : V) ^ 2 ∣ A a b - (D a b : V)
  det_ne : (A.map V.subtype).det ≠ 0
  clean : ∀ q : Pull.V ℚ, Pull.fi i q = 0 → Clean (A.map V.subtype *ᵥ Pull.incl q)
  exact_projection : ∀ e s : Bool, ∀ q : Pull.V ℚ, Pull.fi i q = 0 →
    projection ζ (N *ᵥ Pull.incl q) (J e s).1 (J e s).2 =
      value (GridFrames.exactView (V.subtype ξ) e s (A.map V.subtype *ᵥ Pull.incl q))

theorem realize [IsAlgClosed K] {F : Type} [Field F] [CharP F 251]
    {V : ValuationSubring K} (ρ : V →+* F) [IsLocalHom ρ]
    {ζ : K} (hz : IsPrimitiveRoot ζ 7)
    {i : Fin 10} {R : KleinTensor.Entry} (hR : R.Checked) (hi : R.Registered i)
    {t₀ : K} {N : Pull.M K} (hN : R.Represents t₀ N)
    {t r l b : ℤ} {D : Pull.M ℤ} (hSeed : Good.Seeds.Matches R 251 t r l b D) :
    Nonempty (ActualFrame V ζ N i D) := by
  obtain ⟨I, ξ, hI, hξ, _, hr⟩ := GridFrames.root251_exact ρ
  obtain ⟨u, A, c, hc, hA, hd⟩ := Good.Seeds.lift_model ρ hSeed hR
  obtain ⟨J, hJ⟩ := GridFrames.transport_exact hz hξ (hN.compatible hi)
    (hA.compatible hi) hA.unit R.anchor (hN.above hi) (hA.above hi)
  refine ⟨⟨I, ξ, A, J, hI, hξ, hr, hd, ?_, ?_, ?_⟩⟩
  · intro hn
    exact hA.unit (by rw [Matrix.det_smul, hn, mul_zero])
  · intro q hq
    have hclean : Clean ((c • A.map V.subtype) *ᵥ Pull.incl q) := by
      have he := hA.compatible hi q
      rw [hq, Rat.cast_zero, one_mul] at he
      exact he.symm
    rw [smul_mulVec] at hclean
    exact (by simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul]
      using Cyclic.Family.scale hclean c⁻¹)
  · intro e s q hq
    rw [hJ e s q hq, smul_mulVec, GridFrames.exactView_smul, value_invariant _ hc]

/-- Three actual rows: direct, inverse-root direct, and reflected. -/
def direction (j : Fin 3) : Bool × Bool :=
  ![(false, false), (true, false), (false, true)] j

namespace ActualFrame

variable {V : ValuationSubring K} {ζ : K} {N : Pull.M K} {i : Fin 10} {D : Pull.M ℤ}
variable (M : ActualFrame V ζ N i D)

def raw (q : Pull.V ℚ) : Pull.V K := M.A.map V.subtype *ᵥ Pull.incl q

def chart (q : Pull.V ℚ) : Pull.V K := (M.raw q 0)⁻¹ • M.raw q

def proj (q : Pull.V ℚ) (j : Fin 3) : (Cyclic.E K).Point :=
  let d := direction j
  projection ζ (N *ᵥ Pull.incl q) (M.J d.1 d.2).1 (M.J d.1 d.2).2

theorem chart_x {q : Pull.V ℚ} (h0 : M.raw q 0 ≠ 0) : M.chart q 0 = 1 := by
  simp only [chart, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ h0]

theorem chart_clean {q : Pull.V ℚ} (hq : Pull.fi i q = 0) :
    Clean (M.chart q) :=
  Cyclic.Family.scale (M.clean q hq) (M.raw q 0)⁻¹

theorem proj_chart {q : Pull.V ℚ} (hq : Pull.fi i q = 0) (h0 : M.raw q 0 ≠ 0)
    (j : Fin 3) :
    M.proj q j =
      value (GridFrames.exactView (V.subtype M.ξ) (direction j).1 (direction j).2 (M.chart q)) := by
  unfold proj
  dsimp only
  rw [M.exact_projection _ _ q hq, chart, GridFrames.exactView_smul,
    value_invariant _ (inv_ne_zero h0)]
  rfl

theorem chart_eq_projective {q o : Pull.V ℚ} (he : M.chart q = M.chart o) :
    (M.raw q 0)⁻¹ • (Pull.incl q : Pull.V K) =
      (M.raw o 0)⁻¹ • (Pull.incl o : Pull.V K) := by
  let q' : Pull.V K := (M.raw q 0)⁻¹ • Pull.incl q
  let o' : Pull.V K := (M.raw o 0)⁻¹ • Pull.incl o
  have h : (M.A.map V.subtype) *ᵥ (q' - o') = 0 := by
    dsimp only [q', o']
    rw [Matrix.mulVec_sub, mulVec_smul, mulVec_smul]
    change M.chart q - M.chart o = 0
    exact sub_eq_zero.mpr he
  exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero M.det_ne h)

end ActualFrame

end FctCubeSeven.Smooth.OddFrame

end
end JoinSmoothOddFrame

section JoinSmoothNormResidue

/-!
Norm interpretations of actual valuation-ring congruences. The
threshold for a congruence modulo (m^2) is ‖m‖², even if the
valuation has nondiscrete depths.
-/
noncomputable section
open scoped NNReal

namespace FctCubeSeven.Smooth.NormResidue

variable (L : Type) [NormedField L] [IsUltrametricDist L]

abbrev integers : ValuationSubring L := (NormedField.valuation (K := L)).valuationSubring

theorem integral_iff (x : L) : x ∈ integers L ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply]
  rfl

theorem residue_zero_iff (x : integers L) :
    IsLocalRing.residue (integers L) x = 0 ↔ ‖(x : L)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff,
    NormedField.valuation_apply]
  rfl

theorem residue_eq_iff (x y : integers L) :
    IsLocalRing.residue (integers L) x = IsLocalRing.residue (integers L) y ↔
      ‖(x : L) - (y : L)‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub]
  exact residue_zero_iff L (x - y)

theorem norm_one_iff (x : integers L) :
    ‖(x : L)‖ = 1 ↔ IsLocalRing.residue (integers L) x ≠ 0 := by
  constructor
  · intro he hr
    have hh := (residue_zero_iff L x).mp hr
    rw [he] at hh
    exact (lt_irrefl 1) hh
  · intro hn
    apply le_antisymm ((integral_iff L (x : L)).mp x.2)
    exact le_of_not_gt (fun h => hn ((residue_zero_iff L x).mpr h))

theorem residue_char {p : ℕ} (hp : p.Prime) (h : ‖(p : L)‖ < 1) :
    CharP (IsLocalRing.ResidueField (integers L)) p := by
  apply (CharP.charP_iff_prime_eq_zero hp).mpr
  rw [← map_natCast (IsLocalRing.residue (integers L))]
  exact (residue_zero_iff L (p : integers L)).mpr h

theorem square_dvd_iff {m : ℕ} (hm : 0 < ‖(m : L)‖) (x : integers L) :
    (m : integers L) ^ 2 ∣ x ↔ ‖(x : L)‖ ≤ ‖(m : L)‖ ^ 2 := by
  constructor
  · rintro ⟨y, hxy⟩
    have he := congrArg (integers L).subtype hxy
    change (x : L) = (m : L) ^ 2 * (y : L) at he
    rw [he, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) ((integral_iff L (y : L)).mp y.2)
  · intro hx
    let u : L := (x : L) / (m : L) ^ 2
    have hu : ‖u‖ ≤ 1 := by
      rw [show u = (x : L) / (m : L) ^ 2 by rfl, norm_div, norm_pow,
        div_le_one₀ (pow_pos hm 2)]
      exact hx
    refine ⟨⟨u, (integral_iff L u).mpr hu⟩, (integers L).subtype_injective ?_⟩
    change (x : L) = (m : L) ^ 2 * u
    dsimp only [u]
    rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_pos_iff.mp hm))]

abbrev squareIdeal (m : ℕ) : Ideal (integers L) := Ideal.span {(m : integers L) ^ 2}

abbrev ModSquare (m : ℕ) := (integers L) ⧸ squareIdeal L m

@[simp]
theorem modulus_zero (m : ℕ) : ((m ^ 2 : ℕ) : ModSquare L m) = 0 := by
  have h : Ideal.Quotient.mk (squareIdeal L m) ((m : integers L) ^ 2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  simpa only [map_pow, map_natCast, Nat.cast_pow] using h

/-- Finite coefficient arithmetic modulo (m^2) maps to the exact
valuation-ring quotient. -/
def castSquare (m : ℕ) : ZMod (m ^ 2) →+* ModSquare L m :=
  ZMod.castHom (ringChar.dvd (modulus_zero L m)) (ModSquare L m)

theorem modSquare_eq_iff {m : ℕ} (hm : 0 < ‖(m : L)‖) (x y : integers L) :
    Ideal.Quotient.mk (squareIdeal L m) x = Ideal.Quotient.mk (squareIdeal L m) y ↔
      ‖(x : L) - (y : L)‖ ≤ ‖(m : L)‖ ^ 2 := by
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact square_dvd_iff L hm (x - y)

end FctCubeSeven.Smooth.NormResidue

end
end JoinSmoothNormResidue

section JoinSmoothGrid251

/-!
The finite second-order arithmetic for one C7 disk (row 167).
These closed checks are over the quadratic ring modulo 251², not
statements about the global points of the curve. All divisions in
the computation carry explicit inverse checks.
-/
namespace FctCubeSeven.Smooth.Grid251

abbrev R := QuadraticAlgebra (ZMod 63001) (-1) 0
abbrev S := QuadraticAlgebra (ZMod 251) (-1) 0
abbrev Triple (α : Type) := α × α × α

def conjInv (z : R) : R :=
  let s := (z.re ^ 2 + z.im ^ 2)⁻¹
  ⟨z.re * s, -z.im * s⟩

def unitInv (z : R) : Option R :=
  let s := conjInv z
  if z * s = 1 then some s else none

def R251 (z : R) : S := ⟨(z.re.val : ZMod 251), (z.im.val : ZMod 251)⟩

def digit (z : R) : Option S :=
  if R251 z = 0 then
    some ⟨((z.re.val / 251 : ℕ) : ZMod 251), ((z.im.val / 251 : ℕ) : ZMod 251)⟩
  else none

def zeta : R := ⟨32432, 52271⟩

def normalize (p : Triple R) : Option (Triple R) := do
  let inv ← unitInv p.1
  pure (1, p.2.1 * inv, p.2.2 * inv)

def baseO : Triple R := (6581, 7205, 17077)
def baseA : Triple R := (32706, 46830, 27069)
def baseB : Triple R := (39287, 54035, 44146)

def transform (e s : Bool) (p : Triple R) : Triple R :=
  let η := if e then zeta ^ 6 else zeta
  let t := η + η ^ 6
  let l := 1 - t ^ 2
  let (x, y, z) := p
  let (u, v, w) := if s then (x + t * y + l * z, t * x + l * y + z, l * x + y + t * z)
    else p
  (η * u, η ^ 4 * v, η ^ 2 * w)

structure Pt where
  x : R
  y : R
  deriving DecidableEq

def onCurve (p : Pt) : Prop := p.y ^ 2 = p.x ^ 3 - 35 * p.x - 98
instance (p : Pt) : Decidable (onCurve p) := inferInstanceAs (Decidable (_ = _))

def view (e s : Bool) (v : Triple R) : Option Pt := do
  let (x, y, z) := transform e s v
  let t := x * y * z
  let it ← unitInv t
  let u := x ^ 2 * y + y ^ 2 * z + z ^ 2 * x + t
  let v := x * y ^ 2 + y * z ^ 2 + z * x ^ 2
  let w := -3 * u + 2 * v + 4 * t
  let p : Pt := ⟨7 - 4 * u * it, 4 * w * it⟩
  if onCurve p then pure p else none

def step (P Q : Pt) (double : Bool) : Option Pt := do
  let inv ← unitInv (if double then 2 * P.y else P.x - Q.x)
  let m := (if double then 3 * P.x ^ 2 - 35 else P.y - Q.y) * inv
  let x := m ^ 2 - P.x - Q.x
  let H : Pt := ⟨x, m * (P.x - x) - P.y⟩
  if onCurve H then pure H else none

def ladder (P : Pt) : List Bool → Pt → Option Pt
  | [], Q => some Q
  | b :: bs, Q => do
    let D ← step Q Q true
    let T ← if b then step D P false else pure D
    ladder P bs T

def ordBits (o : ℕ) : List Bool :=
  match o with
  | 36 => [false, false, false, true, true]
  | 42 => [false, true, false, false, true]
  | 126 => [true, true, true, true, false, true]
  | 252 => [true, true, true, true, false, true, true]
  | _ => []

def anchorDigit (o : ℕ) (P : Pt) : Option S := do
  let bits := ordBits o
  if bits.foldl (fun a b => 2 * a + if b then 1 else 0) 1 + 1 ≠ o ∨ 252 % o ≠ 0
    then none
  else
    let Q ← ladder P bits P
    if R251 (Q.x - P.x) ≠ 0 ∨ R251 (Q.y + P.y) ≠ 0 then none
    else
      let inv ← unitInv (2 * (-P.y))
      digit ((252 / o : ℕ) * ((Q.x - P.x) * inv))

def tangentDigit (P Q : Pt) : Option S := do
  if R251 (Q.x - P.x) ≠ 0 ∨ R251 (Q.y - P.y) ≠ 0 then none
  else
    let inv ← unitInv (2 * P.y)
    digit (252 * (Q.x - P.x) * inv)

def vectorAnchor (o t : ℕ) (v : Triple R) : Option (Triple S) := do
  let p ← view false false v
  let q ← view true false v
  let r ← view false true v
  let a ← anchorDigit o p
  let b ← anchorDigit o q
  let c ← anchorDigit t r
  pure (a, b, c)

def vectorTangent (b a : Triple R) : Option (Triple S) := do
  let f (e s : Bool) : Option S := do
    let P ← view e s a
    let Q ← view e s b
    tangentDigit P Q
  let x ← f false false
  let y ← f true false
  let z ← f false true
  pure (x, y, z)

def sub (a b : Triple S) : Triple S :=
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

def det (a b c : Triple S) : S :=
  let (x, y, z) := a
  let (u, v, w) := b
  let (s, t, h) := c
  x * (v * h - w * t) - u * (y * h - z * t) + s * (y * w - z * v)

structure Output where
  U : Triple S
  V : Triple S
  W : Triple S
  determinant : S
  deriving DecidableEq

def check : Option Output := do
  let O ← normalize baseO
  let A ← normalize baseA
  let B ← normalize baseB
  let T0 ← vectorAnchor 252 42 O
  let T1 ← vectorAnchor 36 126 A
  let T2 ← vectorAnchor 252 126 B
  let (x, y, z) := O
  let hy := 1 + 3 * y ^ 2 * z
  let hz := y ^ 3 + 3 * z ^ 2
  let W ← vectorTangent (x, y + 251 * hz, z - 251 * hy) O
  let U := sub T1 T0
  let V := sub T2 T0
  pure ⟨U, V, W, det U V W⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem check_one :
    check = some ⟨(⟨184,150⟩, ⟨184,101⟩, ⟨102,224⟩),
      (⟨54,48⟩, ⟨54,203⟩, ⟨185,168⟩),
      (⟨183,224⟩, ⟨183,27⟩, ⟨156,200⟩), ⟨50,198⟩⟩ := by decide +kernel

theorem determinant_unit (O : Output) (h : check = some O) :
    O.determinant ≠ 0 := by
  rw [check_one] at h
  injection h with he
  rw [← he]
  decide +kernel

end FctCubeSeven.Smooth.Grid251

end JoinSmoothGrid251

section JoinSmoothGridCoefficients

/-!
Exact coefficient and digit semantics for the closed arithmetic.
The quadratic ring maps into any target ring equipped with a root
of minus one. Detecting a digit modulo 251² entails the corresponding
ring equality, not just a statement about the chosen representatives.
-/
namespace FctCubeSeven.Smooth.Grid251

variable {A B : Type*} [CommRing A] [CommRing B]

def quadraticHom (f : A →+* B) (I : B) (hI : I ^ 2 = -1) :
    QuadraticAlgebra A (-1) 0 →+* B where
  toFun z := f z.re + f z.im * I
  map_zero' := by simp
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' z w := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add, add_mul]
    ring
  map_mul' z w := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul,
      map_neg, map_one, zero_mul, add_zero]
    linear_combination -(f z.im) * f w.im * hI

theorem quadraticHom_apply (f : A →+* B) (I : B) (hI : I ^ 2 = -1)
    (z : QuadraticAlgebra A (-1) 0) :
    quadraticHom f I hI z = f z.re + f z.im * I := rfl

def liftDigit (a : S) : R := ⟨(a.re.val : ZMod 63001), (a.im.val : ZMod 63001)⟩

private theorem digit_component (a : ZMod 63001) (h : (a.val : ZMod 251) = 0) :
    a = (251 : ZMod 63001) * ((a.val / 251 : ℕ) : ZMod 63001) := by
  have ha := (ZMod.natCast_eq_zero_iff a.val 251).mp h
  have hd : 251 * (a.val / 251) = a.val := Nat.mul_div_cancel' ha
  exact (ZMod.natCast_zmod_val a).symm.trans (by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ZMod 63001)) hd.symm)

theorem digit_sound {a : R} {b : S} (h : digit a = some b) :
    a = (251 : R) * liftDigit b := by
  unfold digit at h
  split at h
  · rename_i ha
    injection h with hb
    have hre := congrArg (fun z : S => z.re) ha
    have him := congrArg (fun z : S => z.im) ha
    change (a.re.val : ZMod 251) = 0 at hre
    change (a.im.val : ZMod 251) = 0 at him
    have hR : a.re.val / 251 < 251 := Nat.div_lt_of_lt_mul a.re.val_lt
    have hI : a.im.val / 251 < 251 := Nat.div_lt_of_lt_mul a.im.val_lt
    have h251Re : (251 : R).re = (251 : ZMod 63001) := QuadraticAlgebra.re_ofNat 251
    have h251Im : (251 : R).im = 0 := QuadraticAlgebra.im_ofNat 251
    rw [← hb]
    ext
    · simpa [liftDigit, h251Re, h251Im, ZMod.val_natCast_of_lt hR] using digit_component a.re hre
    · simpa [liftDigit, h251Re, h251Im, ZMod.val_natCast_of_lt hI] using digit_component a.im him
  · contradiction

theorem checked_det_isUnit (O : Output) (h : check = some O) : IsUnit O.determinant := by
  rw [check_one] at h
  injection h with he
  rw [← he]
  exact IsUnit.of_mul_eq_one (⟨107, 8⟩ : S) (by decide +kernel)

end FctCubeSeven.Smooth.Grid251

end JoinSmoothGridCoefficients

section JoinSmoothGridMatch

/-!
Interpret the finite affine ladder in an actual elliptic group. The
coefficient arithmetic can map into any local quotient of the
valuation subring, including the quotient by 251². An inverse check
is used only when it proves existence of an actual integral inverse.
-/
noncomputable section

namespace FctCubeSeven.Smooth.Grid251

open WeierstrassCurve WeierstrassCurve.Affine C5.Formal

variable {L : Type} [Field L] {T : Type*} [CommRing T]
variable {V : ValuationSubring L} {φ : V →+* T} {F : R →+* T}

def Match (φ : V →+* T) (F : R →+* T) (x : L) (a : R) : Prop :=
  ∃ u : V, V.subtype u = x ∧ φ u = F a

namespace Match
variable {x y : L} {a b : R}

theorem nat (φ : V →+* T) (F : R →+* T) (n : ℕ) : Match φ F (n : L) (n : R) :=
  ⟨(n : V), by rw [map_natCast], by rw [map_natCast, map_natCast]⟩

theorem add (hx : Match φ F x a) (hy : Match φ F y b) : Match φ F (x + y) (a + b) := by
  obtain ⟨u, rfl, hu⟩ := hx
  obtain ⟨v, rfl, hv⟩ := hy
  exact ⟨u + v, map_add _ _ _, by rw [map_add, map_add, hu, hv]⟩

theorem sub (hx : Match φ F x a) (hy : Match φ F y b) : Match φ F (x - y) (a - b) := by
  obtain ⟨u, rfl, hu⟩ := hx
  obtain ⟨v, rfl, hv⟩ := hy
  exact ⟨u - v, map_sub _ _ _, by rw [map_sub, map_sub, hu, hv]⟩

theorem mul (hx : Match φ F x a) (hy : Match φ F y b) : Match φ F (x * y) (a * b) := by
  obtain ⟨u, rfl, hu⟩ := hx
  obtain ⟨v, rfl, hv⟩ := hy
  exact ⟨u * v, map_mul _ _ _, by rw [map_mul, map_mul, hu, hv]⟩

theorem pow (hx : Match φ F x a) (n : ℕ) : Match φ F (x ^ n) (a ^ n) := by
  obtain ⟨u, rfl, hu⟩ := hx
  exact ⟨u ^ n, map_pow _ _ _, by rw [map_pow, map_pow, hu]⟩

theorem inverse [IsLocalHom φ] (hx : Match φ F x a) (h : unitInv a = some b) :
    x ≠ 0 ∧ Match φ F x⁻¹ b := by
  have hI : a * b = 1 := by
    change (if a * conjInv a = 1 then some (conjInv a) else none) = some b at h
    by_cases he : a * conjInv a = 1
    · rw [ite_eq_left he] at h
      exact Option.some.inj h ▸ he
    · rw [ite_eq_right he] at h
      contradiction
  obtain ⟨v, rfl, hv⟩ := hx
  have hm : φ v * F b = 1 := by rw [hv, ← map_mul, hI, map_one]
  obtain ⟨u, rfl⟩ := isUnit_of_map_unit φ v (IsUnit.of_mul_eq_one _ hm)
  refine ⟨(u.isUnit.map V.subtype).ne_zero, ⟨↑(u⁻¹), by simp, ?_⟩⟩
  calc
    φ ↑(u⁻¹) = φ ↑(u⁻¹) * 1 := (mul_one _).symm
    _ = φ ↑(u⁻¹) * (φ (u : V) * F b) := by rw [hm]
    _ = F b := by rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

end Match

open Match

variable [DecidableEq L]

def MatchesPoint (φ : V →+* T) (F : R →+* T) (P : (E L).Point) (a : Pt) : Prop :=
  ∃ (x y : L) (h : (E L).Nonsingular x y),
    P = .some x y h ∧ Match φ F x a.x ∧ Match φ F y a.y

private theorem checked_some {α β : Type} (C : β → Prop) [DecidablePred C]
    (q : Option α) (g : α → β) (H : β)
    (h : q.bind (fun i => if C (g i) then some (g i) else none) = some H) :
    ∃ i, q = some i ∧ H = g i := by
  cases q with
  | none => contradiction
  | some i =>
    change (if C (g i) then some (g i) else none) = some H at h
    by_cases hi : C (g i)
    · rw [ite_eq_left hi] at h
      exact ⟨i, rfl, (Option.some.inj h).symm⟩
    · rw [ite_eq_right hi] at h
      contradiction

private def stepDen (P Q : Pt) (b : Bool) : R :=
  if b then 2 * P.y else P.x - Q.x

private def stepNum (P Q : Pt) (b : Bool) : R :=
  if b then 3 * P.x ^ 2 - 35 else P.y - Q.y

private def fromSlope (P Q : Pt) (m : R) : Pt :=
  let x := m ^ 2 - P.x - Q.x
  ⟨x, m * (P.x - x) - P.y⟩

private theorem step_data {P Q H : Pt} (b : Bool) (h : step P Q b = some H) :
    ∃ inv : R, unitInv (stepDen P Q b) = some inv ∧
      H = fromSlope P Q (stepNum P Q b * inv) :=
  checked_some onCurve (unitInv (stepDen P Q b))
    (fun i => fromSlope P Q (stepNum P Q b * i)) H h

private theorem match_add_formula
    {x y u v m : L} {p : (E L).Nonsingular x y} {q : (E L).Nonsingular u v}
    {X Y U M : R}
    (hx : Match φ F x X) (hy : Match φ F y Y) (hu : Match φ F u U)
    (hm : Match φ F m M)
    (hNot : ¬ (x = u ∧ y = (E L).negY u v))
    (hSlope : (E L).slope x u y v = m) :
    MatchesPoint φ F (.some x y p + .some u v q)
      ⟨M ^ 2 - X - U, M * (X - (M ^ 2 - X - U)) - Y⟩ := by
  let z := m ^ 2 - x - u
  let w := m * (x - z) - y
  have hZ : (E L).addX x u m = z := by simp only [addX, zero_mul, add_zero, sub_zero, z]
  have hW : (E L).addY x u y m = w := by
    rw [addY, negAddY, hZ]
    simp only [negY, zero_mul, sub_zero, w]
    ring
  have hN : (E L).Nonsingular z w := by
    simpa only [hSlope, hZ, hW] using nonsingular_add p q hNot
  have hZmatch := ((hm.pow 2).sub hx).sub hu
  refine ⟨z, w, hN, ?_, hZmatch, (hm.mul (hx.sub hZmatch)).sub hy⟩
  rw [Point.add_some hNot, Point.some.injEq]
  exact ⟨by rw [hSlope, hZ], by rw [hSlope, hW]⟩

/-- A successful modular secant or doubling step is an actual group
sum, with coordinates matching those in the checked computation. -/
theorem step_sound [IsLocalHom φ] {P Q H : Pt} {p q : (E L).Point} {b : Bool}
    (h : step P Q b = some H) (hp : MatchesPoint φ F p P)
    (hq : MatchesPoint φ F q Q) (hd : b = true → p = q) :
    MatchesPoint φ F (p + q) H := by
  obtain ⟨x, y, p, rfl, hx, hy⟩ := hp
  obtain ⟨u, v, q, rfl, hu, hv⟩ := hq
  obtain ⟨d, hI, hH⟩ := step_data b h
  cases b
  · change unitInv (P.x - Q.x) = some d at hI
    have hInv := (hx.sub hu).inverse hI
    have hne : x ≠ u := sub_ne_zero.mp hInv.1
    rw [hH]
    change MatchesPoint φ F (.some x y p + .some u v q)
      (fromSlope P Q ((P.y - Q.y) * d))
    exact match_add_formula hx hy hu ((hy.sub hv).mul hInv.2)
      (fun h => hne h.1) (by rw [slope_of_X_ne hne, div_eq_mul_inv])
  · have heq := hd rfl
    rw [Point.some.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    change unitInv (2 * P.y) = some d at hI
    have hden := ((Match.nat φ F 2).mul hy).inverse hI
    have hne : y ≠ (E L).negY x y := by
      intro he
      change y = -y - 0 * x - 0 at he
      simp only [zero_mul, sub_zero] at he
      apply hden.1
      linear_combination he
    rw [hH]
    change MatchesPoint φ F (.some x y p + .some x y q)
      (fromSlope P Q ((3 * P.x ^ 2 - 35) * d))
    have hslope : (E L).slope x x y y = (3 * x ^ 2 - 35) * (2 * y)⁻¹ := by
      rw [slope_of_Y_ne rfl hne]
      simp only [negY, zero_mul, sub_zero]
      rw [show y - -y = 2 * y by ring, div_eq_mul_inv]
      ring
    exact match_add_formula hx hy hu
      ((((Match.nat φ F 3).mul (hx.pow 2)).sub (Match.nat φ F 35)).mul hden.2)
      (fun h => hne h.2) hslope

/-- The verified whole finite ladder computes the named multiple in the
actual elliptic group, without any assumption of finite order there. -/
theorem ladder_sound [IsLocalHom φ] {P Q H : Pt} {p : (E L).Point}
    (bs : List Bool) (n : ℕ)
    (h : ladder P bs Q = some H) (hp : MatchesPoint φ F p P)
    (hq : MatchesPoint φ F (n • p) Q) :
    MatchesPoint φ F ((bs.foldl (fun a b => 2 * a + if b then 1 else 0) n) • p) H := by
  induction bs generalizing n Q with
  | nil =>
    simp only [ladder, Option.some.injEq] at h
    simpa only [List.foldl_nil, ← h] using hq
  | cons b bs ih =>
    rw [ladder] at h
    change (step Q Q true).bind
      (fun D => if b then (step D P false).bind (ladder P bs)
        else (some D).bind (ladder P bs)) = some H at h
    cases hD : step Q Q true with
    | none => rw [hD, Option.bind_none] at h; contradiction
    | some D =>
      rw [hD, Option.bind_some] at h
      have hMD := step_sound hD hq hq (fun _ => rfl)
      have h₂ : MatchesPoint φ F ((2 * n) • p) D := by
        rw [two_mul, add_nsmul]
        exact hMD
      cases b
      · change ladder P bs D = some H at h
        change MatchesPoint φ F
          ((bs.foldl (fun a b => 2 * a + if b then 1 else 0) (2 * n + 0)) • p) H
        rw [add_zero]
        exact ih (2 * n) h h₂
      · change (step D P false).bind (ladder P bs) = some H at h
        cases hE : step D P false with
        | none => rw [hE, Option.bind_none] at h; contradiction
        | some G =>
          rw [hE, Option.bind_some] at h
          have hMG := step_sound hE h₂ hp (by intro hb; cases hb)
          have h₃ : MatchesPoint φ F ((2 * n + 1) • p) G := by
            rw [succ_nsmul]
            exact hMG
          exact ih (2 * n + 1) h h₃

end FctCubeSeven.Smooth.Grid251

end
end JoinSmoothGridMatch

section JoinSmoothGridView

/-!
Exact interpretation of the modular normalization and cyclic chart.
Together with ladder_sound, a successful affine calculation can start
from the actual projected anchor coordinates rather than a synthetic
elliptic point over a finite ring.
-/
noncomputable section

namespace FctCubeSeven.Smooth.Grid251

open WeierstrassCurve WeierstrassCurve.Affine C5.Formal Octic.Flex
open Matrix

variable {L : Type} [Field L] [DecidableEq L] {T : Type*} [CommRing T]
variable {V : ValuationSubring L} {φ : V →+* T} {F : R →+* T}

def MatchTriple (φ : V →+* T) (F : R →+* T) (p : Triple L) (q : Triple R) : Prop :=
  Match φ F p.1 q.1 ∧ Match φ F p.2.1 q.2.1 ∧ Match φ F p.2.2 q.2.2

theorem normalize_sound [IsLocalHom φ] {p : Triple L} {q a : Triple R}
    (h : normalize q = some a) (hp : MatchTriple φ F p q) :
    p.1 ≠ 0 ∧ MatchTriple φ F (1, p.2.1 / p.1, p.2.2 / p.1) a := by
  cases hi : unitInv q.1 with
  | none => simp [normalize, hi] at h
  | some d =>
    have he : (1, q.2.1 * d, q.2.2 * d) = a := by simpa [normalize, hi] using h
    have hm := hp.1.inverse hi
    rw [← he]
    have h1 : Match φ F (1 : L) (1 : R) := by
      simpa only [Nat.cast_one] using Match.nat φ F 1
    exact ⟨hm.1, h1, by simpa only [div_eq_mul_inv] using hp.2.1.mul hm.2,
      by simpa only [div_eq_mul_inv] using hp.2.2.mul hm.2⟩

def transformOver (ξ : L) (e s : Bool) (p : Triple L) : Triple L :=
  let η := if e then ξ ^ 6 else ξ
  let t := η + η ^ 6
  let l := 1 - t ^ 2
  let (x, y, z) := p
  let (u, v, w) := if s then (x + t * y + l * z, t * x + l * y + z, l * x + y + t * z)
    else p
  (η * u, η ^ 4 * v, η ^ 2 * w)

theorem transform_sound {ξ : L} (hξ : Match φ F ξ zeta) (e s : Bool)
    {p : Triple L} {q : Triple R} (hq : MatchTriple φ F p q) :
    MatchTriple φ F (transformOver ξ e s p) (transform e s q) := by
  let η := if e then ξ ^ 6 else ξ
  let k := if e then zeta ^ 6 else zeta
  have hη : Match φ F η k := by
    cases e
    · exact hξ
    · exact hξ.pow 6
  have ht := hη.add (hη.pow 6)
  have h1 : Match φ F (1 : L) (1 : R) := by
    simpa only [Nat.cast_one] using Match.nat φ F 1
  have hl := h1.sub (ht.pow 2)
  obtain ⟨x, y, z⟩ := p
  obtain ⟨a, b, c⟩ := q
  obtain ⟨hx, hy, hz⟩ := hq
  cases s
  · exact ⟨hη.mul hx, (hη.pow 4).mul hy, (hη.pow 2).mul hz⟩
  · exact ⟨hη.mul ((hx.add (ht.mul hy)).add (hl.mul hz)),
      (hη.pow 4).mul (((ht.mul hx).add (hl.mul hy)).add hz),
      (hη.pow 2).mul (((hl.mul hx).add hy).add (ht.mul hz))⟩

/-- The affine formulas that occur in the successful finite view. -/
def affineAt (p : Triple R) (g : R) : Pt :=
  let (r,t,u) := p
  let T := r*t*u
  let U := r^2*t+t^2*u+u^2*r+T
  let V := r*t^2+t*u^2+u*r^2
  let W := -3*U+2*V+4*T
  ⟨7-4*U*g, 4*W*g⟩

theorem view_payload (e s : Bool) {a : Triple R} {b : Pt} (h : view e s a = some b) :
    ∃ g : R, unitInv ((transform e s a).1*(transform e s a).2.1*(transform e s a).2.2) = some g ∧
      affineAt (transform e s a) g = b := by
  generalize he : transform e s a = p
  unfold view at h
  rw [he] at h
  obtain ⟨r,t,u⟩ := p
  change ((unitInv (r*t*u)).bind (fun g =>
    if onCurve (affineAt (r,t,u) g) then some (affineAt (r,t,u) g) else none)) = some b at h
  obtain ⟨g,hg,hp⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨g,hg,?_⟩
  by_cases hc : onCurve (affineAt (r,t,u) g)
  · rw [ite_eq_left hc] at hp
    exact Option.some.inj hp
  · rw [ite_eq_right hc] at hp
    cases hp

variable [CharZero L]

theorem view_sound (e s : Bool) {a : Triple R} {b : Pt} {p : Triple L}
    (h : view e s a = some b) (hp : MatchTriple φ F p (transform e s a))
    (hK : Octic.klein p.1 p.2.1 p.2.2 = 0) [IsLocalHom φ] :
    MatchesPoint φ F (Cyclic.image p.1 p.2.1 p.2.2 hK) b := by
  obtain ⟨g,hg,hb⟩ := view_payload e s h
  obtain ⟨x, y, z⟩ := p
  generalize ha : transform e s a = q at hp
  rw [ha] at hg hb
  obtain ⟨r,t,u⟩ := q
  obtain ⟨hx,hy,hz⟩ := hp
  have hT := (hx.mul hy).mul hz
  have hInv := hT.inverse hg
  let U := r ^ 2 * t + t ^ 2 * u + u ^ 2 * r + r * t * u
  let D := r * t ^ 2 + t * u ^ 2 + u * r ^ 2
  let W₀ := -3 * U + 2 * D + 4 * (r * t * u)
  let S : Pt := ⟨7 - 4 * U * g, 4 * W₀ * g⟩
  have hS : S = b := hb
  have hU : Match φ F (Cyclic.U x y z) U :=
    (((hx.pow 2).mul hy).add ((hy.pow 2).mul hz)).add ((hz.pow 2).mul hx) |>.add hT
  have hD : Match φ F (Cyclic.V x y z) D :=
    (hx.mul (hy.pow 2)).add (hy.mul (hz.pow 2)) |>.add (hz.mul (hx.pow 2))
  have hm2 : Match φ F (2 : L) (2 : R) := by
    simpa only [Nat.cast_ofNat] using Match.nat φ F 2
  have hm3 : Match φ F (-3 : L) (-3 : R) := by
    simpa only [Nat.cast_zero, Nat.cast_ofNat, zero_sub] using (Match.nat φ F 0).sub (Match.nat φ F 3)
  have hm4 : Match φ F (4 : L) (4 : R) := by
    simpa only [Nat.cast_ofNat] using Match.nat φ F 4
  have hm7 : Match φ F (7 : L) (7 : R) := by
    simpa only [Nat.cast_ofNat] using Match.nat φ F 7
  have hW : Match φ F (Cyclic.W x y z) W₀ := by
    simpa only [Cyclic.W, W₀, mul_assoc] using ((hm3.mul hU).add (hm2.mul hD)).add (hm4.mul hT)
  have hX : Match φ F (Cyclic.X x y z) S.x := by
    simpa only [Cyclic.X, div_eq_mul_inv] using hm7.sub ((hm4.mul hU).mul hInv.2)
  have hY : Match φ F (Cyclic.Y x y z) S.y := by
    simpa only [Cyclic.Y, div_eq_mul_inv] using (hm4.mul hW).mul hInv.2
  rw [← hS]
  refine ⟨Cyclic.X x y z, Cyclic.Y x y z, Cyclic.finite_lift hK hInv.1, ?_, hX, hY⟩
  exact Cyclic.image_finite hK hInv.1


end FctCubeSeven.Smooth.Grid251

end
end JoinSmoothGridView

section JoinSmoothOddFrameMatch

/-!
Interpret the concrete quadratic-ring calculations in the actual
251-adic chart. Both the integral matrix and the chosen seventh root
are compared modulo (251²), not merely in the residue field.
-/
noncomputable section

namespace FctCubeSeven.Smooth.OddFrame
open Matrix Octic Grid251 NormResidue

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]

abbrev q251 : integers K →+* ModSquare K 251 :=
  Ideal.Quotient.mk (squareIdeal K 251)

omit [CharZero K] in
theorem q251_eq_of_dvd {x y : integers K} (h : (251 : integers K)^2 ∣ x - y) :
    q251 x = q251 y := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)

theorem q251_local (hr : ‖(251 : K)‖ < 1) : IsLocalHom (q251 (K := K)) := by
  let ρ := IsLocalRing.residue (integers K)
  have hp : ρ (251 : integers K) = 0 :=
    (residue_zero_iff K (251 : integers K)).mpr (by
      change ‖(integers K).subtype (251 : integers K)‖ < 1
      rwa [map_ofNat])
  have hle : squareIdeal K 251 ≤ RingHom.ker ρ := by
    refine Ideal.span_le.mpr ?_
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    change ρ w = 0
    rw [hw]
    change ρ ((251 : integers K)^2) = 0
    rw [map_pow, hp, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have ht : squareIdeal K 251 ≠ ⊤ := ne_top_of_le_ne_top (RingHom.ker_ne_top ρ) hle
  let _ : Nontrivial (ModSquare K 251) := Ideal.Quotient.nontrivial_iff.mpr ht
  exact IsLocalHom.of_surjective q251 Ideal.Quotient.mk_surjective

def castVec (T : Type) [Ring T] (v : Pull.V ℤ) : Pull.V T :=
  fun j => (v j : T)

def coordsTriple {T : Type} (v : Pull.V T) : Triple T :=
  (v 0, v 1, v 2)

namespace ActualFrame

variable {ζ : K} {N : Pull.M K} {i : Fin 10} {D : Pull.M ℤ}
variable (M : ActualFrame (integers K) ζ N i D)

private theorem square_I : (q251 M.I)^2 = -1 := by
  rw [← map_pow, M.I_sq, map_neg, map_one]

def coefficients : R →+* ModSquare K 251 :=
  quadraticHom (castSquare K 251) (q251 M.I) M.square_I

theorem root_match : Match q251 M.coefficients ((integers K).subtype M.ξ) zeta := by
  refine ⟨M.ξ, rfl, ?_⟩
  calc
    q251 M.ξ = q251 (32432 + 52271 * M.I) := q251_eq_of_dvd M.root_lift
    _ = M.coefficients zeta := by
      change q251 (32432 + 52271 * M.I) =
        castSquare K 251 (32432 : ZMod 63001) +
          castSquare K 251 (52271 : ZMod 63001) * q251 M.I
      simp only [map_add, map_mul, map_ofNat]

theorem raw_coord_match (w : Pull.V ℤ) (j : Fin 3) :
    Match q251 M.coefficients (M.raw (castVec ℚ w) j) (((D *ᵥ w) j : ℤ) : R) := by
  let V := integers K
  let B := D.map (Int.castRingHom V)
  have hsub : V.subtype ∘ castVec V w = Pull.incl (castVec ℚ w) := by
    funext k
    simp only [castVec, Function.comp_apply, Pull.incl, map_intCast, Rat.cast_intCast]
  have hB : B.map q251 = M.A.map q251 := by
    ext u v
    change q251 ((D u v : ℤ) : V) = q251 (M.A u v)
    exact (q251_eq_of_dvd (M.entries u v)).symm
  have hD : (((D *ᵥ w) j : ℤ) : V) = (B *ᵥ castVec V w) j := by
    exact RingHom.map_mulVec (Int.castRingHom V) D w j
  refine ⟨(M.A *ᵥ castVec V w) j, ?_, ?_⟩
  · change V.subtype ((M.A *ᵥ castVec V w) j) =
      (M.A.map V.subtype *ᵥ Pull.incl (castVec ℚ w)) j
    rw [← hsub]
    exact RingHom.map_mulVec V.subtype M.A (castVec V w) j
  · calc
      q251 ((M.A *ᵥ castVec V w) j) =
          ((M.A.map q251) *ᵥ (q251 ∘ castVec V w)) j :=
        RingHom.map_mulVec q251 M.A (castVec V w) j
      _ = q251 ((B *ᵥ castVec V w) j) := by rw [← hB, ← RingHom.map_mulVec]
      _ = M.coefficients (((D *ᵥ w) j : ℤ) : R) := by rw [← hD, map_intCast, map_intCast]

theorem raw_triple_match (w : Pull.V ℤ) :
    MatchTriple q251 M.coefficients (coordsTriple (M.raw (castVec ℚ w)))
      (coordsTriple (castVec R (D *ᵥ w))) :=
  ⟨M.raw_coord_match w 0, M.raw_coord_match w 1, M.raw_coord_match w 2⟩

theorem chart_match (hr : ‖(251 : K)‖ < 1) (w : Pull.V ℤ) {a : Triple R}
    (ha : normalize (coordsTriple (castVec R (D *ᵥ w))) = some a) :
    M.raw (castVec ℚ w) 0 ≠ 0 ∧
      MatchTriple q251 M.coefficients (coordsTriple (M.chart (castVec ℚ w))) a := by
  classical
  let _ : IsLocalHom (q251 (K := K)) := q251_local hr
  obtain ⟨h0, hMatch⟩ := normalize_sound ha (M.raw_triple_match w)
  refine ⟨h0, ?_⟩
  have he : coordsTriple (M.chart (castVec ℚ w)) =
      (1, M.raw (castVec ℚ w) 1 / M.raw (castVec ℚ w) 0,
        M.raw (castVec ℚ w) 2 / M.raw (castVec ℚ w) 0) := by
    change (M.chart (castVec ℚ w) 0, M.chart (castVec ℚ w) 1, M.chart (castVec ℚ w) 2) = _
    rw [M.chart_x h0]
    simp only [chart, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [he]
  exact hMatch

end ActualFrame

end FctCubeSeven.Smooth.OddFrame

end
end JoinSmoothOddFrameMatch

section JoinSmoothGridOptionData

/-! Successful finite 251² calculations expose precisely the elliptic
points and digits needed by the actual chart soundness theorems. -/
namespace FctCubeSeven.Smooth.Grid251

/-- The order in which `vectorAnchor` and `vectorTangent` evaluate their
three projections. -/
def calcDirection (j : Fin 3) : Bool × Bool :=
  ![(false, false), (true, false), (false, true)] j

def tripleAt {A : Type} (v : Triple A) (j : Fin 3) : A :=
  ![v.1, v.2.1, v.2.2] j

theorem vectorAnchor_certificate {o t : ℕ} {v : Triple R} {w : Triple S}
    (h : vectorAnchor o t v = some w) :
    ∃ P : Fin 3 → Pt, ∀ j : Fin 3,
      view (calcDirection j).1 (calcDirection j).2 v = some (P j) ∧
      anchorDigit (if j = 2 then t else o) (P j) = some (tripleAt w j) := by
  change (view false false v >>= fun p =>
    view true false v >>= fun q => view false true v >>= fun r =>
    anchorDigit o p >>= fun a => anchorDigit o q >>= fun b =>
    anchorDigit t r >>= fun c => some (a, b, c)) = some w at h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  have hw : (a, b, c) = w := Option.some.inj h
  subst w
  refine ⟨![p, q, r], ?_⟩
  intro j
  fin_cases j
  · exact ⟨hp, ha⟩
  · exact ⟨hq, hb⟩
  · exact ⟨hr, hc⟩

theorem vectorTangent_certificate {a b : Triple R} {w : Triple S}
    (h : vectorTangent b a = some w) :
    ∃ P Q : Fin 3 → Pt, ∀ j : Fin 3,
      view (calcDirection j).1 (calcDirection j).2 a = some (P j) ∧
      view (calcDirection j).1 (calcDirection j).2 b = some (Q j) ∧
      tangentDigit (P j) (Q j) = some (tripleAt w j) := by
  let test (e s : Bool) : Option S :=
    view e s a >>= fun p => view e s b >>= fun q => tangentDigit p q
  have unpack (e s : Bool) (d : S) (he : test e s = some d) :
      ∃ p q : Pt, view e s a = some p ∧ view e s b = some q ∧ tangentDigit p q = some d := by
    change (view e s a >>= fun p => view e s b >>= fun q => tangentDigit p q) = some d at he
    obtain ⟨p, hp, he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨q, hq, he⟩ := Option.bind_eq_some_iff.mp he
    exact ⟨p, q, hp, hq, he⟩
  change (test false false >>= fun x =>
    test true false >>= fun y => test false true >>= fun z => some (x, y, z)) = some w at h
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
  have hw : (x, y, z) = w := Option.some.inj h
  subst w
  obtain ⟨p₀, q₀, hp₀, hq₀, h₀⟩ := unpack false false x hx
  obtain ⟨p₁, q₁, hp₁, hq₁, h₁⟩ := unpack true false y hy
  obtain ⟨p₂, q₂, hp₂, hq₂, h₂⟩ := unpack false true z hz
  refine ⟨![p₀, p₁, p₂], ![q₀, q₁, q₂], ?_⟩
  intro j
  fin_cases j
  · exact ⟨hp₀, hq₀, h₀⟩
  · exact ⟨hp₁, hq₁, h₁⟩
  · exact ⟨hp₂, hq₂, h₂⟩

end FctCubeSeven.Smooth.Grid251

end JoinSmoothGridOptionData

section JoinSmoothOddDiskRows

/-!
The exact integer frame controls the radius of a protected disk.
Equal residues in a possibly nondiscrete valuation alone would only
give a strict bound by one. Here the actual entries are congruent to
an integer matrix modulo 251² and the cross numerator is divisible
by 251 over the integers, giving the required actual 251 radius.
-/
noncomputable section
namespace FctCubeSeven.Smooth.OddFrame.ActualFrame

open Matrix Octic NormResidue
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {ζ : K} {N : Pull.M K} {i : Fin 10} {D : Pull.M ℤ}
variable (M : ActualFrame (integers K) ζ N i D)

def rawLift (w : Pull.V ℤ) (j : Fin 3) : integers K :=
  (M.A *ᵥ castVec (integers K) w) j

theorem rawLift_coe (w : Pull.V ℤ) (j : Fin 3) :
    ((M.rawLift w j : integers K) : K) = M.raw (castVec ℚ w) j := by
  have hsub : (integers K).subtype ∘ castVec (integers K) w =
      Pull.incl (castVec ℚ w) := by
    funext k
    simp only [castVec, Function.comp_apply, Pull.incl, map_intCast, Rat.cast_intCast]
  change (integers K).subtype ((M.A *ᵥ castVec (integers K) w) j) =
    (M.A.map (integers K).subtype *ᵥ Pull.incl (castVec ℚ w)) j
  rw [← hsub]
  exact RingHom.map_mulVec (integers K).subtype M.A (castVec (integers K) w) j

theorem rawLift_congr (w : Pull.V ℤ) (j : Fin 3) :
    (251 : integers K) ^ 2 ∣ M.rawLift w j - ((D *ᵥ w) j : integers K) := by
  have hV : GridFrames.vint (integers K) (w 0) (w 1) (w 2) = castVec (integers K) w := by
    funext k
    fin_cases k <;> rfl
  have hZ : GridFrames.vint ℤ (w 0) (w 1) (w 2) = w := by
    funext k
    fin_cases k <;> simp [GridFrames.vint]
  have hh := GridFrames.lift_coordinates M.entries (w 0) (w 1) (w 2) j
  simpa only [hV, hZ, rawLift, Nat.cast_ofNat] using hh

private theorem rawLift_dvd (w : Pull.V ℤ) (j : Fin 3) :
    (251 : integers K) ∣ M.rawLift w j - ((D *ᵥ w) j : integers K) :=
  (dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)).trans (M.rawLift_congr w j)

theorem first_unit (hr : ‖(251 : K)‖ < 1) (w : Pull.V ℤ)
    (h : ((D *ᵥ w) 0 : ZMod 251) ≠ 0) : ‖M.raw (castVec ℚ w) 0‖ = 1 := by
  let ρ := IsLocalRing.residue (integers K)
  let _ : CharP (IsLocalRing.ResidueField (integers K)) 251 :=
    residue_char K (by norm_num : Nat.Prime 251) hr
  have hp : ρ (251 : integers K) = 0 :=
    (residue_zero_iff K (251 : integers K)).mpr (by
      change ‖(integers K).subtype (251 : integers K)‖ < 1
      rwa [map_ofNat])
  obtain ⟨r, hrw⟩ := M.rawLift_dvd w 0
  have he := congrArg ρ hrw
  rw [map_sub, map_intCast, map_mul, hp, zero_mul] at he
  rw [← M.rawLift_coe w 0]
  apply (norm_one_iff K _).mpr
  change ρ (M.rawLift w 0) ≠ 0
  rw [sub_eq_zero.mp he]
  intro hz
  exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd ((D *ᵥ w) 0) 251).mpr
    ((CharP.intCast_eq_zero_iff (IsLocalRing.ResidueField (integers K)) 251 _).mp hz))

omit [CharZero K] in
private theorem dvd_mul_approx {a b x y : integers K}
    (ha : (251 : integers K) ∣ x - a) (hb : (251 : integers K) ∣ y - b) :
    (251 : integers K) ∣ x*y - a*b := by
  rw [show x*y-a*b = (x-a)*y + a*(y-b) by ring]
  exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)

private theorem cross_dvd (w o : Pull.V ℤ) (j : Fin 3)
    (h : (((D *ᵥ w) j : ℤ) : ZMod 251) * (((D *ᵥ o) 0 : ℤ) : ZMod 251) =
      (((D *ᵥ o) j : ℤ) : ZMod 251) * (((D *ᵥ w) 0 : ℤ) : ZMod 251)) :
    (251 : integers K) ∣ M.rawLift w j * M.rawLift o 0 - M.rawLift o j * M.rawLift w 0 := by
  let a := (D *ᵥ w) j
  let b := (D *ᵥ o) 0
  let c := (D *ᵥ o) j
  let d := (D *ᵥ w) 0
  have hprod : (251 : ℤ) ∣ a*b-c*d := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa only [Int.cast_sub, Int.cast_mul] using sub_eq_zero.mpr h
  obtain ⟨r, hr⟩ := hprod
  have hv : (251 : integers K) ∣ (a : integers K)*(b : integers K) -
      (c : integers K)*(d : integers K) := by
    refine ⟨(r : integers K), ?_⟩
    exact_mod_cast hr
  have h1 := dvd_mul_approx (M.rawLift_dvd w j) (M.rawLift_dvd o 0)
  have h2 := dvd_mul_approx (M.rawLift_dvd o j) (M.rawLift_dvd w 0)
  change (251 : integers K) ∣ M.rawLift w j * M.rawLift o 0 -
    (a : integers K)*(b : integers K) at h1
  change (251 : integers K) ∣ M.rawLift o j * M.rawLift w 0 -
    (c : integers K)*(d : integers K) at h2
  rw [show M.rawLift w j * M.rawLift o 0 - M.rawLift o j * M.rawLift w 0 =
    ((M.rawLift w j * M.rawLift o 0 - (a : integers K)*(b : integers K)) -
      (M.rawLift o j * M.rawLift w 0 - (c : integers K)*(d : integers K))) +
      ((a : integers K)*(b : integers K) - (c : integers K)*(d : integers K)) by ring]
  exact dvd_add (dvd_sub h1 h2) hv

omit [CharZero K] in
private theorem norm_cross_of_dvd {x : integers K} (hx : (251 : integers K) ∣ x) :
    ‖(x : K)‖ ≤ ‖(251 : K)‖ := by
  obtain ⟨v, hv⟩ := hx
  have h := congrArg (integers K).subtype hv
  rw [map_mul, map_ofNat] at h
  change ‖(integers K).subtype x‖ ≤ ‖(251 : K)‖
  rw [h, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) ((integral_iff K (v : K)).mp v.2)

theorem chart_close_of_cross (hr : ‖(251 : K)‖ < 1) (w o : Pull.V ℤ)
    (hw : ((D *ᵥ w) 0 : ZMod 251) ≠ 0) (ho : ((D *ᵥ o) 0 : ZMod 251) ≠ 0)
    (j : Fin 3)
    (hc : (((D *ᵥ w) j : ℤ) : ZMod 251) * (((D *ᵥ o) 0 : ℤ) : ZMod 251) =
      (((D *ᵥ o) j : ℤ) : ZMod 251) * (((D *ᵥ w) 0 : ℤ) : ZMod 251)) :
    ‖M.chart (castVec ℚ w) j - M.chart (castVec ℚ o) j‖ ≤ ‖(251 : K)‖ := by
  have hW := M.first_unit hr w hw
  have hO := M.first_unit hr o ho
  have hW₀ : M.raw (castVec ℚ w) 0 ≠ 0 := norm_pos_iff.mp (by rw [hW]; exact zero_lt_one)
  have hO₀ : M.raw (castVec ℚ o) 0 ≠ 0 := norm_pos_iff.mp (by rw [hO]; exact zero_lt_one)
  have hm := norm_cross_of_dvd (M.cross_dvd w o j hc)
  change ‖(integers K).subtype (M.rawLift w j * M.rawLift o 0 -
    M.rawLift o j * M.rawLift w 0)‖ ≤ _ at hm
  rw [map_sub, map_mul, map_mul] at hm
  change ‖(M.rawLift w j : K) * (M.rawLift o 0 : K) -
    (M.rawLift o j : K) * (M.rawLift w 0 : K)‖ ≤ _ at hm
  rw [M.rawLift_coe, M.rawLift_coe, M.rawLift_coe, M.rawLift_coe] at hm
  have hs (v : Pull.V ℤ) :
      M.chart (castVec ℚ v) j = M.raw (castVec ℚ v) j / M.raw (castVec ℚ v) 0 := by
    simp only [chart, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [hs, hs, div_sub_div _ _ hW₀ hO₀, norm_div, norm_mul, hW, hO, mul_one, div_one]
  simpa only [mul_comm] using hm

end FctCubeSeven.Smooth.OddFrame.ActualFrame

end
end JoinSmoothOddDiskRows

section JoinSmoothInfinitesimal

/-!
Higher-order addition in the infinity chart on the cyclic elliptic quotient.
The estimates are valid over an arbitrary ultrametric normed field. They
do not make any assertion about which rational points occupy a residue disk.
-/
noncomputable section

namespace FctCubeSeven.Smooth.Infinitesimal

open WeierstrassCurve WeierstrassCurve.Affine C5.Formal

variable {L : Type} [NormedField L] [IsUltrametricDist L] [DecidableEq L]
variable {r : ℝ} {P Q : (E L).Point}

omit [IsUltrametricDist L] [DecidableEq L] in
private theorem product_le {x y : L} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x * y‖ ≤ a * b := by
  rw [norm_mul]
  exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

omit [IsUltrametricDist L] [DecidableEq L] in
private theorem product {x y : L} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x * y‖ ≤ r ^ 2 := by
  rw [sq]
  exact product_le hx hy

omit [IsUltrametricDist L] [DecidableEq L] in
private theorem square {x : L} (hx : ‖x‖ ≤ r) : ‖x ^ 2‖ ≤ r ^ 2 := by
  rw [sq]
  exact product hx hx

omit [DecidableEq L] in
private theorem absolute_unit {z : L} (hr : r ≤ 1 / 4) (hz : ‖z‖ ≤ r) :
    ‖1 + z‖ = 1 := by
  have h : ‖z‖ < ‖(1 : L)‖ := by rw [norm_one]; linarith
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le, norm_one]

omit [DecidableEq L] in
private theorem absolute_unit_sub {z : L} (hr : r ≤ 1 / 4) (hz : ‖z‖ ≤ r) :
    ‖1 - z‖ = 1 := by
  rw [sub_eq_add_neg]
  exact absolute_unit hr (by rwa [norm_neg])

omit [IsUltrametricDist L] [DecidableEq L] in
private theorem ordinate_ne {x y : L} {p : (E L).Nonsingular x y}
    (h : Near r (.some x y p)) : y ≠ 0 := by
  intro he
  rcases h.1 with h' | h'
  · cases h'
  · exact h' (by simp [w, he])

/-- The additive chart at infinity has an error of order at least five. -/
theorem add_error (hr : 0 < r) (hr' : r ≤ 1 / 4) (hp : Near r P) (hq : Near r Q) :
    ‖t (P + Q) - (t P + t Q)‖ ≤ r ^ 5 := by
  have hr₁ : r ≤ 1 := by linarith
  have hr₂ : r ^ 2 ≤ r := by rw [sq]; exact mul_le_of_le_one_left hr.le hr₁
  have hr₅ := pow_nonneg hr.le 5
  rcases P with _ | ⟨x, y, p⟩
  · change ‖t (0 + Q) - (0 + t Q)‖ ≤ r ^ 5
    rwa [zero_add, zero_add, sub_self, norm_zero]
  rcases Q with _ | ⟨u, v, q⟩
  · rw [show (Point.zero : (E L).Point) = 0 by rfl, add_zero]
    simpa only [show t (0 : (E L).Point) = 0 by rfl, add_zero, sub_self, norm_zero] using hr₅
  by_cases hxy : x = u ∧ y = (E L).negY u v
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    have he : t (.some x y p) + t (.some u v q) = 0 := by
      have hy : y = -v := by simpa [E, W, negY] using hxy.2
      simp [t, hxy.1, hy, neg_div, div_neg]
    rw [he, show t (0 : (E L).Point) = 0 by rfl, sub_zero, norm_zero]
    exact hr₅
  let a := -x / y
  let b := -u / v
  let d := -1 / y
  let e := -1 / v
  have ha : ‖a‖ ≤ r := hp.2.1
  have hb : ‖b‖ ≤ r := hq.2.1
  have hd : ‖d‖ ≤ r := hp.2.2
  have he : ‖e‖ ≤ r := hq.2.2
  let D := 1 - (-35 : L) * a * (d + e) - (-98 : L) * (d ^ 2 + d * e + e ^ 2)
  let N := a ^ 2 + a * b + b ^ 2 + (-35 : L) * e ^ 2
  let α := N / D
  let γ := d - α * a
  let A := 1 + (-35 : L) * α ^ 2 + (-98 : L) * α ^ 3
  let β := (2 * (-35 : L) * α * γ + 3 * (-98 : L) * α ^ 2 * γ) / A
  have hD : ‖D‖ = 1 := by
    unfold D
    rw [← sub_add_eq_sub_sub]
    apply absolute_unit_sub hr'
    exact (sum (product (times scalarB ha) (sum hd he))
      (times scalarC (sum (sum (square hd) (product hd he)) (square he)))).trans hr₂
  have hD' : D ≠ 0 := norm_ne_zero_iff.mp (by rw [hD]; norm_num)
  have hα : ‖α‖ ≤ r ^ 2 := by
    rw [show α = N / D by rfl, norm_div, hD, div_one]
    exact sum (sum (sum (square ha) (product ha hb)) (square hb)) (times scalarB (square he))
  have hαr := hα.trans hr₂
  have hα₁ := hαr.trans hr₁
  have hd₃ : ‖d‖ ≤ r ^ 3 := by
    change ‖w (.some x y p)‖ ≤ r ^ 3
    rw [hp.norm_w hr']
    exact pow_le_pow_left₀ (norm_nonneg _) ha 3
  have hγ : ‖γ‖ ≤ r ^ 3 := by
    refine diff hd₃ ?_
    rw [show r ^ 3 = r ^ 2 * r by ring]
    exact product_le hα ha
  have hA : ‖A‖ = 1 := by
    unfold A
    rw [add_assoc]
    apply absolute_unit hr'
    exact sum (times scalarB ((square hαr).trans hr₂))
      (times scalarC (by rw [pow_succ]; exact times ((square hαr).trans (hr₂.trans hr₁)) hαr))
  have hA' : A ≠ 0 := norm_ne_zero_iff.mp (by rw [hA]; norm_num)
  have hβ : ‖β‖ ≤ r ^ 5 := by
    unfold β
    rw [norm_div, hA, div_one, show r ^ 5 = r ^ 2 * r ^ 3 by ring]
    have h₂ : ‖(2 : L)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one L 2
    have h₃ : ‖(3 : L)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one L 3
    have hα₂ : ‖α ^ 2‖ ≤ r ^ 2 := by
      rw [sq]
      exact times hα₁ hα
    exact sum (product_le (times (times h₂ scalarB) hα) hγ)
      (product_le (times (times h₃ scalarC) hα₂) hγ)
  obtain ⟨_, hx, _⟩ := chord p q hxy (ordinate_ne hp) (ordinate_ne hq) α γ hD'
    (mul_div_cancel₀ N hD') rfl hA'
  rw [Point.add_some hxy]
  dsimp only [t]
  rw [hx, add_sub_cancel_left]
  exact hβ

/-- The error stays of order five for any integral multiple, uniformly in the multiple. -/
theorem nsmul_error (hr : 0 < r) (hr' : r ≤ 1 / 4) (hp : Near r P) (n : ℕ) :
    Near r (n • P) ∧ ‖t (n • P) - (n : L) * t P‖ ≤ r ^ 5 := by
  induction n with
  | zero =>
    rw [zero_nsmul, Nat.cast_zero, zero_mul]
    refine ⟨origin hr.le, ?_⟩
    change ‖(0 : L) - 0‖ ≤ r ^ 5
    rw [sub_zero, norm_zero]
    exact pow_nonneg hr.le 5
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    refine ⟨(Near.plus hr hr' ih.1 hp).1, ?_⟩
    have he := add_error hr hr' ih.1 hp
    calc
      _ = ‖(t (n • P + P) - (t (n • P) + t P)) + (t (n • P) - (n : L) * t P)‖ := by
        congr 1
        ring
      _ ≤ _ := sum he ih.2

theorem zsmul_error (hr : 0 < r) (hr' : r ≤ 1 / 4) (hp : Near r P) (n : ℤ) :
    Near r (n • P) ∧ ‖t (n • P) - (n : L) * t P‖ ≤ r ^ 5 := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, natCast_zsmul, Int.cast_natCast]
      using nsmul_error hr hr' hp n
  | negSucc n =>
    have hn := nsmul_error hr hr' hp (n + 1)
    rw [negSucc_zsmul, Int.negSucc_eq, Int.cast_neg, ← Int.natCast_succ,
      Int.cast_natCast, neg_mul, neg_t]
    refine ⟨hn.1.neg, ?_⟩
    rw [show -t ((n + 1) • P) - -(((n + 1 : ℕ) : L) * t P) =
      -(t ((n + 1) • P) - ((n + 1 : ℕ) : L) * t P) by ring, norm_neg]
    exact hn.2

/-- One contraction step preserving the normalized leading coordinate. -/
theorem scaled_step (hr : 0 < r) (hr' : r ≤ 1 / 4) (hp : Near r P) (m : ℕ)
    (hm : r ≤ ‖(m : L)‖) :
    Near (‖(m : L)‖ * r) (m • P) ∧ ‖t (m • P) / (m : L) - t P‖ < r := by
  have hmn : 0 < ‖(m : L)‖ := hr.trans_le hm
  have hm0 := norm_pos_iff.mp hmn
  have hr₁ : r < 1 := by linarith
  have h₄ : r ^ 4 < r := by
    rw [show r ^ 4 = r ^ 3 * r by ring]
    exact mul_lt_of_lt_one_left hr (pow_lt_one₀ hr.le hr₁ (by decide))
  have hl : r ^ 5 < ‖(m : L)‖ * r := by
    rw [show r ^ 5 = r ^ 4 * r by ring]
    exact mul_lt_mul_of_pos_right (h₄.trans_le hm) hr
  obtain ⟨hn, hn'⟩ := nsmul_error hr hr' hp m
  have ht : ‖t (m • P)‖ ≤ ‖(m : L)‖ * r := by
    have hs : ‖(m : L) * t P‖ ≤ ‖(m : L)‖ * r := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hp.2.1 (norm_nonneg _)
    rw [← sub_add_cancel (t (m • P)) ((m : L) * t P)]
    exact sum (hn'.trans hl.le) hs
  refine ⟨(hn.tighter hr').increase ht, ?_⟩
  rw [show t (m • P) / (m : L) - t P =
      (t (m • P) - (m : L) * t P) / (m : L) by field_simp,
    norm_div, div_lt_iff₀ hmn, mul_comm r]
  exact hn'.trans_lt hl

end FctCubeSeven.Smooth.Infinitesimal

end
end JoinSmoothInfinitesimal

section JoinSmoothLeading

/-!
A finite-depth way to use independent leading columns. By rescaling all
points sufficiently far into the identity chart, the addition error
becomes smaller than the largest scaled coefficient times its column
radius. The original individual leading columns survive the rescaling.
No completeness, logarithm, or classification of points is assumed.
-/
open scoped BigOperators
noncomputable section

namespace FctCubeSeven.Smooth.Leading

open WeierstrassCurve WeierstrassCurve.Affine C5.Formal Infinitesimal

variable {L : Type} [NormedField L] [IsUltrametricDist L] [DecidableEq L]

omit [DecidableEq L] in
private theorem sum_small {J : Type*} (s : Finset J) (f : J → L)
    {r : ℝ} (hr : 0 < r) (h : ∀ j ∈ s, ‖f j‖ < r) :
    ‖∑ j ∈ s, f j‖ < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, norm_zero] using hr
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h j (Finset.mem_insert_self _ _))
        (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

private theorem sum_error {J : Type*} (s : Finset J) (P : J → (E L).Point)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 4) (hP : ∀ j ∈ s, Near r (P j)) :
    Near r (∑ j ∈ s, P j) ∧
      ‖t (∑ j ∈ s, P j) - ∑ j ∈ s, t (P j)‖ ≤ r ^ 5 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨origin hr.le, by
      change ‖(0 : L) - 0‖ ≤ r ^ 5
      simpa only [sub_zero, norm_zero] using pow_nonneg hr.le 5⟩
  | @insert j s hj ih =>
    have hj' := hP j (Finset.mem_insert_self _ _)
    obtain ⟨hs, he⟩ := ih fun k hk => hP k (Finset.mem_insert_of_mem hk)
    simp only [Finset.sum_insert hj]
    refine ⟨(Near.plus hr hr' hj' hs).1, ?_⟩
    have ha := add_error hr hr' hj' hs
    calc
      _ = ‖(t (P j + ∑ a ∈ s, P a) - (t (P j) + t (∑ a ∈ s, P a))) +
          (t (∑ a ∈ s, P a) - ∑ a ∈ s, t (P a))‖ := by
        congr 1
        ring
      _ ≤ _ := sum ha he

/-- Multiplication by repeated powers of a small nonzero natural
scalar preserves the leading residue at its corresponding radius. -/
theorem scale_leading (m : ℕ) (hm : 0 < ‖(m : L)‖) (hm' : ‖(m : L)‖ ≤ 1 / 4)
    {P : (E L).Point} {d a : L} (hd : d ≠ 0) (hdm : ‖d‖ ≤ ‖(m : L)‖)
    (hp : Near ‖d‖ P) (ha : ‖t P / d - a‖ < 1) (n : ℕ) :
    Near ‖(m : L) ^ n * d‖ ((m ^ n) • P) ∧
      ‖t ((m ^ n) • P) / ((m : L) ^ n * d) - a‖ < 1 := by
  have hm₀ := norm_pos_iff.mp hm
  have hm₁ : ‖(m : L)‖ ≤ 1 := by linarith
  induction n with
  | zero => simpa only [pow_zero, one_mul, one_nsmul] using And.intro hp ha
  | succ n ih =>
    let d' := (m : L) ^ n * d
    let Q := (m ^ n) • P
    have hd' : d' ≠ 0 := mul_ne_zero (pow_ne_zero n hm₀) hd
    have hpos : 0 < ‖d'‖ := norm_pos_iff.mpr hd'
    have hle : ‖d'‖ ≤ ‖(m : L)‖ := by
      rw [show d' = (m : L) ^ n * d by rfl, norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hm.le hm₁)).trans hdm
    obtain ⟨hN, hE⟩ := scaled_step hpos (hle.trans hm') ih.1 m hle
    change Near (‖(m : L)‖ * ‖d'‖) (m • Q) at hN
    change ‖t (m • Q) / (m : L) - t Q‖ < ‖d'‖ at hE
    rw [pow_succ', pow_succ', mul_nsmul',
      show (m : L) * (m : L) ^ n * d = (m : L) * d' by dsimp only [d']; rw [mul_assoc]]
    change Near ‖(m : L) * d'‖ (m • Q) ∧
      ‖t (m • Q) / ((m : L) * d') - a‖ < 1
    refine ⟨by simpa only [norm_mul] using hN, ?_⟩
    have hE' : ‖t (m • Q) / ((m : L) * d') - t Q / d'‖ < 1 := by
      rw [show t (m • Q) / ((m : L) * d') - t Q / d' =
        (t (m • Q) / (m : L) - t Q) / d' by field_simp [hm₀, hd'],
        norm_div, div_lt_one₀ hpos]
      exact hE
    rw [← sub_add_sub_cancel (t (m • Q) / ((m : L) * d')) (t Q / d') a]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hE' ih.2)

variable {I J : Type*} [Fintype J]

/-- Every vector of integral scalars with some unit coordinate has an
image with a unit coordinate. This is precisely the residue independence
needed for the finite-depth argument. -/
def ResidueIndependent (A : I → J → L) : Prop :=
  ∀ c : J → L, (∀ j, ‖c j‖ ≤ 1) → (∃ j, ‖c j‖ = 1) →
    ∃ i, ‖∑ j, A i j * c j‖ = 1

/-- Independent leading columns rule out an integer relation with a
nonzero scalar. Each column can have its own arbitrarily small radius. -/
theorem excludes_relation (m : ℕ) (hm : 0 < ‖(m : L)‖) (hm' : ‖(m : L)‖ ≤ 1 / 4)
    (P : I → J → (E L).Point) (d : J → L) (A : I → J → L)
    (hd : ∀ j, d j ≠ 0) (hdm : ∀ j, ‖d j‖ ≤ ‖(m : L)‖)
    (hp : ∀ i j, Near ‖d j‖ (P i j)) (ha : ∀ i j, ‖t (P i j) / d j - A i j‖ < 1)
    (hA : ResidueIndependent A) (c : J → ℤ) (hc : ∃ j, (c j : L) ≠ 0)
    (hrel : ∀ i, ∑ j, c j • P i j = 0) : False := by
  classical
  obtain ⟨j₀, hj₀⟩ := hc
  let z (j : J) : L := (c j : L) * d j
  obtain ⟨j₁, _, hj₁⟩ := (Finset.univ : Finset J).exists_max_image (fun j => ‖z j‖)
    ⟨j₀, Finset.mem_univ j₀⟩
  let s := z j₁
  have hs : 0 < ‖s‖ :=
    (norm_pos_iff.mpr (mul_ne_zero hj₀ (hd j₀))).trans_le (hj₁ j₀ (Finset.mem_univ j₀))
  have hs₀ : s ≠ 0 := norm_pos_iff.mp hs
  let v (j : J) : L := z j / s
  have hv (j : J) : ‖v j‖ ≤ 1 := by
    rw [show v j = z j / s by rfl, norm_div, div_le_one₀ hs]
    exact hj₁ j (Finset.mem_univ j)
  have hv₁ : ‖v j₁‖ = 1 := by
    change ‖s / s‖ = 1
    rw [div_self hs₀, norm_one]
  obtain ⟨i, hi⟩ := hA v hv ⟨j₁, hv₁⟩
  let q := ‖(m : L)‖
  have hq₁ : q < 1 := by dsimp only [q]; linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hs hq₁
  let R := q ^ n * q
  have hR : 0 < R := mul_pos (pow_pos hm n) hm
  have hR' : R ≤ 1 / 4 :=
    (mul_le_of_le_one_left hm.le (pow_le_one₀ hm.le hq₁.le)).trans hm'
  have hRn : R ≤ q ^ n := mul_le_of_le_one_right (pow_nonneg hm.le _) hq₁.le
  have hsmall : R ^ 5 < q ^ n * ‖s‖ := by
    calc
      _ ≤ R ^ 2 := pow_le_pow_of_le_one hR.le (by linarith) (by decide)
      _ ≤ (q ^ n) ^ 2 := pow_le_pow_left₀ hR.le hRn 2
      _ < _ := by rw [sq]; exact mul_lt_mul_of_pos_left hn (pow_pos hm n)
  let Q (j : J) := (m ^ n) • P i j
  let C (j : J) := (m : L) ^ n * d j
  have hQ (j : J) : Near ‖C j‖ (Q j) ∧ ‖t (Q j) / C j - A i j‖ < 1 :=
    scale_leading m hm hm' (hd j) (hdm j) (hp i j) (ha i j) n
  have hQR (j : J) : Near R (Q j) := by
    apply (hQ j).1.increase
    rw [show C j = (m : L) ^ n * d j by rfl, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hdm j) (pow_nonneg hm.le n)
  let U (j : J) := c j • Q j
  have hU (j : J) : Near R (U j) ∧ ‖t (U j) - (c j : L) * t (Q j)‖ ≤ R ^ 5 :=
    zsmul_error hR hR' (hQR j) (c j)
  have hU₀ : ∑ j, U j = 0 := by
    let f : (E L).Point →+ (E L).Point := nsmulAddMonoidHom (m ^ n)
    calc
      _ = f (∑ j, c j • P i j) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => (map_zsmul f (c j) (P i j)).symm
      _ = 0 := by rw [hrel i, map_zero]
  have hsum := (sum_error Finset.univ U hR hR' (fun j _ => (hU j).1)).2
  rw [hU₀] at hsum
  change ‖(0 : L) - ∑ j, t (U j)‖ ≤ R ^ 5 at hsum
  rw [zero_sub, norm_neg] at hsum
  have hsum' : ‖∑ j, (c j : L) * t (Q j) - ∑ j, t (U j)‖ < q ^ n * ‖s‖ := by
    rw [← Finset.sum_sub_distrib]
    apply sum_small _ _ (mul_pos (pow_pos hm n) hs)
    intro j _
    rw [norm_sub_rev]
    exact (hU j).2.trans_lt hsmall
  have htotal : ‖∑ j, (c j : L) * t (Q j)‖ < q ^ n * ‖s‖ := by
    rw [← sub_add_cancel (∑ j, (c j : L) * t (Q j)) (∑ j, t (U j))]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hsum' (hsum.trans_lt hsmall))
  let B (j : J) := t (Q j) / C j
  have hB : ‖∑ j, B j * v j‖ < 1 := by
    have he : (∑ j, B j * v j) = (∑ j, (c j : L) * t (Q j)) / ((m : L) ^ n * s) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [B, C, v, z]
      field_simp [pow_ne_zero n (norm_pos_iff.mp hm), hd j, hs₀]
    rw [he, norm_div, norm_mul, norm_pow, div_lt_one₀ (mul_pos (pow_pos hm n) hs)]
    exact htotal
  have herr : ‖∑ j, A i j * v j - ∑ j, B j * v j‖ < 1 := by
    rw [← Finset.sum_sub_distrib]
    apply sum_small _ _ (by norm_num)
    intro j _
    rw [← sub_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hv j)).trans_lt
      (by simpa only [norm_sub_rev] using (hQ j).2)
  have hbad : ‖∑ j, A i j * v j‖ < 1 := by
    rw [← sub_add_cancel (∑ j, A i j * v j) (∑ j, B j * v j)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt herr hB)
  exact (not_lt_of_ge hi.ge) hbad

end FctCubeSeven.Smooth.Leading

end
end JoinSmoothLeading

section JoinSmoothAffineJet

/-!
An infinitesimal affine coordinate for differences of neighboring points
on the cyclic elliptic quotient. The ordinate at the reference point
is a unit. No claim about the residue classes of rational points is used.
-/
noncomputable section

namespace FctCubeSeven.Smooth.AffineJet

open WeierstrassCurve WeierstrassCurve.Affine C5.Formal

variable {L : Type} [NormedField L] [IsUltrametricDist L] [DecidableEq L]
variable {r : ℝ} {x y u v : L}

omit [IsUltrametricDist L] [DecidableEq L] in
private theorem norm_product {a b : L} {c d : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ d) :
    ‖a * b‖ ≤ c * d := by
  rw [norm_mul]
  exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)

omit [DecidableEq L] in
private theorem norm_unit_add {a b : L} (ha : ‖a‖ = 1) (hb : ‖b‖ < 1) :
    ‖a + b‖ = 1 := by
  have hh : ‖b‖ < ‖a‖ := by rwa [ha]
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hh.ne', max_eq_left hh.le, ha]

/-- On a nonvertical reduction disk, the infinity-chart difference equals the
affine horizontal difference divided by twice the reference ordinate, up to
an error of order two. The estimate applies at every sufficiently small radius. -/
theorem affine_difference
    (p : (E L).Nonsingular x y) (q : (E L).Nonsingular u v)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) (h₂ : ‖(2 : L)‖ = 1)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ = 1) (hu : ‖u - x‖ ≤ r) (hv : ‖v - y‖ ≤ r) :
    let S : (E L).Point := .some u v q - .some x y p
    Near r S ∧ ‖t S - (u - x) / (2 * y)‖ ≤ r ^ 2 := by
  dsimp only
  have hr₁ : r < 1 := by linarith
  have hr₂ : r ^ 2 ≤ r := by
    rw [sq]
    exact mul_le_of_le_one_left hr.le hr₁.le
  have hr₃ : r ^ 3 ≤ r ^ 2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) hr₁.le
  have hu₁ : ‖u‖ ≤ 1 := by
    rw [← sub_add_cancel u x]
    exact sum (hu.trans hr₁.le) hx
  have hv₁ : ‖v‖ ≤ 1 := by
    rw [← sub_add_cancel v y]
    exact sum (hv.trans hr₁.le) hy.le
  have hTwo : ‖2 * y‖ = 1 := by rw [norm_mul, h₂, hy, one_mul]
  have hY : ‖v + y‖ = 1 := by
    rw [show v + y = 2 * y + (v - y) by ring]
    exact norm_unit_add hTwo (hv.trans_lt hr₁)
  have hTwo0 : 2 * y ≠ 0 := norm_ne_zero_iff.mp (by rw [hTwo]; norm_num)
  have hY0 : v + y ≠ 0 := norm_ne_zero_iff.mp (by rw [hY]; norm_num)
  by_cases he : u = x
  · have hne : v ≠ (E L).negY x y := by
      intro hh
      have hh' : v = -y := by simpa only [E, W, negY, zero_mul, sub_zero] using hh
      exact hY0 (by rw [hh', neg_add_cancel])
    have hEqY : v = y := Y_eq_of_Y_ne q.1 p.1 he hne
    have hEq : (.some u v q : (E L).Point) = .some x y p := by
      subst u
      subst v
      rfl
    rw [hEq, sub_self]
    refine ⟨origin hr.le, ?_⟩
    rw [he, sub_self, zero_div, sub_zero, show t (0 : (E L).Point) = 0 by rfl, norm_zero]
    exact sq_nonneg r
  let δ : L := (u - x) / (v + y)
  let J : L := 1 - (2 * u + x) * δ ^ 2 + v * δ ^ 3
  let M : L := (v + y) / (u - x)
  let X : L := M ^ 2 - u - x
  let Y : L := -(M * (X - u) + v)
  let S : (E L).Point := .some u v q - .some x y p
  have hδ : ‖δ‖ ≤ r := by rw [show δ = (u - x) / (v + y) by rfl, norm_div, hY, div_one]; exact hu
  have hδ0 : δ ≠ 0 := div_ne_zero (sub_ne_zero.mpr he) hY0
  have hδ₂ : ‖δ ^ 2‖ ≤ r ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hδ 2
  have hδ₃ : ‖δ ^ 3‖ ≤ r ^ 3 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hδ 3
  have h2ux : ‖2 * u + x‖ ≤ 1 := sum (times h₂.le hu₁) hx
  have hJ : ‖J‖ = 1 := by
    rw [show J = 1 + (v * δ ^ 3 - (2 * u + x) * δ ^ 2) by dsimp only [J]; ring]
    apply norm_unit_add (norm_one : ‖(1 : L)‖ = 1)
    exact (diff (times hv₁ (hδ₃.trans hr₃)) (times h2ux hδ₂)).trans_lt (hr₂.trans_lt hr₁)
  have hJ0 : J ≠ 0 := norm_ne_zero_iff.mp (by rw [hJ]; norm_num)
  have hM : M * δ = 1 := by
    dsimp only [M, δ]
    field_simp [hY0, sub_ne_zero.mpr he]
  have hX : -X * δ ^ 3 = -(δ * (1 - (u + x) * δ ^ 2)) := by
    calc
      _ = -((M * δ) ^ 2 * δ - (u + x) * δ ^ 3) := by dsimp only [X]; ring
      _ = _ := by rw [hM]; ring
  have hYY : Y * δ ^ 3 = -J := by
    calc
      _ = -((M * δ) ^ 3 - (M * δ) * (2 * u + x) * δ ^ 2 + v * δ ^ 3) := by
        dsimp only [X, Y]
        ring
      _ = _ := by rw [hM]; dsimp only [J]; ring
  have hAdd : ∃ h : (E L).Nonsingular X Y, S = .some X Y h := by
    have hm : (E L).slope u x v ((E L).negY x y) = M := by
      rw [slope_of_X_ne he]
      simp only [negY, zero_mul, sub_zero, sub_neg_eq_add, M]
    have hX' : (E L).addX u x M = X := by simp only [addX, zero_mul, add_zero, sub_zero, X]
    have hY' : (E L).addY u x v M = Y := by
      rw [addY, negAddY, hX']
      simp only [negY, zero_mul, sub_zero, Y]
    have hb : ¬ (u = x ∧ v = (E L).negY x ((E L).negY x y)) := fun e => he e.1
    have hh := nonsingular_add q ((nonsingular_neg ..).mpr p) hb
    have h : (E L).Nonsingular X Y := by simpa only [hm, hX', hY'] using hh
    refine ⟨h, ?_⟩
    unfold S
    rw [sub_eq_add_neg, Point.neg_some, Point.add_some hb, Point.some.injEq]
    exact ⟨by rw [hm, hX'], by rw [hm, hY']⟩
  obtain ⟨h, hS⟩ := hAdd
  have ht : t S = δ * (1 - (u + x) * δ ^ 2) / J := by
    rw [hS]
    change (-X) / Y = _
    calc
      _ = ((-X) * δ ^ 3) / (Y * δ ^ 3) := by
        rw [mul_div_mul_right _ _ (pow_ne_zero 3 hδ0)]
      _ = _ := by rw [hX, hYY, neg_div_neg_eq]
  have hw : w S = δ ^ 3 / J := by
    rw [hS]
    change (-1 : L) / Y = _
    calc
      _ = ((-1 : L) * δ ^ 3) / (Y * δ ^ 3) := by
        rw [mul_div_mul_right _ _ (pow_ne_zero 3 hδ0)]
      _ = _ := by rw [neg_one_mul, hYY, neg_div_neg_eq]
  have hQ : ‖1 - (u + x) * δ ^ 2‖ ≤ 1 := by
    exact diff norm_one.le (times (sum hu₁ hx) (hδ₂.trans (hr₂.trans hr₁.le)))
  have hn : Near r S := by
    refine ⟨Or.inr (by rw [hw]; exact div_ne_zero (pow_ne_zero 3 hδ0) hJ0), ?_, ?_⟩
    · rw [ht, norm_div, hJ, div_one]
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hQ).trans hδ
    · rw [hw, norm_div, hJ, div_one]
      exact hδ₃.trans (hr₃.trans hr₂)
  have htδ : ‖t S - δ‖ ≤ r ^ 2 := by
    rw [ht, show δ * (1 - (u + x) * δ ^ 2) / J - δ =
      δ * δ ^ 2 * (u - v * δ) / J by field_simp [hJ0]; dsimp only [J]; ring,
      norm_div, hJ, div_one]
    have hi : ‖u - v * δ‖ ≤ 1 := diff hu₁ (times hv₁ (hδ.trans hr₁.le))
    have hh := norm_product hδ hδ₂
    calc
      _ ≤ r * (r ^ 2) := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hi).trans hh
      _ = r ^ 3 := by ring
      _ ≤ r ^ 2 := hr₃
  have hδ' : ‖δ - (u - x) / (2 * y)‖ ≤ r ^ 2 := by
    rw [show δ - (u - x) / (2 * y) = (u - x) * (y - v) / ((v + y) * (2 * y)) by
      dsimp only [δ]
      rw [div_sub_div _ _ hY0 hTwo0]
      congr 1
      ring,
      norm_div, norm_mul (v + y) (2 * y), hY, hTwo, one_mul, div_one, sq]
    have hv' : ‖y - v‖ ≤ r := by rwa [norm_sub_rev]
    exact norm_product hu hv'
  change Near r S ∧ ‖t S - (u - x) / (2 * y)‖ ≤ r ^ 2
  refine ⟨hn, ?_⟩
  rw [← sub_add_sub_cancel (t S) δ ((u - x) / (2 * y))]
  exact sum htδ hδ'

end FctCubeSeven.Smooth.AffineJet

end
end JoinSmoothAffineJet

section JoinSmoothAnchor

/-!
A conditional one-disk exclusion. One column is made from the differences
of the actual projected affine points; the remaining columns can be
known group differences. A unit determinant for the proposed leading
columns excludes an integer relation at every separation depth.
-/
open scoped BigOperators
noncomputable section

namespace FctCubeSeven.Smooth.Anchor

open WeierstrassCurve WeierstrassCurve.Affine C5.Formal

variable {L : Type} [NormedField L] [IsUltrametricDist L]
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- A square matrix with integral entries and unit determinant is
independent on residues. -/
theorem independent_of_unit_det (A : Matrix J J L) (hA : ∀ i j, ‖A i j‖ ≤ 1)
    (hdet : ‖A.det‖ = 1) : Leading.ResidueIndependent A := by
  intro c hc hunit
  obtain ⟨j, hj⟩ := hunit
  let b (i : J) : L := ∑ k, A i k * c k
  have hb (i : J) : ‖b i‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by norm_num)
      (fun k _ => times (hA i k) (hc k))
  by_contra! hn
  have hsmall (i : J) : ‖b i‖ < 1 := (hb i).lt_of_ne (hn i)
  let D := A.updateCol j b
  have hD : D.det = c j * A.det := by
    simpa only [D, b, smul_eq_mul, mul_comm] using A.det_updateCol_sum j c
  have hB (i k : J) : ‖D i k‖ ≤ 1 := by
    by_cases hk : k = j
    · subst k
      simpa only [D, Matrix.updateCol_self] using hb i
    · simpa only [D, Matrix.updateCol_ne hk] using hA i k
  have hD' : ‖D.det‖ < 1 := by
    rw [Matrix.det_apply']
    let f (σ : Equiv.Perm J) := ((Equiv.Perm.sign σ : ℤ) : L) * ∏ k, D (σ k) k
    change ‖∑ σ, f σ‖ < 1
    classical
    obtain ⟨τ, _, hτ⟩ := (Finset.univ : Finset (Equiv.Perm J)).exists_max_image
      (fun σ => ‖f σ‖) ⟨1, Finset.mem_univ 1⟩
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg (f τ)) hτ).trans_lt ?_
    have hfac : ‖∏ k ∈ Finset.univ.erase j, D (τ k) k‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun k _ => hB (τ k) k)
    have hp : ‖∏ k, D (τ k) k‖ < 1 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hfac).trans_lt
        (by simpa only [D, Matrix.updateCol_self] using hsmall (τ j))
    change ‖((Equiv.Perm.sign τ : ℤ) : L) * ∏ k, D (τ k) k‖ < 1
    exact (times (IsUltrametricDist.norm_intCast_le_one L _) (le_refl _)).trans_lt hp
  rw [hD, norm_mul, hj, hdet, one_mul] at hD'
  exact (lt_irrefl 1) hD'

variable [DecidableEq L]

/-- The affine jet supplies the selected column from actual projected
nearby points. Other columns, the common coefficient relation, and the
unit determinant must be justified by the application. -/
theorem excludes_projected_neighbor
    (m : ℕ) (hm : 0 < ‖(m : L)‖) (hm' : ‖(m : L)‖ ≤ 1 / 4)
    (j₀ : J) (P : J → J → (E L).Point) (d : J → L) (A : Matrix J J L)
    (x y u v : J → L)
    (p : ∀ i, (E L).Nonsingular (x i) (y i))
    (q : ∀ i, (E L).Nonsingular (u i) (v i))
    (hcol : ∀ i, P i j₀ = .some (u i) (v i) (q i) - .some (x i) (y i) (p i))
    (h₂ : ‖(2 : L)‖ = 1) (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ = 1)
    (hu : ∀ i, ‖u i - x i‖ ≤ ‖d j₀‖) (hv : ∀ i, ‖v i - y i‖ ≤ ‖d j₀‖)
    (hjet : ∀ i, ‖((u i - x i) / (2 * y i)) / d j₀ - A i j₀‖ < 1)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hdet : ‖A.det‖ = 1)
    (hd : ∀ j, d j ≠ 0) (hdm : ∀ j, ‖d j‖ ≤ ‖(m : L)‖)
    (hp : ∀ i j, j ≠ j₀ → Near ‖d j‖ (P i j))
    (ha : ∀ i j, j ≠ j₀ → ‖t (P i j) / d j - A i j‖ < 1)
    (c : J → ℤ) (hc : ∃ j, (c j : L) ≠ 0) (hrel : ∀ i, ∑ j, c j • P i j = 0) :
    False := by
  have hr : 0 < ‖d j₀‖ := norm_pos_iff.mpr (hd j₀)
  have hr' := (hdm j₀).trans hm'
  have hdiag (i : J) : Near ‖d j₀‖ (P i j₀) ∧
      ‖t (P i j₀) - (u i - x i) / (2 * y i)‖ ≤ ‖d j₀‖ ^ 2 := by
    rw [hcol i]
    exact AffineJet.affine_difference (p i) (q i) hr hr' h₂ (hx i) (hy i) (hu i) (hv i)
  refine Leading.excludes_relation m hm hm' P d A hd hdm ?_ ?_
    (independent_of_unit_det A hA hdet) c hc hrel
  · intro i j
    by_cases hj : j = j₀
    · subst j
      exact (hdiag i).1
    · exact hp i j hj
  · intro i j
    by_cases hj : j = j₀
    · subst j
      have he : ‖t (P i j₀) / d j₀ - ((u i - x i) / (2 * y i)) / d j₀‖ < 1 := by
        rw [← sub_div, norm_div, div_lt_one₀ hr]
        apply (hdiag i).2.trans_lt
        rw [sq]
        exact mul_lt_of_lt_one_left hr (by linarith)
      rw [← sub_add_sub_cancel (t (P i j₀) / d j₀) (((u i - x i) / (2 * y i)) / d j₀)]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt he (hjet i))
    · exact ha i j hj

end FctCubeSeven.Smooth.Anchor

end
end JoinSmoothAnchor
