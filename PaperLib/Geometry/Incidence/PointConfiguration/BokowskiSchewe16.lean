module

public import PaperLib.Geometry.Incidence.PointConfiguration.Basic

import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweAlg1
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweMask
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweSound

/-!
# Nonexistence of Real Geometric `(16_4)` Configurations

This module instantiates the verified three-stage Bokowski–Schewe classification and
refutation pipeline for `(16_4)` configurations (`M = 12`, `E = 3`), combining:
1. the `19`-entry catalog `cat16` (18 mod-2 Grassmann–Plücker certificates and 1 algebraic
   coordinate refutation `not_hasRealGeom_alg16_4`),
2. the Stage-1 canonical `E`-type enumeration (`5` isomorphism classes),
3. the witnessed Stage-2 `M`-tuple enumeration (`31` canonical patterns), and
4. the Stage-3 leaf-witnessed backtrack refutation (`399` leaves).

## References

- J. Bokowski and L. Schewe, *There are no realizable `15_4`- and `16_4`-configurations*,
  Rev. Roumaine Math. Pures Appl. **50** (2005), 483–493.
- J. Bokowski and L. Schewe, *On the finite set of missing geometric configurations `(n_4)`*,
  Computational Geometry **46** (2013), 532–540, DOI `10.1016/j.comgeo.2011.11.001`.
-/

namespace PaperLib.PointConfiguration

open scoped LinearAlgebra.Projectivization

public section

/-! ### 1. Catalog `cat16` and Unconditional Safety -/

private def cat16P_0 : ℕ :=
  689073078229509048653199437774624018666770559961882064380682940132351078400

private def cat16D_0 : ℕ :=
  12666550790514883291218500868183465949346388506703370252668878845641728484480

private def f2Bits16_0 : ℕ :=
  502879620297203380552564355964495948398650424235500532012031456978646400
  ||| (166299593310325350667837283589050969382170596616242208078296023632917984 <<< 240)
  ||| (568381980334752253616089362142982154129173730173449222370429107950721347 <<< 480)
  ||| (785622079435406954644105205728112061381597177394534821028630853977473351 <<< 720)
  ||| (513065397443710686196860806199871980 <<< 960)

private theorem cat16_safe_0 :
    CatSafe 16 (.leaf cat16P_0 cat16D_0) :=
  CatSafe.leaf_of_dual
    (not_hasRealGeom_of_checkF2Tree (d := 6) (k := 36) (bits := f2Bits16_0)
      (by decide))
    (by decide)

private def cat16P_1 : ℕ :=
  689073078229509048653199437784614632736319036757510893724975068323351162880

private def cat16D_1 : ℕ :=
  12666550790514883291214286543450836317722308368212175496049063559447610156160

private def f2Bits16_1 : ℕ :=
  564939679979784636246379295653320520916730597251797743440318839259641216
  ||| (833989737667431435285116159761920422292337179821512005885398672325652928 <<< 240)
  ||| (511503181842937792826782199258889874046653747487030715532314454291557668 <<< 480)
  ||| (851400500630850327538699928314573488541027984637662064397147474936409415 <<< 720)
  ||| (725510878115112215181898277733704998060532611479506854421051951676627400 <<< 960)
  ||| (483757548 <<< 1200)

private theorem cat16_safe_1 :
    CatSafe 16 (.leaf cat16P_1 cat16D_1) :=
  CatSafe.leaf_of_dual
    (not_hasRealGeom_of_checkF2Tree (d := 6) (k := 41) (bits := f2Bits16_1)
      (by decide))
    (by decide)

private def cat16P_2 : ℕ :=
  689073078229509048653199437784614632736319055772124826049994781793920020480

private def cat16D_2 : ℕ :=
  12666550790514883291214286543450836327250360026310491447680634706071122896000

private def f2Bits16_2 : ℕ :=
  395956419475753502212644521654946148295527229806668191549689160712829312
  ||| (847841882844805498698624333197237123128779402927634119684688760776602080 <<< 240)
  ||| (676980117575971037572291196121664662237152747952993248882200516933979522 <<< 480)
  ||| (665053349265904297403072160202050333569111005178232868445325221998010566 <<< 720)
  ||| (673689116635977627829306746593695576327041489438474065850491535133707496 <<< 960)
  ||| (588532435996875951804784852255900657846228832927130057 <<< 1200)

private theorem cat16_safe_2 :
    CatSafe 16 (.leaf cat16P_2 cat16D_2) :=
  CatSafe.leaf_of_dual
    (not_hasRealGeom_of_checkF2Tree (d := 6) (k := 46) (bits := f2Bits16_2)
      (by decide))
    (by decide)

private def cat16P_3 : ℕ :=
  689073078229497172330744774364869015002463295641843811459073038576914329600

private def cat16D_3 : ℕ :=
  12666550790514883290960848722507080848567425967080044937128256785723143775360

private def f2Bits16_3 : ℕ :=
  851304605447321055239187842102249991302568282218135808415914027369574816
  ||| (735803145633324518715868618124610873617300235082643351396001881253094723 <<< 240)
  ||| (794197027467922834748748575601929202439396797481835925196425305741630919 <<< 480)
  ||| (477633877255624172 <<< 720)

private theorem cat16_safe_3 :
    CatSafe 16 (.leaf cat16P_3 cat16D_3) :=
  CatSafe.leaf_of_dual
    (not_hasRealGeom_of_checkF2Tree (d := 5) (k := 26) (bits := f2Bits16_3)
      (by decide))
    (by decide)

private def cat16P_4 : ℕ :=
  689073078229499582884927928687409487629652786558708137497548522885565706240

private def cat16D_4 : ℕ :=
  12666550790514883291054905706525341360145523333042433998854332180337275200640

private theorem cat16_safe_4 :
    CatSafe 16 (.leaf cat16P_4 cat16D_4) :=
  CatSafe.leaf_of_dual not_hasRealGeom_alg16_4 (by decide)

private def cat16P_5 : ℕ :=
  6784699199142575614500597798182076672904407473177696011356686297077758750720

private def cat16D_5 : ℕ :=
  12666550790514883293972824727558544495176889526872247610565688630597090682000

private def f2Bits16_5 : ℕ :=
  670183948395768729319251927954289136708002748983573247390486394971863456
  ||| (851018425881544623193557024739588749703253719496881685729417493679087845 <<< 240)
  ||| (777265812477202885933321270204452549517712163044639087888921798051660231 <<< 480)
  ||| (794307980603645735500207336104650291241098350975815069247634564788492555 <<< 720)
  ||| (597598193202584519927177583 <<< 960)

private theorem cat16_safe_5 :
    CatSafe 16 (.leaf cat16P_5 cat16D_5) :=
  CatSafe.leaf_of_dual
    (not_hasRealGeom_of_checkF2Tree (d := 6) (k := 35) (bits := f2Bits16_5)
      (by decide))
    (by decide)

private def cat16P_6 : ℕ :=
  6784699199142578828376685567873788920740557893759134716236577049135953408000

private def cat16D_6 : ℕ :=
  12666550790514883293964783542561427003265844045725441015673934764329201181840

private def f2Bits16_6 : ℕ :=
  621879087485534734513127937256748298725532713486534409405170148375475584
  ||| (851306130946005386142589221582657724303489665015052636900179780193202624 <<< 240)
  ||| (614695961779667114113131873631632459932144353208032271704306004467712420 <<< 480)
  ||| (778718649371328170600328089000663386348176838669812892094285252508521929 <<< 720)
  ||| (721839643493118906772551236704686813507735311308356000325236686148936975 <<< 960)

private theorem cat16_safe_6 :
    CatSafe 16 (.leaf cat16P_6 cat16D_6) :=
  CatSafe.leaf_of_dual
    (not_hasRealGeom_of_checkF2Tree (d := 6) (k := 40) (bits := f2Bits16_6)
      (by decide))
    (by decide)

private def cat16P_7 : ℕ :=
  6784699199142574108065142903202224039288418554602194429336992432467768176640

private def cat16D_7 : ℕ :=
  12666550790514883293961524005156363968203701257770578195153349896593041663120

private def f2Bits16_7 : ℕ :=
  502879620617034219282337118627006609635085207933497654791182576949604768
  ||| (853073960652046106287184918254911890251180955847551022079605733412185314 <<< 240)
  ||| (668187863993438863271138743647198771438888549579302861722778745753046438 <<< 480)
  ||| (792791477081260695701468301035321307611109937333870106482983888434433321 <<< 720)
  ||| (679927623705049482274489059209397730865500730332288492 <<< 960)

private theorem cat16_safe_7 :
    CatSafe 16 (.leaf cat16P_7 cat16D_7) :=
  CatSafe.leaf_of_dual
    (not_hasRealGeom_of_checkF2Tree (d := 6) (k := 38) (bits := f2Bits16_7)
      (by decide))
    (by decide)

private def cat16P_8 : ℕ :=
  1586631710651339778398712858640377925974876981745346209663087583302932295680

private def cat16D_8 : ℕ :=
  12666550790514883290933839863104367390090453702286882439024352602919998088320

private def f2Bits16_8 : ℕ :=
  566432483517222755112182913823177443624349657979366501432650085325845888
  ||| (788912654293086029904423236456416445307446404156242132286560062797026689 <<< 240)
  ||| (847907393884418551275749350132040954925469091005475203996345119347742980 <<< 480)
  ||| (830490056767065734210555120267458687824219393674755634995556268109009190 <<< 720)
  ||| (338629224392489157114387545930992955694362259382795953313212200102866056 <<< 960)
  ||| (409214255 <<< 1200)

private theorem cat16_safe_8 :
    CatSafe 16 (.leaf cat16P_8 cat16D_8) :=
  CatSafe.leaf_of_dual
    (not_hasRealGeom_of_checkF2Tree (d := 6) (k := 41) (bits := f2Bits16_8)
      (by decide))
    (by decide)

private def cat16P_9 : ℕ :=
  1586631710651339878830808129285333839053173552138062889681033266478759342080

private def cat16D_9 : ℕ :=
  12666550790514883290933265183122549232453289676668872765156051744982619415680

private def f2Bits16_9 : ℕ :=
  623658496636071479377350619188122986806851995785836896467949090978116992
  ||| (723723511162964566133660068368745783364597400962281559137785109505484161 <<< 240)
  ||| (553138402870037961 <<< 480)

private theorem cat16_safe_9 :
    CatSafe 16 (.leaf cat16P_9 cat16D_9) :=
  CatSafe.leaf_of_dual
    (not_hasRealGeom_of_checkF2Tree (d := 5) (k := 18) (bits := f2Bits16_9)
      (by decide))
    (by decide)

private def cat16P_10 : ℕ :=
  689073078229499407123014346775851040995250164072943008913789465767614935040

private def cat16D_10 : ℕ :=
  12666550790514883291054905706524761550295764977758653972416767196360859477120

private def f2Bits16_10 : ℕ :=
  395956419421120698223341848288049653521661476167269684464343196212114816
  ||| (727071591575510221768007403357765394694333425171791739115448377512801728 <<< 240)
  ||| (677084378342019375752968088846109978698918252816278921160088724792812899 <<< 480)
  ||| (840840991652144373656614263859849362474980669283517923773148770983124261 <<< 720)
  ||| (778723701430277973384196724656789230043958028106321106476957745347503367 <<< 960)
  ||| (678477834543106591544828121469664190012145214127996224694347774190523883 <<< 1200)
  ||| (449022223 <<< 1440)

private theorem cat16_safe_10 :
    CatSafe 16 (.leaf cat16P_10 cat16D_10) :=
  CatSafe.leaf_of_dual
    (not_hasRealGeom_of_checkF2Tree (d := 6) (k := 49) (bits := f2Bits16_10)
      (by decide))
    (by decide)

private def cat16P_11 : ℕ :=
  689073078229499407123014346775851040995250237596561749924720678849282109440

private def cat16D_11 : ℕ :=
  12666550790514883291059503122995280608654112490160572912886630825756828132480

private def f2Bits16_11 : ℕ :=
  111245236160279447633850586122520284374166098919874385176626510988217569
  ||| (445324473880037353212739200900340552560379800212506943539922779637253291 <<< 240)
  ||| (619539861403929355583565985177467317939513438360895073894583910405341229 <<< 480)
  ||| (522609936422238037508961713200019107833879393587050181566726318 <<< 720)

private theorem cat16_safe_11 :
    CatSafe 16 (.leaf cat16P_11 cat16D_11) :=
  CatSafe.leaf_of_dual
    (not_hasRealGeom_of_checkF2Tree (d := 5) (k := 31) (bits := f2Bits16_11)
      (by decide))
    (by decide)

private def cat16P_12 : ℕ :=
  1586631710651339803605389580190106425537262594504557902705875575834629304320

private def cat16D_12 : ℕ :=
  12666550790514883291018126132800021602410679779068383509268424867757734126720

private def f2Bits16_12 : ℕ :=
  559699027904515587962617194423066187457789166136845712573904840792978816
  ||| (561429679257460979090796331666297173873635644933508886930959911175461122 <<< 240)
  ||| (444207788259612469258662522755504410651702993778105667569498982591074691 <<< 480)
  ||| (733532094238030056236712228048121276353639111668761442845243345011680585 <<< 720)
  ||| (724728403369166139480042328622902468478421259374530028 <<< 960)

private theorem cat16_safe_12 :
    CatSafe 16 (.leaf cat16P_12 cat16D_12) :=
  CatSafe.leaf_of_dual
    (not_hasRealGeom_of_checkF2Tree (d := 6) (k := 38) (bits := f2Bits16_12)
      (by decide))
    (by decide)

private def cat16P_13 : ℕ :=
  1586631710651339878830808129285333839053173630731200849418198455654134640640

private def cat16D_13 : ℕ :=
  12666550790514883290936521689378836851688407778889933685391425126580514481280

private def f2Bits16_13 : ℕ :=
  792471416404667834056496213558856558176403924118817659033091504741004672
  ||| (663337866180407326570723151118266860680689872024937742717003466997640290 <<< 240)
  ||| (553313053408961641 <<< 480)

private theorem cat16_safe_13 :
    CatSafe 16 (.leaf cat16P_13 cat16D_13) :=
  CatSafe.leaf_of_dual
    (not_hasRealGeom_of_checkF2Tree (d := 5) (k := 18) (bits := f2Bits16_13)
      (by decide))
    (by decide)

private def cat16P_14 : ℕ :=
  1586631710651339778398712858640377925974876981743179847650651350178533273600

private def cat16D_14 : ℕ :=
  12666550790514883290931924249524291585146744010549019013366939284291046106240

private def f2Bits16_14 : ℕ :=
  397626303822118059340255307107775472295557412044613955403855397774636416
  ||| (737311369021821537437090126663267250588337925949819846672916644901631456 <<< 240)
  ||| (675362366045591223536121501346342320053555142072792129622871276822661476 <<< 480)
  ||| (678858790233456103027301398783236153091926067740307239817976104809211302 <<< 720)
  ||| (687974243325399735955595613414101931961509697675215570497477065 <<< 960)

private theorem cat16_safe_14 :
    CatSafe 16 (.leaf cat16P_14 cat16D_14) :=
  CatSafe.leaf_of_dual
    (not_hasRealGeom_of_checkF2Tree (d := 6) (k := 39) (bits := f2Bits16_14)
      (by decide))
    (by decide)

private def cat16P_15 : ℕ :=
  1586631710651339778398712858639307506538901245731889972991720304266524815360

private def cat16D_15 : ℕ :=
  12666550790514883290936904851262159266610958620868258245536859589051953472640

private def f2Bits16_15 : ℕ :=
  552849521588555218942627229622749948747273161241704665989719788200833504
  ||| (596228659300039250731742100776719621 <<< 240)

private theorem cat16_safe_15 :
    CatSafe 16 (.leaf cat16P_15 cat16D_15) :=
  CatSafe.leaf_of_dual
    (not_hasRealGeom_of_checkF2Tree (d := 4) (k := 12) (bits := f2Bits16_15)
      (by decide))
    (by decide)

private def cat16P_16 : ℕ :=
  1586631710651339778398712858639307506538901103757189142499055975293671239680

private def cat16D_16 : ℕ :=
  12666550790514883290933839868949437323768695177506090200740389978784716055680

private def f2Bits16_16 : ℕ :=
  847904339720187474161791366482637309591098163707751814395219505677022592
  ||| (592806564616215729851108339816099824396476838 <<< 240)

private theorem cat16_safe_16 :
    CatSafe 16 (.leaf cat16P_16 cat16D_16) :=
  CatSafe.leaf_of_dual
    (not_hasRealGeom_of_checkF2Tree (d := 4) (k := 13) (bits := f2Bits16_16)
      (by decide))
    (by decide)

private def cat16P_17 : ℕ :=
  1586631710651340581965813019111393288142098472590444682635743813778708951040

private def cat16D_17 : ℕ :=
  12666550790514883291022340480912976490347270801672536223805924859969637737600

private def f2Bits16_17 : ℕ :=
  335456666759512279554861160848665299775691150621550778556075157441983872
  ||| (616306757390780759040742723313743225321189064384836039547948354680065409 <<< 240)
  ||| (790969882200778043161884381812123771525437096362895849309963218842879396 <<< 480)
  ||| (682092458243499246326682409610456623620918783155303952514120354367966566 <<< 720)
  ||| (684486250691514416972034935354634762995441130 <<< 960)

private theorem cat16_safe_17 :
    CatSafe 16 (.leaf cat16P_17 cat16D_17) :=
  CatSafe.leaf_of_dual
    (not_hasRealGeom_of_checkF2Tree (d := 6) (k := 37) (bits := f2Bits16_17)
      (by decide))
    (by decide)

private def cat16P_18 : ℕ :=
  689073078229509048653199437773910403667759133909754830601039720214379950080

private def cat16D_18 : ℕ :=
  12666550790514883291218883986222675882445671257978043155357215210648583038080

private def f2Bits16_18 : ℕ :=
  618199008793868114655686385695572658722276401198332447038264169244079488
  ||| (680592388318891525479023301553579958681267188036668623049014529886694598 <<< 240)
  ||| (449257609 <<< 480)

private theorem cat16_safe_18 :
    CatSafe 16 (.leaf cat16P_18 cat16D_18) :=
  CatSafe.leaf_of_dual
    (not_hasRealGeom_of_checkF2Tree (d := 5) (k := 17) (bits := f2Bits16_18)
      (by decide))
    (by decide)

private def cat16 : CatTree :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.leaf cat16P_0 cat16D_0)
            (.leaf cat16P_16 cat16D_16))
          (.node
            (.leaf cat16P_8 cat16D_8)
            (.leaf 0 0)))
        (.node
          (.node
            (.leaf cat16P_4 cat16D_4)
            (.leaf 0 0))
          (.node
            (.leaf cat16P_12 cat16D_12)
            (.leaf 0 0))))
      (.node
        (.node
          (.node
            (.leaf cat16P_2 cat16D_2)
            (.leaf cat16P_18 cat16D_18))
          (.node
            (.leaf cat16P_10 cat16D_10)
            (.leaf 0 0)))
        (.node
          (.node
            (.leaf cat16P_6 cat16D_6)
            (.leaf 0 0))
          (.node
            (.leaf cat16P_14 cat16D_14)
            (.leaf 0 0)))))
    (.node
      (.node
        (.node
          (.node
            (.leaf cat16P_1 cat16D_1)
            (.leaf cat16P_17 cat16D_17))
          (.node
            (.leaf cat16P_9 cat16D_9)
            (.leaf 0 0)))
        (.node
          (.node
            (.leaf cat16P_5 cat16D_5)
            (.leaf 0 0))
          (.node
            (.leaf cat16P_13 cat16D_13)
            (.leaf 0 0))))
      (.node
        (.node
          (.node
            (.leaf cat16P_3 cat16D_3)
            (.leaf 0 0))
          (.node
            (.leaf cat16P_11 cat16D_11)
            (.leaf 0 0)))
        (.node
          (.node
            (.leaf cat16P_7 cat16D_7)
            (.leaf 0 0))
          (.node
            (.leaf cat16P_15 cat16D_15)
            (.leaf 0 0)))))

private theorem cat16_safe : CatSafe 16 cat16 :=
  CatSafe.node
    (CatSafe.node
      (CatSafe.node
        (CatSafe.node
          (CatSafe.node
            (cat16_safe_0)
            (cat16_safe_16))
          (CatSafe.node
            (cat16_safe_8)
            (CatSafe.leaf_zero 16)))
        (CatSafe.node
          (CatSafe.node
            (cat16_safe_4)
            (CatSafe.leaf_zero 16))
          (CatSafe.node
            (cat16_safe_12)
            (CatSafe.leaf_zero 16))))
      (CatSafe.node
        (CatSafe.node
          (CatSafe.node
            (cat16_safe_2)
            (cat16_safe_18))
          (CatSafe.node
            (cat16_safe_10)
            (CatSafe.leaf_zero 16)))
        (CatSafe.node
          (CatSafe.node
            (cat16_safe_6)
            (CatSafe.leaf_zero 16))
          (CatSafe.node
            (cat16_safe_14)
            (CatSafe.leaf_zero 16)))))
    (CatSafe.node
      (CatSafe.node
        (CatSafe.node
          (CatSafe.node
            (cat16_safe_1)
            (cat16_safe_17))
          (CatSafe.node
            (cat16_safe_9)
            (CatSafe.leaf_zero 16)))
        (CatSafe.node
          (CatSafe.node
            (cat16_safe_5)
            (CatSafe.leaf_zero 16))
          (CatSafe.node
            (cat16_safe_13)
            (CatSafe.leaf_zero 16))))
      (CatSafe.node
        (CatSafe.node
          (CatSafe.node
            (cat16_safe_3)
            (CatSafe.leaf_zero 16))
          (CatSafe.node
            (cat16_safe_11)
            (CatSafe.leaf_zero 16)))
        (CatSafe.node
          (CatSafe.node
            (cat16_safe_7)
            (CatSafe.leaf_zero 16))
          (CatSafe.node
            (cat16_safe_15)
            (CatSafe.leaf_zero 16)))))

/-! ### 2. Stage-1 Canonical `E`-Types -/

private def canonHs16 : List (List ℕ) := [[], [3], [3, 5], [3, 5, 6], [7]]

private theorem checkAllETypes16 :
    checkAllETypes 12 3 [3, 5, 6, 7] perms3 canonHs16 = true := by decide

/-! ### 3. Stage-2 Witnessed `M`-Tuples and Stage-3 Refutations -/

private def em16_1 : List ℕ := [1, 1, 1, 1, 2, 2, 2, 2, 4, 4, 4, 4]

private def canonMs16_1 : List (List ℕ) := [
  [1, 2, 4, 8, 1, 2, 4, 8, 1, 2, 4, 8]
]

private def s2Wits16_1 : List ℕ :=
  [0]

private theorem checkAllM16_1 :
    checkAllM 3 0 em16_1 canonMs16_1 s2Wits16_1 = true := by decide

private def wits16_1_0 : List ℕ :=
  [4762689371279695269291630603, 4762688152606798320985710603, 4762689371279695269291630605,
   4762689371278533052249710605, 4481611412816670197687590925, 947810047496723027712909323,
   4781426520678801002962427917, 4781426520681125437046267917, 947810047499337715409805323,
   4481611412817832414729510925, 4453506298052135637250514957, 4453506298053297854292434957,
   3863245266365037584731119629, 3853877301001933192048680973, 29629364753092971454087179,
   3853877300999608757964840973, 29629364751913445710471179, 3863245266363875367689199629,
   4481612631489567145993510925, 947809105533730492924403723, 4781425302005904054656507917,
   4762686933932739155637870605, 4762688152606798320985710605, 4781427739354022385352187917,
   4481613850163626311341350925, 947811847235111641041395723, 4781718089008227632886874125,
   4481905418493052941265797133, 948101893095054569690955787, 4781720526354021529498714125,
   4481906637165949889571717133, 948104634235375208893054987, 4453505079378076471902674957,
   4453503860705179523596754957, 4781425302007066271698427917, 4481612631491891580077350925,
   947809105535446854708314123, 4481905418490728507181957133, 948101893093338474194763787,
   4781718089007065415844954125, 3863247703711993698384879627, 929070746394536516351795211,
   929073479159894720274841611, 4781719307682286798234714123, 4781427739354022385352187915,
   4781720526355183746540634127, 929071670489868938654310411, 3863247703711993698384879629,
   3853878519673667923312680973, 29631811593619790894522379, 4453505079380400905986514957,
   4453503860706341740638674957, 3863247703710831481342959629, 3853878519674830140354600973,
   29631811592465828771872779, 3853876082326711809658920973, 29630574768900165137440779,
   3863246485036772315995119629, 4781427739352860168310267917, 4481613850164788528383270925,
   947811847234213315128410123, 3863246485039096750078959627, 929070746396261399342694411,
   4781720526355183746540634123, 4781426520681125437046267915, 4781719307682286798234714127,
   929073479160776003773849611, 929071670487262772164403211, 4481904199817831558876037133,
   948102834777108098374270987, 4781719307679962364150874125, 3863246485039096750078959629,
   29630574771233653003706379, 3853876082327874026700840973, 4762686933931576938595950605,
   4762688152604473886901870605, 4781720526355183746540634125, 4481906637164787672529797133,
   948104634236273268518322187, 4781719307682286798234714125, 948102834779722253495730187,
   4481904199818993775917957133]

private theorem ref16_1_0 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_1 →
      List.ofFn d.pm = [1, 2, 4, 8, 1, 2, 4, 8, 1, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits16_1_0) (by decide)

private theorem refEType16_1 (d : Decomp 12 3)
    (hg : DecompGood (by omega) d) (hem : List.ofFn d.em = em16_1) : False := by
  obtain ⟨d', hg', hem', hpm_mem⟩ :=
    exists_canonM (Or.inl rfl) checkAllM16_1 hg hem
  simp only [canonMs16_1, List.mem_cons, List.not_mem_nil, or_false] at hpm_mem
  exact ref16_1_0 d' hem' hpm_mem hg'

private def em16_2 : List ℕ := [3, 1, 1, 1, 2, 2, 2, 4, 4, 4, 4, 0]

private def canonMs16_2 : List (List ℕ) := [
  [3, 1, 4, 8, 2, 4, 8, 1, 2, 4, 8, 0]
]

private def s2Wits16_2 : List ℕ :=
  [0, 0, 7]

private theorem checkAllM16_2 :
    checkAllM 3 1 em16_2 canonMs16_2 s2Wits16_2 = true := by decide

private def wits16_2_0 : List ℕ :=
[]

private theorem ref16_2_0 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_2 →
      List.ofFn d.pm = [3, 1, 4, 8, 2, 4, 8, 1, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits16_2_0) (by decide)

private theorem refEType16_2 (d : Decomp 12 3)
    (hg : DecompGood (by omega) d) (hem : List.ofFn d.em = em16_2) : False := by
  obtain ⟨d', hg', hem', hpm_mem⟩ :=
    exists_canonM (Or.inl rfl) checkAllM16_2 hg hem
  simp only [canonMs16_2, List.mem_cons, List.not_mem_nil, or_false] at hpm_mem
  exact ref16_2_0 d' hem' hpm_mem hg'

private def em16_3 : List ℕ := [3, 5, 1, 1, 2, 2, 2, 4, 4, 4, 0, 0]

private def canonMs16_3 : List (List ℕ) := [
  [3, 3, 4, 8, 1, 4, 8, 2, 4, 8, 0, 0],
  [3, 5, 1, 8, 2, 4, 8, 2, 4, 8, 0, 0],
  [3, 5, 1, 8, 4, 4, 8, 2, 2, 8, 0, 0],
  [3, 5, 2, 8, 1, 4, 8, 2, 4, 8, 0, 0],
  [3, 5, 2, 8, 4, 4, 8, 1, 2, 8, 0, 0],
  [3, 12, 1, 2, 4, 4, 8, 1, 2, 8, 0, 0],
  [3, 12, 1, 4, 2, 4, 8, 1, 2, 8, 0, 0],
  [3, 12, 1, 4, 4, 8, 8, 1, 2, 2, 0, 0]
]

private def s2Wits16_3 : List ℕ :=
  [0, 0, 7, 0, 0, 0, 0, 0, 27, 27, 7, 0, 0, 2, 0, 0, 2, 2, 7, 7, 2, 2, 41, 7]

private theorem checkAllM16_3 :
    checkAllM 3 2 em16_3 canonMs16_3 s2Wits16_3 = true := by decide

private def wits16_3_0 : List ℕ :=
  [4781720526355183746540634141, 4781720526355183746540634129, 4781427452816182773572182045,
   4781720526355183746540634139, 4481614135197056182370967579, 4781720526355183746540634131,
   4781720526355183746540634145, 4781720526355183746540634143, 4481906636886990870343319571,
   4781427452816182773572182043, 4481906636886990870343319579, 4781427452816182773572182047,
   4781427452816182773572182049, 4481614135197056182370967581, 4481906636886990870343319581,
   4481906636886990870343319569, 4481906636886990870343319585, 4481906636886990870343319583,
   4481614135197056182370967583, 4481614135197056182370967585]

private theorem ref16_3_0 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_3 →
      List.ofFn d.pm = [3, 3, 4, 8, 1, 4, 8, 2, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits16_3_0) (by decide)

private def wits16_3_1 : List ℕ :=
  [30, 28, 4781720526355183746540634147, 16, 10, 28, 30]

private theorem ref16_3_1 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_3 →
      List.ofFn d.pm = [3, 5, 1, 8, 2, 4, 8, 2, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits16_3_1) (by decide)

private def wits16_3_2 : List ℕ :=
  [697693983959390578904997923, 2]

private theorem ref16_3_2 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_3 →
      List.ofFn d.pm = [3, 5, 1, 8, 4, 4, 8, 2, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits16_3_2) (by decide)

private def wits16_3_3 : List ℕ :=
  [30, 28, 28, 4, 8]

private theorem ref16_3_3 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_3 →
      List.ofFn d.pm = [3, 5, 2, 8, 1, 4, 8, 2, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits16_3_3) (by decide)

private def wits16_3_4 : List ℕ :=
  [1587924750767121158938886179]

private theorem ref16_3_4 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_3 →
      List.ofFn d.pm = [3, 5, 2, 8, 4, 4, 8, 1, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits16_3_4) (by decide)

private def wits16_3_5 : List ℕ :=
  [3153305056668249125320163363, 3156817925360275851154587683]

private theorem ref16_3_5 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_3 →
      List.ofFn d.pm = [3, 12, 1, 2, 4, 4, 8, 1, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits16_3_5) (by decide)

private def wits16_3_6 : List ℕ :=
  [4781720240430650604042584089, 4144031044514687290873749529, 28]

private theorem ref16_3_6 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_3 →
      List.ofFn d.pm = [3, 12, 1, 4, 2, 4, 8, 1, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits16_3_6) (by decide)

private def wits16_3_7 : List ℕ :=
[]

private theorem ref16_3_7 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_3 →
      List.ofFn d.pm = [3, 12, 1, 4, 4, 8, 8, 1, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits16_3_7) (by decide)

private theorem refEType16_3 (d : Decomp 12 3)
    (hg : DecompGood (by omega) d) (hem : List.ofFn d.em = em16_3) : False := by
  obtain ⟨d', hg', hem', hpm_mem⟩ :=
    exists_canonM (Or.inl rfl) checkAllM16_3 hg hem
  simp only [canonMs16_3, List.mem_cons, List.not_mem_nil, or_false] at hpm_mem
  rcases hpm_mem with hpm | hpm_mem
  · exact ref16_3_0 d' hem' hpm hg'
  rcases hpm_mem with hpm | hpm_mem
  · exact ref16_3_1 d' hem' hpm hg'
  rcases hpm_mem with hpm | hpm_mem
  · exact ref16_3_2 d' hem' hpm hg'
  rcases hpm_mem with hpm | hpm_mem
  · exact ref16_3_3 d' hem' hpm hg'
  rcases hpm_mem with hpm | hpm_mem
  · exact ref16_3_4 d' hem' hpm hg'
  rcases hpm_mem with hpm | hpm_mem
  · exact ref16_3_5 d' hem' hpm hg'
  rcases hpm_mem with hpm | hpm_mem
  · exact ref16_3_6 d' hem' hpm hg'
  exact ref16_3_7 d' hem' hpm_mem hg'

private def em16_4 : List ℕ := [3, 5, 6, 1, 1, 2, 2, 4, 4, 0, 0, 0]

private def canonMs16_4 : List (List ℕ) := [
  [3, 3, 3, 4, 8, 4, 8, 4, 8, 0, 0, 0],
  [3, 3, 5, 4, 8, 2, 8, 4, 8, 0, 0, 0],
  [3, 3, 12, 4, 8, 1, 2, 4, 8, 0, 0, 0],
  [3, 3, 12, 4, 8, 1, 4, 2, 8, 0, 0, 0],
  [3, 5, 6, 1, 8, 2, 8, 4, 8, 0, 0, 0],
  [3, 5, 6, 1, 8, 4, 8, 2, 8, 0, 0, 0],
  [3, 5, 6, 2, 8, 4, 8, 1, 8, 0, 0, 0],
  [3, 5, 9, 2, 8, 4, 4, 2, 8, 0, 0, 0],
  [3, 5, 9, 2, 8, 4, 8, 2, 4, 0, 0, 0],
  [3, 5, 9, 8, 8, 4, 4, 2, 2, 0, 0, 0],
  [3, 5, 10, 1, 8, 2, 4, 4, 8, 0, 0, 0],
  [3, 5, 10, 1, 8, 4, 4, 2, 8, 0, 0, 0],
  [3, 5, 10, 1, 8, 4, 8, 2, 4, 0, 0, 0],
  [3, 5, 10, 2, 8, 1, 4, 4, 8, 0, 0, 0],
  [3, 5, 10, 2, 8, 4, 4, 1, 8, 0, 0, 0],
  [3, 5, 10, 2, 8, 4, 8, 1, 4, 0, 0, 0],
  [3, 5, 10, 4, 8, 4, 8, 1, 2, 0, 0, 0],
  [3, 5, 10, 8, 8, 4, 4, 1, 2, 0, 0, 0]
]

private def s2Wits16_4 : List ℕ :=
  [0, 0, 0, 0, 25, 7, 0, 0, 0, 2, 7, 2, 25, 49, 27, 0, 0, 0, 81, 0, 27, 27, 0, 0, 0, 27, 27, 50,
   0, 0, 0, 0, 0, 0, 0, 0, 56, 56, 0, 56, 56, 0, 27, 7, 7, 7, 7, 7, 7, 49, 49, 7, 2, 2, 41]

private theorem checkAllM16_4 :
    checkAllM 3 3 em16_4 canonMs16_4 s2Wits16_4 = true := by decide

private def wits16_4_0 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 4, 8, 2, 2, 2, 2, 8, 8, 4, 8, 4, 8, 8, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2,
   2, 4, 8, 2, 2, 2, 2, 4, 8, 4, 8, 8, 4, 8, 8, 4, 4]

private theorem ref16_4_0 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_4 →
      List.ofFn d.pm = [3, 3, 3, 4, 8, 4, 8, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits16_4_0) (by decide)

private def wits16_4_1 : List ℕ :=
  [2, 2, 4, 2, 2, 4, 6, 2, 4781720526355183746540634149, 2, 2, 2, 3222726878924257154949562405]

private theorem ref16_4_1 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_4 →
      List.ofFn d.pm = [3, 3, 5, 4, 8, 2, 8, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits16_4_1) (by decide)

private def wits16_4_2 : List ℕ :=
  [14, 2, 3811804031069737677561389093, 2, 14, 3812389604513545343846965285,
   3212759753243837849925443621, 3212174179800030183639867429]

private theorem ref16_4_2 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_4 →
      List.ofFn d.pm = [3, 3, 12, 4, 8, 1, 2, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits16_4_2) (by decide)

private def wits16_4_3 : List ℕ :=
  [10, 6, 4781720526355183746540634119, 6, 8, 2, 8, 4781720526355183746540634121, 6, 2, 6, 6, 4,
   4, 4481614136350258578367455239, 6, 2, 6]

private theorem ref16_4_3 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_4 →
      List.ofFn d.pm = [3, 3, 12, 4, 8, 1, 4, 2, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits16_4_3) (by decide)

private def wits16_4_4 : List ℕ :=
  [2, 4, 2, 2]

private theorem ref16_4_4 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_4 →
      List.ofFn d.pm = [3, 5, 6, 1, 8, 2, 8, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits16_4_4) (by decide)

private def wits16_4_5 : List ℕ :=
  [2, 4, 2, 2]

private theorem ref16_4_5 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_4 →
      List.ofFn d.pm = [3, 5, 6, 1, 8, 4, 8, 2, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits16_4_5) (by decide)

private def wits16_4_6 : List ℕ :=
  [4, 2, 2, 2, 4781720526355183746540634117]

private theorem ref16_4_6 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_4 →
      List.ofFn d.pm = [3, 5, 6, 2, 8, 4, 8, 1, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits16_4_6) (by decide)

private def wits16_4_7 : List ℕ :=
  [2, 8, 737844753605383639957004293, 2, 2, 2, 2, 14, 2902124264655939428249534469, 8, 4]

private theorem ref16_4_7 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_4 →
      List.ofFn d.pm = [3, 5, 9, 2, 8, 4, 4, 2, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits16_4_7) (by decide)

private def wits16_4_8 : List ℕ :=
  [2, 2, 2, 2]

private theorem ref16_4_8 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_4 →
      List.ofFn d.pm = [3, 5, 9, 2, 8, 4, 8, 2, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits16_4_8) (by decide)

private def wits16_4_9 : List ℕ :=
  [2]

private theorem ref16_4_9 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_4 →
      List.ofFn d.pm = [3, 5, 9, 8, 8, 4, 4, 2, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits16_4_9) (by decide)

private def wits16_4_10 : List ℕ :=
  [2, 4, 4, 2, 2, 2]

private theorem ref16_4_10 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_4 →
      List.ofFn d.pm = [3, 5, 10, 1, 8, 2, 4, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits16_4_10) (by decide)

private def wits16_4_11 : List ℕ :=
  [2, 2, 4, 2, 2, 2]

private theorem ref16_4_11 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_4 →
      List.ofFn d.pm = [3, 5, 10, 1, 8, 4, 4, 2, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits16_4_11) (by decide)

private def wits16_4_12 : List ℕ :=
  [2, 4, 2, 2, 2, 2, 2]

private theorem ref16_4_12 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_4 →
      List.ofFn d.pm = [3, 5, 10, 1, 8, 4, 8, 2, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits16_4_12) (by decide)

private def wits16_4_13 : List ℕ :=
  [4, 4, 2, 8, 2, 2, 2, 4, 2]

private theorem ref16_4_13 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_4 →
      List.ofFn d.pm = [3, 5, 10, 2, 8, 1, 4, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits16_4_13) (by decide)

private def wits16_4_14 : List ℕ :=
  [4, 4, 2253583540726910157405618181, 4, 4]

private theorem ref16_4_14 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_4 →
      List.ofFn d.pm = [3, 5, 10, 2, 8, 4, 4, 1, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits16_4_14) (by decide)

private def wits16_4_15 : List ℕ :=
  [4, 2, 348201085591315993160425477, 1046100431710051016831492101, 2, 2, 2, 2, 2]

private theorem ref16_4_15 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_4 →
      List.ofFn d.pm = [3, 5, 10, 2, 8, 4, 8, 1, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits16_4_15) (by decide)

private def wits16_4_16 : List ℕ :=
  [2, 2, 8, 3446708432960906570323730437, 1346256400505416117064048645, 2, 2]

private theorem ref16_4_16 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_4 →
      List.ofFn d.pm = [3, 5, 10, 4, 8, 4, 8, 1, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits16_4_16) (by decide)

private def wits16_4_17 : List ℕ :=
  [2, 2, 2]

private theorem ref16_4_17 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_4 →
      List.ofFn d.pm = [3, 5, 10, 8, 8, 4, 4, 1, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits16_4_17) (by decide)

private theorem refEType16_4 (d : Decomp 12 3)
    (hg : DecompGood (by omega) d) (hem : List.ofFn d.em = em16_4) : False := by
  obtain ⟨d', hg', hem', hpm_mem⟩ :=
    exists_canonM (Or.inl rfl) checkAllM16_4 hg hem
  simp only [canonMs16_4, List.mem_cons, List.not_mem_nil, or_false] at hpm_mem
  rcases hpm_mem with hpm | hpm_mem
  · exact ref16_4_0 d' hem' hpm hg'
  rcases hpm_mem with hpm | hpm_mem
  · exact ref16_4_1 d' hem' hpm hg'
  rcases hpm_mem with hpm | hpm_mem
  · exact ref16_4_2 d' hem' hpm hg'
  rcases hpm_mem with hpm | hpm_mem
  · exact ref16_4_3 d' hem' hpm hg'
  rcases hpm_mem with hpm | hpm_mem
  · exact ref16_4_4 d' hem' hpm hg'
  rcases hpm_mem with hpm | hpm_mem
  · exact ref16_4_5 d' hem' hpm hg'
  rcases hpm_mem with hpm | hpm_mem
  · exact ref16_4_6 d' hem' hpm hg'
  rcases hpm_mem with hpm | hpm_mem
  · exact ref16_4_7 d' hem' hpm hg'
  rcases hpm_mem with hpm | hpm_mem
  · exact ref16_4_8 d' hem' hpm hg'
  rcases hpm_mem with hpm | hpm_mem
  · exact ref16_4_9 d' hem' hpm hg'
  rcases hpm_mem with hpm | hpm_mem
  · exact ref16_4_10 d' hem' hpm hg'
  rcases hpm_mem with hpm | hpm_mem
  · exact ref16_4_11 d' hem' hpm hg'
  rcases hpm_mem with hpm | hpm_mem
  · exact ref16_4_12 d' hem' hpm hg'
  rcases hpm_mem with hpm | hpm_mem
  · exact ref16_4_13 d' hem' hpm hg'
  rcases hpm_mem with hpm | hpm_mem
  · exact ref16_4_14 d' hem' hpm hg'
  rcases hpm_mem with hpm | hpm_mem
  · exact ref16_4_15 d' hem' hpm hg'
  rcases hpm_mem with hpm | hpm_mem
  · exact ref16_4_16 d' hem' hpm hg'
  exact ref16_4_17 d' hem' hpm_mem hg'

private def em16_5 : List ℕ := [7, 1, 1, 1, 2, 2, 2, 4, 4, 4, 0, 0]

private def canonMs16_5 : List (List ℕ) := [
  [7, 1, 1, 8, 2, 2, 8, 4, 4, 8, 0, 0],
  [7, 1, 1, 8, 2, 4, 8, 2, 4, 8, 0, 0],
  [7, 1, 2, 8, 1, 4, 8, 2, 4, 8, 0, 0]
]

private def s2Wits16_5 : List ℕ :=
  [0, 0, 0, 3, 81, 0, 7, 25, 3, 3, 3, 3, 7, 7, 7, 7, 7, 3, 7, 3, 3, 3]

private theorem checkAllM16_5 :
    checkAllM 3 1 em16_5 canonMs16_5 s2Wits16_5 = true := by decide

private def wits16_5_0 : List ℕ :=
  [2, 2, 2837981837305112797577273345, 2, 3164479153367030492452380673,
   3213081747718939075046825985, 3774308440401626063957778455, 2922308701196450806677692417, 2,
   2837981837383644049742815233, 2, 2922308701205174134412730369, 3774308440349270120537382935,
   3166235873777202901643190273, 3166237303321337361951645697, 3793046790336008017634254871,
   2834765472231813220305002497, 2, 3213081747727662402765611009, 3164479153445560945794637825,
   3793046504359118931715809303, 2834761183442346003600564225]

private theorem ref16_5_0 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_5 →
      List.ofFn d.pm = [7, 1, 1, 8, 2, 2, 8, 4, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits16_5_0) (by decide)

private def wits16_5_1 : List ℕ :=
  [3801507141026043915044470785, 12, 98972255209731190650077207, 70864729938597154922201111, 8,
   718520893899704765220151299, 3801507140188681414385680385, 98972254607674589336076311, 12, 8,
   70864729406344217528664087, 718520894179200887288782851, 2, 3783071316892275069180272643,
   1247641323571289715896844291, 2, 2, 2, 2, 2, 6, 1074234780608287687499350019,
   2169257423909581429577154561, 6, 6, 2, 4, 2253579999818975291387215873,
   1247641324797638763088281603, 3783071316578440048030605315, 2, 952435504334470007815438339, 2,
   2, 3783071316578440047924961283, 2, 1247641324797638763080155139, 6, 2,
   1247641323571289715904970755, 2, 3783071316892275069285916675, 952435504613121730723741699, 2,
   2, 2169257423341863727449833473, 1074234780878213952417595395, 2, 6, 4, 6,
   2253579999233806673279778817, 98972255209731190666330135, 12, 12, 98972254607674589352329239,
   3801507141026043915125735425, 10, 718522037877333457272856579, 70864157557277932516311063,
   70864158089530869909848087, 10, 718522037597837335204225027, 3801507140188681414466945025]

private theorem ref16_5_1 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_5 →
      List.ofFn d.pm = [7, 1, 1, 8, 2, 4, 8, 2, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits16_5_1) (by decide)

private def wits16_5_2 : List ℕ :=
  [4, 3783064003027066107574992917, 3764325652220965445830557719, 2, 2, 4, 4, 6, 2, 6, 4, 2, 2,
   8, 3783063430584658826876272663, 2, 10, 10, 3764325080912885012029358101, 10, 4, 10, 4]

private theorem ref16_5_2 :
    ∀ d : Decomp 12 3, List.ofFn d.em = em16_5 →
      List.ofFn d.pm = [7, 1, 2, 8, 1, 4, 8, 2, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM16 cat16_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits16_5_2) (by decide)

private theorem refEType16_5 (d : Decomp 12 3)
    (hg : DecompGood (by omega) d) (hem : List.ofFn d.em = em16_5) : False := by
  obtain ⟨d', hg', hem', hpm_mem⟩ :=
    exists_canonM (Or.inl rfl) checkAllM16_5 hg hem
  simp only [canonMs16_5, List.mem_cons, List.not_mem_nil, or_false] at hpm_mem
  rcases hpm_mem with hpm | hpm_mem
  · exact ref16_5_0 d' hem' hpm hg'
  rcases hpm_mem with hpm | hpm_mem
  · exact ref16_5_1 d' hem' hpm hg'
  exact ref16_5_2 d' hem' hpm_mem hg'

/-! ### 4. Main Nonexistence Theorem for `(16_4)` -/

/-- There is no real geometric `(16_4)` point-line configuration in `ℙ ℝ (Fin 3 → ℝ)`
(Bokowski–Schewe, 2005). -/
theorem not_exists_isGeomConfig_sixteen_four_real :
    ¬ ∃ P L : Finset (ℙ ℝ (Fin 3 → ℝ)), Projectivization.IsGeomConfig 16 4 P L := by
  rintro ⟨P, L, hcfg⟩
  obtain ⟨inc, hc, hr⟩ := exists_combConfig_and_hasRealGeom_of_isGeomConfig hcfg
  obtain ⟨d, hg⟩ := exists_decompGood (M := 12) (E := 3) (by omega) hc hr
  obtain ⟨hlist, hh_mem, d', hg', hem'⟩ :=
    exists_canonEType (E := 3) (by omega) (highMasks := [3, 5, 6, 7]) (permsE := perms3)
      (canonHs := canonHs16) (by decide) (by decide) (by decide) checkAllETypes16 hg
  simp only [canonHs16, List.mem_cons, List.not_mem_nil, or_false] at hh_mem
  rcases hh_mem with rfl | rfl | rfl | rfl | rfl
  · exact refEType16_1 d' hg' (hem'.trans (by decide))
  · exact refEType16_2 d' hg' (hem'.trans (by decide))
  · exact refEType16_3 d' hg' (hem'.trans (by decide))
  · exact refEType16_4 d' hg' (hem'.trans (by decide))
  · exact refEType16_5 d' hg' (hem'.trans (by decide))

end

end PaperLib.PointConfiguration
