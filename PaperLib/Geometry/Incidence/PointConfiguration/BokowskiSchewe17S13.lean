module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweDecomp
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M3

import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweSound

/-!
# Bokowski–Schewe `(17_4)` Stage-3 Refutation Shard `S13`

Leaf-witnessed Stage-3 backtrack refutations (`checkM17` / `checkM17Mask`) for `(17_4)`.
-/

namespace PaperLib.PointConfiguration

public section

private def wits17_5_6 : List ℕ :=
  [0x286c1237298b389e5200d3df, 40, 0x12e204477ad806c0a3329140b, 0x20d0918a5b8a379849020f5c1, 6,
   0x12e111e63ad806c0251a9165f, 0x1ea1106d62d000b8c72c126cb, 44, 44, 0x20b01d4d20c4f30525431c963,
   0x20d0914c5b8a379849020f6c5, 0x20b01d4d20c4f30525431c99f, 0xe54c10d3398b0046f50886cb, 44, 44,
   0x1064b5cb1414763c851802177, 0x16e099aa640e028d04125e3a1, 0x1074804c70d462860b23db7ef,
   0x6b72121834e57a9823100265, 0x625b88c0990d828057a4e177, 0x446a9203ae061a1cc784a4a3,
   0x1b00918a5986e2bc49020f64d, 0x15001dac205e610d65425c18b, 0x981d061a9c2605eb6948213, 46,
   0x1c830cef28924029700b5987f, 0xa46ad2083c6c538c83882547, 0x4c535e82b96681d2418403a1,
   0x1b00918a5946f3384901d1819, 0xf3ae060a1a57098951061f7, 0xa46ad2083d461b98838446b9,
   0x687140b399e9111ac805471b, 0xc76a9227416563d032040549, 0x1046a921741671bd853004963, 40,
   0x1606290329cd01352f704989b, 40, 0x9050c265a4e0131af720b599, 0x830050a2a582399707b9a54b,
   0x625b9840b50a3c005799239f, 0x17028544681e710d86425c79d, 0xf59cc1821a5709895106695, 40,
   0x8e1a5e7320305016513593df, 0x1405b0a3399101352e7849727, 0xae40c246ad40389e9830d5c1,
   0x1c2624c76840353d10590a54b, 0x10e199e53903050169135964d, 0x1503046b681e711524431c239,
   0x14f381246c0262a163131c561, 46, 0xed2150e5bd40484c21b20265, 0x130380856bc2612963431c7ad]

private theorem ref17_5_6 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T5 →
      List.ofFn d.pm = [3, 3, 12, 4, 1, 4, 8, 4, 8, 8, 1, 2, 2] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_5_6) (by decide)

private def wits17_5_7 : List ℕ :=
  [28, 32, 28, 28, 30, 28, 28, 28, 30, 28, 28, 30, 0x1a521c0f5059012c69419c16b,
   0x1640c0673092e03d0c6954245, 10, 2, 12, 0x17009008789c9198ec515a245, 2, 10, 12,
   0x1a7214435860c029e9719016b]

private theorem ref17_5_7 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T5 →
      List.ofFn d.pm = [3, 5, 6, 8, 1, 4, 8, 2, 2, 8, 1, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_5_7) (by decide)

private def wits17_5_8 : List ℕ :=
  [30, 30, 0x8008cca414eb624506b9e69f, 28, 28, 28, 0x853d813348772c69814416b,
   0xad489c479c70581480999503, 0x853d61234c77152c80c4245, 0xa7a1c92ac2469ccc1406245,
   0x446ade3424e0730ca2c025f3, 0x85bd22234677194c81423f3, 28, 0xb7a1ca3244469c6c0c0a3f3, 10, 30,
   28, 0xb3c144138296950c79863ad, 0x1860b88d1150f3c00a58d25f3, 28, 0x6d431ea29d307056230087e1, 6,
   30, 0xef28c286984e60164825549b, 30, 28, 28, 40, 32, 28, 0x4b23527038cc7a06a804a5f3, 30, 28,
   32, 0x181718e0811a22bd0a4ac65f3, 0x68635cb0bd453c12221807e1, 30, 32,
   0xe51bd8b0050d33844541349b, 32, 28, 28, 28, 28, 28, 4, 0xe3794c2731600b5044aa149b, 28, 28,
   0xf429a63b9255902c18a0245, 0xf42da33b9464904c28603f3, 0x4d591c663c68480ea09605f3, 16, 30,
   0xa7a1c35b02669c89140a16b, 30, 0xf429a43b86b6182928a016b, 0x8118182499482acf07b5c69f,
   0x782da82a8827242c1bcc3ad, 28, 30, 30, 28, 0x83004a75b0493215073da69f,
   0x6c6a0e98396179542010c7e1, 0x18e304a879c10209aa1a565f3, 0x1059dc14b5055088c30de3ad, 32]

private theorem ref17_5_8 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T5 →
      List.ofFn d.pm = [3, 5, 6, 8, 1, 4, 8, 2, 4, 8, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_5_8) (by decide)

private def wits17_5_9 : List ℕ :=
  [0x18f204cd5020758c45425c503, 0x184784ca6ac62040e54392503, 28, 28, 30, 28, 28, 28, 28, 30]

private theorem ref17_5_9 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T5 →
      List.ofFn d.pm = [3, 5, 6, 8, 4, 4, 8, 2, 2, 8, 1, 1, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_5_9) (by decide)

private def wits17_5_10 : List ℕ :=
  [32, 30, 32, 0x20f7358b52507314831040009, 0x20f7358b52507314831040301,
   0xee53570410c57b121180556f, 0x304954263d0030dc46ace6a5, 0x666a0ec009e972c2a810a3a7, 30,
   0xc36a1e24b0e05b82a240a3a7, 0x2014950f0094c199c45b4e6a5, 0x1c7534c42c16863d2100c556f,
   0x2090956078ce6131a44394977, 30, 0x6d320e06382b125ea81483a7, 0x1825350b79dc64c0a400c2977, 28,
   0x1ca3b4c52312f82161008756f, 0x2090950078dc61314459da6a5, 28, 0x2014956f009ac198e4429c977,
   0xcd1a1e912c2e600ea21603a7, 28, 0x18a1350f5a4b0399c40046977, 28, 0x14c134a983d0b31dc40806977,
   0x30495a263d6030ce4521c977, 0x20f7358b52507314831040007, 0x1a61a02b725e2030ea29203a7,
   0x1a33202e580ec489ea2c083a7]

private theorem ref17_5_10 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T5 →
      List.ofFn d.pm = [3, 5, 9, 1, 2, 4, 8, 2, 4, 8, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_5_10) (by decide)

private def wits17_5_11 : List ℕ :=
  [0x1e901c3060c4e3214522da131, 30, 0x1426356e43ce62c12020c256f, 0x182535cb320af4c0e408c04fd, 30,
   0xe46950f024c17306b54044ef, 30, 0x1c51260458ced0214c099e245, 30, 0xae124676c08b4014c305e245,
   0x656a08a119c13bd2b83005e1, 0x87695260a1e06386b82844ef, 32, 0xa36a0ce0914279d2b64005e1]

private theorem ref17_5_11 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T5 →
      List.ofFn d.pm = [3, 5, 9, 1, 2, 4, 8, 2, 8, 8, 2, 4, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_5_11) (by decide)

private def wits17_5_12 : List ℕ :=
  [30, 32, 28, 32, 28, 30]

private theorem ref17_5_12 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T5 →
      List.ofFn d.pm = [3, 5, 9, 1, 4, 4, 8, 2, 8, 8, 2, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_5_12) (by decide)

private def wits17_5_13 : List ℕ :=
  [32, 30, 28, 28, 28, 0x106535cb111904bce51840131, 0x20858de248086729a1614f56f, 32, 4,
   0x49711a1331602bcf042874c1, 28, 0xa379d4b009c9434d061034c1, 0x1227116c005a6794f052074c1, 30,
   6, 28, 30, 28, 28, 0x6579dc24ad406a0d023034c1, 0x209380657ac26131a443944fd,
   0x1c560408810493ada353cc301, 30, 0x1825350b79dc64c0a400c26a5, 30]

private theorem ref17_5_13 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T5 →
      List.ofFn d.pm = [3, 5, 9, 2, 1, 4, 8, 2, 4, 8, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_5_13) (by decide)

private def wits17_5_14 : List ℕ :=
  [0xc52014261c2883da35a5c009, 28, 0x2054850471867129a05bd856f, 32, 0x10d28c093916e305ea80986ab,
   0xc8535847b9624c0e508c08a3, 0xcc0c04b71cad78109191416b, 32, 30, 0x1a828c8b70127099ea14186ab,
   30, 0x106535cb1308f824e518408a3, 0x1860c0e56896e03d0920d416b]

private theorem ref17_5_14 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T5 →
      List.ofFn d.pm = [3, 5, 9, 2, 1, 4, 8, 2, 8, 8, 2, 4, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_5_14) (by decide)

private def wits17_5_15 : List ℕ :=
  [28, 0xc8535cb12607611e51802503, 32, 30, 28, 0x981d464384363c256ac88a3,
   0x14062caf389260b6041b9149b, 30, 28, 32, 28, 46, 62, 54, 28, 0x1860bd056adc201e0920d4371, 32,
   0xa878c8b1302e4820a698e5f3, 56, 10, 28, 30, 28, 30, 30, 14, 0x6669ca14bc0c42a0272c853d]

private theorem ref17_5_15 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T5 →
      List.ofFn d.pm = [3, 5, 9, 2, 4, 4, 8, 1, 2, 8, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_5_15) (by decide)

private def wits17_5_16 : List ℕ :=
  [0x1cb10cca69030024e5431e131, 28, 30, 0x4472d81334654c0ea7a006ab, 30, 30, 28, 28, 30,
   0xb0435c44a98b3bcc118054e9, 32, 30]

private theorem ref17_5_16 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T5 →
      List.ofFn d.pm = [3, 5, 9, 2, 4, 4, 8, 2, 8, 8, 1, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_5_16) (by decide)

private def wits17_5_17 : List ℕ :=
  [0x6e12cc16400a411a979ca371, 28, 30, 28, 28, 30, 32, 28, 30, 32, 2, 28, 28,
   0xce0a6003914f40cac589a3ad, 0x1a32a12e300eb209ec0c143ad, 0xc46a56c72a00794620a0e9e9,
   0x4923d650c00c1b50a71cc3a7, 0x4a5b9ec226076a0c128068b5, 0x1c55848978d0601e0a13583a7,
   0xc33b968029ac0c0a478926a5, 0x6671daa62160804a413d2977, 32, 0x7825cb1308568d0153cc8b5]

private theorem ref17_5_17 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T5 →
      List.ofFn d.pm = [3, 5, 10, 1, 2, 4, 8, 2, 4, 8, 1, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_5_17) (by decide)

private def wits17_5_18 : List ℕ :=
  [0x4d62c20241457250f19cc33b, 28, 32, 4, 30, 50, 38, 14, 24, 28, 50, 28, 2,
   0x1478156d621c60806f124833b, 32, 28]

private theorem ref17_5_18 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T5 →
      List.ofFn d.pm = [3, 5, 10, 1, 2, 4, 8, 2, 8, 8, 1, 4, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_5_18) (by decide)

private def wits17_5_19 : List ℕ :=
  [28, 32, 28, 2, 2, 30, 30, 28, 44]

private theorem ref17_5_19 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T5 →
      List.ofFn d.pm = [3, 5, 10, 1, 4, 4, 8, 2, 2, 8, 1, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_5_19) (by decide)

private def wits17_5_20 : List ℕ :=
  [28, 28, 30, 30, 28]

private theorem ref17_5_20 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T5 →
      List.ofFn d.pm = [3, 5, 10, 1, 4, 4, 8, 2, 8, 8, 1, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_5_20) (by decide)

private def wits17_5_21 : List ℕ :=
  [28, 28, 28, 30]

private theorem ref17_5_21 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T5 →
      List.ofFn d.pm = [3, 5, 10, 1, 4, 8, 8, 2, 2, 8, 1, 4, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_5_21) (by decide)

private def wits17_5_22 : List ℕ :=
  [32, 0x1a14192470de56015011d74c1, 2, 32, 30, 30, 32, 0x12672023235623960f031433b,
   0xe98004b6b0261bcaa23905f3, 2, 34, 34, 32, 6, 0x1805bda6191502a5c23a0253d, 28,
   0xc1729a72a1608112c1bc43f3, 32, 0xcd19c0f5402b2a44c411c245, 66, 28, 28, 24, 28, 28, 30]

private theorem ref17_5_22 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T5 →
      List.ofFn d.pm = [3, 5, 10, 1, 4, 8, 8, 2, 4, 8, 1, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_5_22) (by decide)

private def wits17_5_23 : List ℕ :=
  [0x1cb18885684d0021493b1e16b, 28, 0x124140a7185ca03d0c69963f3, 30, 30,
   0x81180aa3ac4c4192f835c33b, 28, 30, 32, 16, 28, 10, 0xcb0b8682a98d3c00478924fd, 28, 30, 28,
   30, 28, 30, 28, 28, 28, 28, 32, 28, 32, 32, 28, 32]

private theorem ref17_5_23 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T5 →
      List.ofFn d.pm = [3, 5, 10, 4, 1, 4, 8, 2, 2, 8, 1, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_5_23) (by decide)

private def wits17_5_24 : List ℕ :=
  [4, 28, 32, 28, 32, 28, 30, 28, 64, 46, 32, 28, 32, 30, 30, 32, 28, 46, 32,
   0x160531c4120c11bcf04b4b4c1, 30]

private theorem ref17_5_24 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T5 →
      List.ofFn d.pm = [3, 5, 10, 4, 1, 4, 8, 2, 8, 8, 1, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 3) (F3 := 1)
    (wits := wits17_5_24) (by decide)

private def wits17_5_25 : List ℕ :=
  [30, 28, 0xc86a9ec12cee20c10494269f, 0x6d321c253cac3812159208b5, 0x1a728c448054602dec4b903f3,
   0x4453d260c00b1b50c71ca3ad, 0xab71d066bc4920470530069f, 0x1c23240a614e3820245bdb49b,
   0x1824bd6e29001429b038cc69f, 32, 28, 30, 32, 28, 28, 32, 6, 28, 0xac7916a7186d80121120e8b5, 6,
   32, 0x12e1114063ca7099b058d14f7, 0x1c47858a5944d30e08024f503, 28, 0x1066848e4946f52c1011d94f7,
   42, 32, 32, 32, 28, 46, 0x8d415e13386b3814960a0371, 32, 6, 54, 44, 24, 32, 28, 32,
   0x18081c2e2904f3350a5a463a7, 0xf49d051a8507058b690c5e1, 0x181798ad400f02384a1a566ab, 28]

private theorem ref17_5_25 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T5 →
      List.ofFn d.pm = [3, 5, 10, 4, 2, 4, 8, 1, 2, 8, 1, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_5_25) (by decide)

private def wits17_5_26 : List ℕ :=
  [52, 32, 0x74c0a81b96263c2a690c6ab, 30, 32, 14, 28, 30, 28, 0x1c258d4d4048c0412533ce8a3, 28,
   40, 28, 0x8e1a40b51c4f440a1619b4e9, 28, 28, 64, 32, 30, 14, 0x1cc10c268014f390ab4a1a4ef, 30,
   28, 30, 28, 28, 6, 32, 28, 32]

private theorem ref17_5_26 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T5 →
      List.ofFn d.pm = [3, 5, 10, 4, 2, 4, 8, 2, 8, 8, 1, 1, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_5_26) (by decide)

private def wits17_5_27 : List ℕ :=
  [0x101834ef189c95b144298149b, 8, 30, 28, 28, 46, 32, 2, 30, 28, 30, 32, 32,
   0x2022292f019811a1ab3b8a5e1, 0x14081da52086b0bd89438c371, 0x181339e7012022a1ab4a865e1, 30, 24,
   32, 0x1e96096341dcd280c1828956f, 24]

private theorem ref17_5_27 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T5 →
      List.ofFn d.pm = [3, 5, 10, 4, 4, 8, 8, 1, 2, 8, 1, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_5_27) (by decide)

private def wits17_5_28 : List ℕ :=
  [28, 8, 30, 30, 30, 0x1ec09007828cd189654a1c8a3, 30, 30, 28, 32, 28,
   0x10e22d300b14d1bce0288c56f, 14, 30]

private theorem ref17_5_28 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T5 →
      List.ofFn d.pm = [3, 5, 10, 4, 4, 8, 8, 2, 2, 8, 1, 1, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_5_28) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `5`, slice `1` (`[6, 29)`). -/
theorem ref17_S13_t5 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T5)
    (hpm : List.ofFn d.pm ∈ canonMs17T5.drop 6) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, ((show (canonMs17T5.drop 6).length = 23 from rfl) ▸
      (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_5_6 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_5_7 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_5_8 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_5_9 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_5_10 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_5_11 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_5_12 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_5_13 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_5_14 d hem (Option.some.inj h).symm
  | 9, _, h => exact ref17_5_15 d hem (Option.some.inj h).symm
  | 10, _, h => exact ref17_5_16 d hem (Option.some.inj h).symm
  | 11, _, h => exact ref17_5_17 d hem (Option.some.inj h).symm
  | 12, _, h => exact ref17_5_18 d hem (Option.some.inj h).symm
  | 13, _, h => exact ref17_5_19 d hem (Option.some.inj h).symm
  | 14, _, h => exact ref17_5_20 d hem (Option.some.inj h).symm
  | 15, _, h => exact ref17_5_21 d hem (Option.some.inj h).symm
  | 16, _, h => exact ref17_5_22 d hem (Option.some.inj h).symm
  | 17, _, h => exact ref17_5_23 d hem (Option.some.inj h).symm
  | 18, _, h => exact ref17_5_24 d hem (Option.some.inj h).symm
  | 19, _, h => exact ref17_5_25 d hem (Option.some.inj h).symm
  | 20, _, h => exact ref17_5_26 d hem (Option.some.inj h).symm
  | 21, _, h => exact ref17_5_27 d hem (Option.some.inj h).symm
  | 22, _, h => exact ref17_5_28 d hem (Option.some.inj h).symm
  | _ + 23, hk, _ => omega

private def wits17_6_0 : List ℕ :=
  []

private theorem ref17_6_0 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 5, 7, 8, 2, 8, 4, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_6_0) (by decide)

private def wits17_6_1 : List ℕ :=
  []

private theorem ref17_6_1 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 5, 7, 8, 4, 8, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_6_1) (by decide)

private def wits17_6_2 : List ℕ :=
  [10, 20, 2, 2, 2, 2, 2, 2, 4, 2, 2, 4, 2]

private theorem ref17_6_2 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 5, 11, 8, 2, 4, 4, 4, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_6_2) (by decide)

private def wits17_6_3 : List ℕ :=
  [24, 2, 2, 2, 4, 2, 2, 2, 2, 4, 2, 4, 2, 2, 4, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2,
   0xc5bcd06a924089c538d07f3, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 0xc7ad5071924089a538d001f, 2, 2, 2,
   2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 24, 4, 2, 2, 2, 2, 2, 4, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 4, 2, 8, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 20, 4, 2, 2, 2, 8, 2, 2, 2, 2, 2, 2, 2, 10, 4,
   8, 2, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_3 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 5, 11, 8, 2, 4, 4, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_6_3) (by decide)

private def wits17_6_4 : List ℕ :=
  [2, 2, 2, 2, 2, 6, 2, 2, 2, 2, 4, 4, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 2, 6, 2, 6, 4, 4, 2, 2, 2,
   2, 4, 4, 2, 2, 2, 2, 10, 2, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_4 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 5, 11, 8, 4, 4, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_6_4) (by decide)

private def wits17_6_5 : List ℕ :=
  [6, 2, 6, 2, 2, 2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 10, 2, 10, 2, 2, 8, 2, 2, 2, 2, 2, 2, 2, 2,
   4, 2, 4, 2, 2, 8, 2, 2, 2, 8, 2, 4, 2, 2, 6, 2, 2, 8, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 4,
   2, 4, 2, 2, 2, 2, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 8, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 4,
   2, 4, 2, 2, 2, 2, 2, 2, 2, 10, 2, 10, 2, 2, 8, 2, 2, 4, 2, 6, 2, 2, 2, 4, 2, 8, 2, 6, 2]

private theorem ref17_6_5 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 5, 11, 8, 4, 8, 4, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_6_5) (by decide)

private def wits17_6_6 : List ℕ :=
  [2, 8, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2, 6, 4, 4, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 4, 4, 2, 2, 2, 2, 8, 2, 2, 2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2,
   2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_6 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 5, 13, 8, 2, 4, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_6_6) (by decide)

private def wits17_6_7 : List ℕ :=
  [2, 2, 2, 2, 4, 2, 2, 2, 6, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_7 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 5, 13, 8, 2, 4, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_6_7) (by decide)

private def wits17_6_8 : List ℕ :=
  [4, 2, 2, 4, 2, 2, 2, 8, 0xf62d504048369dc5124c017, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_8 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 5, 13, 8, 2, 8, 4, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_6_8) (by decide)

private def wits17_6_9 : List ℕ :=
  [2, 2, 2, 2, 4, 22, 4, 2, 4, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2,
   6, 2, 2, 10, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 2, 2, 6, 2, 2, 2, 2,
   0x1217a9667150d80c0c3904025, 2, 6, 2, 2, 2, 2, 2, 4, 10, 2, 2, 8, 2, 2, 2]

private theorem ref17_6_9 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 5, 13, 8, 2, 8, 4, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_6_9) (by decide)

private def wits17_6_10 : List ℕ :=
  [2, 2, 4, 6, 2, 2]

private theorem ref17_6_10 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 5, 13, 8, 4, 4, 8, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_6_10) (by decide)

private def wits17_6_11 : List ℕ :=
  [18, 18, 2, 6, 2, 2, 4, 2, 6, 4, 2, 4, 2, 6, 4, 2, 2, 4, 2, 4, 6, 2, 2, 2, 2, 2, 2, 4, 2, 6, 2,
   2, 2, 2, 2, 4, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 6, 2, 4, 2, 2, 2, 2, 6,
   2, 2, 2, 2, 2, 2]

private theorem ref17_6_11 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 5, 13, 8, 4, 8, 4, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_6_11) (by decide)

private def wits17_6_12 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_12 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 5, 14, 8, 1, 2, 4, 4, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_12) (by decide)

private def wits17_6_13 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2]

private theorem ref17_6_13 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 5, 14, 8, 1, 2, 4, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_13) (by decide)

private def wits17_6_14 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_14 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 5, 14, 8, 1, 2, 8, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_6_14) (by decide)

private def wits17_6_15 : List ℕ :=
  [2, 2, 2, 4, 2, 2, 2, 2, 2, 4, 2, 2]

private theorem ref17_6_15 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 5, 14, 8, 1, 4, 2, 4, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 2) (F3 := 1)
    (wits := wits17_6_15) (by decide)

private def wits17_6_16 : List ℕ :=
  [2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_16 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 5, 14, 8, 1, 4, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 3) (F3 := 1)
    (wits := wits17_6_16) (by decide)

private def wits17_6_17 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 4, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 2]

private theorem ref17_6_17 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 5, 14, 8, 1, 4, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 2) (F3 := 1)
    (wits := wits17_6_17) (by decide)

private def wits17_6_18 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_18 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 5, 14, 8, 1, 4, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_18) (by decide)

private def wits17_6_19 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 4, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2]

private theorem ref17_6_19 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 5, 14, 8, 1, 8, 2, 4, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 3) (F3 := 1)
    (wits := wits17_6_19) (by decide)

private def wits17_6_20 : List ℕ :=
  [2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_20 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 5, 14, 8, 1, 8, 2, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_6_20) (by decide)

private def wits17_6_21 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_21 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 5, 14, 8, 1, 8, 4, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 3) (F3 := 1)
    (wits := wits17_6_21) (by decide)

private def wits17_6_22 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 4, 2, 2, 2, 2, 2, 6, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2]

private theorem ref17_6_22 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 5, 14, 8, 1, 8, 4, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_6_22) (by decide)

private def wits17_6_23 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_23 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 5, 14, 8, 2, 4, 4, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_23) (by decide)

private def wits17_6_24 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4]

private theorem ref17_6_24 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 5, 14, 8, 2, 4, 8, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_24) (by decide)

private def wits17_6_25 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_25 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 5, 14, 8, 2, 8, 4, 4, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_25) (by decide)

private def wits17_6_26 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_26 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 5, 14, 8, 2, 8, 4, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_26) (by decide)

private def wits17_6_27 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_27 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 5, 14, 8, 4, 4, 8, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_27) (by decide)

private def wits17_6_28 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2]

private theorem ref17_6_28 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 5, 14, 8, 4, 8, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_28) (by decide)

private def wits17_6_29 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 2, 2, 2, 2, 2, 4, 8, 4, 2, 2, 2, 4, 4, 2, 2, 2, 2,
   2, 14, 2, 2, 2, 2, 2, 2, 4, 2, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_29 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 12, 7, 1, 2, 8, 4, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_6_29) (by decide)

private def wits17_6_30 : List ℕ :=
  [2, 4, 4, 4, 2, 2, 2, 4, 2, 2]

private theorem ref17_6_30 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 12, 7, 1, 2, 8, 8, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_6_30) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `6`, slice `0` (`[0, 31)`). -/
theorem ref17_S13_t6 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T6)
    (hpm : List.ofFn d.pm ∈ canonMs17T6.take 31) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, ((show (canonMs17T6.take 31).length = 31 from rfl) ▸
      (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_6_0 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_6_1 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_6_2 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_6_3 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_6_4 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_6_5 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_6_6 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_6_7 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_6_8 d hem (Option.some.inj h).symm
  | 9, _, h => exact ref17_6_9 d hem (Option.some.inj h).symm
  | 10, _, h => exact ref17_6_10 d hem (Option.some.inj h).symm
  | 11, _, h => exact ref17_6_11 d hem (Option.some.inj h).symm
  | 12, _, h => exact ref17_6_12 d hem (Option.some.inj h).symm
  | 13, _, h => exact ref17_6_13 d hem (Option.some.inj h).symm
  | 14, _, h => exact ref17_6_14 d hem (Option.some.inj h).symm
  | 15, _, h => exact ref17_6_15 d hem (Option.some.inj h).symm
  | 16, _, h => exact ref17_6_16 d hem (Option.some.inj h).symm
  | 17, _, h => exact ref17_6_17 d hem (Option.some.inj h).symm
  | 18, _, h => exact ref17_6_18 d hem (Option.some.inj h).symm
  | 19, _, h => exact ref17_6_19 d hem (Option.some.inj h).symm
  | 20, _, h => exact ref17_6_20 d hem (Option.some.inj h).symm
  | 21, _, h => exact ref17_6_21 d hem (Option.some.inj h).symm
  | 22, _, h => exact ref17_6_22 d hem (Option.some.inj h).symm
  | 23, _, h => exact ref17_6_23 d hem (Option.some.inj h).symm
  | 24, _, h => exact ref17_6_24 d hem (Option.some.inj h).symm
  | 25, _, h => exact ref17_6_25 d hem (Option.some.inj h).symm
  | 26, _, h => exact ref17_6_26 d hem (Option.some.inj h).symm
  | 27, _, h => exact ref17_6_27 d hem (Option.some.inj h).symm
  | 28, _, h => exact ref17_6_28 d hem (Option.some.inj h).symm
  | 29, _, h => exact ref17_6_29 d hem (Option.some.inj h).symm
  | 30, _, h => exact ref17_6_30 d hem (Option.some.inj h).symm
  | _ + 31, hk, _ => omega

end

end PaperLib.PointConfiguration
