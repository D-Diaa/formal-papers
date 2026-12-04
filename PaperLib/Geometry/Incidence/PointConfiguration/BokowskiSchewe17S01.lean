module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweDecomp
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M1

import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweSound

/-!
# Bokowski–Schewe `(17_4)` Stage-3 Refutation Shard `S01`

Leaf-witnessed Stage-3 backtrack refutations (`checkM17` / `checkM17Mask`) for `(17_4)`.
-/

namespace PaperLib.PointConfiguration

public section

private def wits17_1_0 : List ℕ :=
  [0x1e229c69712083340a0ad960d, 0x20f7358b525073148310407c9, 0x4f3952323910501a6585960d,
   0x20f7358b5250720cc508806eb, 0x1f06b96c4a8e82986410407c9, 0x20f7358b525073148310406eb,
   0x1f06b96c4a8e8190a608807c9, 0x4f3952323910699400ad960d, 0x20f7358b5250720cc508807c9,
   0x1e229c6971208028cd585960d, 0x7059da9131cf520a0090d0d1, 0x20359d2d13005429ee31030d1,
   0x4f29d23711406991062c360d, 0x1f07356c52464298e800447c9, 0x4f29d2371140441a65b0360d,
   0x1f07356c524643a0a608047c9, 0x7059da9131cf28148204d0d1, 0x20359d2d130057b90a21830d1,
   0x2033ad2d6090a7b80509890d1, 0x703ada9608a073d4821830d1, 0x20f7358b524c541c8310026d3,
   0x1f07356c524643a0a608046d3, 0x1e239469238cd02a08605760d, 0x1f07356c524a6190e800826eb,
   0x20f6b98b4a8833150700447c9, 0x1f07356c524a63a06410026eb, 0x1e239469238cd8200a0b1760d,
   0x20f6b98b4a88341cc508047c9, 0x20f7358b524c520d0700826d3, 0x1f07356c52464298e800446d3,
   0x2033ad2d6090a015ee30490d1, 0x703ada9608a0521cf31030d1, 0x1f06b96c4a8e8190a608806d3,
   0x20f6b98b4a9073148310406d3, 0x1f06b96c4a8a63a06410026eb, 0x20f6b98b4a8c520d0700826eb,
   0x703ada9609cf520a0090d0d1, 0x2033ad2d609ee0150a204d0d1, 0x20f7358b5250720cc508806d3,
   0x1f07356c524e82986410406d3, 0x20359d2d1310a7b80509890d1, 0x7059da913148281cf30490d1,
   0x20f6b98b4a9073148310406eb, 0x1f06b96c4a864298e800446eb, 0x20f6b98b4a8c520d0700826d3,
   0x1f06b96c4a864298e800446d3, 0x20f6b98b4a8c541c8310027c9, 0x1e2394692380a820cd5b0360d,
   0x1f07356c524643a0a608046eb, 0x1e229c69710cd02a08605760d, 0x20f7358b524c520d0700827c9,
   0x1f06b96c4a8a63a06410026d3, 0x20f6b98b4a88341cc508046d3, 0x20f6b98b4a88341cc508046eb,
   0x1f06b96c4a8e8190a608806eb, 0x1f07356c524a63a06410027c9, 0x4f29d23711a6441400b1760d,
   0x4f39523239406991062c360d, 0x1f06b96c4a8a6190e800827c9, 0x20f7358b524833150700446eb,
   0x1e229c69710cd8200a0b1760d, 0x20f7358b524c541c8310027c9, 0x4f3952323940441a65b0360d,
   0x20f7358b5248341cc508046eb, 0x1f06b96c4a8a63a06410027c9, 0x1f06b96c4a8643a0a608047c9,
   0x4f39523239a6441400b1760d, 0x20f7358b524c541c8310026eb, 0x20f7358b5248341cc508047c9,
   0x1e229c697100a820cd5b0360d, 0x20359d2d1310a015ee30490d1, 0x7059da91314873ca009890d1,
   0x1f07356c524a6190e800827c9, 0x4f29d23711a650110605760d, 0x4f29d2371110501a6585960d,
   0x1f07356c524e8190a608807c9, 0x7059da9130a073d4821830d1, 0x20359d2d131ee0150a204d0d1,
   0x703ada9609cf28148204d0d1, 0x20f7358b525073148310406d3, 0x1f07356c524e8190a608806d3,
   0x2033ad2d609ee42805090d0d1, 0x1f07356c52464298e800446eb, 0x20f6b98b4a8c520d0700827c9,
   0x1e2394692380a3360862c360d, 0x1e23946923a083340a0ad960d, 0x20f6b98b4a90720cc508807c9,
   0x1f07356c524e82986410406eb, 0x2033ad2d60805429ee31030d1, 0x703ada960948281cf30490d1,
   0x1f07356c524a6190e800826d3, 0x20f7358b524833150700446d3, 0x20f6b98b4a8c541c8310026d3,
   0x1f06b96c4a8643a0a608046d3, 0x20f6b98b4a8833150700446eb, 0x1f06b96c4a8e82986410406eb,
   0x2033ad2d608057b90a21830d1, 0x1f07356c524a63a06410026d3, 0x20f7358b5248341cc508046d3,
   0x703ada96094873ca009890d1, 0x7059da9130a0521cf31030d1, 0x20359d2d131ee42805090d0d1,
   0x1f06b96c4a8a6190e800826eb, 0x20f6b98b4a8c541c8310026eb, 0x1f06b96c4a8a6190e800826d3,
   0x20f6b98b4a8833150700446d3, 0x20f6b98b4a9073148310407c9, 0x1e23946923a08028cd585960d,
   0x1f07356c524e8190a608806eb, 0x20f7358b524833150700447c9, 0x1e229c697100a3360862c360d,
   0x1f06b96c4a8e82986410406d3, 0x20f6b98b4a90720cc508806d3, 0x20f6b98b4a90720cc508806eb,
   0x1f06b96c4a8643a0a608046eb, 0x1f07356c524e82986410407c9, 0x4f29d2371110699400ad960d,
   0x1f06b96c4a864298e800447c9, 0x20f7358b524c520d0700826eb, 0x4f39523239a650110605760d]
private theorem ref17_1_0 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T1 →
      List.ofFn d.pm = [3, 3, 3, 4, 8, 4, 8, 4, 8, 1, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_1_0) (by decide)
private def wits17_1_1 : List ℕ :=
  [0x20f7358b525073148310405dd, 0x20f7358b525073148310405f5, 0x20f7358b5250731483104062b,
   0xa62da9111e57220119cd62b, 0x20f7358b52507314831040821, 0x1c1320677900b2b6096285583,
   0x20f7358b52507314831040605, 0x146141093802c1948d73d751b, 0x146141093802c1948d73d7753,
   0x1461c1093802c1148d73d752f, 0x20f7358b525073148310406f3, 0xb629a4125c179e053207485,
   0x18d094465b8e0811e34255375, 0x20f7358b525073148310409a3, 0x20f7358b52507314831040749,
   0xb629a40a5c379e062a05611, 0x143341093808d2882c5bdd5b5, 0x20f7358b525073148310408a7,
   0x204429c959803635e7088b377, 0x20f7358b525073148310409bf, 0x20f7358b5250731483104066b,
   0x20159dc81b1ea0192d28895c3, 0x20f7358b5250731483104068b, 0x20f7358b525073148310406b5,
   0x20f7358b52507314831040729, 0x20f7358b52507314831040485, 0x20f7358b525073148310406a3,
   0x20f7358b5250731483104076d]
private theorem ref17_1_1 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T1 →
      List.ofFn d.pm = [3, 3, 5, 4, 8, 2, 8, 4, 8, 1, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_1_1) (by decide)
private def wits17_1_2 : List ℕ :=
  [0x20f7358b5250731483104074d, 32, 32, 0x20f7358b525073148310406e9, 0x1f06b96c4a8e82986410406e9,
   0x20c41803104a922dc77a9b35b, 0x1903206008925590ee7a9b35b, 0x1888182200c8b3b9256bd5075, 32, 32,
   0x12a62dae83ca63a083100274d, 0x1cf405301348653067015729d, 0x1ee0a209688c4628e3015729d,
   0x22180c8641253b88b53db35b, 0xc182907025a47086c5bcb96f, 0x4100d06830a971d6453db35b,
   0x26540e84808d139835bcb96f, 0x1a64844f29e087100a1ad9635, 0x14962dcd83cc53a064100274d, 32, 32,
   0x1cf0a1306888662867015729d, 0x1ee40609134c4530e3015729d, 0xcd485e229d10711401ad9635,
   0x2200cc88312571c8b53db35b, 0x4118106640a93b96453db35b, 0x26828e80248d709835bcb96f,
   0xc154107481a41386c5bcb96f, 32, 32, 0x1f07356c524e831464104074d, 0x20f6b98b4a9072988310406e9,
   0x1f07356c524e83146410406e9, 0x10c8184100d643b8a96bd5075, 0x20c32003088a9591c77a9b35b,
   0x190418601052522cee7a9b35b]
private theorem ref17_1_2 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T1 →
      List.ofFn d.pm = [3, 3, 12, 4, 8, 1, 2, 4, 8, 1, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_1_2) (by decide)
private def wits17_1_3 : List ℕ :=
  [0x20f7358b52507314831040603, 0x14b4b1cf6c0a6191070082605, 0x1017b9a980867530c45941037,
   0x20f7358b525073148310407c3, 0x20f7358b5250731483104070b, 0x20f7358b52507314831040759,
   0x1f06b96c4a8c541c641002759, 0x1f06b96c4a8c541c64100270b, 0x16a625ee83464298e80044605,
   0x1f06b96c4a8c541c641002603, 0x1e720cc143a092b40b1299583, 0x1f06b96c4a8c541c6410027c3,
   0xef19026720ad825601315583]
private theorem ref17_1_3 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T1 →
      List.ofFn d.pm = [3, 3, 12, 4, 8, 1, 4, 2, 8, 1, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_1_3) (by decide)
private def wits17_1_4 : List ℕ :=
  [32, 32, 32, 32, 0x20d73d8952c833150700445d9, 0x20f7358b525073148310405d9,
   0x20e6bd8a4acc520d070082719, 0x16880cc4015220bdca634f043, 0xd06a50f2b94b104e4030704b,
   0x20f7358b52507314831040719, 0x20d7b9895a88341cc50804719, 0x20f6b98b4a90720cc50880719,
   0x17040cc02142f489ca61db043, 0x20d73d8952c83315070044719, 0xcd825057b84152ce400d904b,
   0x20e7b58a5a4c541c831002719, 32, 32, 32, 0x20f6b98b4a90720cc508805d9, 32,
   0x20d7b9895a88341cc508045d9, 32, 32, 32, 0x20e6bd8a4acc520d0700825d9, 32,
   0x20e7b58a5a4c541c8310025d9, 0x12d809c17a085530670197039, 0x130689cf0a14c2146702cd039]
private theorem ref17_1_4 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T1 →
      List.ofFn d.pm = [3, 5, 6, 1, 8, 2, 8, 4, 8, 1, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_1_4) (by decide)
private def wits17_1_5 : List ℕ :=
  [32, 0x20f7358b52507314831040747, 32, 32, 0x20f7358b5250731483104070d,
   0xc2828e802583595a1711f2bd, 0x20f7358b52507314831040523, 0x2041a1e2495cd3040b3a9974f,
   0x20f7358b525073148310407df, 0x2e32d826954f4009048cf68f, 0xaf72130334225a8e400d95e9,
   0x2672d8d1150053c9049c768f, 0x20e7b58a5a4c541c8310027df, 0xae7a1268356a088e403075e9,
   0x20f7358b5250731483104080b, 32, 32, 0x20e7b58a5a4c541c83100280b, 32,
   0x203221e9114c17340b3b1574f, 0x20e7b58a5a4c541c83100270d, 32, 0x20e7b58a5a4c541c831002523, 32,
   0xd0128e04256560da173c92bd, 0x20e7b58a5a4c541c831002747, 32, 32, 32, 32]
private theorem ref17_1_5 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T1 →
      List.ofFn d.pm = [3, 5, 6, 1, 8, 4, 8, 2, 8, 1, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_1_5) (by decide)
private def wits17_1_6 : List ℕ :=
  [0x12578868811ae305603a9974f, 0x20f7358b525073148310406fd, 0x10e794c98356a08887030704b,
   0x1222bc64441606b8c1530f74f, 0x20d7b9895a88341cc508046fd, 0x12f11470220c1581ae61d574f,
   0x20e6bd8a4acc520d0700826fd, 0x20f7358b52507314831040669, 0x20e6bd8a4acc520d070082669,
   0x20d7b9895a88341cc50804669, 0xd0508e04a165685837b892bb]
private theorem ref17_1_6 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T1 →
      List.ofFn d.pm = [3, 5, 6, 2, 8, 4, 8, 1, 8, 1, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_1_6) (by decide)
private def wits17_1_7 : List ℕ :=
  [0x20f7358b525073148310404d5, 0x20f7358b52507314831040779, 0x20f7358b52507314831040657,
   0x20f7358b5250731483104064b, 0x20f7358b52507314831040709, 0x62081893408b51d056bdd2a7,
   0x22180c9640a83a96473db2a7, 0x1cf8354b62464298e800444d5, 0x1cf8354b62464298e8004464b,
   0x1cf8354b62464298e80044657, 0x1cf8354b62464298e80044779, 0x1cf8354b62464298e80044709,
   0x18a5a60e7b46441ca60804709, 0x16a625ee834c53a0831002709, 0x20f7358b5250731483104062f,
   0x20f7358b525073148310406c9, 0x10d1ac893bd8e1020a284c6c9, 0x20f7358b525073148310409e1]
private theorem ref17_1_7 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T1 →
      List.ofFn d.pm = [3, 5, 9, 2, 8, 4, 4, 2, 8, 1, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_1_7) (by decide)
private def wits17_1_8 : List ℕ :=
  [0xa40186882c2f4894e61db043, 0x20f7358b5250731483104063b, 0x20f7358b52507314831040633,
   0x18b5260f73507190c50880779, 0x16c525f0734e8314641040657, 0x14c5a5d07b464298e80044779,
   0x14b625cf834c520d070082657, 0x1d07b54c5a4c5190e8008263b, 0x1d07b54c5a4c5190e80082633,
   0x18a5a60e7b4833a0a60804657, 0x1ee8356a6246441ca6080463b, 0x1ee8356a6246441ca60804633,
   0x16a625ee834a641c831002779, 0x20f7358b525073148310405e3, 0x20f7358b52507314831040625]
private theorem ref17_1_8 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T1 →
      List.ofFn d.pm = [3, 5, 9, 2, 8, 4, 8, 2, 4, 1, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_1_8) (by decide)
private def wits17_1_9 : List ℕ :=
  [0x1e80ba026a58a214e302cd039, 0x18a5a60e7b4a61910700826c9, 0x20f7358b52507314831040455,
   0x10f0b8506a54c38c85580d039, 0x18b5260f73464298e800446c9, 0x20e7b58a5a4c541c641002455,
   0x16c525f0734833a0a608046c9, 0x1d07b54c5a4a6191070082455, 0x1a81ad243bd8e54040094c9e1,
   0xe44bc686ac405418e31426c9, 0xe923c6d42d50101cc304a6c9, 0x12723da342e0a73040098a6c9]
private theorem ref17_1_9 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T1 →
      List.ofFn d.pm = [3, 5, 9, 8, 8, 4, 4, 2, 2, 1, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_1_9) (by decide)
private def wits17_1_10 : List ℕ :=
  [32, 32, 32, 0x12b629af838e8190c508804d5, 32, 0x20f7358b5250731483104061f,
   0x1405b04d2a48f81d030b8d12d, 0x1f06b96c4a8e820cc5088061f, 0xa62da2495e440e07704d12d,
   0x169531ed741073146410404d5, 32]
private theorem ref17_1_10 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T1 →
      List.ofFn d.pm = [3, 5, 10, 1, 8, 2, 4, 4, 8, 1, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_1_10) (by decide)
private def wits17_1_11 : List ℕ :=
  [32, 32, 32, 32, 32, 32, 32, 32, 0x1037198a02c303bc892b45581, 0x16c525f0734c5190e800827df,
   0xe37996c02830438892b454ad, 0x20f7358b525073148310408cd, 42]
private theorem ref17_1_11 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T1 →
      List.ofFn d.pm = [3, 5, 10, 1, 8, 4, 4, 2, 8, 1, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_1_11) (by decide)
private def wits17_1_12 : List ℕ :=
  [32, 0x20c4980310505591477b9b2a7, 0x4d615c60ac90401ea38d368f, 0xb629e719889805c8688b4ad, 32,
   32, 0x16a030c379d0e090a9809b163, 32, 0xa5b1e131c83721a2824b23d, 32, 32, 32]
private theorem ref17_1_12 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T1 →
      List.ofFn d.pm = [3, 5, 10, 1, 8, 4, 8, 2, 4, 1, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_1_12) (by decide)
private def wits17_1_13 : List ℕ :=
  [0x11020c4f49960734a1530f335, 0x20f7358b525073148310406fb, 0x20f7358b525073148310407c7,
   0x20f7358b52507314831040421, 0x20f7358b525073148310405d7, 0x1f06b96c4a8e820cc50880421,
   0x20f7358b525073148310405f1, 0x14b625cf83483314e800446fb, 0x22180cc440a93b96453db347, 32, 32,
   0x14962dcd83ce8190a6088061f, 0x12a5b1ae7c10729864104061f, 0x6733d4c580812a50e6c05163,
   0xe37998a02c24438a98345163, 0x1f06b96c4a8e820cc508806fb, 0x1f06b96c4a8e820cc508807c7,
   0x16a4b1ee6c0643a0c508046fb, 0x1f06b96c4a8e820cc508805f1, 0x1f06b96c4a8e820cc508805d7]
private theorem ref17_1_13 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T1 →
      List.ofFn d.pm = [3, 5, 10, 2, 8, 1, 4, 4, 8, 1, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_1_13) (by decide)
private def wits17_1_14 : List ℕ :=
  [0x1691c0a43002f130ea439b45d, 0x16c525f0734c520d070082719, 0x14c5a5d07b4c520d070082523,
   0x14b625cf83464298e800445f1, 0x20f7358b5250729883104045d, 0x20f7358b525072988310406cd,
   0x20f7358b525072988310403dd, 0x20f7358b525072988310405db, 0x20f7358b525072988310407ed,
   0x150095003a46c6bc4623973dd]
private theorem ref17_1_14 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T1 →
      List.ofFn d.pm = [3, 5, 10, 2, 8, 4, 4, 1, 8, 1, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_1_14) (by decide)
private def wits17_1_15 : List ℕ :=
  [0x263bd4b601a2438832a6123d, 0x1895aa0d7b8a620d070082421, 0xe37998b028a923828136109b, 32,
   0xa24b56a60103790f0718312d, 32, 0x16a625ee83464314e800446cd, 0x18b4aa0f6b8833a0c50804747, 32,
   32, 0x20f7358b52507314831040903, 0x18a4ae0e6bcc53a08310026fd, 32, 0xac685c232e0453d0019d3379]
private theorem ref17_1_15 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T1 →
      List.ofFn d.pm = [3, 5, 10, 2, 8, 4, 8, 1, 4, 1, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_1_15) (by decide)
private def wits17_1_16 : List ℕ :=
  [32, 32, 0x12c5a9b07b86429907004480b, 32, 0x126788838200b285ae628f335,
   0x18952e0d73c833a0c5080480b, 32]
private theorem ref17_1_16 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T1 →
      List.ofFn d.pm = [3, 5, 10, 4, 8, 4, 8, 1, 2, 1, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 3) (F3 := 1)
    (wits := wits17_1_16) (by decide)
private def wits17_1_17 : List ℕ :=
  [32, 32, 32, 0x20f7358b525073148310405b7, 4, 0x20861803104a922dc77a9b347,
   0x1f06b96c4a8e8190c508805b7, 0x14c5a5d07b4a620d0700825d9, 32, 0x20f7358b52507314831040457,
   0x18a4ae0e6bcc541c8310025d9]
private theorem ref17_1_17 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T1 →
      List.ofFn d.pm = [3, 5, 10, 8, 8, 4, 4, 1, 2, 1, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 3) (F3 := 1)
    (wits := wits17_1_17) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `1`, slice `0` (`[0, 18)`). -/
theorem ref17_S01_t1 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T1)
    (hpm : List.ofFn d.pm ∈ canonMs17T1S0) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, (canonMs17T1S0_length ▸ (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_1_0 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_1_1 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_1_2 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_1_3 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_1_4 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_1_5 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_1_6 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_1_7 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_1_8 d hem (Option.some.inj h).symm
  | 9, _, h => exact ref17_1_9 d hem (Option.some.inj h).symm
  | 10, _, h => exact ref17_1_10 d hem (Option.some.inj h).symm
  | 11, _, h => exact ref17_1_11 d hem (Option.some.inj h).symm
  | 12, _, h => exact ref17_1_12 d hem (Option.some.inj h).symm
  | 13, _, h => exact ref17_1_13 d hem (Option.some.inj h).symm
  | 14, _, h => exact ref17_1_14 d hem (Option.some.inj h).symm
  | 15, _, h => exact ref17_1_15 d hem (Option.some.inj h).symm
  | 16, _, h => exact ref17_1_16 d hem (Option.some.inj h).symm
  | 17, _, h => exact ref17_1_17 d hem (Option.some.inj h).symm
  | _ + 18, hk, _ => omega

private def wits17_2_0 : List ℕ :=
  [0x20f7358b525073148310405c9, 22, 44, 40, 46, 0xa279daa581240b90c80cd24f, 66, 8, 8,
   0x20f7358b5250731483104075d, 0x20f7358b525073148310407fd, 16, 16, 22,
   0x20f7358b52507314831040685, 50, 0xa279daa5802e4910c818724f, 8, 8, 66,
   0x20f7358b524c541c83100275d, 0x20f7358b524c541c8310027fd, 14, 20, 14,
   0x20f7358b524c541c831002685, 0x20f7358b524c541c8310025c9, 48, 20, 40]
private theorem ref17_2_0 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 3, 5, 8, 4, 8, 4, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_0) (by decide)
private def wits17_2_1 : List ℕ :=
  [0x22180a93410b3a88c6bdd15f, 64, 64, 64, 0x20f7358b5250731483104059d,
   0x20f7358b52507314831040789, 0x20f6b98b4a8c541c831002789, 0x20f6b98b4a8c541c83100259d, 64,
   0x2200ca9818ea42c8c6b9f15f, 64, 64, 0x41180a64c08c3a90b73db4a1, 64, 46,
   0x20f7358b52507314831040585, 64, 64, 0x12e2ada4521e66400338838c3, 16,
   0x6579c8b031a97050a30a1251, 16, 64, 0x20f6b98b4a907314831040789, 64,
   0x20f6b98b4a90731483104059d, 64, 0x2200ca98190b3a88c6bdd15f, 64, 0x22180a9340ea42c8c6b9f15f,
   64, 0x20f7358b524c541c83100259d, 64, 0x20f7358b524c541c831002789, 64,
   0x20f6b98b4a907314831040585, 46, 64, 0x4100ca68248c3a90b73db4a1, 64, 64,
   0x653bc8b601a97050a30a1251, 16, 16, 64, 0x12e595a4429e66400338838c3,
   0x12e2ada4521907980338458c3, 14, 0x6579c8b031c16a50a3405251, 64, 14,
   0x41180a64c0ea2310b735f4a1, 46, 64, 64, 0x20f7358b524c541c831002585, 64,
   0x653bc8b601c16a50a3405251, 64, 14, 14, 0x12e595a4429907980338458c3,
   0x20f6b98b4a8c541c831002585, 46, 64, 0x4100ca6824ea2310b735f4a1, 64, 64]
private theorem ref17_2_1 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 3, 12, 4, 4, 8, 4, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_2_1) (by decide)
private def wits17_2_2 : List ℕ :=
  [32, 32, 66, 0x20f7358b525073148310409b5, 32, 0x850186c0c1223b96853db0d3,
   0x1c2595ac204cf80c07525130d, 0x20f7358b525073148310409c9, 32, 46, 32, 32]
private theorem ref17_2_2 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 5, 5, 8, 2, 8, 4, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_2_2) (by decide)
private def wits17_2_3 : List ℕ :=
  [0x20f7358b525073148310403e7, 16, 0x20f7358b4a8c541c8310027cf, 16, 0x20f7358b4a8c541c83100271d,
   0x20f7358b4a8c541c8310023e7, 14, 0x504342a62d2e3bc80198b38b, 0x504342a5b0ef4b880194d38b,
   0x20f7358b525073148310407cf, 14, 0x20f7358b5250731483104071d]
private theorem ref17_2_3 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 5, 5, 8, 4, 8, 4, 8, 2, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_3) (by decide)
private def wits17_2_4 : List ℕ :=
  [8, 2, 2, 32, 8, 0x1a6488e18200b1948e531f261, 2, 2, 2, 32, 2, 32]
private theorem ref17_2_4 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 5, 6, 8, 2, 8, 4, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_2_4) (by decide)
private def wits17_2_5 : List ℕ :=
  [46, 2, 0x22180c92c10c3a88b73db42d, 2, 8, 0x20f7358b52507314831040445,
   0x20f7358b5250731483104049f, 2, 0x20f7358b524c541c831002445, 0x20f7358b524c541c83100249f, 2,
   46, 2, 8, 0x22180c92c0ea4308b735f42d, 2]
private theorem ref17_2_5 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 5, 6, 8, 4, 8, 4, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_5) (by decide)
private def wits17_2_6 : List ℕ :=
  [52, 8, 0x20f7358b52507314831040783, 0x18f48d0401430728463adb2b3, 10,
   0x48710ed099e56020950d727d, 0x20f7358b525073148310407f7, 52, 4]
private theorem ref17_2_6 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 5, 9, 4, 2, 8, 4, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_2_6) (by decide)
private def wits17_2_7 : List ℕ :=
  [18, 12, 8, 0x20f7358b525073148310405cb]
private theorem ref17_2_7 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 5, 9, 4, 2, 8, 8, 8, 2, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_2_7) (by decide)
private def wits17_2_8 : List ℕ :=
  [0x8e485e2695033c00c32973d9, 32]
private theorem ref17_2_8 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 5, 9, 4, 4, 8, 8, 8, 2, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_2_8) (by decide)
private def wits17_2_9 : List ℕ :=
  [0x1c32a202690c702de96055275]
private theorem ref17_2_9 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 5, 10, 4, 2, 8, 4, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_2_9) (by decide)
private def wits17_2_10 : List ℕ :=
  []
private theorem ref17_2_10 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 5, 10, 4, 2, 8, 8, 8, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_2_10) (by decide)
private def wits17_2_11 : List ℕ :=
  [32, 44, 0x20f7358b52507314831040469]
private theorem ref17_2_11 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 5, 10, 4, 4, 8, 8, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_2_11) (by decide)
private def wits17_2_12 : List ℕ :=
  [16, 20, 4, 8, 52, 32, 0xa179dac02dc91a0ca20a1437, 0x20f7358b525073148310403d7, 16, 8,
   0x167190016a4cf7320512916dd, 16, 22, 4, 8, 52, 32, 0xa179dac02c68724ca2405437,
   0x20f7358b524c541c8310023d7, 14, 8, 14, 0x167190016a5cc33e0512156dd, 14]
private theorem ref17_2_12 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 5, 12, 2, 4, 8, 4, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_12) (by decide)
private def wits17_2_13 : List ℕ :=
  [32, 18, 4, 32, 4, 32, 32, 32, 32, 0x18052c8e0a0e32b52f8185337, 32, 14, 14, 22, 22, 32, 32,
   0x20f7358b524e83148310406bb, 32, 14, 32, 0x20f7358b524e83148310406a7,
   0x20f7358b524e8314831040609]
private theorem ref17_2_13 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 5, 12, 2, 4, 8, 8, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_2_13) (by decide)
private def wits17_2_14 : List ℕ :=
  [0x20f7358b52507314831040715, 0x20f7358b5250731483104073b, 6, 0x20f7358b52507314831040989,
   0x20f7358b5250731483104081b, 0xe0425661a830289cf69194b1, 0x20f7358b52507314831040813,
   0x20f7358b525073148310404b1, 0x20f7358b52507314831040691, 8, 6]
private theorem ref17_2_14 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 5, 12, 4, 2, 8, 4, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_2_14) (by decide)
private def wits17_2_15 : List ℕ :=
  [0x20f7358b52507314831040849, 12, 0x20f7358b524e83148310409db, 0x20f7358b524e83148310403fb, 2,
   0x1ed22ca93a20a638603045373, 4, 4, 40, 0x1ed22ca93a20a63860304535f, 52]
private theorem ref17_2_15 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 5, 12, 4, 2, 8, 8, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_15) (by decide)
private def wits17_2_16 : List ℕ :=
  [64, 0x20f7358b524e83148310406ff, 12, 6, 24, 14, 32, 4, 64]
private theorem ref17_2_16 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 5, 12, 4, 4, 8, 8, 8, 1, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_16) (by decide)
private def wits17_2_17 : List ℕ :=
  [32, 2, 6, 6, 2, 2, 2, 8, 2, 2, 2, 2, 2, 2, 2]
private theorem ref17_2_17 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 5, 12, 8, 2, 8, 4, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_2_17) (by decide)
private def wits17_2_18 : List ℕ :=
  []
private theorem ref17_2_18 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 5, 12, 8, 4, 8, 4, 8, 1, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_18) (by decide)
private def wits17_2_19 : List ℕ :=
  [0x20f7358b524e831483104067f, 2, 0x20f7358a5a4e83148310408e5]
private theorem ref17_2_19 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 12, 5, 8, 1, 2, 4, 4, 2, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_19) (by decide)
private def wits17_2_20 : List ℕ :=
  [32, 14, 44, 10, 0x20f7358b5250731483104045b, 32, 32, 4, 44, 2, 32, 2, 4, 32, 32,
   0x20f7358b52507314831040569]
private theorem ref17_2_20 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 12, 5, 8, 1, 2, 4, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_20) (by decide)
private def wits17_2_21 : List ℕ :=
  [2, 0xa369dcb208c1429907a406ff, 16, 12, 0x20f7358a5a5073148310405cd]
private theorem ref17_2_21 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 12, 5, 8, 1, 4, 2, 4, 2, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_2_21) (by decide)
private def wits17_2_22 : List ℕ :=
  [0x1e7115c93340b20e0162915bd, 32, 14, 2, 0x1a548603390cf7200b12996dd, 32, 22, 32, 32, 12, 14,
   32, 32, 12]
private theorem ref17_2_22 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 12, 5, 8, 1, 4, 2, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_22) (by decide)
private def wits17_2_23 : List ℕ :=
  [0x20f7358b525073148310405bd, 46, 0x20f7358b52507314831040801]
private theorem ref17_2_23 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 12, 5, 8, 1, 4, 4, 8, 2, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_23) (by decide)
private def wits17_2_24 : List ℕ :=
  [24, 2, 32, 24, 32, 32, 20, 10, 6, 16, 32, 0x20f7358b52507314831040521, 32, 4, 32, 12]
private theorem ref17_2_24 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 12, 5, 8, 1, 8, 2, 4, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_24) (by decide)
private def wits17_2_25 : List ℕ :=
  [0x20f7358b5250731483104051d]
private theorem ref17_2_25 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 12, 5, 8, 1, 8, 4, 4, 2, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_2_25) (by decide)
private def wits17_2_26 : List ℕ :=
  [32, 0xcd0a1c7795601a60262893f9, 4, 2, 0x2c8356a78ce913885400d445, 0xb06348208d6e518e07a132e1,
   8, 2, 0x20f7358b52507314831040511]
private theorem ref17_2_26 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 12, 5, 8, 2, 4, 4, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_26) (by decide)
private def wits17_2_27 : List ℕ :=
  [32, 0x20f7358b525073148310406dd, 0x20f7358b52507314831040937, 46, 2]
private theorem ref17_2_27 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 12, 5, 8, 2, 8, 4, 4, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_27) (by decide)
private def wits17_2_28 : List ℕ :=
  [32, 32, 32, 4, 2, 32, 4, 4, 32, 32, 4, 32]
private theorem ref17_2_28 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 12, 12, 1, 2, 4, 4, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_2_28) (by decide)
private def wits17_2_29 : List ℕ :=
  [0x1477358b821e92144130c14d9, 0x20f7358b525073148310404ed, 4, 32, 18]
private theorem ref17_2_29 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 12, 12, 1, 2, 4, 8, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_2_29) (by decide)
private def wits17_2_30 : List ℕ :=
  [0x20f7358b524e83148310405af, 0x20f7358a5a5072988310404db]
private theorem ref17_2_30 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 12, 12, 1, 4, 4, 8, 8, 1, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_2_30) (by decide)
private def wits17_2_31 : List ℕ :=
  [0x16a1a4907b4a00a18e118e5af, 0x20f7358b525073148310404dd, 0x20f7358b524c541c8310024dd,
   0x16a1a4907b4282818e11cc5af]
private theorem ref17_2_31 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 12, 12, 1, 4, 8, 4, 8, 1, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_2_31) (by decide)
private def wits17_2_32 : List ℕ :=
  [32, 32, 32, 32, 32, 32, 32, 32, 32, 0x12041d4b30c30115ee6919829, 32, 18, 32, 32, 32, 32, 32,
   16, 32, 32, 32, 18, 4, 10, 32, 8, 8, 2, 32, 32, 32, 6, 32, 2, 14, 32, 32, 32, 12, 32, 32, 32,
   32, 0x1203a14b19830289ee6919829, 4, 2, 32, 2, 32, 32, 32, 14, 4, 16, 32, 32, 2, 2, 2, 32, 6,
   32, 32, 32]
private theorem ref17_2_32 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 12, 12, 4, 1, 2, 4, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_2_32) (by decide)
private def wits17_2_33 : List ℕ :=
  [0x20f7358b5250731483104047f, 0x20f7358b525073148310407c5, 0x20f7358b5250731483104086b,
   0x20f6b98b4a8e829883104047f, 22, 18, 2, 6, 2, 2, 0x20f7358b5250731483104080f,
   0x20f6b98b4a9072988310407c5, 0x20f6b98b4a90729883104086b, 4, 22, 18, 2, 4, 8,
   0x20f6b98b4a8e829883104080f]
private theorem ref17_2_33 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 12, 12, 4, 1, 2, 8, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_2_33) (by decide)
private def wits17_2_34 : List ℕ :=
  [32, 32, 4, 4, 14, 52, 32, 0x12041d4b198a2805ee6b0944f, 0x20f7358b52507314831040487, 24,
   0x20f7358b525073148310404b7, 0x695a98f839013008d11ca5c5, 32, 32, 32, 32, 10, 32, 32, 6]
private theorem ref17_2_34 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 12, 12, 4, 1, 4, 2, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_2_34) (by decide)
private def wits17_2_35 : List ℕ :=
  [14, 4, 22, 0x20f7358b52507314831040471, 0x1ab29d0e5306033e0209127f5,
   0x20f7358b525073148310406e5, 6, 10]
private theorem ref17_2_35 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 12, 12, 4, 1, 4, 8, 8, 1, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_2_35) (by decide)
private def wits17_2_36 : List ℕ :=
  [0x1e8480302ac4c339441b4e6e5, 0x20f7358b5250731483104058f, 0x20f7358b52507314831040467, 32, 22,
   0x1e802430594ce1314419da6e5, 20, 2, 22, 22, 40, 26, 10, 26, 0x20f6b98b4a8c541c831002467,
   0x20f6b98b4a8c541c83100258f, 32, 20, 20, 4, 4, 26, 40, 26]
private theorem ref17_2_36 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 12, 12, 4, 1, 8, 2, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_2_36) (by decide)
private def wits17_2_37 : List ℕ :=
  [0xc85b4ee125907946450026e5, 0x20f7358b52507314831040465, 4, 0x6983040314ea5a0246b9f465,
   0x16d394cf52209638201106805, 0x20f7358b5250731483104045f, 0x20f7358b525073148310404c5,
   0x20f7358b52507314831040623, 2, 8, 6, 2]
private theorem ref17_2_37 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 3, 12, 12, 4, 1, 8, 4, 8, 1, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_2_37) (by decide)
private def wits17_2_38 : List ℕ :=
  [0x20f7358b52507314831040461, 66, 0x48714cd205803c1e95a87249, 66]
private theorem ref17_2_38 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 3, 3, 8, 4, 8, 2, 8, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_38) (by decide)
private def wits17_2_39 : List ℕ :=
  [0x12b1a98d7c1013008e11ca791, 0x20f7358b525073148310408cf, 0x1e9129c1634eb01a0828c96a9,
   0xee535ec440235a4a610091b5, 0xad12601320e3501ee5919387, 0x1e7305c22b52302e0861153fd, 32, 32,
   32, 0x190498a2004ea23d036b974f9, 8, 32, 0x20f7358b52507314831040451, 32,
   0x20f7358b52507314831040995, 32]
private theorem ref17_2_39 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 3, 3, 8, 4, 8, 4, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_39) (by decide)
private def wits17_2_40 : List ℕ :=
  [0x20f7358b525073148310405f7, 32, 66, 0x20f7358b525073148310405fd, 16, 20, 16]
private theorem ref17_2_40 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 3, 5, 8, 4, 8, 2, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_40) (by decide)
private def wits17_2_41 : List ℕ :=
  [32, 2, 32, 38, 14, 10, 28, 0x1a331d8182808139255bc874b, 32, 16, 0x169204061a04f3ba0c515b26f,
   16, 0x1225900c099ae2be083a871a5, 0x20f7358b5250731483104043f, 2, 28,
   0x20f7358b525073148310408a5, 16, 0x20f7358b5250731483104058d]
private theorem ref17_2_41 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 3, 5, 8, 4, 8, 4, 8, 2, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_41) (by decide)
private def wits17_2_42 : List ℕ :=
  [2, 14, 0x20f7358b525073148310405a3, 2, 0x20f7358b525073148310406e1,
   0x20f7358b525073148310406b3, 48, 18, 0x20f7358b52507314831040439, 0x20f7358b52507314831040437,
   2]
private theorem ref17_2_42 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 3, 6, 8, 4, 8, 2, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_42) (by decide)
private def wits17_2_43 : List ℕ :=
  [0x20f7358b52507314831040435, 28, 2, 2, 28, 4, 32, 0x22180c92c10c51c8b73db437, 2, 40,
   0x40184c92b0ee4416f534931d, 4, 0x23100a64c08c42cea7b9b20f, 0x20f7358b525073148310407f9,
   0x22180c92c10c3a88b73db651, 2, 2, 66, 8, 0x20f7358b5250731483104042f, 42, 4,
   0x1a7196013284b0312e7910439, 0x20f7358b5250731483104042d, 4, 0x1c260c803c0ab5342943cc813, 4,
   0xc5a86d225c579e020a0d319, 0x20f7358b52507314831040651, 0x307106c5a9a533ce012130af,
   0x20f7358b5250731483104076b]
private theorem ref17_2_43 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 3, 6, 8, 4, 8, 4, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_2_43) (by decide)
private def wits17_2_44 : List ℕ :=
  [8, 0x20f7358b525073148310404ab, 0x20f7358b52507314831040403, 46, 32]
private theorem ref17_2_44 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 3, 9, 2, 4, 8, 4, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_44) (by decide)
private def wits17_2_45 : List ℕ :=
  [0x1634a9907b4050a08e118e6ff, 66]
private theorem ref17_2_45 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 3, 9, 2, 4, 8, 8, 8, 2, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_45) (by decide)
private def wits17_2_46 : List ℕ :=
  [4, 0x20c391af495cb008ca1a0354d, 0x1e329c826a40a839065b03279, 0x20f7358b52507314831040417, 64,
   0x48711ed09980396095a87571, 0x20f7358b52507314831040415, 4, 0x695a88d740c041d8f1142569,
   0x20f7358b5250731483104085f, 4, 0x20f7358b5250731483104098d, 0xeb805a62804a620647a5d85f, 4,
   46, 0x20f7358b5250731483104040f, 44, 0x10b6bd4c72486088f001470d9, 0x20f7358b525073148310403d3]
private theorem ref17_2_46 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 3, 9, 4, 4, 8, 2, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_46) (by decide)
private def wits17_2_47 : List ℕ :=
  [16, 32, 0x20f7358b52507314831040681, 14, 24, 28, 22, 32, 34]
private theorem ref17_2_47 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 3, 9, 4, 4, 8, 8, 8, 2, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_2_47) (by decide)
private def wits17_2_48 : List ℕ :=
  [0x20f7358b525073148310405d5, 0x1c3611eb698a101e0242932db, 18, 52, 0x170111871b40a099c57a126ff,
   0x1634a88d7b8063a190114267f]
private theorem ref17_2_48 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 3, 9, 8, 4, 8, 2, 8, 2, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_48) (by decide)
private def wits17_2_49 : List ℕ :=
  [24, 4, 32, 6, 32, 0x12d309005aa03285cc391f253, 32, 28, 32, 32, 0x1692840460c4f3ba08519b36d,
   0x20f7358b4a9073148310403f9]
private theorem ref17_2_49 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 3, 9, 8, 4, 8, 4, 8, 2, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_49) (by decide)
private def wits17_2_50 : List ℕ :=
  [2, 8, 2, 2, 2, 2, 2]
private theorem ref17_2_50 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 3, 10, 2, 4, 8, 4, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_50) (by decide)
private def wits17_2_51 : List ℕ :=
  [2]
private theorem ref17_2_51 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 3, 10, 2, 4, 8, 8, 8, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_51) (by decide)
private def wits17_2_52 : List ℕ :=
  [2, 0x1a538d822400a0adc97a0c715, 8, 2, 0xa90c0ec10d4d2380f321698d, 0xec1c1c62816d124247a157a3,
   44, 0x18052c62690c83be090b8b227, 18, 0x2016904b629c6794e01a13813, 0x20f7358b525073148310403e3,
   0x20f7358b52507314831040591, 0x1a54860372044029e659d9101, 0x704292b389ac73c0509890c5, 4,
   0x20f7358b525073148310404e5]
private theorem ref17_2_52 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 3, 10, 4, 4, 8, 2, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_52) (by decide)
private def wits17_2_53 : List ℕ :=
  [2, 22, 40, 22, 40, 0x1ec1948658409538503a1b389, 0x41180a64c08c51d0b73db217,
   0x20f7358b525073148310403d9, 0x20f7358b525073148310407d1, 32, 0x20f7358b525073148310403e9, 12,
   0x20f7358b52507314831040613, 2, 2, 2, 2, 2, 0x1476b98b441e92902330813e9,
   0x264bc033958e5410d12c8469, 0x20f7358b52507314831040509]
private theorem ref17_2_53 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 3, 10, 4, 4, 8, 8, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_2_53) (by decide)
private def wits17_2_54 : List ℕ :=
  [46, 50, 24]
private theorem ref17_2_54 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 3, 10, 8, 4, 8, 2, 8, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_54) (by decide)
private def wits17_2_55 : List ℕ :=
  [2, 32, 32, 32, 0x20f7358b52507314831040835, 6, 0xad40d4133889381eb8098591, 46, 50,
   0x20f7358b5250731483104053f, 0x20f7358b52507314831040833, 0x20f7358b5250731483104092d,
   0xcd12603414e1501ee5919761, 0x20f7358b525073148310403cf, 2, 2, 8, 0x1491ad8d83c064048e114e3e9,
   2, 2]
private theorem ref17_2_55 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 3, 10, 8, 4, 8, 4, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_55) (by decide)
private def wits17_2_56 : List ℕ :=
  [0x6b52490735072818f104c849, 0x941c6f5920a708ad3059373, 50, 0x20f7358b5250731483104083f]
private theorem ref17_2_56 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 3, 12, 2, 4, 8, 4, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_56) (by decide)
private def wits17_2_57 : List ℕ :=
  [0x1477358b821e92902230c1613]
private theorem ref17_2_57 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 3, 12, 2, 4, 8, 8, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_57) (by decide)
private def wits17_2_58 : List ℕ :=
  [0x20f7358b52507314831040847, 0x12b14065201aa6202671df853, 0x20f7358b52507314831040745,
   0x20f7358b5250731483104084b, 0x20f7358b52507314831040601, 50, 0x20f7358b525073148310407bf,
   0x20f7358b525073148310406f1]
private theorem ref17_2_58 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 3, 12, 4, 4, 8, 2, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_58) (by decide)
private def wits17_2_59 : List ℕ :=
  [0x20f7358a5a50731483104078d, 0x672bd0c501c4684cb48a13cf, 32, 0x8e4b1eb699483c00228c32b7,
   0x1647b550619c5105071a4150f]
private theorem ref17_2_59 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 3, 12, 4, 4, 8, 8, 8, 1, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_59) (by decide)
private def wits17_2_60 : List ℕ :=
  [0xe9800221b9467948c4356813, 2, 0x20f7358b52507314831040853, 46, 66,
   0x1cc191e12a84d818095a0f3cd, 24, 2, 32, 0x20f7358b5250731483104085b, 32]
private theorem ref17_2_60 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 3, 12, 8, 4, 8, 2, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_60) (by decide)
private def wits17_2_61 : List ℕ :=
  [0x16382445010ed0b106729f6bd, 32, 0x1834100b0a5cd33e0551c536d, 0x190395c45b5061812f0a855b3, 42,
   28, 22, 22, 22, 32, 20, 0x20f7358b525073148310407f1]
private theorem ref17_2_61 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 3, 12, 8, 4, 8, 4, 8, 1, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_61) (by decide)
private def wits17_2_62 : List ℕ :=
  [32, 0x14f1982901c8d2ac48831d151, 38, 16, 32, 32, 16, 2, 0x1c260d017aca404126534e7f7, 32, 2]
private theorem ref17_2_62 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 3, 8, 1, 8, 2, 8, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_62) (by decide)
private def wits17_2_63 : List ℕ :=
  [0x20f7358b52507314831040863, 2, 2, 2, 4, 0x20f7358b525073148310408db, 32]
private theorem ref17_2_63 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 3, 8, 1, 8, 4, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_63) (by decide)
private def wits17_2_64 : List ℕ :=
  [32, 32, 30, 32, 32, 0x20f7358b52507314831040825, 0xc26ae0c23941381e341532db,
   0x20f7358b5250731483104086d, 0x1a548ce28200b3048e531f53b, 16, 0x20f7358b525073148310403f1, 2,
   0x1a828d805402e11127599e437, 2]
private theorem ref17_2_64 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 3, 8, 2, 8, 1, 8, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_64) (by decide)
private def wits17_2_65 : List ℕ :=
  [0x20f7358b52507314831040875, 0xb5304e412066a5e309cb6bd, 66, 0x20f7358b5250731483104087b,
   0x20f7358b52507314831040621, 0x1834bd05200ed12c2672a113b]
private theorem ref17_2_65 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 3, 8, 2, 8, 4, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_65) (by decide)
private def wits17_2_66 : List ℕ :=
  [42, 42, 0x20f7358b5250731483104081d, 66, 0x12a1ac8e7b4c50a190100e783, 54,
   0x803142282d883b46973d5853, 14, 22, 2, 0x20f7358b525073148310406bd, 52,
   0x1e7289c91b5068100c0ad550b, 32, 2, 22, 0xed28ccb020907054f48986f1, 32]
private theorem ref17_2_66 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 3, 8, 4, 8, 1, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_66) (by decide)
private def wits17_2_67 : List ℕ :=
  [0x1c3595e66b08201e0142935d3, 0x20f7358b52507314831040997, 0x20f7358b52507314831040885,
   0x20f7358b52507314831040595]
private theorem ref17_2_67 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 3, 8, 4, 8, 2, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_2_67) (by decide)
private def wits17_2_68 : List ℕ :=
  [0x20f7358b5250731483104090d, 0x1e24a9cc3850d80c05598929f, 0x23100c9241855390b3bdb0b9,
   0x1c8309205a88d8146c0bcf297, 0x12a794cc21c205b9b0189154d, 66, 0x1e229dc16980a4920862c73f9, 46,
   0x20f7358b52507314831040405, 8, 66, 0xa62cce489a878e04284f879, 0x1235a88d7b8282999011c083f,
   0x20f7358b5250731483104088d, 12]
private theorem ref17_2_68 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 6, 8, 1, 8, 2, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_68) (by decide)
private def wits17_2_69 : List ℕ :=
  [28, 0x85300626402943d475b9b7f7, 0x14b1a48e7b4c50a190100e847, 0x85300436412143d475b9b813,
   0xc52ccf40dc281da52243863, 0xc52ccf09dc980da52091437, 0x20f7358b52507314831040893,
   0x20f7358b52507314831040897, 14, 0x1c8209e64b40a1960162cf887, 24, 0x20f7358b52507314831040899,
   32, 0x14b1a48e7b4e801990104a3d7, 32, 32, 0x20f7358b5250731483104089d, 40,
   0x20f7358b525073148310404c3, 0xc52cce1a1e26a60429c381d, 0x20f7358b52507314831040679,
   0x20f7358b52507314831040879, 0x1a2325033940a0c08f5b1d279, 0x23008ab7a124618ed829d659,
   0x14680c4801c2c234a97b97529, 66]
private theorem ref17_2_69 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 6, 8, 1, 8, 4, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_2_69) (by decide)
private def wits17_2_70 : List ℕ :=
  [46, 0x20e7b58b4a8c541c831002735, 50, 66, 32, 0x20f7358b525073148310405b1,
   0x1892c1011808b71cc26bd52ab, 0x20f7358b52507314831040735, 0x20f7358b525073148310408a9,
   0x20e7b58b4a8c541c8310025b1, 0xd0388287154048daf62c92a9, 66]
private theorem ref17_2_70 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 6, 8, 2, 8, 4, 8, 1, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_70) (by decide)
private def wits17_2_71 : List ℕ :=
  [0x2e5990f225a55018238e06b3, 0x2b7310f491a3540c239406e1, 0x20f7358b525073148310408ad, 8, 32,
   0x10e2bda63c16a2242260072a9, 0x2b7190f49140695823c066b3, 0x16a48c9073c0509d8d11908a9,
   0x23008cc4956f3a910691d2ab, 14, 0x2e5b10f2255068cc2380a6e1, 0x20e7b58b4a8c541c8310028ad]
private theorem ref17_2_71 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 6, 8, 4, 8, 2, 8, 1, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_71) (by decide)
private def wits17_2_72 : List ℕ :=
  [32, 32]
private theorem ref17_2_72 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 9, 1, 2, 8, 4, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_2_72) (by decide)
private def wits17_2_73 : List ℕ :=
  [8, 30, 30]
private theorem ref17_2_73 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 9, 1, 2, 8, 8, 8, 2, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_2_73) (by decide)
private def wits17_2_74 : List ℕ :=
  [32, 32, 54, 54, 32, 32, 52, 32, 52, 32, 32, 32]
private theorem ref17_2_74 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 9, 1, 4, 8, 2, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_74) (by decide)
private def wits17_2_75 : List ℕ :=
  [32, 14, 32, 12]
private theorem ref17_2_75 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 9, 1, 4, 8, 8, 8, 2, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_2_75) (by decide)
private def wits17_2_76 : List ℕ :=
  [32, 32, 32, 2, 48]
private theorem ref17_2_76 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 9, 2, 1, 8, 4, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_76) (by decide)
private def wits17_2_77 : List ℕ :=
  [32, 10]
private theorem ref17_2_77 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 9, 2, 1, 8, 8, 8, 2, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_2_77) (by decide)
private def wits17_2_78 : List ℕ :=
  [32, 32, 32, 42, 14, 0x4c6a20a0a5cb3bc04194d333, 32]
private theorem ref17_2_78 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 9, 2, 4, 8, 1, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_78) (by decide)
private def wits17_2_79 : List ℕ :=
  [12, 32, 32, 0x20f7358b52507314831040587]
private theorem ref17_2_79 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 9, 2, 4, 8, 8, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_79) (by decide)
private def wits17_2_80 : List ℕ :=
  []
private theorem ref17_2_80 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 9, 2, 8, 8, 1, 8, 2, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_2_80) (by decide)
private def wits17_2_81 : List ℕ :=
  []
private theorem ref17_2_81 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 9, 2, 8, 8, 4, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_2_81) (by decide)
private def wits17_2_82 : List ℕ :=
  [32, 8, 22, 0x20f7358b525073148310408bf, 32]
private theorem ref17_2_82 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 9, 8, 1, 8, 2, 8, 2, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_2_82) (by decide)
private def wits17_2_83 : List ℕ :=
  [2, 20, 22, 10, 42]
private theorem ref17_2_83 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 9, 8, 1, 8, 4, 8, 2, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_2_83) (by decide)
private def wits17_2_84 : List ℕ :=
  [32, 32, 2, 2, 32, 2, 2, 32]
private theorem ref17_2_84 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 9, 8, 2, 8, 4, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_2_84) (by decide)
private def wits17_2_85 : List ℕ :=
  [14, 14, 32, 32, 32, 8, 8, 32, 32, 32, 2, 2, 2, 2, 2, 2]
private theorem ref17_2_85 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 9, 8, 4, 8, 2, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_85) (by decide)
private def wits17_2_86 : List ℕ :=
  [24, 20, 14, 24, 18, 4, 32, 4, 32, 32, 32, 2, 8]
private theorem ref17_2_86 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 10, 1, 2, 8, 4, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_86) (by decide)
private def wits17_2_87 : List ℕ :=
  [8, 30, 2, 32, 0x1476b970621e93102328814c9, 2]
private theorem ref17_2_87 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 10, 1, 2, 8, 8, 8, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_87) (by decide)
private def wits17_2_88 : List ℕ :=
  [14, 32, 2, 32, 54, 0x20f7358b52507314831040765, 8, 32, 0x150498e10088d2b1037add09f, 8]
private theorem ref17_2_88 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 10, 1, 4, 8, 2, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_2_88) (by decide)
private def wits17_2_89 : List ℕ :=
  [4, 0x6e320e05b1e56848a48a1799, 0x2d32602710a7581e860d58bf, 42, 32, 32, 32, 2, 4, 18]
private theorem ref17_2_89 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 10, 1, 4, 8, 8, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_89) (by decide)
private def wits17_2_90 : List ℕ :=
  [6, 6, 8, 8, 32, 32, 2]
private theorem ref17_2_90 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 10, 1, 8, 8, 2, 8, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_90) (by decide)
private def wits17_2_91 : List ℕ :=
  [32, 32, 0x20f7358b5250731483104059f, 8, 2, 8, 28, 28, 6, 28, 2, 32]
private theorem ref17_2_91 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 10, 1, 8, 8, 4, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_2_91) (by decide)
private def wits17_2_92 : List ℕ :=
  [8, 42, 18, 0x20830c4062de4494ea0b9b3ed]
private theorem ref17_2_92 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 10, 2, 1, 8, 4, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_92) (by decide)
private def wits17_2_93 : List ℕ :=
  [8, 4, 4, 6, 30, 14, 2]
private theorem ref17_2_93 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 10, 2, 1, 8, 8, 8, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_93) (by decide)
private def wits17_2_94 : List ℕ :=
  [64, 20, 2, 4, 0xe04a143818ab0b44c7b89291, 8, 4, 54, 32, 2, 4]
private theorem ref17_2_94 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 10, 2, 4, 8, 1, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_94) (by decide)
private def wits17_2_95 : List ℕ :=
  [32, 32]
private theorem ref17_2_95 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 10, 2, 4, 8, 8, 8, 1, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_2_95) (by decide)
private def wits17_2_96 : List ℕ :=
  [2, 20, 8]
private theorem ref17_2_96 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 10, 2, 8, 8, 1, 8, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_2_96) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `2`, slice `0` (`[0, 97)`). -/
theorem ref17_S01_t2 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T2)
    (hpm : List.ofFn d.pm ∈ canonMs17T2S0) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, (canonMs17T2S0_length ▸ (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_2_0 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_2_1 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_2_2 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_2_3 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_2_4 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_2_5 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_2_6 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_2_7 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_2_8 d hem (Option.some.inj h).symm
  | 9, _, h => exact ref17_2_9 d hem (Option.some.inj h).symm
  | 10, _, h => exact ref17_2_10 d hem (Option.some.inj h).symm
  | 11, _, h => exact ref17_2_11 d hem (Option.some.inj h).symm
  | 12, _, h => exact ref17_2_12 d hem (Option.some.inj h).symm
  | 13, _, h => exact ref17_2_13 d hem (Option.some.inj h).symm
  | 14, _, h => exact ref17_2_14 d hem (Option.some.inj h).symm
  | 15, _, h => exact ref17_2_15 d hem (Option.some.inj h).symm
  | 16, _, h => exact ref17_2_16 d hem (Option.some.inj h).symm
  | 17, _, h => exact ref17_2_17 d hem (Option.some.inj h).symm
  | 18, _, h => exact ref17_2_18 d hem (Option.some.inj h).symm
  | 19, _, h => exact ref17_2_19 d hem (Option.some.inj h).symm
  | 20, _, h => exact ref17_2_20 d hem (Option.some.inj h).symm
  | 21, _, h => exact ref17_2_21 d hem (Option.some.inj h).symm
  | 22, _, h => exact ref17_2_22 d hem (Option.some.inj h).symm
  | 23, _, h => exact ref17_2_23 d hem (Option.some.inj h).symm
  | 24, _, h => exact ref17_2_24 d hem (Option.some.inj h).symm
  | 25, _, h => exact ref17_2_25 d hem (Option.some.inj h).symm
  | 26, _, h => exact ref17_2_26 d hem (Option.some.inj h).symm
  | 27, _, h => exact ref17_2_27 d hem (Option.some.inj h).symm
  | 28, _, h => exact ref17_2_28 d hem (Option.some.inj h).symm
  | 29, _, h => exact ref17_2_29 d hem (Option.some.inj h).symm
  | 30, _, h => exact ref17_2_30 d hem (Option.some.inj h).symm
  | 31, _, h => exact ref17_2_31 d hem (Option.some.inj h).symm
  | 32, _, h => exact ref17_2_32 d hem (Option.some.inj h).symm
  | 33, _, h => exact ref17_2_33 d hem (Option.some.inj h).symm
  | 34, _, h => exact ref17_2_34 d hem (Option.some.inj h).symm
  | 35, _, h => exact ref17_2_35 d hem (Option.some.inj h).symm
  | 36, _, h => exact ref17_2_36 d hem (Option.some.inj h).symm
  | 37, _, h => exact ref17_2_37 d hem (Option.some.inj h).symm
  | 38, _, h => exact ref17_2_38 d hem (Option.some.inj h).symm
  | 39, _, h => exact ref17_2_39 d hem (Option.some.inj h).symm
  | 40, _, h => exact ref17_2_40 d hem (Option.some.inj h).symm
  | 41, _, h => exact ref17_2_41 d hem (Option.some.inj h).symm
  | 42, _, h => exact ref17_2_42 d hem (Option.some.inj h).symm
  | 43, _, h => exact ref17_2_43 d hem (Option.some.inj h).symm
  | 44, _, h => exact ref17_2_44 d hem (Option.some.inj h).symm
  | 45, _, h => exact ref17_2_45 d hem (Option.some.inj h).symm
  | 46, _, h => exact ref17_2_46 d hem (Option.some.inj h).symm
  | 47, _, h => exact ref17_2_47 d hem (Option.some.inj h).symm
  | 48, _, h => exact ref17_2_48 d hem (Option.some.inj h).symm
  | 49, _, h => exact ref17_2_49 d hem (Option.some.inj h).symm
  | 50, _, h => exact ref17_2_50 d hem (Option.some.inj h).symm
  | 51, _, h => exact ref17_2_51 d hem (Option.some.inj h).symm
  | 52, _, h => exact ref17_2_52 d hem (Option.some.inj h).symm
  | 53, _, h => exact ref17_2_53 d hem (Option.some.inj h).symm
  | 54, _, h => exact ref17_2_54 d hem (Option.some.inj h).symm
  | 55, _, h => exact ref17_2_55 d hem (Option.some.inj h).symm
  | 56, _, h => exact ref17_2_56 d hem (Option.some.inj h).symm
  | 57, _, h => exact ref17_2_57 d hem (Option.some.inj h).symm
  | 58, _, h => exact ref17_2_58 d hem (Option.some.inj h).symm
  | 59, _, h => exact ref17_2_59 d hem (Option.some.inj h).symm
  | 60, _, h => exact ref17_2_60 d hem (Option.some.inj h).symm
  | 61, _, h => exact ref17_2_61 d hem (Option.some.inj h).symm
  | 62, _, h => exact ref17_2_62 d hem (Option.some.inj h).symm
  | 63, _, h => exact ref17_2_63 d hem (Option.some.inj h).symm
  | 64, _, h => exact ref17_2_64 d hem (Option.some.inj h).symm
  | 65, _, h => exact ref17_2_65 d hem (Option.some.inj h).symm
  | 66, _, h => exact ref17_2_66 d hem (Option.some.inj h).symm
  | 67, _, h => exact ref17_2_67 d hem (Option.some.inj h).symm
  | 68, _, h => exact ref17_2_68 d hem (Option.some.inj h).symm
  | 69, _, h => exact ref17_2_69 d hem (Option.some.inj h).symm
  | 70, _, h => exact ref17_2_70 d hem (Option.some.inj h).symm
  | 71, _, h => exact ref17_2_71 d hem (Option.some.inj h).symm
  | 72, _, h => exact ref17_2_72 d hem (Option.some.inj h).symm
  | 73, _, h => exact ref17_2_73 d hem (Option.some.inj h).symm
  | 74, _, h => exact ref17_2_74 d hem (Option.some.inj h).symm
  | 75, _, h => exact ref17_2_75 d hem (Option.some.inj h).symm
  | 76, _, h => exact ref17_2_76 d hem (Option.some.inj h).symm
  | 77, _, h => exact ref17_2_77 d hem (Option.some.inj h).symm
  | 78, _, h => exact ref17_2_78 d hem (Option.some.inj h).symm
  | 79, _, h => exact ref17_2_79 d hem (Option.some.inj h).symm
  | 80, _, h => exact ref17_2_80 d hem (Option.some.inj h).symm
  | 81, _, h => exact ref17_2_81 d hem (Option.some.inj h).symm
  | 82, _, h => exact ref17_2_82 d hem (Option.some.inj h).symm
  | 83, _, h => exact ref17_2_83 d hem (Option.some.inj h).symm
  | 84, _, h => exact ref17_2_84 d hem (Option.some.inj h).symm
  | 85, _, h => exact ref17_2_85 d hem (Option.some.inj h).symm
  | 86, _, h => exact ref17_2_86 d hem (Option.some.inj h).symm
  | 87, _, h => exact ref17_2_87 d hem (Option.some.inj h).symm
  | 88, _, h => exact ref17_2_88 d hem (Option.some.inj h).symm
  | 89, _, h => exact ref17_2_89 d hem (Option.some.inj h).symm
  | 90, _, h => exact ref17_2_90 d hem (Option.some.inj h).symm
  | 91, _, h => exact ref17_2_91 d hem (Option.some.inj h).symm
  | 92, _, h => exact ref17_2_92 d hem (Option.some.inj h).symm
  | 93, _, h => exact ref17_2_93 d hem (Option.some.inj h).symm
  | 94, _, h => exact ref17_2_94 d hem (Option.some.inj h).symm
  | 95, _, h => exact ref17_2_95 d hem (Option.some.inj h).symm
  | 96, _, h => exact ref17_2_96 d hem (Option.some.inj h).symm
  | _ + 97, hk, _ => omega

end

end PaperLib.PointConfiguration
