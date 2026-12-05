module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweDecomp
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M1

import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweSound

/-!
# Bokowski–Schewe `(17_4)` Stage-3 Refutation Shard `S02`

Leaf-witnessed Stage-3 backtrack refutations (`checkM17` / `checkM17Mask`) for `(17_4)`.
-/

namespace PaperLib.PointConfiguration

public section

private def wits17_2_97 : List ℕ :=
  [6]

private theorem ref17_2_97 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 10, 2, 8, 8, 4, 8, 1, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_2_97) (by decide)

private def wits17_2_98 : List ℕ :=
  [0x20f7358b525073148310408f3, 2, 2, 8, 16, 0x8530169140683b42c53dd8bf, 8, 32, 4, 22, 16, 32,
   24, 26, 12]

private theorem ref17_2_98 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 10, 4, 1, 8, 2, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_2_98) (by decide)

private def wits17_2_99 : List ℕ :=
  [4, 0x20f7358b525073148310408fd, 32, 14, 2, 6, 14]

private theorem ref17_2_99 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 10, 4, 1, 8, 8, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_2_99) (by decide)

private def wits17_2_100 : List ℕ :=
  [32, 6, 2, 24, 10, 20, 32, 18, 22, 2, 2, 2, 8, 26, 2, 32, 32, 32, 26]

private theorem ref17_2_100 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 10, 4, 2, 8, 1, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_2_100) (by decide)

private def wits17_2_101 : List ℕ :=
  [6, 0x454300b1a4ed341e4538312b]

private theorem ref17_2_101 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 10, 4, 2, 8, 8, 8, 1, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_2_101) (by decide)

private def wits17_2_102 : List ℕ :=
  [2, 2, 32, 14, 32, 8, 2, 8, 2]

private theorem ref17_2_102 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 10, 4, 8, 8, 1, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_2_102) (by decide)

private def wits17_2_103 : List ℕ :=
  [8, 2, 8, 8]

private theorem ref17_2_103 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 10, 4, 8, 8, 2, 8, 1, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_103) (by decide)

private def wits17_2_104 : List ℕ :=
  [30, 6]

private theorem ref17_2_104 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 10, 8, 1, 8, 2, 8, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_2_104) (by decide)

private def wits17_2_105 : List ℕ :=
  [2, 2, 8, 12, 8, 28, 12, 2, 32, 6]

private theorem ref17_2_105 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 10, 8, 1, 8, 4, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_2_105) (by decide)

private def wits17_2_106 : List ℕ :=
  [32, 32, 20, 2, 8, 8, 2, 2]

private theorem ref17_2_106 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 10, 8, 2, 8, 1, 8, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_2_106) (by decide)

private def wits17_2_107 : List ℕ :=
  []

private theorem ref17_2_107 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 10, 8, 2, 8, 4, 8, 1, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_2_107) (by decide)

private def wits17_2_108 : List ℕ :=
  [12, 6, 6, 2, 28, 10, 8, 6, 2, 4, 4]

private theorem ref17_2_108 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 10, 8, 4, 8, 1, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_2_108) (by decide)

private def wits17_2_109 : List ℕ :=
  []

private theorem ref17_2_109 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 6, 10, 8, 4, 8, 2, 8, 1, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_2_109) (by decide)

private def wits17_2_110 : List ℕ :=
  [0x20f7358b5250731483104091b, 38, 4, 0xc77886d40580241c552d390d, 2]

private theorem ref17_2_110 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 9, 3, 8, 2, 4, 2, 4, 4, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_2_110) (by decide)

private def wits17_2_111 : List ℕ :=
  [0x1a12b1e3228ce5c008124f1eb, 8, 12, 32, 10, 10]

private theorem ref17_2_111 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 9, 3, 8, 2, 4, 2, 8, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_111) (by decide)

private def wits17_2_112 : List ℕ :=
  [6, 0x190418a1101643b9236bd5341, 0x6b524906bd070158e104c6db]

private theorem ref17_2_112 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 9, 3, 8, 4, 4, 2, 2, 4, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_2_112) (by decide)

private def wits17_2_113 : List ℕ :=
  [0x20959480089e8534c3730f42d, 0x12a1ac8e7b4c50a190100e4ab, 32, 2, 0x209594c0089e853483730f651,
   0x850182a3b85060d0d4adf173, 0x302a8670216d638c923c539d, 0xac8348a33dcb3a0234881099, 22,
   0x10c834ea4bd6e214233081595, 0x16a1a4907b8054058d118e595, 0x20f7358b525073148310408d3,
   0x10c834eb4b94f2902230c187b]

private theorem ref17_2_113 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 9, 3, 8, 4, 4, 2, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_113) (by decide)

private def wits17_2_114 : List ℕ :=
  [0x20f7358b5250731483104062d, 4, 0x20f7358b5250731483104072b, 2]

private theorem ref17_2_114 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 9, 3, 8, 4, 8, 2, 2, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_114) (by decide)

private def wits17_2_115 : List ℕ :=
  [0x12b1a98d83c282808e11cc7f9, 0x1003a44c805a42b9465bc79b1, 6, 44, 18, 6, 8, 46, 8, 8, 6]

private theorem ref17_2_115 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 9, 3, 8, 4, 8, 2, 4, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_115) (by decide)

private def wits17_2_116 : List ℕ :=
  []

private theorem ref17_2_116 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 9, 6, 8, 2, 4, 2, 4, 1, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_2_116) (by decide)

private def wits17_2_117 : List ℕ :=
  [32, 32, 32, 16, 2, 2, 32]

private theorem ref17_2_117 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 9, 6, 8, 2, 4, 2, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_2_117) (by decide)

private def wits17_2_118 : List ℕ :=
  []

private theorem ref17_2_118 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 9, 6, 8, 4, 4, 2, 2, 1, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_2_118) (by decide)

private def wits17_2_119 : List ℕ :=
  [32, 32, 32, 2, 8, 32]

private theorem ref17_2_119 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 9, 6, 8, 4, 4, 2, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_2_119) (by decide)

private def wits17_2_120 : List ℕ :=
  [8, 32, 2, 32, 32, 32, 2, 32, 32, 32, 38, 2, 10]

private theorem ref17_2_120 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 9, 9, 2, 4, 4, 2, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_2_120) (by decide)

private def wits17_2_121 : List ℕ :=
  [32, 32, 32, 6, 38, 2, 0x20f7358b52507314831040945, 32, 32, 10, 0x1e80b92c5a84d38c80814d337,
   32, 32, 32, 2, 38, 32, 32, 22, 32, 32, 0x496b207585c37a805410d557, 32, 32, 32, 54, 18,
   0x466a204485c379c0a2ad99b1, 0x143795c6689702300809d3703, 0x20f7358b5250731483104094d, 32,
   0x74a04f610ca6856e80cb16f, 32, 0x20f7358b525073148310404b5, 32, 32, 10, 2, 2, 2]

private theorem ref17_2_121 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 9, 9, 2, 4, 8, 2, 4, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_2_121) (by decide)

private def wits17_2_122 : List ℕ :=
  [62, 38, 8, 20]

private theorem ref17_2_122 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 9, 9, 2, 4, 8, 2, 8, 2, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_2_122) (by decide)

private def wits17_2_123 : List ℕ :=
  [32, 32]

private theorem ref17_2_123 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 9, 9, 8, 2, 4, 2, 4, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_2_123) (by decide)

private def wits17_2_124 : List ℕ :=
  [0x1eb234a74a20a7302030c572b, 0x1ec19dc14b60a42c06110b7b5, 54, 0x1e229dcd4840a2220662c752b]

private theorem ref17_2_124 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 9, 9, 8, 2, 4, 2, 8, 2, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_2_124) (by decide)

private def wits17_2_125 : List ℕ :=
  []

private theorem ref17_2_125 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 9, 9, 8, 4, 4, 2, 2, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 0) (F3 := 3)
    (wits := wits17_2_125) (by decide)

private def wits17_2_126 : List ℕ :=
  [0x1643b46c5384643e0101528f5, 32, 0xa8834c4724ef5a82360813c3]

private theorem ref17_2_126 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 9, 9, 8, 4, 4, 2, 8, 2, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_2_126) (by decide)

private def wits17_2_127 : List ℕ :=
  [2, 32, 32, 8, 2, 32, 32]

private theorem ref17_2_127 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 9, 10, 2, 4, 4, 2, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_2_127) (by decide)

private def wits17_2_128 : List ℕ :=
  [0x6952d906bcc04048e114e8fd, 0x16371606685ec2280911d140d, 2, 6, 2, 28, 8, 2]

private theorem ref17_2_128 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 9, 10, 2, 4, 8, 2, 4, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_2_128) (by decide)

private def wits17_2_129 : List ℕ :=
  [8]

private theorem ref17_2_129 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 9, 10, 2, 4, 8, 2, 8, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_2_129) (by decide)

private def wits17_2_130 : List ℕ :=
  [2, 2, 50, 2, 52, 2, 0xaf19ccb0310e4b44a0c0925b, 10, 6, 16, 8, 2, 2, 2,
   0xa71bc4a6010e234cb8053757, 0x62081093408b614ea7b5d09f, 0x20f7358b5250731483104060b,
   0x20f7358b5250731483104095d, 0x20f7358b5250731483104095b, 4, 32, 32, 32, 4, 4, 30, 4, 2, 32,
   10, 2]

private theorem ref17_2_130 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 9, 10, 4, 2, 4, 2, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_2_130) (by decide)

private def wits17_2_131 : List ℕ :=
  [10, 0x43080a9340ea5a08c6b9f157, 28, 28, 32, 2, 2, 20, 2, 2, 2, 52]

private theorem ref17_2_131 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 9, 10, 4, 4, 8, 2, 2, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_2_131) (by decide)

private def wits17_2_132 : List ℕ :=
  [4, 2, 10, 32, 2, 2, 2, 40, 2, 6, 6, 10, 8]

private theorem ref17_2_132 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 9, 10, 4, 4, 8, 2, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_132) (by decide)

private def wits17_2_133 : List ℕ :=
  [12, 32, 2, 2, 52, 18, 8, 2, 32, 32, 0x20f7358b525073148310404df, 4, 6, 4]

private theorem ref17_2_133 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 9, 10, 8, 2, 4, 2, 4, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_2_133) (by decide)

private def wits17_2_134 : List ℕ :=
  [32, 2, 22, 2]

private theorem ref17_2_134 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 9, 10, 8, 2, 4, 2, 8, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_2_134) (by decide)

private def wits17_2_135 : List ℕ :=
  [2, 2, 4]

private theorem ref17_2_135 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 9, 10, 8, 4, 4, 2, 2, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_2_135) (by decide)

private def wits17_2_136 : List ℕ :=
  [32, 12, 6, 4, 32, 4, 2, 32, 40, 2, 2, 12, 2, 32]

private theorem ref17_2_136 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 9, 10, 8, 4, 4, 2, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_2_136) (by decide)

private def wits17_2_137 : List ℕ :=
  [6, 32]

private theorem ref17_2_137 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 9, 10, 8, 4, 8, 2, 2, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_137) (by decide)

private def wits17_2_138 : List ℕ :=
  [20, 2, 52, 2, 20, 32, 32, 2]

private theorem ref17_2_138 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 9, 10, 8, 4, 8, 2, 4, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_138) (by decide)

private def wits17_2_139 : List ℕ :=
  [0x6952c8d838273158f12005d5, 46, 10]

private theorem ref17_2_139 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 3, 8, 1, 4, 2, 4, 4, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_2_139) (by decide)

private def wits17_2_140 : List ℕ :=
  [0x1a149603390cf4380c1297875, 14]

private theorem ref17_2_140 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 3, 8, 1, 4, 2, 8, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_140) (by decide)

private def wits17_2_141 : List ℕ :=
  [2, 32, 32, 8, 8, 4, 42, 0x1a9285e2220ce81c0a1b17199, 0x20f7358b52507314831040971, 66, 32, 46,
   32, 12, 2, 2, 34, 18]

private theorem ref17_2_141 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 3, 8, 1, 4, 4, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_141) (by decide)

private def wits17_2_142 : List ℕ :=
  [0xc02904b441a77858353935ab, 0x160530c71be01711054b453cf]

private theorem ref17_2_142 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 3, 8, 2, 4, 1, 4, 4, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_2_142) (by decide)

private def wits17_2_143 : List ℕ :=
  [0x1635248f6c00541d8e1182681, 46, 0x1a12a60321cce43c0c12d5885, 22, 32]

private theorem ref17_2_143 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 3, 8, 2, 4, 1, 8, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_143) (by decide)

private def wits17_2_144 : List ℕ :=
  [2, 32, 36, 0x1a2321c3795243c00a0b17703, 0x20f7358b525073148310408e7,
   0x20f7358b525073148310406cf, 2]

private theorem ref17_2_144 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 3, 8, 2, 4, 4, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_144) (by decide)

private def wits17_2_145 : List ℕ :=
  [32, 8, 0x695a8907b4e82818e104c7f1, 8, 0x20f7358b52507314831040797]

private theorem ref17_2_145 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 3, 8, 4, 4, 1, 2, 4, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_2_145) (by decide)

private def wits17_2_146 : List ℕ :=
  [0x20f7358b52507314831040525, 66, 0x93a070609a42a9c67ac3833, 0x12c13c2d728a040d6721a17b7, 28,
   8, 0x20f7358b525073148310408dd, 32, 0x146404035b88979e0513590ed, 28, 14, 2, 28, 28]

private theorem ref17_2_146 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 3, 8, 4, 4, 1, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_146) (by decide)

private def wits17_2_147 : List ℕ :=
  [0x1477350429a0b63c204887173, 32, 0x20c118604a08b285c77b55833, 2, 42, 8,
   0x20f7358b525073148310409a5, 0xe0424c18284c7b465239739d, 10, 2, 0x147735062160b63c20488711d]

private theorem ref17_2_147 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 3, 8, 4, 4, 2, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_147) (by decide)

private def wits17_2_148 : List ℕ :=
  [8, 20, 12]

private theorem ref17_2_148 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 3, 8, 4, 8, 1, 2, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_148) (by decide)

private def wits17_2_149 : List ℕ :=
  [0x1e329dc66a50202e0151193c5, 0x20f7358b52507314831040713, 0x20f7358b52507314831040795,
   0x19020869020cb2bda70b9592d, 32, 22, 8, 20, 18, 32, 32, 32, 56, 4, 32, 32, 32, 32]

private theorem ref17_2_149 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 3, 8, 4, 8, 1, 4, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_149) (by decide)

private def wits17_2_150 : List ℕ :=
  [8, 0x12b50d8d83ce13008e120a679, 56, 0x10a3356c788f071483480262d, 32, 2, 8]

private theorem ref17_2_150 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 3, 8, 4, 8, 2, 4, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_150) (by decide)

private def wits17_2_151 : List ℕ :=
  [58, 0x6b4a88f834053a18e118278d, 4]

private theorem ref17_2_151 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 5, 8, 1, 4, 2, 4, 2, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_2_151) (by decide)

private def wits17_2_152 : List ℕ :=
  [0x184808c94006f0ada72a9d835, 0x1235a98d741012808f11cc90d, 0x20f7358b5250731483104052b,
   0x306356a788e970c85400d49f, 42, 20, 48, 0x20f7358b525073148310408b7,
   0x1a5486033904f7200b32998e5, 0x20f7358b5250731483104061d, 4, 52, 32]

private theorem ref17_2_152 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 5, 8, 1, 4, 2, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 3) (F3 := 1)
    (wits := wits17_2_152) (by decide)

private def wits17_2_153 : List ℕ :=
  [20, 28, 20, 0xee5356c7a4858202330055eb, 32, 32, 32, 32, 32, 32, 0x16a1a58f6c0a04048e118e3f9,
   32, 20, 32]

private theorem ref17_2_153 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 5, 8, 1, 4, 4, 8, 2, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 3) (F3 := 1)
    (wits := wits17_2_153) (by decide)

private def wits17_2_154 : List ℕ :=
  [46]

private theorem ref17_2_154 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 5, 8, 2, 4, 1, 4, 2, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_2_154) (by decide)

private def wits17_2_155 : List ℕ :=
  [0x1235a88d7c00541d8e1182651, 2, 32, 0x20f7358b52507314831040717, 18,
   0x802986b7a182804ed4b950c7, 34]

private theorem ref17_2_155 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 5, 8, 2, 4, 1, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_2_155) (by decide)

private def wits17_2_156 : List ℕ :=
  [32, 0x1c6484a043c70510eb131a90d, 32, 46, 0x1a680881795075306e025702b,
   0xe322c064058d7aa0e115365b]

private theorem ref17_2_156 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 5, 8, 2, 4, 4, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_2_156) (by decide)

private def wits17_2_157 : List ℕ :=
  [8, 0x20f7358b525072988310406d1]

private theorem ref17_2_157 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 5, 8, 4, 4, 1, 2, 2, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_157) (by decide)

private def wits17_2_158 : List ℕ :=
  [32, 28, 32, 28, 18]

private theorem ref17_2_158 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 5, 8, 4, 4, 1, 8, 2, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_158) (by decide)

private def wits17_2_159 : List ℕ :=
  [0x20f7358b52507314831040993, 50, 50, 32, 32, 18, 32, 0x1a54860321ccf4380b129967f, 34]

private theorem ref17_2_159 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 5, 8, 4, 4, 2, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_2_159) (by decide)

private def wits17_2_160 : List ℕ :=
  [0x1235a88d7c0e10198e120a42d, 32, 14, 0x20f7358b525073148310407b5, 2,
   0x166384026b1e543a091a898ed]

private theorem ref17_2_160 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 5, 8, 4, 8, 1, 2, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_160) (by decide)

private def wits17_2_161 : List ℕ :=
  [0x20f7358b4a907314831040703, 0x18d0a20953c0438dc2299794d, 4, 0x1a50a20321c4f4b80c329789d,
   0x1e1514c8041641b8e913588e5, 32]

private theorem ref17_2_161 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 5, 8, 4, 8, 1, 4, 2, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_2_161) (by decide)

private def wits17_2_162 : List ℕ :=
  [32, 0x20f7358b5250731483104099d, 0x1614980363c90415c7129b5d1, 32, 0x6c81c440152e6a146585f813,
   16, 0x20f7358b525073148310407b7]

private theorem ref17_2_162 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 5, 8, 4, 8, 2, 4, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_2_162) (by decide)

private def wits17_2_163 : List ℕ :=
  [32, 8, 32, 0x20f7358b525073148310405cf]

private theorem ref17_2_163 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 6, 8, 1, 4, 2, 4, 1, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 3) (F3 := 1)
    (wits := wits17_2_163) (by decide)

private def wits17_2_164 : List ℕ :=
  [2, 4, 32, 4, 2, 2, 2, 16, 4, 10, 2, 2, 0x20f7358b525073148310405df, 4, 10, 8]

private theorem ref17_2_164 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 6, 8, 1, 4, 2, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_2_164) (by decide)

private def wits17_2_165 : List ℕ :=
  [32, 28, 28, 4, 32, 32, 32, 32, 14, 12, 28, 4, 6, 34]

private theorem ref17_2_165 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 6, 8, 1, 4, 4, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_2_165) (by decide)

private def wits17_2_166 : List ℕ :=
  [14, 32, 2, 0x41181266408f2a1475b5d8fd]

private theorem ref17_2_166 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 6, 8, 2, 4, 1, 4, 1, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 3) (F3 := 1)
    (wits := wits17_2_166) (by decide)

private def wits17_2_167 : List ℕ :=
  [8, 2, 32, 32, 2, 2, 2, 16, 8, 32, 12, 32, 2, 2, 32, 32]

private theorem ref17_2_167 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 6, 8, 2, 4, 1, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_2_167) (by decide)

private def wits17_2_168 : List ℕ :=
  [4, 8, 4, 32, 2]

private theorem ref17_2_168 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 6, 8, 2, 4, 4, 8, 1, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_2_168) (by decide)

private def wits17_2_169 : List ℕ :=
  [2, 32, 42, 62]

private theorem ref17_2_169 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 6, 8, 4, 4, 1, 2, 1, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_169) (by decide)

private def wits17_2_170 : List ℕ :=
  [28, 4, 14, 14, 2, 14, 28, 0x1a6486037148879c0b129940d, 12, 32, 6, 32, 4, 20, 4, 32, 6, 58, 34,
   2, 6]

private theorem ref17_2_170 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 6, 8, 4, 4, 1, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_2_170) (by decide)

private def wits17_2_171 : List ℕ :=
  [4, 6, 2, 14]

private theorem ref17_2_171 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 6, 8, 4, 4, 2, 8, 1, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_2_171) (by decide)

private def wits17_2_172 : List ℕ :=
  [64, 50, 8, 8, 32, 8, 6, 32, 8, 2, 32, 32, 2, 4, 56, 42, 2]

private theorem ref17_2_172 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 6, 8, 4, 8, 1, 2, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_172) (by decide)

private def wits17_2_173 : List ℕ :=
  [4, 20, 2, 4, 32, 2, 14, 8, 32, 32, 12, 6, 32, 32, 2, 8, 2, 8]

private theorem ref17_2_173 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 6, 8, 4, 8, 1, 4, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_2_173) (by decide)

private def wits17_2_174 : List ℕ :=
  [2, 2, 8, 8, 4, 32, 32, 14]

private theorem ref17_2_174 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 6, 8, 4, 8, 2, 4, 1, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_2_174) (by decide)

private def wits17_2_175 : List ℕ :=
  [0x20f7358b525073148310409bb, 58, 10, 32, 10, 2, 16, 58, 10, 16, 30, 8, 20, 32, 2, 8]

private theorem ref17_2_175 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 1, 2, 4, 4, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_2_175) (by decide)

private def wits17_2_176 : List ℕ :=
  []

private theorem ref17_2_176 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 1, 2, 4, 8, 8, 2, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_2_176) (by decide)

private def wits17_2_177 : List ℕ :=
  [20, 10, 0x20f7358b52507314831040777, 10]

private theorem ref17_2_177 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 1, 4, 4, 2, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_2_177) (by decide)

private def wits17_2_178 : List ℕ :=
  [32, 32, 0x1606288e1a0a76c0460bd33db]

private theorem ref17_2_178 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 1, 4, 4, 8, 8, 2, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_2_178) (by decide)

private def wits17_2_179 : List ℕ :=
  [28, 32, 32, 32, 28, 32, 32, 12, 14, 14, 2, 32, 2, 14]

private theorem ref17_2_179 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 1, 4, 8, 2, 4, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_2_179) (by decide)

private def wits17_2_180 : List ℕ :=
  [16, 32, 8, 10]

private theorem ref17_2_180 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 1, 4, 8, 2, 8, 2, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_2_180) (by decide)

private def wits17_2_181 : List ℕ :=
  [28, 28, 28, 0x20f7358b525073148310409cf, 28, 32, 10, 32, 32]

private theorem ref17_2_181 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 1, 4, 8, 4, 8, 2, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_2_181) (by decide)

private def wits17_2_182 : List ℕ :=
  [2, 10, 10, 2, 0x6952c8d73d013159011c09bb, 0x857260f580ca4046c3b448f3, 56, 10, 8, 2, 2, 10, 2,
   32, 32]

private theorem ref17_2_182 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 2, 1, 4, 4, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_2_182) (by decide)

private def wits17_2_183 : List ℕ :=
  []

private theorem ref17_2_183 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 2, 1, 4, 8, 8, 2, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_2_183) (by decide)

private def wits17_2_184 : List ℕ :=
  [12, 2, 20, 0x20f7358b52507314831040575, 2, 2, 30, 10, 32, 20]

private theorem ref17_2_184 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 2, 4, 4, 1, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_2_184) (by decide)

private def wits17_2_185 : List ℕ :=
  [0x20f7358b52507314831040407, 36, 40, 0x25828e9401a62386f5b0495b, 32, 32, 12, 2]

private theorem ref17_2_185 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 2, 4, 4, 8, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_185) (by decide)

private def wits17_2_186 : List ℕ :=
  [0x20f7358b52507314831040707, 28, 2, 28, 20, 2, 32, 2, 4, 4, 32, 32, 6, 32]

private theorem ref17_2_186 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 2, 4, 8, 1, 4, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_2_186) (by decide)

private def wits17_2_187 : List ℕ :=
  [2, 8]

private theorem ref17_2_187 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 2, 4, 8, 1, 8, 2, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_187) (by decide)

private def wits17_2_188 : List ℕ :=
  [8, 2, 2, 20, 32, 2, 10, 32, 32, 32, 32, 8, 0x2055b8883a58d7a86030831cf, 14, 2,
   0x1e85b4e521a0a63840484730b, 0x20f7358b525073148310409d5, 66, 32, 0x1a66088b8386a020254bcf1a3,
   2, 0x8e409b009523501e75999295, 32, 0x16950d8e7b4060a090114e707]

private theorem ref17_2_188 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 2, 4, 8, 4, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_2_188) (by decide)

private def wits17_2_189 : List ℕ :=
  [32, 4, 20, 34, 32, 0xf0095a472066031e25a55295, 46, 32, 2, 2, 2, 32,
   0xab8388d3314f3a02248c11a3, 32, 0x6a4ac8e7b4c540590100e60b, 32, 10, 10, 32, 30, 32]

private theorem ref17_2_189 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 4, 1, 4, 2, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 1) (F3 := 3)
    (wits := wits17_2_189) (by decide)

private def wits17_2_190 : List ℕ :=
  [32, 0xea735104adec218232881109, 2, 2, 28, 10, 2]

private theorem ref17_2_190 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 4, 1, 4, 8, 8, 2, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_2_190) (by decide)

private def wits17_2_191 : List ℕ :=
  [32, 2, 12, 32, 16, 0x1c4140ab6282f1b4e0325104d, 30, 4, 32, 2, 2, 0x20f7358b5250731483104077d,
   10]

private theorem ref17_2_191 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 4, 2, 4, 1, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_2_191) (by decide)

private def wits17_2_192 : List ℕ :=
  [32, 12, 4, 32, 32, 2]

private theorem ref17_2_192 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 4, 2, 4, 8, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_2_192) (by decide)

private def wits17_2_193 : List ℕ :=
  [0x891ac08619e153602395d159, 20, 32, 46, 2, 2, 32, 28, 32, 8, 12, 32, 28]

private theorem ref17_2_193 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 4, 4, 8, 1, 2, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_2_193) (by decide)

private def wits17_2_194 : List ℕ :=
  [28, 32, 10, 2, 14, 2, 2, 14, 14, 2, 10]

private theorem ref17_2_194 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 4, 4, 8, 1, 8, 2, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_2_194) (by decide)

private def wits17_2_195 : List ℕ :=
  [32, 12, 8, 0xea7350f4b170214233081411, 32, 32, 14, 2, 2, 2, 2, 2, 2]

private theorem ref17_2_195 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 4, 4, 8, 2, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_2_195) (by decide)

private def wits17_2_196 : List ℕ :=
  [8, 22, 32, 4, 32, 32, 12, 4]

private theorem ref17_2_196 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 8, 1, 4, 2, 4, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_2_196) (by decide)

private def wits17_2_197 : List ℕ :=
  [32, 32, 20]

private theorem ref17_2_197 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 8, 1, 4, 2, 8, 2, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_2_197) (by decide)

private def wits17_2_198 : List ℕ :=
  [28, 22, 2, 2, 32, 2, 4, 32, 4, 10, 32, 32]

private theorem ref17_2_198 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 8, 1, 4, 4, 8, 2, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_2_198) (by decide)

private def wits17_2_199 : List ℕ :=
  [10, 4, 32, 32, 10, 12, 10, 8, 4, 8]

private theorem ref17_2_199 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 8, 2, 4, 1, 4, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_2_199) (by decide)

private def wits17_2_200 : List ℕ :=
  [10]

private theorem ref17_2_200 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 8, 2, 4, 1, 8, 2, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_2_200) (by decide)

private def wits17_2_201 : List ℕ :=
  [32, 2, 32, 42]

private theorem ref17_2_201 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 8, 2, 4, 4, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_2_201) (by decide)

private def wits17_2_202 : List ℕ :=
  [32, 32, 24, 20, 12]

private theorem ref17_2_202 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 8, 4, 4, 1, 2, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_2_202) (by decide)

private def wits17_2_203 : List ℕ :=
  [2, 2, 56, 28, 6, 2, 22, 2, 24, 10]

private theorem ref17_2_203 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 8, 4, 4, 1, 8, 2, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_2_203) (by decide)

private def wits17_2_204 : List ℕ :=
  [0x87a4c329dc12416d5304765, 10, 54, 32, 32, 2, 0x20f7358b52507314831040411, 48]

private theorem ref17_2_204 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 8, 4, 4, 2, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_2_204) (by decide)

private def wits17_2_205 : List ℕ :=
  [16, 10]

private theorem ref17_2_205 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 8, 4, 8, 1, 2, 2, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_2_205) (by decide)

private def wits17_2_206 : List ℕ :=
  [4, 2, 32, 2, 28, 32, 4, 10, 0x1881c16e5348048827299f4c9]

private theorem ref17_2_206 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 8, 4, 8, 1, 4, 2, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_2_206) (by decide)

private def wits17_2_207 : List ℕ :=
  [16, 32, 0x190235cf519282ac223807353, 2, 2, 2, 2, 6]

private theorem ref17_2_207 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 9, 8, 4, 8, 2, 4, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_2_207) (by decide)

private def wits17_2_208 : List ℕ :=
  [32, 32, 4, 32, 4, 4, 0x1c878469134a45a8f001993b5, 32, 20, 2, 30, 4, 4, 8, 46, 2, 30, 32]

private theorem ref17_2_208 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 1, 2, 4, 4, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_2_208) (by decide)

private def wits17_2_209 : List ℕ :=
  []

private theorem ref17_2_209 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 1, 2, 4, 8, 8, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_2_209) (by decide)

private def wits17_2_210 : List ℕ :=
  [38, 38, 8, 32, 32, 32, 38, 32, 4, 32, 32, 32, 0x1c8784e4298696896082993ff, 20]

private theorem ref17_2_210 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 1, 4, 4, 2, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_2_210) (by decide)

private def wits17_2_211 : List ℕ :=
  [0x20f7358b525073148310403b5, 0x16a1a58f734283009011ca495, 0x16a1a48f6b90730190104a699,
   0x292c0071998d4396f5088795, 0x14b1a5906b8063848f115045b, 0x14b1a4907b5070158e104c8f9,
   0xad38d013388a0260b789892d, 32, 38, 12]

private theorem ref17_2_211 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 1, 4, 4, 8, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_2_211) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `2`, slice `1` (`[97, 212)`). -/
theorem ref17_S02_t2 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T2)
    (hpm : List.ofFn d.pm ∈ canonMs17T2S1) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, (canonMs17T2S1_length ▸ (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_2_97 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_2_98 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_2_99 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_2_100 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_2_101 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_2_102 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_2_103 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_2_104 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_2_105 d hem (Option.some.inj h).symm
  | 9, _, h => exact ref17_2_106 d hem (Option.some.inj h).symm
  | 10, _, h => exact ref17_2_107 d hem (Option.some.inj h).symm
  | 11, _, h => exact ref17_2_108 d hem (Option.some.inj h).symm
  | 12, _, h => exact ref17_2_109 d hem (Option.some.inj h).symm
  | 13, _, h => exact ref17_2_110 d hem (Option.some.inj h).symm
  | 14, _, h => exact ref17_2_111 d hem (Option.some.inj h).symm
  | 15, _, h => exact ref17_2_112 d hem (Option.some.inj h).symm
  | 16, _, h => exact ref17_2_113 d hem (Option.some.inj h).symm
  | 17, _, h => exact ref17_2_114 d hem (Option.some.inj h).symm
  | 18, _, h => exact ref17_2_115 d hem (Option.some.inj h).symm
  | 19, _, h => exact ref17_2_116 d hem (Option.some.inj h).symm
  | 20, _, h => exact ref17_2_117 d hem (Option.some.inj h).symm
  | 21, _, h => exact ref17_2_118 d hem (Option.some.inj h).symm
  | 22, _, h => exact ref17_2_119 d hem (Option.some.inj h).symm
  | 23, _, h => exact ref17_2_120 d hem (Option.some.inj h).symm
  | 24, _, h => exact ref17_2_121 d hem (Option.some.inj h).symm
  | 25, _, h => exact ref17_2_122 d hem (Option.some.inj h).symm
  | 26, _, h => exact ref17_2_123 d hem (Option.some.inj h).symm
  | 27, _, h => exact ref17_2_124 d hem (Option.some.inj h).symm
  | 28, _, h => exact ref17_2_125 d hem (Option.some.inj h).symm
  | 29, _, h => exact ref17_2_126 d hem (Option.some.inj h).symm
  | 30, _, h => exact ref17_2_127 d hem (Option.some.inj h).symm
  | 31, _, h => exact ref17_2_128 d hem (Option.some.inj h).symm
  | 32, _, h => exact ref17_2_129 d hem (Option.some.inj h).symm
  | 33, _, h => exact ref17_2_130 d hem (Option.some.inj h).symm
  | 34, _, h => exact ref17_2_131 d hem (Option.some.inj h).symm
  | 35, _, h => exact ref17_2_132 d hem (Option.some.inj h).symm
  | 36, _, h => exact ref17_2_133 d hem (Option.some.inj h).symm
  | 37, _, h => exact ref17_2_134 d hem (Option.some.inj h).symm
  | 38, _, h => exact ref17_2_135 d hem (Option.some.inj h).symm
  | 39, _, h => exact ref17_2_136 d hem (Option.some.inj h).symm
  | 40, _, h => exact ref17_2_137 d hem (Option.some.inj h).symm
  | 41, _, h => exact ref17_2_138 d hem (Option.some.inj h).symm
  | 42, _, h => exact ref17_2_139 d hem (Option.some.inj h).symm
  | 43, _, h => exact ref17_2_140 d hem (Option.some.inj h).symm
  | 44, _, h => exact ref17_2_141 d hem (Option.some.inj h).symm
  | 45, _, h => exact ref17_2_142 d hem (Option.some.inj h).symm
  | 46, _, h => exact ref17_2_143 d hem (Option.some.inj h).symm
  | 47, _, h => exact ref17_2_144 d hem (Option.some.inj h).symm
  | 48, _, h => exact ref17_2_145 d hem (Option.some.inj h).symm
  | 49, _, h => exact ref17_2_146 d hem (Option.some.inj h).symm
  | 50, _, h => exact ref17_2_147 d hem (Option.some.inj h).symm
  | 51, _, h => exact ref17_2_148 d hem (Option.some.inj h).symm
  | 52, _, h => exact ref17_2_149 d hem (Option.some.inj h).symm
  | 53, _, h => exact ref17_2_150 d hem (Option.some.inj h).symm
  | 54, _, h => exact ref17_2_151 d hem (Option.some.inj h).symm
  | 55, _, h => exact ref17_2_152 d hem (Option.some.inj h).symm
  | 56, _, h => exact ref17_2_153 d hem (Option.some.inj h).symm
  | 57, _, h => exact ref17_2_154 d hem (Option.some.inj h).symm
  | 58, _, h => exact ref17_2_155 d hem (Option.some.inj h).symm
  | 59, _, h => exact ref17_2_156 d hem (Option.some.inj h).symm
  | 60, _, h => exact ref17_2_157 d hem (Option.some.inj h).symm
  | 61, _, h => exact ref17_2_158 d hem (Option.some.inj h).symm
  | 62, _, h => exact ref17_2_159 d hem (Option.some.inj h).symm
  | 63, _, h => exact ref17_2_160 d hem (Option.some.inj h).symm
  | 64, _, h => exact ref17_2_161 d hem (Option.some.inj h).symm
  | 65, _, h => exact ref17_2_162 d hem (Option.some.inj h).symm
  | 66, _, h => exact ref17_2_163 d hem (Option.some.inj h).symm
  | 67, _, h => exact ref17_2_164 d hem (Option.some.inj h).symm
  | 68, _, h => exact ref17_2_165 d hem (Option.some.inj h).symm
  | 69, _, h => exact ref17_2_166 d hem (Option.some.inj h).symm
  | 70, _, h => exact ref17_2_167 d hem (Option.some.inj h).symm
  | 71, _, h => exact ref17_2_168 d hem (Option.some.inj h).symm
  | 72, _, h => exact ref17_2_169 d hem (Option.some.inj h).symm
  | 73, _, h => exact ref17_2_170 d hem (Option.some.inj h).symm
  | 74, _, h => exact ref17_2_171 d hem (Option.some.inj h).symm
  | 75, _, h => exact ref17_2_172 d hem (Option.some.inj h).symm
  | 76, _, h => exact ref17_2_173 d hem (Option.some.inj h).symm
  | 77, _, h => exact ref17_2_174 d hem (Option.some.inj h).symm
  | 78, _, h => exact ref17_2_175 d hem (Option.some.inj h).symm
  | 79, _, h => exact ref17_2_176 d hem (Option.some.inj h).symm
  | 80, _, h => exact ref17_2_177 d hem (Option.some.inj h).symm
  | 81, _, h => exact ref17_2_178 d hem (Option.some.inj h).symm
  | 82, _, h => exact ref17_2_179 d hem (Option.some.inj h).symm
  | 83, _, h => exact ref17_2_180 d hem (Option.some.inj h).symm
  | 84, _, h => exact ref17_2_181 d hem (Option.some.inj h).symm
  | 85, _, h => exact ref17_2_182 d hem (Option.some.inj h).symm
  | 86, _, h => exact ref17_2_183 d hem (Option.some.inj h).symm
  | 87, _, h => exact ref17_2_184 d hem (Option.some.inj h).symm
  | 88, _, h => exact ref17_2_185 d hem (Option.some.inj h).symm
  | 89, _, h => exact ref17_2_186 d hem (Option.some.inj h).symm
  | 90, _, h => exact ref17_2_187 d hem (Option.some.inj h).symm
  | 91, _, h => exact ref17_2_188 d hem (Option.some.inj h).symm
  | 92, _, h => exact ref17_2_189 d hem (Option.some.inj h).symm
  | 93, _, h => exact ref17_2_190 d hem (Option.some.inj h).symm
  | 94, _, h => exact ref17_2_191 d hem (Option.some.inj h).symm
  | 95, _, h => exact ref17_2_192 d hem (Option.some.inj h).symm
  | 96, _, h => exact ref17_2_193 d hem (Option.some.inj h).symm
  | 97, _, h => exact ref17_2_194 d hem (Option.some.inj h).symm
  | 98, _, h => exact ref17_2_195 d hem (Option.some.inj h).symm
  | 99, _, h => exact ref17_2_196 d hem (Option.some.inj h).symm
  | 100, _, h => exact ref17_2_197 d hem (Option.some.inj h).symm
  | 101, _, h => exact ref17_2_198 d hem (Option.some.inj h).symm
  | 102, _, h => exact ref17_2_199 d hem (Option.some.inj h).symm
  | 103, _, h => exact ref17_2_200 d hem (Option.some.inj h).symm
  | 104, _, h => exact ref17_2_201 d hem (Option.some.inj h).symm
  | 105, _, h => exact ref17_2_202 d hem (Option.some.inj h).symm
  | 106, _, h => exact ref17_2_203 d hem (Option.some.inj h).symm
  | 107, _, h => exact ref17_2_204 d hem (Option.some.inj h).symm
  | 108, _, h => exact ref17_2_205 d hem (Option.some.inj h).symm
  | 109, _, h => exact ref17_2_206 d hem (Option.some.inj h).symm
  | 110, _, h => exact ref17_2_207 d hem (Option.some.inj h).symm
  | 111, _, h => exact ref17_2_208 d hem (Option.some.inj h).symm
  | 112, _, h => exact ref17_2_209 d hem (Option.some.inj h).symm
  | 113, _, h => exact ref17_2_210 d hem (Option.some.inj h).symm
  | 114, _, h => exact ref17_2_211 d hem (Option.some.inj h).symm
  | _ + 115, hk, _ => omega

end

end PaperLib.PointConfiguration
