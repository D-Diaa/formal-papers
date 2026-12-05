module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweDecomp
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M4

import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweSound

/-!
# Bokowski–Schewe `(17_4)` Stage-3 Refutation Shard `S22`

Leaf-witnessed Stage-3 backtrack refutations (`checkM17` / `checkM17Mask`) for `(17_4)`.
-/

namespace PaperLib.PointConfiguration

public section

private def wits17_9_98 : List ℕ :=
  [2, 10, 4, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 18, 2, 8, 14, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 4, 2, 2, 6, 26, 10, 2]

private theorem ref17_9_98 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 1, 4, 2, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 2) (F3 := 1)
    (wits := wits17_9_98) (by decide)

private def wits17_9_99 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 14, 2, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 12, 2, 8, 2, 2, 2]

private theorem ref17_9_99 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 1, 4, 4, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 2) (F3 := 1)
    (wits := wits17_9_99) (by decide)

private def wits17_9_100 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_9_100 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 1, 4, 8, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 2) (F3 := 1)
    (wits := wits17_9_100) (by decide)

private def wits17_9_101 : List ℕ :=
  [2, 24, 2, 2, 10, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 4, 2, 2, 2, 2, 2, 2]

private theorem ref17_9_101 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 1, 8, 2, 4, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 2) (F3 := 1)
    (wits := wits17_9_101) (by decide)

private def wits17_9_102 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_9_102 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 1, 8, 2, 8, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 2) (F3 := 1)
    (wits := wits17_9_102) (by decide)

private def wits17_9_103 : List ℕ :=
  [4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2, 2, 2, 2, 4, 2, 2, 2, 2, 4, 2, 2, 2, 2, 4, 2, 2, 2, 2,
   2, 2, 2]

private theorem ref17_9_103 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 1, 8, 4, 4, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 2) (F3 := 1)
    (wits := wits17_9_103) (by decide)

private def wits17_9_104 : List ℕ :=
  [2, 2, 4, 14, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 10, 2, 24, 2, 12, 2, 2, 2, 2, 2, 2, 4, 16, 2, 4, 2,
   2, 2, 4, 2, 2]

private theorem ref17_9_104 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 1, 8, 4, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 2) (F3 := 1)
    (wits := wits17_9_104) (by decide)

private def wits17_9_105 : List ℕ :=
  [2, 14, 2, 2, 12, 10, 8, 6]

private theorem ref17_9_105 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 2, 4, 1, 4, 1, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 2) (F3 := 1)
    (wits := wits17_9_105) (by decide)

private def wits17_9_106 : List ℕ :=
  [4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 8, 8, 8, 8, 2, 2, 2, 2, 4]

private theorem ref17_9_106 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 2, 4, 1, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_9_106) (by decide)

private def wits17_9_107 : List ℕ :=
  [2, 14, 2, 2, 2, 4, 10, 10, 14, 2, 10]

private theorem ref17_9_107 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 2, 4, 4, 8, 1, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_9_107) (by decide)

private def wits17_9_108 : List ℕ :=
  [2, 2, 2, 2, 2]

private theorem ref17_9_108 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 2, 4, 8, 8, 1, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 1) (F3 := 2)
    (wits := wits17_9_108) (by decide)

private def wits17_9_109 : List ℕ :=
  [14, 2, 4, 2, 2, 2, 6, 2, 2, 8, 8, 4, 16, 2, 2, 2, 2, 2, 4, 2, 2, 2, 8, 2, 2, 2]

private theorem ref17_9_109 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 2, 8, 1, 4, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 2) (F3 := 1)
    (wits := wits17_9_109) (by decide)

private def wits17_9_110 : List ℕ :=
  [2, 2, 2, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 8, 2]

private theorem ref17_9_110 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 2, 8, 1, 8, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 2) (F3 := 1)
    (wits := wits17_9_110) (by decide)

private def wits17_9_111 : List ℕ :=
  [6, 2, 2, 4, 10, 8, 2, 6, 2, 2, 2]

private theorem ref17_9_111 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 2, 8, 4, 4, 1, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 1) (F3 := 3)
    (wits := wits17_9_111) (by decide)

private def wits17_9_112 : List ℕ :=
  [2, 8, 2, 16, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_9_112 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 2, 8, 4, 8, 1, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_9_112) (by decide)

private def wits17_9_113 : List ℕ :=
  [2, 2, 6, 2, 2, 6, 4, 6, 2]

private theorem ref17_9_113 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 4, 4, 1, 2, 1, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 2) (F3 := 1)
    (wits := wits17_9_113) (by decide)

private def wits17_9_114 : List ℕ :=
  [2, 2, 4, 14, 2, 2, 16, 2, 2, 2, 16, 2, 2, 26, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_9_114 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 4, 4, 1, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 2) (F3 := 1)
    (wits := wits17_9_114) (by decide)

private def wits17_9_115 : List ℕ :=
  [2, 2, 6, 2, 2, 2, 2, 14, 2, 4, 2, 2, 4, 2, 4, 2, 2]

private theorem ref17_9_115 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 4, 4, 2, 8, 1, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_9_115) (by decide)

private def wits17_9_116 : List ℕ :=
  [2, 4, 2, 2]

private theorem ref17_9_116 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 4, 4, 8, 8, 1, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 2) (F3 := 1)
    (wits := wits17_9_116) (by decide)

private def wits17_9_117 : List ℕ :=
  [2, 16, 26, 2, 8, 16, 2, 2, 2, 2, 2, 2, 2, 16, 6, 2, 2, 2, 2, 2, 2, 2, 2, 10, 2, 14, 6, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 14, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 6, 2, 2, 8, 2, 2, 2,
   2, 2, 2]

private theorem ref17_9_117 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 4, 8, 1, 2, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 2) (F3 := 1)
    (wits := wits17_9_117) (by decide)

private def wits17_9_118 : List ℕ :=
  [2, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 4, 2, 2, 2, 2, 10, 8, 2, 10, 8, 2]

private theorem ref17_9_118 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 4, 8, 1, 4, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 2) (F3 := 1)
    (wits := wits17_9_118) (by decide)

private def wits17_9_119 : List ℕ :=
  [2, 2, 2, 8, 2, 26, 14, 2, 2, 2, 22, 2, 2, 14, 6, 24, 2, 2, 16, 12, 10, 2, 8, 4, 2, 2, 2, 2, 2,
   2, 2, 4, 2, 2, 6]

private theorem ref17_9_119 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 4, 8, 1, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 2) (F3 := 1)
    (wits := wits17_9_119) (by decide)

private def wits17_9_120 : List ℕ :=
  [2, 2, 8, 8, 8, 4, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_9_120 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 4, 8, 2, 4, 1, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_9_120) (by decide)

private def wits17_9_121 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 12, 2, 12, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2]

private theorem ref17_9_121 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 4, 8, 2, 8, 1, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_9_121) (by decide)

private def wits17_9_122 : List ℕ :=
  [2, 2, 2, 2, 30, 4, 2, 6, 10, 2, 8, 4, 2, 10, 6, 2, 2, 2, 2, 2, 8, 2, 2]

private theorem ref17_9_122 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 4, 8, 4, 8, 1, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_9_122) (by decide)

private def wits17_9_123 : List ℕ :=
  [32, 12, 2, 2, 6, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 2, 4, 4, 2, 2, 2]

private theorem ref17_9_123 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 8, 8, 1, 2, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 2) (F3 := 1)
    (wits := wits17_9_123) (by decide)

private def wits17_9_124 : List ℕ :=
  [26, 2, 2, 2, 2, 6, 12, 12, 2, 2, 2, 4, 4, 4, 4, 4]

private theorem ref17_9_124 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 8, 8, 1, 4, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 3) (F3 := 1)
    (wits := wits17_9_124) (by decide)

private def wits17_9_125 : List ℕ :=
  [8, 16, 2, 4, 4, 6, 2, 2, 2, 2, 2]

private theorem ref17_9_125 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 8, 8, 2, 4, 1, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 2) (F3 := 1)
    (wits := wits17_9_125) (by decide)

private def wits17_9_126 : List ℕ :=
  [6, 6, 12, 2, 2, 2, 2, 2]

private theorem ref17_9_126 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 8, 8, 4, 4, 1, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 3) (F3 := 1)
    (wits := wits17_9_126) (by decide)

private def wits17_9_127 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 18, 2, 2, 2]

private theorem ref17_9_127 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 8, 8, 1, 2, 2, 4, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_9_127) (by decide)

private def wits17_9_128 : List ℕ :=
  [2, 2, 2]

private theorem ref17_9_128 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 8, 8, 1, 2, 2, 8, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_9_128) (by decide)

private def wits17_9_129 : List ℕ :=
  [2, 2, 4, 2, 2, 4, 8, 2, 4, 4, 2, 2, 2, 2, 12]

private theorem ref17_9_129 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 8, 8, 1, 2, 4, 4, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_9_129) (by decide)

private def wits17_9_130 : List ℕ :=
  [6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 8, 8, 8]

private theorem ref17_9_130 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 8, 8, 1, 2, 4, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_9_130) (by decide)

private def wits17_9_131 : List ℕ :=
  [2, 4, 2, 4, 2, 4, 2, 10, 2, 2, 2, 4, 6, 2, 16, 8, 2]

private theorem ref17_9_131 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 8, 8, 1, 4, 2, 2, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 1) (F3 := 2)
    (wits := wits17_9_131) (by decide)

private def wits17_9_132 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 24, 2, 10, 12, 2, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_9_132 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 8, 8, 1, 4, 2, 4, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 3) (F3 := 1)
    (wits := wits17_9_132) (by decide)

private def wits17_9_133 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 12, 2, 2, 2, 2]

private theorem ref17_9_133 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 8, 8, 1, 4, 2, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 1) (F3 := 2)
    (wits := wits17_9_133) (by decide)

private def wits17_9_134 : List ℕ :=
  [14, 2, 2]

private theorem ref17_9_134 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 8, 8, 1, 4, 4, 8, 1, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 1) (F3 := 2)
    (wits := wits17_9_134) (by decide)

private def wits17_9_135 : List ℕ :=
  [2, 2, 2, 2, 4, 2]

private theorem ref17_9_135 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 8, 8, 1, 8, 2, 2, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 2) (F3 := 1)
    (wits := wits17_9_135) (by decide)

private def wits17_9_136 : List ℕ :=
  [2, 2, 2, 10, 2, 12, 2, 2, 10, 2, 2, 6, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2]

private theorem ref17_9_136 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 8, 8, 1, 8, 2, 4, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 2) (F3 := 1)
    (wits := wits17_9_136) (by decide)

private def wits17_9_137 : List ℕ :=
  [2, 2, 2, 2, 12, 8, 2, 4, 4, 2]

private theorem ref17_9_137 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 8, 8, 1, 8, 4, 4, 1, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_9_137) (by decide)

private def wits17_9_138 : List ℕ :=
  [6, 6]

private theorem ref17_9_138 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 8, 8, 2, 2, 4, 4, 1, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_9_138) (by decide)

private def wits17_9_139 : List ℕ :=
  [2, 2, 2, 4, 2, 2, 20, 2, 2, 10, 2, 8]

private theorem ref17_9_139 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 8, 8, 2, 2, 4, 8, 1, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 1) (F3 := 3)
    (wits := wits17_9_139) (by decide)

private def wits17_9_140 : List ℕ :=
  [4, 2, 12, 2, 6, 2, 2, 6, 8, 6, 2, 2, 6, 10, 10, 4, 2, 2]

private theorem ref17_9_140 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 8, 8, 2, 4, 2, 4, 1, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_9_140) (by decide)

private def wits17_9_141 : List ℕ :=
  [2, 2, 2, 2, 2, 26]

private theorem ref17_9_141 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 8, 8, 2, 4, 2, 8, 1, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 1) (F3 := 2)
    (wits := wits17_9_141) (by decide)

private def wits17_9_142 : List ℕ :=
  [2]

private theorem ref17_9_142 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 8, 8, 2, 4, 4, 8, 1, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_9_142) (by decide)

private def wits17_9_143 : List ℕ :=
  [2, 4, 2, 2, 4, 2]

private theorem ref17_9_143 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 8, 8, 4, 4, 2, 2, 1, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 1) (F3 := 2)
    (wits := wits17_9_143) (by decide)

private def wits17_9_144 : List ℕ :=
  [2, 2, 2]

private theorem ref17_9_144 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 8, 8, 4, 4, 2, 8, 1, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 1) (F3 := 2)
    (wits := wits17_9_144) (by decide)

private def wits17_9_145 : List ℕ :=
  [0x1646992c1be00104ee428a99b, 0x492c02c78164538683b4c195, 2, 12, 6, 0x83524ae6c1805984879c21a9]

private theorem ref17_9_145 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 1, 2, 8, 2, 4, 4, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_145) (by decide)

private def wits17_9_146 : List ℕ :=
  [28, 2, 0x1b0205c32bd283098a38173d5, 4, 0x248300979cc86a9632b8412f, 4, 2, 2,
   0x44018693960d6202b73d4499, 2]

private theorem ref17_9_146 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 1, 2, 8, 2, 8, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_146) (by decide)

private def wits17_9_147 : List ℕ :=
  [0x1ca290411a1eb3360c3812003, 2, 0x2811d6e6bc0c3146482920db, 0x20a098a32340f4258259dc003, 2, 2]

private theorem ref17_9_147 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 1, 2, 8, 4, 4, 2, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_147) (by decide)

private def wits17_9_148 : List ℕ :=
  [2, 2, 2, 2, 0x24830067a1276a9632b84499, 0x123228cd8380c5944179d0195, 2, 10, 2, 2, 28, 12, 2,
   2, 0x2341cc9601af5888a838a003, 2]

private theorem ref17_9_148 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 1, 2, 8, 4, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_148) (by decide)

private def wits17_9_149 : List ℕ :=
  [0xc33ac0a1219073d25234312f, 0xa3080445a12683cea6b1c12f, 8, 4, 12, 8]

private theorem ref17_9_149 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 1, 4, 8, 2, 2, 4, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_9_149) (by decide)

private def wits17_9_150 : List ℕ :=
  [2, 0x1a640a03491cf028e56057083, 10, 32, 14, 2, 10, 0x1a830dc24954b090ef8018195, 2, 2,
   0x1c730da04a08b0a850795879f, 16, 8]

private theorem ref17_9_150 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 1, 4, 8, 2, 4, 2, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_150) (by decide)

private def wits17_9_151 : List ℕ :=
  [2, 0xa008d424ad04838e66b1e527, 2, 66, 10, 0x1241a8cf6b80c5950181c41c1,
   0xea7356c7a60821443304112f, 2, 32, 8, 0xb628cf19e016a5042b85285, 2, 2, 10, 8, 2, 8, 2, 2, 14,
   0x1c730da122d2802850795819d, 2, 2, 0x1441a5707340c3144179d0499, 0xc71c0291150d7100a7ad91c1,
   10, 2, 2, 16, 2, 22, 14, 12, 0xcd48a08191ee500a7605705b, 0x1232280d73cac32d0780829b3,
   0xee315af0208a5844c48e0223, 56, 18, 14, 0x1a7215437200f099825a6005b, 2, 2, 4, 2, 2]

private theorem ref17_9_151 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 1, 4, 8, 2, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_9_151) (by decide)

private def wits17_9_152 : List ℕ :=
  [32, 2, 12, 32, 2, 12, 2, 0x463bc8d0952e40c0a82d90db, 14, 2, 2, 0xc3730270256f5149043450cf, 2,
   2, 2, 0x123290405b0277b506829c015, 2, 2, 2, 10, 16, 2]

private theorem ref17_9_152 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 1, 4, 8, 4, 8, 2, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_152) (by decide)

private def wits17_9_153 : List ℕ :=
  [18, 8, 2, 10, 4, 2, 8]

private theorem ref17_9_153 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 1, 8, 8, 2, 2, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_9_153) (by decide)

private def wits17_9_154 : List ℕ :=
  [6, 42, 0x93c04c0bd636a904338a285, 16, 2, 2, 8, 56, 2, 0x1b0094447b94b198e9601179f, 18, 54, 24,
   4, 2, 24, 2, 2, 10, 0x1c638da15910a024507958187, 12, 18, 0x123228ce7b58558101808e19d, 2, 2, 8,
   16, 16, 10, 2, 24, 4, 2, 2, 32, 2, 42, 8, 0x1a830dc22a92b090ef80183d5, 10, 8, 2]

private theorem ref17_9_154 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 1, 8, 8, 2, 4, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_154) (by decide)

private def wits17_9_155 : List ℕ :=
  [0x1a830dc251569090ef80181a9, 0x1057a460209a782d8e328206b, 32, 0x185834867a9cb41c2248c1527, 2,
   8, 0x1a72154043cce0a58258e0083, 2]

private theorem ref17_9_155 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 1, 8, 8, 4, 4, 2, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_9_155) (by decide)

private def wits17_9_156 : List ℕ :=
  [28, 10, 0xe8088c91900b2b1cf541a195, 4, 8, 8, 6, 4, 4, 2, 10, 10, 0x83524ad73d60618e282020e1,
   0x1860c10703cae20da24ad40e1, 10]

private theorem ref17_9_156 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 2, 1, 8, 2, 4, 4, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_9_156) (by decide)

private def wits17_9_157 : List ℕ :=
  [8, 6, 8, 8, 10, 2, 10, 12, 10, 4, 4, 0xac6aa0e58c803a12f1182195, 0xb7a0cd395c14a8502306083,
   0x1235418b435c111cc0790b12f, 4, 0x1cf091a38156c308e95011117, 4, 4]

private theorem ref17_9_157 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 2, 1, 8, 2, 8, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_157) (by decide)

private def wits17_9_158 : List ℕ :=
  [12, 2, 8, 12, 6, 12, 0xea73570621e9088c419410db, 8, 0x18523c0b1b9aa40a0939821f1,
   0x891a8b06b8cc580e27850229, 4, 0x1851402b03da7491c8518606b, 0xe8088c41a80b2b1cf4c1a1a9, 2]

private theorem ref17_9_158 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 2, 1, 8, 4, 4, 2, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_9_158) (by decide)

private def wits17_9_159 : List ℕ :=
  [42, 8, 0x1241a80e7b58b31447805003f, 2, 26, 10, 26, 0x1241a8ae834cc580e27850285, 2, 8, 54, 22,
   0x472bdc60a1a448d60831512f, 12, 0xa5b02d491e572067140d023, 0x1666a6051814f4088e0b0e0cf,
   0x123228ce7b4ac58028808e79f, 0x16043c25718ed226025306229, 14, 26, 14, 4, 26, 4, 14, 2, 10, 22,
   4, 12, 4]

private theorem ref17_9_159 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 2, 1, 8, 4, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_9_159) (by decide)

private def wits17_9_160 : List ℕ :=
  [14, 4, 12, 8, 4, 4, 18, 2, 10, 10, 4, 8, 4, 4, 4, 8, 2, 2, 4, 10, 4, 4, 6, 2, 2, 6, 18, 14, 6,
   6, 2, 4, 2, 12, 16, 2, 6, 16, 4, 4, 4, 4]

private theorem ref17_9_160 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 2, 4, 8, 1, 2, 4, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_9_160) (by decide)

private def wits17_9_161 : List ℕ :=
  [2, 6, 10, 12, 2, 14, 2, 2, 4, 26, 2, 10, 2, 26, 26, 4, 8, 4, 18, 2, 16, 2, 26]

private theorem ref17_9_161 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 2, 4, 8, 1, 4, 2, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_161) (by decide)

private def wits17_9_162 : List ℕ :=
  [14, 26, 2, 2, 26, 0x2071ad0f63805505a2219322d, 46, 26, 26, 6, 4, 26, 2, 2, 66, 12, 2, 2, 12,
   24, 0xa30048b1310a7c0e9719a1cb, 14, 14, 14, 0x82300a758e0d0a92873d81f5,
   0x107088a91900b331cf541a209, 14, 14, 14, 4, 2, 14, 20, 2, 26, 26, 4, 8, 2, 16, 8, 4, 4, 8, 4,
   2, 2, 2, 2, 2, 2, 2, 12, 0x16163e076952343802510c22b, 10, 2, 2, 0x18333d4082c224b5c43a0a425,
   26, 2, 14, 2, 4, 2, 4, 2, 2, 2, 8, 40, 6, 8, 46]

private theorem ref17_9_162 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 2, 4, 8, 1, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_9_162) (by decide)

private def wits17_9_163 : List ℕ :=
  [4, 26, 2, 4, 26, 2, 8, 4, 8, 16, 4, 0x4a7988c0b5c558c07821322f, 8, 4, 8, 12, 2, 14, 16, 16,
   26, 4, 14, 0x107105891900b299ee541a1b7, 2, 2, 2, 4, 14, 32, 4, 2, 66,
   0xa3004864296283ce96b1c259, 14, 8, 8, 6, 4, 16, 6, 2, 32, 14, 14, 2, 2, 26, 10,
   0x12a20cce7b58558028808e425, 26, 12, 12, 2, 4, 2, 18, 4, 22, 40, 12, 14, 4, 10, 6, 42, 2, 4,
   4, 4, 12, 4, 14, 14, 0x12a190ce6bd8558101808e425, 6, 14, 2, 26, 18, 10,
   0xa3080865216283d276b1c259, 66, 14, 26, 2, 4, 6, 16, 8, 32, 2, 22, 12, 2, 4, 8, 8, 2, 26, 14,
   2, 14, 0x4a33c8c685c558ce0821322f, 6, 18, 0x1070898920c0b299cf541a1b7, 32, 6, 8, 18, 2, 2, 18,
   10, 10, 2, 26, 2, 26, 2, 8, 2, 14, 2, 2]

private theorem ref17_9_163 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 2, 4, 8, 4, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_9_163) (by decide)

private def wits17_9_164 : List ℕ :=
  [4, 14, 8, 2, 2, 24, 2, 2, 24, 14, 2, 8, 2, 12, 2, 2, 0x1b0285c2799091914c38170db, 2, 4,
   0x1b0095c27992820d8a38170db, 4, 16, 2, 6, 4, 10, 8, 4, 18, 2, 2, 6, 2, 2]

private theorem ref17_9_164 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 2, 8, 8, 1, 2, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_9_164) (by decide)

private def wits17_9_165 : List ℕ :=
  [6, 24, 2, 2, 4, 2, 4, 4, 2, 2, 2, 26, 2, 16, 4, 4, 12, 26, 4, 26, 26, 24, 2, 32, 62, 4, 14, 4,
   20, 10, 2, 44, 6, 8, 8, 8, 2, 8, 2, 2]

private theorem ref17_9_165 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 2, 8, 8, 1, 4, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_9_165) (by decide)

private def wits17_9_166 : List ℕ :=
  [0x107104c41a40b615ee541a1cb, 2, 0x1890c14b78dc7101a831485b9, 6, 4, 12, 12, 4, 2, 10, 2, 2, 2,
   4, 6, 2, 4, 8, 2, 6, 2, 2, 4, 0xca1402c710a36ace07a511cb, 0x1e7215a60a40b10dc8829825d, 6, 4,
   62, 2, 26, 36, 26, 4, 10, 10, 0x107088c448c0b2b1cf541a1cb, 4, 6, 6, 32,
   0x1898054b1bcee0090d31485b9, 10, 4, 0xca8082c238a35b4077a511cb, 2, 26, 6, 26, 6, 2, 36, 2, 60,
   4, 32, 4, 0x1e7291a64840b1890e829825d, 2, 4, 8]

private theorem ref17_9_166 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 2, 8, 8, 4, 4, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_9_166) (by decide)

private def wits17_9_167 : List ℕ :=
  [4, 8, 8, 18, 6, 14, 14, 4, 4, 26, 4, 26, 18, 6, 6]

private theorem ref17_9_167 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 4, 1, 8, 2, 2, 4, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_167) (by decide)

private def wits17_9_168 : List ℕ :=
  [8, 12, 26, 26, 14, 64, 2, 2, 0x143490c1409602b20d3bdc0db, 26, 4, 8, 32,
   0x146721a9195e111d9022c0015]

private theorem ref17_9_168 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 4, 1, 8, 2, 4, 2, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_168) (by decide)

private def wits17_9_169 : List ℕ :=
  [66, 26, 4, 4, 26, 26, 12, 8, 2, 8, 0xea735eb82588088c51901107, 26, 14,
   0x1241a80e7b4cb614e8804406b, 0x10209cd07340b614697a881f1, 14, 2, 0x1603c0466942f48dc8530879f,
   14, 4, 2, 14, 2, 14, 4, 8, 14, 4, 2, 8, 18, 18, 2, 0x43004885bcee2b0c96aa1259, 10, 2, 28, 2,
   8, 2, 10, 26, 2, 8, 14, 26, 2, 26, 2, 12, 2, 0xc24280758d9073ca92343117, 4, 48]

private theorem ref17_9_169 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 4, 1, 8, 2, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_169) (by decide)

private def wits17_9_170 : List ℕ :=
  [2, 0x102384a35100b619ee4c1a895, 2, 2, 4, 2, 14, 14, 0x102384a41a80c599ee4c1a0cf, 14, 6, 8,
   0x143491611200c3160d3bdc3d5, 64, 8, 26, 14]

private theorem ref17_9_170 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 4, 1, 8, 4, 8, 2, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_9_170) (by decide)

private def wits17_9_171 : List ℕ :=
  [2, 2, 4, 4, 2, 6, 18, 4, 14, 0x1aa289c3399690910f801812f, 2, 2, 4, 2, 26, 6, 4, 4, 4, 14, 4,
   14, 4, 12, 12, 28, 6, 4, 2, 26, 2, 4]

private theorem ref17_9_171 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 4, 2, 8, 1, 2, 4, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_171) (by decide)

private def wits17_9_172 : List ℕ :=
  [2, 10, 0x1e152d04101ac1c1c5324e499, 2, 6, 4, 2, 0x1a9095e619dd003088589512f, 10, 14, 10,
   0x2c6c14e58c4f2152831c1209, 0x875b54e43202798604942195, 0xe1408aa20ccc581cf4b60499, 2]

private theorem ref17_9_172 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 4, 2, 8, 1, 4, 2, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_172) (by decide)

private def wits17_9_173 : List ℕ :=
  [10, 0x185808266a00f490ee52c606d, 24, 2, 2, 16, 0x14448ca80880b331cf3c1a08d, 14, 14,
   0x10c6a5e3286073114e02c422f, 14, 2, 2, 12, 2, 0x20758d00299ee5044d231379f, 4, 2, 2, 2, 12, 8,
   14, 14, 2, 2, 10, 8, 2, 2, 22, 2, 2, 2, 0x2f5310e1ada54c0463900723,
   0x19038dc60142a489ed22171cb, 0x1a42a1e03ad26189ca8058693]

private theorem ref17_9_173 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 4, 2, 8, 1, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_173) (by decide)

private def wits17_9_174 : List ℕ :=
  [8, 6, 0x14f415a772c800a46c30a0209, 0x182394081b9af8194959031f1, 14, 12, 2,
   0x14e399a87ac031248c2860195, 2, 6, 2, 2]

private theorem ref17_9_174 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 4, 2, 8, 2, 4, 1, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_174) (by decide)

private def wits17_9_175 : List ℕ :=
  [14, 6, 10, 28, 6, 8, 18, 8, 6, 12, 6, 8, 6, 18, 12, 6, 8, 0x14448ca20a160331cd3c1e907, 2, 44,
   26, 24, 0x6f5196d0b1c520807825122d, 10, 14, 2, 2, 10, 6, 0x12351182404a6581ed3ba022d, 16, 12,
   2, 2, 14, 22, 0x10238410734cb6154978c8871, 0x2015986a6b8087948c3a45527, 22, 14, 12, 12, 4, 2,
   2, 6, 4, 4, 12, 6, 2, 8, 28, 10, 2, 14, 16, 10, 6, 0xac6c14e23d6610d2809c1259, 64, 20, 6, 6,
   32, 0xcc3be0d5890e510014946907, 26, 2, 12, 2, 10, 4, 10, 10, 14, 14, 4, 2, 12, 6, 2, 8, 2, 2,
   4, 8, 0x1a42a1e03ad26189ca805808d]

private theorem ref17_9_175 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 4, 2, 8, 2, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_175) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `9`, slice `2` (`[98, 176)`). -/
theorem ref17_S22_t9 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T9)
    (hpm : List.ofFn d.pm ∈ canonMs17T9S2) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, (canonMs17T9S2_length ▸ (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_9_98 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_9_99 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_9_100 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_9_101 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_9_102 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_9_103 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_9_104 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_9_105 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_9_106 d hem (Option.some.inj h).symm
  | 9, _, h => exact ref17_9_107 d hem (Option.some.inj h).symm
  | 10, _, h => exact ref17_9_108 d hem (Option.some.inj h).symm
  | 11, _, h => exact ref17_9_109 d hem (Option.some.inj h).symm
  | 12, _, h => exact ref17_9_110 d hem (Option.some.inj h).symm
  | 13, _, h => exact ref17_9_111 d hem (Option.some.inj h).symm
  | 14, _, h => exact ref17_9_112 d hem (Option.some.inj h).symm
  | 15, _, h => exact ref17_9_113 d hem (Option.some.inj h).symm
  | 16, _, h => exact ref17_9_114 d hem (Option.some.inj h).symm
  | 17, _, h => exact ref17_9_115 d hem (Option.some.inj h).symm
  | 18, _, h => exact ref17_9_116 d hem (Option.some.inj h).symm
  | 19, _, h => exact ref17_9_117 d hem (Option.some.inj h).symm
  | 20, _, h => exact ref17_9_118 d hem (Option.some.inj h).symm
  | 21, _, h => exact ref17_9_119 d hem (Option.some.inj h).symm
  | 22, _, h => exact ref17_9_120 d hem (Option.some.inj h).symm
  | 23, _, h => exact ref17_9_121 d hem (Option.some.inj h).symm
  | 24, _, h => exact ref17_9_122 d hem (Option.some.inj h).symm
  | 25, _, h => exact ref17_9_123 d hem (Option.some.inj h).symm
  | 26, _, h => exact ref17_9_124 d hem (Option.some.inj h).symm
  | 27, _, h => exact ref17_9_125 d hem (Option.some.inj h).symm
  | 28, _, h => exact ref17_9_126 d hem (Option.some.inj h).symm
  | 29, _, h => exact ref17_9_127 d hem (Option.some.inj h).symm
  | 30, _, h => exact ref17_9_128 d hem (Option.some.inj h).symm
  | 31, _, h => exact ref17_9_129 d hem (Option.some.inj h).symm
  | 32, _, h => exact ref17_9_130 d hem (Option.some.inj h).symm
  | 33, _, h => exact ref17_9_131 d hem (Option.some.inj h).symm
  | 34, _, h => exact ref17_9_132 d hem (Option.some.inj h).symm
  | 35, _, h => exact ref17_9_133 d hem (Option.some.inj h).symm
  | 36, _, h => exact ref17_9_134 d hem (Option.some.inj h).symm
  | 37, _, h => exact ref17_9_135 d hem (Option.some.inj h).symm
  | 38, _, h => exact ref17_9_136 d hem (Option.some.inj h).symm
  | 39, _, h => exact ref17_9_137 d hem (Option.some.inj h).symm
  | 40, _, h => exact ref17_9_138 d hem (Option.some.inj h).symm
  | 41, _, h => exact ref17_9_139 d hem (Option.some.inj h).symm
  | 42, _, h => exact ref17_9_140 d hem (Option.some.inj h).symm
  | 43, _, h => exact ref17_9_141 d hem (Option.some.inj h).symm
  | 44, _, h => exact ref17_9_142 d hem (Option.some.inj h).symm
  | 45, _, h => exact ref17_9_143 d hem (Option.some.inj h).symm
  | 46, _, h => exact ref17_9_144 d hem (Option.some.inj h).symm
  | 47, _, h => exact ref17_9_145 d hem (Option.some.inj h).symm
  | 48, _, h => exact ref17_9_146 d hem (Option.some.inj h).symm
  | 49, _, h => exact ref17_9_147 d hem (Option.some.inj h).symm
  | 50, _, h => exact ref17_9_148 d hem (Option.some.inj h).symm
  | 51, _, h => exact ref17_9_149 d hem (Option.some.inj h).symm
  | 52, _, h => exact ref17_9_150 d hem (Option.some.inj h).symm
  | 53, _, h => exact ref17_9_151 d hem (Option.some.inj h).symm
  | 54, _, h => exact ref17_9_152 d hem (Option.some.inj h).symm
  | 55, _, h => exact ref17_9_153 d hem (Option.some.inj h).symm
  | 56, _, h => exact ref17_9_154 d hem (Option.some.inj h).symm
  | 57, _, h => exact ref17_9_155 d hem (Option.some.inj h).symm
  | 58, _, h => exact ref17_9_156 d hem (Option.some.inj h).symm
  | 59, _, h => exact ref17_9_157 d hem (Option.some.inj h).symm
  | 60, _, h => exact ref17_9_158 d hem (Option.some.inj h).symm
  | 61, _, h => exact ref17_9_159 d hem (Option.some.inj h).symm
  | 62, _, h => exact ref17_9_160 d hem (Option.some.inj h).symm
  | 63, _, h => exact ref17_9_161 d hem (Option.some.inj h).symm
  | 64, _, h => exact ref17_9_162 d hem (Option.some.inj h).symm
  | 65, _, h => exact ref17_9_163 d hem (Option.some.inj h).symm
  | 66, _, h => exact ref17_9_164 d hem (Option.some.inj h).symm
  | 67, _, h => exact ref17_9_165 d hem (Option.some.inj h).symm
  | 68, _, h => exact ref17_9_166 d hem (Option.some.inj h).symm
  | 69, _, h => exact ref17_9_167 d hem (Option.some.inj h).symm
  | 70, _, h => exact ref17_9_168 d hem (Option.some.inj h).symm
  | 71, _, h => exact ref17_9_169 d hem (Option.some.inj h).symm
  | 72, _, h => exact ref17_9_170 d hem (Option.some.inj h).symm
  | 73, _, h => exact ref17_9_171 d hem (Option.some.inj h).symm
  | 74, _, h => exact ref17_9_172 d hem (Option.some.inj h).symm
  | 75, _, h => exact ref17_9_173 d hem (Option.some.inj h).symm
  | 76, _, h => exact ref17_9_174 d hem (Option.some.inj h).symm
  | 77, _, h => exact ref17_9_175 d hem (Option.some.inj h).symm
  | _ + 78, hk, _ => omega

end

end PaperLib.PointConfiguration
