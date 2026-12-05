module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweDecomp
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M2

import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweSound

/-!
# Bokowski–Schewe `(17_4)` Stage-3 Refutation Shard `S05`

Leaf-witnessed Stage-3 backtrack refutations (`checkM17` / `checkM17Mask`) for `(17_4)`.
-/

namespace PaperLib.PointConfiguration

public section

private def wits17_3_76 : List ℕ :=
  [8, 10, 8, 2, 2, 14, 20, 40, 2, 2]

private theorem ref17_3_76 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 3, 2, 8, 4, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_76) (by decide)

private def wits17_3_77 : List ℕ :=
  [2, 2, 2, 6]

private theorem ref17_3_77 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 3, 2, 8, 8, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_77) (by decide)

private def wits17_3_78 : List ℕ :=
  [8, 2]

private theorem ref17_3_78 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 3, 4, 8, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_78) (by decide)

private def wits17_3_79 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_79 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 3, 4, 8, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_79) (by decide)

private def wits17_3_80 : List ℕ :=
  [2, 2, 2, 4, 2]

private theorem ref17_3_80 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 3, 4, 8, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_80) (by decide)

private def wits17_3_81 : List ℕ :=
  [2, 2]

private theorem ref17_3_81 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 3, 8, 8, 2, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_81) (by decide)

private def wits17_3_82 : List ℕ :=
  [6, 2, 8, 8, 2, 6, 2, 6, 2, 12, 8, 8, 8, 24, 24]

private theorem ref17_3_82 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 3, 8, 8, 4, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_82) (by decide)

private def wits17_3_83 : List ℕ :=
  [8, 8, 6, 4, 2, 8, 2, 18, 6, 8, 6, 6, 2, 2, 2, 2]

private theorem ref17_3_83 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 5, 2, 8, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_83) (by decide)

private def wits17_3_84 : List ℕ :=
  [6, 6, 10, 4]

private theorem ref17_3_84 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 5, 2, 8, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_84) (by decide)

private def wits17_3_85 : List ℕ :=
  [2, 2, 18, 14, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_85 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 5, 4, 8, 2, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_85) (by decide)

private def wits17_3_86 : List ℕ :=
  [2, 6, 6, 4, 6, 4, 6]

private theorem ref17_3_86 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 5, 4, 8, 8, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_86) (by decide)

private def wits17_3_87 : List ℕ :=
  [28, 6, 2, 2, 2, 2, 10, 6, 6]

private theorem ref17_3_87 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 5, 8, 8, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_87) (by decide)

private def wits17_3_88 : List ℕ :=
  [2, 2, 6, 2, 6, 6, 6, 6, 6, 8, 6, 8, 8]

private theorem ref17_3_88 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 5, 8, 8, 4, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_88) (by decide)

private def wits17_3_89 : List ℕ :=
  [4, 2, 2, 2, 4, 4, 4, 4, 4, 4, 14, 4, 14, 14, 10, 4, 10, 4, 4, 4, 8, 4, 2, 4, 2, 4, 8, 8, 8, 8,
   4, 2, 8, 8, 4, 2, 8, 8, 2, 2]

private theorem ref17_3_89 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 6, 2, 8, 4, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_89) (by decide)

private def wits17_3_90 : List ℕ :=
  [2, 4, 4, 2, 4]

private theorem ref17_3_90 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 6, 2, 8, 8, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_90) (by decide)

private def wits17_3_91 : List ℕ :=
  [4, 2, 6, 14, 2, 4, 4, 8, 6, 2, 4, 2, 4, 2, 4, 2]

private theorem ref17_3_91 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 6, 4, 8, 2, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_91) (by decide)

private def wits17_3_92 : List ℕ :=
  [4, 2, 2, 2, 8, 4, 2, 2, 4]

private theorem ref17_3_92 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 6, 4, 8, 8, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_92) (by decide)

private def wits17_3_93 : List ℕ :=
  [4, 2, 6, 2, 2, 2, 4, 2, 2, 2, 2, 2, 4, 4]

private theorem ref17_3_93 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 6, 8, 8, 2, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_93) (by decide)

private def wits17_3_94 : List ℕ :=
  [2, 4, 2, 4, 2, 4, 4, 2, 4, 6, 4, 4, 2, 6, 4, 4, 4, 6, 4, 2, 2, 4, 4, 2, 4]

private theorem ref17_3_94 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 6, 8, 8, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_94) (by decide)

private def wits17_3_95 : List ℕ :=
  [2, 10, 4, 2, 12, 4, 4, 8, 8, 4, 10, 10, 8, 2, 2, 2, 6, 2, 2, 2, 2]

private theorem ref17_3_95 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 2, 4, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_95) (by decide)

private def wits17_3_96 : List ℕ :=
  [2, 4, 6, 4]

private theorem ref17_3_96 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 2, 4, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_3_96) (by decide)

private def wits17_3_97 : List ℕ :=
  [2, 2, 2, 4, 16, 10, 4, 2, 2, 2, 6, 6, 2, 6, 6, 2, 6, 2, 6]

private theorem ref17_3_97 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 2, 8, 4, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_97) (by decide)

private def wits17_3_98 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 8, 2, 2, 2]

private theorem ref17_3_98 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 4, 2, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_98) (by decide)

private def wits17_3_99 : List ℕ :=
  [2, 2, 2, 2, 2, 2]

private theorem ref17_3_99 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 4, 2, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_99) (by decide)

private def wits17_3_100 : List ℕ :=
  [2, 2, 2, 6, 8, 2, 2, 4, 8, 12, 8, 2, 2, 8]

private theorem ref17_3_100 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 4, 4, 2, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_100) (by decide)

private def wits17_3_101 : List ℕ :=
  [2, 2, 12, 2, 2, 2, 8, 2, 6, 2, 6]

private theorem ref17_3_101 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 4, 4, 8, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_101) (by decide)

private def wits17_3_102 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 16, 2, 6, 2, 2, 2, 2, 8, 2, 4, 2, 2, 4, 2, 2]

private theorem ref17_3_102 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 4, 8, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_102) (by decide)

private def wits17_3_103 : List ℕ :=
  [2, 2, 2, 2, 6, 6, 2, 6, 2, 6]

private theorem ref17_3_103 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 4, 8, 4, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_103) (by decide)

private def wits17_3_104 : List ℕ :=
  [2, 2, 2, 2, 4, 8, 18, 8, 8, 2, 2, 2, 2, 6]

private theorem ref17_3_104 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 8, 2, 4, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_104) (by decide)

private def wits17_3_105 : List ℕ :=
  [6, 2, 6, 6, 2, 2, 2, 2, 6]

private theorem ref17_3_105 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 8, 4, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_105) (by decide)

private def wits17_3_106 : List ℕ :=
  [2, 2, 2, 6]

private theorem ref17_3_106 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 8, 4, 4, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_106) (by decide)

private def wits17_3_107 : List ℕ :=
  [4, 4, 4, 4, 2, 4, 4, 4, 22, 2, 4, 4, 4, 2, 24, 4, 2, 4, 6, 4, 4, 6, 6, 2, 8]

private theorem ref17_3_107 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 10, 2, 4, 4, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_107) (by decide)

private def wits17_3_108 : List ℕ :=
  [4, 2, 4, 4, 2, 6, 6]

private theorem ref17_3_108 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 10, 2, 4, 8, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_108) (by decide)

private def wits17_3_109 : List ℕ :=
  [4, 4, 2, 10, 10, 4, 10, 4, 10, 2, 2, 2, 2, 2, 4, 2, 6, 8, 2, 4, 4, 8]

private theorem ref17_3_109 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 10, 2, 8, 4, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_109) (by decide)

private def wits17_3_110 : List ℕ :=
  [6, 2, 4, 2, 16, 4, 4, 2, 4]

private theorem ref17_3_110 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 10, 4, 2, 4, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_110) (by decide)

private def wits17_3_111 : List ℕ :=
  [2, 6, 6, 4, 2]

private theorem ref17_3_111 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 10, 4, 2, 8, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_111) (by decide)

private def wits17_3_112 : List ℕ :=
  [6, 2, 2, 2, 2, 2, 2, 4, 2, 2]

private theorem ref17_3_112 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 10, 4, 4, 2, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_112) (by decide)

private def wits17_3_113 : List ℕ :=
  [2, 2, 4, 4, 2, 2, 6, 6, 4, 6, 4, 4, 4, 14, 6, 2, 6, 2, 2, 4, 4, 2, 2, 2, 4, 4, 6, 4, 2, 2, 2]

private theorem ref17_3_113 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 10, 4, 4, 8, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_113) (by decide)

private def wits17_3_114 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 4, 2]

private theorem ref17_3_114 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 10, 4, 8, 2, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_114) (by decide)

private def wits17_3_115 : List ℕ :=
  [2, 4, 2, 2, 4, 4, 2, 2, 2, 4, 6, 2, 4, 4, 4, 4, 2, 2, 4, 4, 4, 4, 2, 6, 8]

private theorem ref17_3_115 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 10, 4, 8, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_115) (by decide)

private def wits17_3_116 : List ℕ :=
  [2, 6, 2, 2, 2, 2, 4, 4, 2, 2, 24, 2, 2, 18, 4, 2]

private theorem ref17_3_116 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 10, 8, 2, 4, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_116) (by decide)

private def wits17_3_117 : List ℕ :=
  [2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 8, 2]

private theorem ref17_3_117 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 10, 8, 4, 2, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_117) (by decide)

private def wits17_3_118 : List ℕ :=
  [4, 2, 4, 4, 8, 4, 8, 4, 4, 6, 4, 2, 12, 2, 4, 4, 2, 4, 4]

private theorem ref17_3_118 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 10, 8, 4, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_118) (by decide)

private def wits17_3_119 : List ℕ :=
  [4, 4, 4, 2, 4, 14, 2, 6, 8]

private theorem ref17_3_119 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 12, 2, 4, 8, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_3_119) (by decide)

private def wits17_3_120 : List ℕ :=
  [6, 6, 8, 8, 8, 2, 18, 6, 4, 4, 4, 4, 4, 18, 16, 4, 6, 4, 4, 2, 2, 4, 2, 4, 2, 2, 2, 2, 2, 4,
   18]

private theorem ref17_3_120 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 12, 2, 8, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_120) (by decide)

private def wits17_3_121 : List ℕ :=
  [18, 2, 2, 2, 12, 18, 2, 2, 10]

private theorem ref17_3_121 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 12, 4, 2, 8, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_121) (by decide)

private def wits17_3_122 : List ℕ :=
  [18, 4, 6, 4, 18, 4, 2, 4, 4, 4, 4, 2, 4, 26, 6, 30, 4]

private theorem ref17_3_122 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 12, 4, 8, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_122) (by decide)

private def wits17_3_123 : List ℕ :=
  [6, 24, 8, 6, 8, 2, 2, 8, 6, 2, 18, 14, 18]

private theorem ref17_3_123 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 12, 8, 2, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_123) (by decide)

private def wits17_3_124 : List ℕ :=
  [2, 2, 2, 4, 4, 2, 6, 2, 4, 2, 2]

private theorem ref17_3_124 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 12, 12, 8, 4, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_124) (by decide)

private def wits17_3_125 : List ℕ :=
  [2, 8, 4, 30, 2, 8, 16, 10, 2, 2, 6, 2, 2, 2, 2, 14, 2, 6, 2, 14, 2, 2, 12, 2, 14, 2, 14, 2,
   18, 6, 2, 10, 4, 2, 2, 2, 2, 2]

private theorem ref17_3_125 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 5, 8, 2, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_125) (by decide)

private def wits17_3_126 : List ℕ :=
  [30, 2, 2, 2]

private theorem ref17_3_126 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 5, 8, 4, 2, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_126) (by decide)

private def wits17_3_127 : List ℕ :=
  [30, 2, 14, 2, 30, 2, 30, 2, 2, 30, 18, 24, 2, 2, 4, 4, 6, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_127 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 5, 8, 8, 2, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_127) (by decide)

private def wits17_3_128 : List ℕ :=
  [2, 2, 4, 4, 4, 12, 4, 4, 2, 2, 8, 6, 6, 4]

private theorem ref17_3_128 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 6, 8, 1, 2, 4, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_128) (by decide)

private def wits17_3_129 : List ℕ :=
  [4, 4, 10, 12, 4, 6, 4, 4, 2]

private theorem ref17_3_129 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 6, 8, 1, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_129) (by decide)

private def wits17_3_130 : List ℕ :=
  [2, 2, 2, 6, 4, 2, 10, 26, 10, 10, 2, 6, 6, 14, 4, 2, 12, 14, 8, 26, 26, 4, 4, 2, 4]

private theorem ref17_3_130 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 6, 8, 1, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_130) (by decide)

private def wits17_3_131 : List ℕ :=
  [4, 4, 8, 6, 6, 4]

private theorem ref17_3_131 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 6, 8, 2, 1, 4, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_131) (by decide)

private def wits17_3_132 : List ℕ :=
  [4, 8, 6, 4, 6, 2, 8, 6, 4, 2, 4, 4]

private theorem ref17_3_132 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 6, 8, 2, 1, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_132) (by decide)

private def wits17_3_133 : List ℕ :=
  [4, 6, 4, 6, 6, 8, 6, 4, 8, 4, 4, 30, 4, 8, 26, 8, 38, 4, 4, 4, 8, 4, 4, 8, 2]

private theorem ref17_3_133 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 6, 8, 2, 4, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_133) (by decide)

private def wits17_3_134 : List ℕ :=
  [2, 4, 8, 6]

private theorem ref17_3_134 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 6, 8, 4, 1, 2, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_134) (by decide)

private def wits17_3_135 : List ℕ :=
  [2, 20, 4, 28, 2, 30, 2]

private theorem ref17_3_135 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 6, 8, 4, 1, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_135) (by decide)

private def wits17_3_136 : List ℕ :=
  [2]

private theorem ref17_3_136 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 6, 8, 4, 2, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_136) (by decide)

private def wits17_3_137 : List ℕ :=
  [4, 4, 4, 18, 16, 4, 4, 10, 8, 8]

private theorem ref17_3_137 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 6, 8, 8, 1, 2, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_137) (by decide)

private def wits17_3_138 : List ℕ :=
  [2, 2, 2, 2, 8, 4, 2]

private theorem ref17_3_138 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 6, 8, 8, 1, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_138) (by decide)

private def wits17_3_139 : List ℕ :=
  [10, 4, 12, 2, 4, 4, 6, 2, 4, 4, 6, 6, 4]

private theorem ref17_3_139 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 6, 8, 8, 2, 4, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_139) (by decide)

private def wits17_3_140 : List ℕ :=
  [2, 6, 6, 2, 2, 2, 2, 2]

private theorem ref17_3_140 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 9, 8, 2, 4, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_140) (by decide)

private def wits17_3_141 : List ℕ :=
  [2, 6, 6, 4, 10, 4, 4, 2, 6, 2, 4, 2, 2, 2, 2, 4, 2, 10, 6, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_141 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 9, 8, 2, 4, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_141) (by decide)

private def wits17_3_142 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 4, 2, 4, 2, 2, 2, 4, 2, 6, 4, 2, 2]

private theorem ref17_3_142 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 9, 8, 4, 2, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_142) (by decide)

private def wits17_3_143 : List ℕ :=
  [22, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_143 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 9, 8, 4, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_143) (by decide)

private def wits17_3_144 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 16, 2, 2, 2, 4, 6]

private theorem ref17_3_144 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 9, 8, 4, 4, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_144) (by decide)

private def wits17_3_145 : List ℕ :=
  [2, 2, 4, 2, 4, 4, 4, 2, 4, 2, 4]

private theorem ref17_3_145 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 9, 8, 8, 2, 4, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_145) (by decide)

private def wits17_3_146 : List ℕ :=
  [4]

private theorem ref17_3_146 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 9, 8, 8, 4, 4, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_146) (by decide)

private def wits17_3_147 : List ℕ :=
  [4, 2, 4, 4, 8, 4, 4, 4, 4, 22, 8, 4, 4, 6, 6, 6, 4, 4, 4, 4, 4, 2, 2, 2]

private theorem ref17_3_147 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 10, 8, 1, 2, 4, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_147) (by decide)

private def wits17_3_148 : List ℕ :=
  [8, 4]

private theorem ref17_3_148 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 10, 8, 1, 2, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_148) (by decide)

private def wits17_3_149 : List ℕ :=
  [2, 4, 2, 2, 4, 2, 2]

private theorem ref17_3_149 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 10, 8, 1, 4, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_149) (by decide)

private def wits17_3_150 : List ℕ :=
  [2, 6, 2, 6, 2, 2, 2, 2, 4, 4, 4, 2, 2, 6, 4, 4, 6, 2, 4, 2, 2, 4, 6, 2, 2, 2, 2, 10, 2, 2, 2]

private theorem ref17_3_150 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 10, 8, 1, 4, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_150) (by decide)

private def wits17_3_151 : List ℕ :=
  [4, 4, 4, 4, 4, 4, 6, 4, 2, 6, 8, 6]

private theorem ref17_3_151 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 10, 8, 2, 1, 4, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_151) (by decide)

private def wits17_3_152 : List ℕ :=
  [6, 18, 4, 6]

private theorem ref17_3_152 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 10, 8, 2, 1, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_152) (by decide)

private def wits17_3_153 : List ℕ :=
  [6, 4, 6]

private theorem ref17_3_153 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 10, 8, 2, 4, 4, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_153) (by decide)

private def wits17_3_154 : List ℕ :=
  [6, 4, 4, 8, 8, 4, 6, 6, 2, 2, 4, 14, 8, 2, 6, 10, 2, 2, 2, 2, 8, 2]

private theorem ref17_3_154 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 10, 8, 2, 4, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_154) (by decide)

private def wits17_3_155 : List ℕ :=
  [4, 8, 8, 8, 4, 2, 8]

private theorem ref17_3_155 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 10, 8, 4, 1, 2, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_155) (by decide)

private def wits17_3_156 : List ℕ :=
  [2, 2, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2]

private theorem ref17_3_156 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 10, 8, 4, 1, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_156) (by decide)

private def wits17_3_157 : List ℕ :=
  [2, 2, 2, 6, 2, 2, 2, 8]

private theorem ref17_3_157 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 10, 8, 4, 1, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_157) (by decide)

private def wits17_3_158 : List ℕ :=
  [10, 4, 4, 4, 4, 8, 4, 6, 4, 8, 6, 4, 4, 4, 6, 8, 4, 8, 4, 8, 6, 4]

private theorem ref17_3_158 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 10, 8, 4, 2, 4, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_158) (by decide)

private def wits17_3_159 : List ℕ :=
  [4, 8, 2, 12, 6, 8, 2, 4, 2, 2]

private theorem ref17_3_159 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 10, 8, 4, 2, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_159) (by decide)

private def wits17_3_160 : List ℕ :=
  [4, 2, 2, 2, 2, 10, 4, 4, 2, 4, 10, 8, 8, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_160 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 10, 8, 4, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_160) (by decide)

private def wits17_3_161 : List ℕ :=
  [4, 4]

private theorem ref17_3_161 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 10, 8, 8, 1, 2, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_161) (by decide)

private def wits17_3_162 : List ℕ :=
  [2, 2, 4, 4, 2, 2, 4, 8]

private theorem ref17_3_162 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 10, 8, 8, 1, 4, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_162) (by decide)

private def wits17_3_163 : List ℕ :=
  [10, 4, 2, 6, 2]

private theorem ref17_3_163 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 10, 8, 8, 2, 4, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_163) (by decide)

private def wits17_3_164 : List ℕ :=
  [2, 2]

private theorem ref17_3_164 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 10, 8, 8, 4, 4, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_164) (by decide)

private def wits17_3_165 : List ℕ :=
  [6, 14, 4, 4, 6, 4, 2, 2, 4, 18, 6, 14, 4, 4, 16, 30, 4, 38, 18, 38,
   0x20f7356c525073148310400ff, 6, 2, 8, 2]

private theorem ref17_3_165 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 12, 8, 1, 2, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_165) (by decide)

private def wits17_3_166 : List ℕ :=
  [4, 6, 6, 22, 4, 32, 4, 2, 4, 14, 2, 26, 8, 2, 4, 14, 6, 8]

private theorem ref17_3_166 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 12, 8, 1, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_166) (by decide)

private def wits17_3_167 : List ℕ :=
  [0x10209d656b8893020f1a98137, 0x10209d65734893020f1a989d3, 6, 18, 6, 6, 24, 2, 6, 2, 2, 2, 6]

private theorem ref17_3_167 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 12, 8, 1, 4, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_167) (by decide)

private def wits17_3_168 : List ℕ :=
  [2, 12, 2, 6, 2, 2, 2, 16, 12, 6, 6, 6, 0x20f7356c525073148310400f5, 2, 16, 2, 12, 6, 16, 12,
   12, 10, 16, 6, 12, 6, 2]

private theorem ref17_3_168 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 12, 8, 2, 1, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_168) (by decide)

private def wits17_3_169 : List ℕ :=
  [18, 2, 2, 2, 6, 2, 2, 6, 6, 6, 14, 12, 6, 6, 10, 20, 6, 6, 6, 12, 6, 2]

private theorem ref17_3_169 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 12, 8, 2, 1, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_169) (by decide)

private def wits17_3_170 : List ℕ :=
  [12, 12, 6, 2, 10, 10, 0x20f7358b525073148310400f1, 2, 8, 6, 10, 2, 8, 12, 8, 12, 8, 2, 18, 30,
   2, 8, 6, 6, 6, 18, 12, 12, 12, 24, 2, 2, 2]

private theorem ref17_3_170 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 12, 8, 2, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_170) (by decide)

private def wits17_3_171 : List ℕ :=
  [4, 2, 2, 16, 18, 2, 2, 26, 4, 4, 2, 4, 16, 6, 4]

private theorem ref17_3_171 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 12, 8, 4, 1, 2, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_171) (by decide)

private def wits17_3_172 : List ℕ :=
  [2, 2, 2, 2]

private theorem ref17_3_172 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 12, 8, 4, 1, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_172) (by decide)

private def wits17_3_173 : List ℕ :=
  [2, 6, 6, 8, 2, 2, 2, 4, 6, 14, 6]

private theorem ref17_3_173 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 12, 8, 4, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_173) (by decide)

private def wits17_3_174 : List ℕ :=
  [10, 2, 4, 16, 6, 2, 2, 22, 32]

private theorem ref17_3_174 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 12, 8, 8, 1, 2, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_174) (by decide)

private def wits17_3_175 : List ℕ :=
  [2, 2, 10, 12, 2, 2, 2]

private theorem ref17_3_175 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 12, 8, 8, 1, 4, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_175) (by decide)

private def wits17_3_176 : List ℕ :=
  [2, 4, 28, 12, 2, 10, 6, 2, 2, 4, 4, 2, 2, 4, 2, 4, 4]

private theorem ref17_3_176 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 5, 12, 8, 8, 2, 4, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_176) (by decide)

private def wits17_3_177 : List ℕ :=
  [4, 10]

private theorem ref17_3_177 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 3, 1, 2, 4, 4, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_3_177) (by decide)

private def wits17_3_178 : List ℕ :=
  [18, 4, 14, 4, 14, 14, 14, 10, 18, 2, 4, 4, 4, 2, 6, 14, 4, 4, 2, 4, 14, 10, 2, 6]

private theorem ref17_3_178 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 3, 1, 2, 4, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_3_178) (by decide)

private def wits17_3_179 : List ℕ :=
  [4, 4, 4, 4, 4, 4, 2, 14, 4]

private theorem ref17_3_179 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 3, 1, 4, 2, 4, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_179) (by decide)

private def wits17_3_180 : List ℕ :=
  [14, 4, 4, 4, 24, 4, 16, 8, 4, 4, 4, 4, 46, 4, 2, 2, 4]

private theorem ref17_3_180 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 3, 1, 4, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_180) (by decide)

private def wits17_3_181 : List ℕ :=
  [8, 8, 18, 16, 14, 2, 2, 2, 6, 14, 2, 6, 0x20f7358b525073148310400eb, 20, 2, 2, 4, 4, 2, 2, 14,
   2, 2, 10, 2, 2]

private theorem ref17_3_181 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 3, 1, 4, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_181) (by decide)

private def wits17_3_182 : List ℕ :=
  [4, 2, 2, 6, 14, 14]

private theorem ref17_3_182 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 3, 1, 4, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_182) (by decide)

private def wits17_3_183 : List ℕ :=
  [4, 22, 14, 4, 6, 22, 4, 10, 14, 4]

private theorem ref17_3_183 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 3, 4, 4, 1, 2, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_183) (by decide)

private def wits17_3_184 : List ℕ :=
  [30, 30, 6, 4, 16, 2, 2, 4, 18, 6, 6, 2, 4, 12, 30, 6, 2, 8, 12, 14, 8, 10, 32, 4, 4, 2, 14, 2,
   2, 4, 4, 10, 2, 6, 4, 2, 2, 2, 2, 4, 4, 2, 2, 8, 8, 8, 2, 2, 2, 4, 2, 6, 2, 2, 2, 2, 2, 10, 6,
   6, 6, 2, 2]

private theorem ref17_3_184 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 3, 4, 4, 1, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_184) (by decide)

private def wits17_3_185 : List ℕ :=
  [8, 4, 4, 22, 4, 6, 2, 2, 16, 10, 2, 2, 2, 2, 8, 8, 6, 4, 2, 2, 10, 22, 4, 4, 4, 16, 4, 2, 2,
   6, 2, 4, 4, 4]

private theorem ref17_3_185 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 3, 4, 8, 1, 2, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_185) (by decide)

private def wits17_3_186 : List ℕ :=
  [4, 2, 2, 2, 6, 16, 2, 4, 6, 6, 14, 4, 6, 6, 14, 2, 6, 4, 2, 14, 2, 2]

private theorem ref17_3_186 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 3, 4, 8, 1, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_186) (by decide)

private def wits17_3_187 : List ℕ :=
  [4, 16, 2, 4, 36, 6, 6, 2, 2, 2, 8, 2, 8, 2, 8, 8, 2, 8, 2, 4, 2, 4, 2, 6, 16, 2, 4, 16, 6, 6,
   2, 2, 2, 12, 2, 2, 2, 2, 8, 2, 2, 2, 2, 2, 4, 2, 6, 4, 4, 6, 6, 12, 6, 36, 4, 24, 6, 6, 2, 2,
   2, 2, 6, 2, 2, 4, 12, 2, 4, 2, 6]

private theorem ref17_3_187 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 3, 4, 8, 1, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_187) (by decide)

private def wits17_3_188 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 14, 2, 4, 2, 4, 6, 10, 2, 2, 2, 2, 4, 2, 6, 2, 2, 2, 30, 2]

private theorem ref17_3_188 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 1, 2, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_3_188) (by decide)

private def wits17_3_189 : List ℕ :=
  [10, 2, 14, 8, 10]

private theorem ref17_3_189 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 1, 2, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_189) (by decide)

private def wits17_3_190 : List ℕ :=
  [10, 2, 2, 2, 2, 2, 4, 4, 2, 4, 24, 2, 2, 2, 2, 2, 14, 2, 2, 4]

private theorem ref17_3_190 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 1, 4, 2, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_190) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `3`, slice `1` (`[76, 191)`). -/
theorem ref17_S05_t3 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T3)
    (hpm : List.ofFn d.pm ∈ canonMs17T3S1) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, (canonMs17T3S1_length ▸ (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_3_76 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_3_77 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_3_78 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_3_79 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_3_80 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_3_81 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_3_82 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_3_83 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_3_84 d hem (Option.some.inj h).symm
  | 9, _, h => exact ref17_3_85 d hem (Option.some.inj h).symm
  | 10, _, h => exact ref17_3_86 d hem (Option.some.inj h).symm
  | 11, _, h => exact ref17_3_87 d hem (Option.some.inj h).symm
  | 12, _, h => exact ref17_3_88 d hem (Option.some.inj h).symm
  | 13, _, h => exact ref17_3_89 d hem (Option.some.inj h).symm
  | 14, _, h => exact ref17_3_90 d hem (Option.some.inj h).symm
  | 15, _, h => exact ref17_3_91 d hem (Option.some.inj h).symm
  | 16, _, h => exact ref17_3_92 d hem (Option.some.inj h).symm
  | 17, _, h => exact ref17_3_93 d hem (Option.some.inj h).symm
  | 18, _, h => exact ref17_3_94 d hem (Option.some.inj h).symm
  | 19, _, h => exact ref17_3_95 d hem (Option.some.inj h).symm
  | 20, _, h => exact ref17_3_96 d hem (Option.some.inj h).symm
  | 21, _, h => exact ref17_3_97 d hem (Option.some.inj h).symm
  | 22, _, h => exact ref17_3_98 d hem (Option.some.inj h).symm
  | 23, _, h => exact ref17_3_99 d hem (Option.some.inj h).symm
  | 24, _, h => exact ref17_3_100 d hem (Option.some.inj h).symm
  | 25, _, h => exact ref17_3_101 d hem (Option.some.inj h).symm
  | 26, _, h => exact ref17_3_102 d hem (Option.some.inj h).symm
  | 27, _, h => exact ref17_3_103 d hem (Option.some.inj h).symm
  | 28, _, h => exact ref17_3_104 d hem (Option.some.inj h).symm
  | 29, _, h => exact ref17_3_105 d hem (Option.some.inj h).symm
  | 30, _, h => exact ref17_3_106 d hem (Option.some.inj h).symm
  | 31, _, h => exact ref17_3_107 d hem (Option.some.inj h).symm
  | 32, _, h => exact ref17_3_108 d hem (Option.some.inj h).symm
  | 33, _, h => exact ref17_3_109 d hem (Option.some.inj h).symm
  | 34, _, h => exact ref17_3_110 d hem (Option.some.inj h).symm
  | 35, _, h => exact ref17_3_111 d hem (Option.some.inj h).symm
  | 36, _, h => exact ref17_3_112 d hem (Option.some.inj h).symm
  | 37, _, h => exact ref17_3_113 d hem (Option.some.inj h).symm
  | 38, _, h => exact ref17_3_114 d hem (Option.some.inj h).symm
  | 39, _, h => exact ref17_3_115 d hem (Option.some.inj h).symm
  | 40, _, h => exact ref17_3_116 d hem (Option.some.inj h).symm
  | 41, _, h => exact ref17_3_117 d hem (Option.some.inj h).symm
  | 42, _, h => exact ref17_3_118 d hem (Option.some.inj h).symm
  | 43, _, h => exact ref17_3_119 d hem (Option.some.inj h).symm
  | 44, _, h => exact ref17_3_120 d hem (Option.some.inj h).symm
  | 45, _, h => exact ref17_3_121 d hem (Option.some.inj h).symm
  | 46, _, h => exact ref17_3_122 d hem (Option.some.inj h).symm
  | 47, _, h => exact ref17_3_123 d hem (Option.some.inj h).symm
  | 48, _, h => exact ref17_3_124 d hem (Option.some.inj h).symm
  | 49, _, h => exact ref17_3_125 d hem (Option.some.inj h).symm
  | 50, _, h => exact ref17_3_126 d hem (Option.some.inj h).symm
  | 51, _, h => exact ref17_3_127 d hem (Option.some.inj h).symm
  | 52, _, h => exact ref17_3_128 d hem (Option.some.inj h).symm
  | 53, _, h => exact ref17_3_129 d hem (Option.some.inj h).symm
  | 54, _, h => exact ref17_3_130 d hem (Option.some.inj h).symm
  | 55, _, h => exact ref17_3_131 d hem (Option.some.inj h).symm
  | 56, _, h => exact ref17_3_132 d hem (Option.some.inj h).symm
  | 57, _, h => exact ref17_3_133 d hem (Option.some.inj h).symm
  | 58, _, h => exact ref17_3_134 d hem (Option.some.inj h).symm
  | 59, _, h => exact ref17_3_135 d hem (Option.some.inj h).symm
  | 60, _, h => exact ref17_3_136 d hem (Option.some.inj h).symm
  | 61, _, h => exact ref17_3_137 d hem (Option.some.inj h).symm
  | 62, _, h => exact ref17_3_138 d hem (Option.some.inj h).symm
  | 63, _, h => exact ref17_3_139 d hem (Option.some.inj h).symm
  | 64, _, h => exact ref17_3_140 d hem (Option.some.inj h).symm
  | 65, _, h => exact ref17_3_141 d hem (Option.some.inj h).symm
  | 66, _, h => exact ref17_3_142 d hem (Option.some.inj h).symm
  | 67, _, h => exact ref17_3_143 d hem (Option.some.inj h).symm
  | 68, _, h => exact ref17_3_144 d hem (Option.some.inj h).symm
  | 69, _, h => exact ref17_3_145 d hem (Option.some.inj h).symm
  | 70, _, h => exact ref17_3_146 d hem (Option.some.inj h).symm
  | 71, _, h => exact ref17_3_147 d hem (Option.some.inj h).symm
  | 72, _, h => exact ref17_3_148 d hem (Option.some.inj h).symm
  | 73, _, h => exact ref17_3_149 d hem (Option.some.inj h).symm
  | 74, _, h => exact ref17_3_150 d hem (Option.some.inj h).symm
  | 75, _, h => exact ref17_3_151 d hem (Option.some.inj h).symm
  | 76, _, h => exact ref17_3_152 d hem (Option.some.inj h).symm
  | 77, _, h => exact ref17_3_153 d hem (Option.some.inj h).symm
  | 78, _, h => exact ref17_3_154 d hem (Option.some.inj h).symm
  | 79, _, h => exact ref17_3_155 d hem (Option.some.inj h).symm
  | 80, _, h => exact ref17_3_156 d hem (Option.some.inj h).symm
  | 81, _, h => exact ref17_3_157 d hem (Option.some.inj h).symm
  | 82, _, h => exact ref17_3_158 d hem (Option.some.inj h).symm
  | 83, _, h => exact ref17_3_159 d hem (Option.some.inj h).symm
  | 84, _, h => exact ref17_3_160 d hem (Option.some.inj h).symm
  | 85, _, h => exact ref17_3_161 d hem (Option.some.inj h).symm
  | 86, _, h => exact ref17_3_162 d hem (Option.some.inj h).symm
  | 87, _, h => exact ref17_3_163 d hem (Option.some.inj h).symm
  | 88, _, h => exact ref17_3_164 d hem (Option.some.inj h).symm
  | 89, _, h => exact ref17_3_165 d hem (Option.some.inj h).symm
  | 90, _, h => exact ref17_3_166 d hem (Option.some.inj h).symm
  | 91, _, h => exact ref17_3_167 d hem (Option.some.inj h).symm
  | 92, _, h => exact ref17_3_168 d hem (Option.some.inj h).symm
  | 93, _, h => exact ref17_3_169 d hem (Option.some.inj h).symm
  | 94, _, h => exact ref17_3_170 d hem (Option.some.inj h).symm
  | 95, _, h => exact ref17_3_171 d hem (Option.some.inj h).symm
  | 96, _, h => exact ref17_3_172 d hem (Option.some.inj h).symm
  | 97, _, h => exact ref17_3_173 d hem (Option.some.inj h).symm
  | 98, _, h => exact ref17_3_174 d hem (Option.some.inj h).symm
  | 99, _, h => exact ref17_3_175 d hem (Option.some.inj h).symm
  | 100, _, h => exact ref17_3_176 d hem (Option.some.inj h).symm
  | 101, _, h => exact ref17_3_177 d hem (Option.some.inj h).symm
  | 102, _, h => exact ref17_3_178 d hem (Option.some.inj h).symm
  | 103, _, h => exact ref17_3_179 d hem (Option.some.inj h).symm
  | 104, _, h => exact ref17_3_180 d hem (Option.some.inj h).symm
  | 105, _, h => exact ref17_3_181 d hem (Option.some.inj h).symm
  | 106, _, h => exact ref17_3_182 d hem (Option.some.inj h).symm
  | 107, _, h => exact ref17_3_183 d hem (Option.some.inj h).symm
  | 108, _, h => exact ref17_3_184 d hem (Option.some.inj h).symm
  | 109, _, h => exact ref17_3_185 d hem (Option.some.inj h).symm
  | 110, _, h => exact ref17_3_186 d hem (Option.some.inj h).symm
  | 111, _, h => exact ref17_3_187 d hem (Option.some.inj h).symm
  | 112, _, h => exact ref17_3_188 d hem (Option.some.inj h).symm
  | 113, _, h => exact ref17_3_189 d hem (Option.some.inj h).symm
  | 114, _, h => exact ref17_3_190 d hem (Option.some.inj h).symm
  | _ + 115, hk, _ => omega

end

end PaperLib.PointConfiguration
