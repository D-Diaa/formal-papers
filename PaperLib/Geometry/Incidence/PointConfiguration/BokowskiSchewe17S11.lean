module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweDecomp
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M3

import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweSound

/-!
# Bokowski–Schewe `(17_4)` Stage-3 Refutation Shard `S11`

Leaf-witnessed Stage-3 backtrack refutations (`checkM17` / `checkM17Mask`) for `(17_4)`.
-/

namespace PaperLib.PointConfiguration

public section

private def wits17_4_75 : List ℕ :=
  [2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_75 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 3, 12, 4, 8, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_75) (by decide)

private def wits17_4_76 : List ℕ :=
  [2, 2, 2, 2]

private theorem ref17_4_76 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 3, 12, 8, 8, 2, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_76) (by decide)

private def wits17_4_77 : List ℕ :=
  [2, 2, 2, 2, 4, 6, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_77 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 3, 12, 8, 8, 4, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_77) (by decide)

private def wits17_4_78 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_78 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 5, 10, 2, 8, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_78) (by decide)

private def wits17_4_79 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_79 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 5, 10, 2, 8, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_79) (by decide)

private def wits17_4_80 : List ℕ :=
  [2, 2, 2, 2]

private theorem ref17_4_80 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 5, 10, 4, 8, 2, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_80) (by decide)

private def wits17_4_81 : List ℕ :=
  [2, 2, 2, 4, 6, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_81 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 5, 10, 4, 8, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_4_81) (by decide)

private def wits17_4_82 : List ℕ :=
  [2, 2, 2, 4, 2]

private theorem ref17_4_82 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 5, 10, 8, 8, 2, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_82) (by decide)

private def wits17_4_83 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 4, 2, 2, 2]

private theorem ref17_4_83 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 5, 10, 8, 8, 4, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_83) (by decide)

private def wits17_4_84 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 4, 4, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_84 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 6, 9, 2, 8, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_4_84) (by decide)

private def wits17_4_85 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_85 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 6, 9, 2, 8, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_85) (by decide)

private def wits17_4_86 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2]

private theorem ref17_4_86 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 6, 9, 4, 8, 2, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_86) (by decide)

private def wits17_4_87 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_87 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 6, 9, 4, 8, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_87) (by decide)

private def wits17_4_88 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 4, 2]

private theorem ref17_4_88 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 6, 9, 8, 8, 2, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_88) (by decide)

private def wits17_4_89 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 2, 4, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_89 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 6, 9, 8, 8, 4, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_89) (by decide)

private def wits17_4_90 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_90 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 6, 10, 4, 8, 8, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_90) (by decide)

private def wits17_4_91 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 4, 2, 4, 4, 2, 2, 2, 2, 2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_91 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 6, 10, 8, 8, 4, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_4_91) (by decide)

private def wits17_4_92 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_92 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 6, 12, 2, 8, 8, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_4_92) (by decide)

private def wits17_4_93 : List ℕ :=
  [2, 2, 2, 2, 8, 2, 2, 2]

private theorem ref17_4_93 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 6, 12, 8, 8, 2, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_93) (by decide)

private def wits17_4_94 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_94 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 10, 2, 4, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_94) (by decide)

private def wits17_4_95 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_95 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 10, 2, 4, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_95) (by decide)

private def wits17_4_96 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 4, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_96 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 10, 2, 8, 4, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_96) (by decide)

private def wits17_4_97 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_97 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 10, 4, 2, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_97) (by decide)

private def wits17_4_98 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_98 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 10, 4, 2, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_98) (by decide)

private def wits17_4_99 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_99 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 10, 4, 4, 2, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_99) (by decide)

private def wits17_4_100 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_100 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 10, 4, 4, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_4_100) (by decide)

private def wits17_4_101 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_101 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 10, 4, 8, 2, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_101) (by decide)

private def wits17_4_102 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_102 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 10, 4, 8, 4, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_4_102) (by decide)

private def wits17_4_103 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_103 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 10, 8, 2, 4, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_103) (by decide)

private def wits17_4_104 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_104 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 10, 8, 4, 2, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_104) (by decide)

private def wits17_4_105 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_105 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 10, 8, 4, 4, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_105) (by decide)

private def wits17_4_106 : List ℕ :=
  [2, 2, 4, 4, 2, 2, 2, 2, 2, 4, 2, 2]

private theorem ref17_4_106 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 12, 2, 4, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_4_106) (by decide)

private def wits17_4_107 : List ℕ :=
  [2, 2, 2, 4, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_107 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 12, 2, 8, 4, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_4_107) (by decide)

private def wits17_4_108 : List ℕ :=
  [2, 2, 2, 4, 4, 2, 2, 2, 4, 2, 2]

private theorem ref17_4_108 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 12, 4, 2, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_108) (by decide)

private def wits17_4_109 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_109 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 12, 4, 8, 2, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_109) (by decide)

private def wits17_4_110 : List ℕ :=
  [2, 2, 4, 2, 2, 2]

private theorem ref17_4_110 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 12, 8, 2, 4, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_110) (by decide)

private def wits17_4_111 : List ℕ :=
  [2]

private theorem ref17_4_111 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 9, 12, 8, 4, 2, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_111) (by decide)

private def wits17_4_112 : List ℕ :=
  [2, 2, 2, 4, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_112 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 10, 10, 4, 4, 8, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_4_112) (by decide)

private def wits17_4_113 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2]

private theorem ref17_4_113 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 10, 10, 8, 4, 4, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_113) (by decide)

private def wits17_4_114 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 2, 2]

private theorem ref17_4_114 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 10, 12, 2, 4, 8, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_114) (by decide)

private def wits17_4_115 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_115 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 10, 12, 2, 8, 4, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_115) (by decide)

private def wits17_4_116 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 2, 4, 2, 2, 2]

private theorem ref17_4_116 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 10, 12, 4, 2, 8, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_116) (by decide)

private def wits17_4_117 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_117 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 10, 12, 4, 8, 2, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_117) (by decide)

private def wits17_4_118 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_118 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 10, 12, 8, 2, 4, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_118) (by decide)

private def wits17_4_119 : List ℕ :=
  [2]

private theorem ref17_4_119 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 10, 12, 8, 4, 2, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_119) (by decide)

private def wits17_4_120 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_120 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 5, 6, 9, 8, 2, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_120) (by decide)

private def wits17_4_121 : List ℕ :=
  [2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_121 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 5, 6, 9, 8, 2, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_121) (by decide)

private def wits17_4_122 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_122 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 5, 6, 9, 8, 4, 2, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_122) (by decide)

private def wits17_4_123 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_123 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 5, 6, 9, 8, 4, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_123) (by decide)

private def wits17_4_124 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_124 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 5, 6, 9, 8, 8, 2, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_124) (by decide)

private def wits17_4_125 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2]

private theorem ref17_4_125 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 5, 6, 9, 8, 8, 4, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_125) (by decide)

private def wits17_4_126 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4]

private theorem ref17_4_126 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 5, 6, 10, 8, 1, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_4_126) (by decide)

private def wits17_4_127 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 4, 2, 2]

private theorem ref17_4_127 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 5, 6, 10, 8, 1, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_4_127) (by decide)

private def wits17_4_128 : List ℕ :=
  [2, 2, 4]

private theorem ref17_4_128 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 5, 6, 10, 8, 4, 1, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_4_128) (by decide)

private def wits17_4_129 : List ℕ :=
  [2, 2]

private theorem ref17_4_129 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 5, 6, 10, 8, 4, 8, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_129) (by decide)

private def wits17_4_130 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 4, 2]

private theorem ref17_4_130 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 5, 6, 10, 8, 8, 1, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_4_130) (by decide)

private def wits17_4_131 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_131 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 5, 6, 10, 8, 8, 4, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_4_131) (by decide)

private def wits17_4_132 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_132 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 5, 9, 10, 8, 2, 4, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_4_132) (by decide)

private def wits17_4_133 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_133 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 5, 9, 10, 8, 4, 2, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 0) (F3 := 3)
    (wits := wits17_4_133) (by decide)

private def wits17_4_134 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_134 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 5, 9, 10, 8, 4, 4, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_4_134) (by decide)

private def wits17_4_135 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 6, 4, 2, 2, 2, 2, 2, 2, 2, 6, 6, 4, 2, 2, 2, 6,
   4, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 4, 4, 2, 2, 2, 6, 4, 6, 2, 6, 6,
   4, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_135 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 3, 3, 4, 4, 8, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_4_135) (by decide)

private def wits17_4_136 : List ℕ :=
  [2, 2, 2, 6, 6, 4, 6, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 4, 4, 4, 2, 2, 2, 4, 6, 4, 6, 6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 6, 6, 4, 2, 2, 2, 4, 6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 2, 6, 4, 4, 2, 2, 2, 6, 6, 4, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 2]

private theorem ref17_4_136 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 3, 3, 4, 8, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_4_136) (by decide)

private def wits17_4_137 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 4, 2, 6, 2, 2, 2, 2, 4, 4, 4, 2, 4, 2, 2]

private theorem ref17_4_137 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 3, 5, 2, 4, 8, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_4_137) (by decide)

private def wits17_4_138 : List ℕ :=
  [2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_138 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 3, 5, 2, 8, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_4_138) (by decide)

private def wits17_4_139 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_139 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 3, 5, 2, 8, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_139) (by decide)

private def wits17_4_140 : List ℕ :=
  [2, 2, 4, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 4, 2, 2, 0x20f7358b52507314831040537, 6, 4, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2]

private theorem ref17_4_140 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 3, 5, 4, 8, 2, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_140) (by decide)

private def wits17_4_141 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 4, 4, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2,
   2, 2, 2, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_141 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 3, 5, 4, 8, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_141) (by decide)

private def wits17_4_142 : List ℕ :=
  [2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 2, 4, 2, 2, 2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   4, 6, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_142 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 3, 5, 8, 8, 2, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_142) (by decide)

private def wits17_4_143 : List ℕ :=
  [4, 4, 4, 2, 2, 4, 2, 4]

private theorem ref17_4_143 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 3, 12, 1, 2, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_4_143) (by decide)

private def wits17_4_144 : List ℕ :=
  [6, 2, 2, 2, 2, 4, 4, 2, 4, 2, 4, 4, 2, 4]

private theorem ref17_4_144 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 3, 12, 1, 4, 2, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_4_144) (by decide)

private def wits17_4_145 : List ℕ :=
  [2, 2, 4, 4, 2, 6, 2, 2, 2, 2, 6, 2, 2, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_145 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 3, 12, 4, 8, 1, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_4_145) (by decide)

private def wits17_4_146 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2]

private theorem ref17_4_146 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 6, 1, 2, 8, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_4_146) (by decide)

private def wits17_4_147 : List ℕ :=
  [2, 2, 4, 2, 4, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_147 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 6, 1, 8, 2, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_4_147) (by decide)

private def wits17_4_148 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2,
   2, 2]

private theorem ref17_4_148 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 6, 1, 8, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 2) (F3 := 1)
    (wits := wits17_4_148) (by decide)

private def wits17_4_149 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_149 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 6, 8, 1, 2, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_4_149) (by decide)

private def wits17_4_150 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_150 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 6, 8, 1, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_4_150) (by decide)

private def wits17_4_151 : List ℕ :=
  [4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_151 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 6, 8, 2, 1, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_4_151) (by decide)

private def wits17_4_152 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_152 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 6, 8, 2, 8, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_4_152) (by decide)

private def wits17_4_153 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2]

private theorem ref17_4_153 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 9, 2, 4, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_4_153) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `4`, slice `1` (`[75, 154)`). -/
theorem ref17_S11_t4 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T4)
    (hpm : List.ofFn d.pm ∈ (canonMs17T4.drop 75).take 79) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k,
    ((show ((canonMs17T4.drop 75).take 79).length = 79 from rfl) ▸
      (List.getElem?_eq_some_iff.mp hk_eq).1),
    hk_eq with
  | 0, _, h => exact ref17_4_75 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_4_76 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_4_77 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_4_78 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_4_79 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_4_80 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_4_81 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_4_82 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_4_83 d hem (Option.some.inj h).symm
  | 9, _, h => exact ref17_4_84 d hem (Option.some.inj h).symm
  | 10, _, h => exact ref17_4_85 d hem (Option.some.inj h).symm
  | 11, _, h => exact ref17_4_86 d hem (Option.some.inj h).symm
  | 12, _, h => exact ref17_4_87 d hem (Option.some.inj h).symm
  | 13, _, h => exact ref17_4_88 d hem (Option.some.inj h).symm
  | 14, _, h => exact ref17_4_89 d hem (Option.some.inj h).symm
  | 15, _, h => exact ref17_4_90 d hem (Option.some.inj h).symm
  | 16, _, h => exact ref17_4_91 d hem (Option.some.inj h).symm
  | 17, _, h => exact ref17_4_92 d hem (Option.some.inj h).symm
  | 18, _, h => exact ref17_4_93 d hem (Option.some.inj h).symm
  | 19, _, h => exact ref17_4_94 d hem (Option.some.inj h).symm
  | 20, _, h => exact ref17_4_95 d hem (Option.some.inj h).symm
  | 21, _, h => exact ref17_4_96 d hem (Option.some.inj h).symm
  | 22, _, h => exact ref17_4_97 d hem (Option.some.inj h).symm
  | 23, _, h => exact ref17_4_98 d hem (Option.some.inj h).symm
  | 24, _, h => exact ref17_4_99 d hem (Option.some.inj h).symm
  | 25, _, h => exact ref17_4_100 d hem (Option.some.inj h).symm
  | 26, _, h => exact ref17_4_101 d hem (Option.some.inj h).symm
  | 27, _, h => exact ref17_4_102 d hem (Option.some.inj h).symm
  | 28, _, h => exact ref17_4_103 d hem (Option.some.inj h).symm
  | 29, _, h => exact ref17_4_104 d hem (Option.some.inj h).symm
  | 30, _, h => exact ref17_4_105 d hem (Option.some.inj h).symm
  | 31, _, h => exact ref17_4_106 d hem (Option.some.inj h).symm
  | 32, _, h => exact ref17_4_107 d hem (Option.some.inj h).symm
  | 33, _, h => exact ref17_4_108 d hem (Option.some.inj h).symm
  | 34, _, h => exact ref17_4_109 d hem (Option.some.inj h).symm
  | 35, _, h => exact ref17_4_110 d hem (Option.some.inj h).symm
  | 36, _, h => exact ref17_4_111 d hem (Option.some.inj h).symm
  | 37, _, h => exact ref17_4_112 d hem (Option.some.inj h).symm
  | 38, _, h => exact ref17_4_113 d hem (Option.some.inj h).symm
  | 39, _, h => exact ref17_4_114 d hem (Option.some.inj h).symm
  | 40, _, h => exact ref17_4_115 d hem (Option.some.inj h).symm
  | 41, _, h => exact ref17_4_116 d hem (Option.some.inj h).symm
  | 42, _, h => exact ref17_4_117 d hem (Option.some.inj h).symm
  | 43, _, h => exact ref17_4_118 d hem (Option.some.inj h).symm
  | 44, _, h => exact ref17_4_119 d hem (Option.some.inj h).symm
  | 45, _, h => exact ref17_4_120 d hem (Option.some.inj h).symm
  | 46, _, h => exact ref17_4_121 d hem (Option.some.inj h).symm
  | 47, _, h => exact ref17_4_122 d hem (Option.some.inj h).symm
  | 48, _, h => exact ref17_4_123 d hem (Option.some.inj h).symm
  | 49, _, h => exact ref17_4_124 d hem (Option.some.inj h).symm
  | 50, _, h => exact ref17_4_125 d hem (Option.some.inj h).symm
  | 51, _, h => exact ref17_4_126 d hem (Option.some.inj h).symm
  | 52, _, h => exact ref17_4_127 d hem (Option.some.inj h).symm
  | 53, _, h => exact ref17_4_128 d hem (Option.some.inj h).symm
  | 54, _, h => exact ref17_4_129 d hem (Option.some.inj h).symm
  | 55, _, h => exact ref17_4_130 d hem (Option.some.inj h).symm
  | 56, _, h => exact ref17_4_131 d hem (Option.some.inj h).symm
  | 57, _, h => exact ref17_4_132 d hem (Option.some.inj h).symm
  | 58, _, h => exact ref17_4_133 d hem (Option.some.inj h).symm
  | 59, _, h => exact ref17_4_134 d hem (Option.some.inj h).symm
  | 60, _, h => exact ref17_4_135 d hem (Option.some.inj h).symm
  | 61, _, h => exact ref17_4_136 d hem (Option.some.inj h).symm
  | 62, _, h => exact ref17_4_137 d hem (Option.some.inj h).symm
  | 63, _, h => exact ref17_4_138 d hem (Option.some.inj h).symm
  | 64, _, h => exact ref17_4_139 d hem (Option.some.inj h).symm
  | 65, _, h => exact ref17_4_140 d hem (Option.some.inj h).symm
  | 66, _, h => exact ref17_4_141 d hem (Option.some.inj h).symm
  | 67, _, h => exact ref17_4_142 d hem (Option.some.inj h).symm
  | 68, _, h => exact ref17_4_143 d hem (Option.some.inj h).symm
  | 69, _, h => exact ref17_4_144 d hem (Option.some.inj h).symm
  | 70, _, h => exact ref17_4_145 d hem (Option.some.inj h).symm
  | 71, _, h => exact ref17_4_146 d hem (Option.some.inj h).symm
  | 72, _, h => exact ref17_4_147 d hem (Option.some.inj h).symm
  | 73, _, h => exact ref17_4_148 d hem (Option.some.inj h).symm
  | 74, _, h => exact ref17_4_149 d hem (Option.some.inj h).symm
  | 75, _, h => exact ref17_4_150 d hem (Option.some.inj h).symm
  | 76, _, h => exact ref17_4_151 d hem (Option.some.inj h).symm
  | 77, _, h => exact ref17_4_152 d hem (Option.some.inj h).symm
  | 78, _, h => exact ref17_4_153 d hem (Option.some.inj h).symm
  | _ + 79, hk, _ => omega

end

end PaperLib.PointConfiguration
