module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweDecomp
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M3

import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweSound

/-!
# Bokowski–Schewe `(17_4)` Stage-3 Refutation Shard `S15`

Leaf-witnessed Stage-3 backtrack refutations (`checkM17` / `checkM17Mask`) for `(17_4)`.
-/

namespace PaperLib.PointConfiguration

public section

private def wits17_6_62 : List ℕ :=
  [2, 2, 2, 2, 2, 6, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 4, 2, 2, 6, 2, 4, 6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 6, 4, 4, 2, 2, 2, 2, 6, 2, 2, 4, 2, 4]

private theorem ref17_6_62 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 6, 11, 8, 1, 4, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_6_62) (by decide)

private def wits17_6_63 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_63 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 6, 11, 8, 1, 4, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_6_63) (by decide)

private def wits17_6_64 : List ℕ :=
  [2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_64 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 6, 11, 8, 4, 4, 1, 2, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_64) (by decide)

private def wits17_6_65 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 10, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 4, 4, 2, 2, 2, 4, 2, 2, 2, 4, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 4, 4, 4, 2, 2, 2, 2, 2]

private theorem ref17_6_65 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 6, 11, 8, 4, 4, 1, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_65) (by decide)

private def wits17_6_66 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 0x1e55012123867340485b5821f, 2, 2, 2, 6, 2, 2,
   2, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_66 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 6, 11, 8, 4, 4, 2, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_66) (by decide)

private def wits17_6_67 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 4, 6, 2, 2, 6, 2, 2, 2, 2, 2, 6, 2, 2, 4, 8, 2, 2, 2, 2, 2, 4, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 6, 6, 4, 2, 2, 2, 2, 6, 2, 4, 2, 2, 2]

private theorem ref17_6_67 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 6, 11, 8, 4, 8, 1, 2, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_67) (by decide)

private def wits17_6_68 : List ℕ :=
  [2, 2, 2, 2, 6, 6, 4, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 4, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_68 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 6, 11, 8, 4, 8, 1, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_68) (by decide)

private def wits17_6_69 : List ℕ :=
  [2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 16, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2]

private theorem ref17_6_69 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 6, 11, 8, 4, 8, 2, 4, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_6_69) (by decide)

private def wits17_6_70 : List ℕ :=
  [2, 2, 2, 2, 4, 2, 2, 0x16e3a1af290c1131434820017, 2, 2, 2, 2, 10, 2, 2, 4, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 6, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   6, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_70 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 7, 2, 2, 8, 4, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_6_70) (by decide)

private def wits17_6_71 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_71 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 7, 2, 2, 8, 8, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_6_71) (by decide)

private def wits17_6_72 : List ℕ :=
  [2, 2, 2, 12, 2, 2, 2, 4, 2, 2, 4, 2, 14, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 4, 2, 2, 2, 6, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 6, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 0xc3005422216983cad61dc025, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_72 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 7, 2, 4, 8, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_6_72) (by decide)

private def wits17_6_73 : List ℕ :=
  [2, 2, 10, 4, 2, 4, 2, 8, 2, 4, 8, 2, 2, 2, 2, 6, 2, 2, 2, 2, 6, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 12, 4, 2, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2, 2, 2, 2, 6, 2, 2, 2, 2, 8,
   2, 6, 2, 2, 2, 10, 2, 4, 4, 2, 2, 2, 2, 4, 2, 2, 2, 10, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_73 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 7, 2, 4, 8, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_6_73) (by decide)

private def wits17_6_74 : List ℕ :=
  [2, 2, 2, 8, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 12, 2,
   2, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_74 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 7, 2, 4, 8, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_6_74) (by decide)

private def wits17_6_75 : List ℕ :=
  [2, 2, 2, 4, 2, 2, 4, 2, 2, 2, 2, 4, 2, 2, 4, 2]

private theorem ref17_6_75 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 7, 2, 8, 8, 2, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_6_75) (by decide)

private def wits17_6_76 : List ℕ :=
  [2, 2, 2, 6, 2, 2, 8, 2, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2]

private theorem ref17_6_76 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 7, 2, 8, 8, 4, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_6_76) (by decide)

private def wits17_6_77 : List ℕ :=
  [0xc11810449e0f128ae635621d, 2, 4, 4, 4, 2, 2, 2, 4, 6, 2]

private theorem ref17_6_77 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 7, 8, 2, 8, 2, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_6_77) (by decide)

private def wits17_6_78 : List ℕ :=
  [2, 2, 2, 2, 4, 2, 2, 0xab6b20a185e9389c0320821d, 18, 2, 4, 8, 2, 4, 2, 2, 4, 4, 2, 2, 2, 4, 2,
   0xad5b15008ce27a5c0311021d, 12, 4, 2, 2, 2, 4, 2, 2, 2]

private theorem ref17_6_78 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 7, 8, 2, 8, 4, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_6_78) (by decide)

private def wits17_6_79 : List ℕ :=
  [4, 6, 2, 2, 6, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 6, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 4, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_79 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 7, 8, 4, 8, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_6_79) (by decide)

private def wits17_6_80 : List ℕ :=
  [2]

private theorem ref17_6_80 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 14, 1, 2, 2, 4, 4, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_6_80) (by decide)

private def wits17_6_81 : List ℕ :=
  [2, 2, 2, 2, 2]

private theorem ref17_6_81 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 14, 1, 2, 2, 4, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_6_81) (by decide)

private def wits17_6_82 : List ℕ :=
  [2, 2]

private theorem ref17_6_82 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 14, 1, 2, 2, 8, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_6_82) (by decide)

private def wits17_6_83 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_83 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 14, 1, 2, 4, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_6_83) (by decide)

private def wits17_6_84 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_84 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 14, 1, 2, 4, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_6_84) (by decide)

private def wits17_6_85 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_85 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 14, 1, 2, 4, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 1) (F3 := 2)
    (wits := wits17_6_85) (by decide)

private def wits17_6_86 : List ℕ :=
  [2]

private theorem ref17_6_86 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 14, 1, 4, 4, 8, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_6_86) (by decide)

private def wits17_6_87 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_87 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 14, 1, 4, 8, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_6_87) (by decide)

private def wits17_6_88 : List ℕ :=
  [2, 2, 2, 2, 2, 2]

private theorem ref17_6_88 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 14, 2, 1, 2, 4, 4, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_6_88) (by decide)

private def wits17_6_89 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_89 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 14, 2, 1, 2, 4, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_6_89) (by decide)

private def wits17_6_90 : List ℕ :=
  [2, 2, 2, 2]

private theorem ref17_6_90 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 14, 2, 1, 2, 8, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_6_90) (by decide)

private def wits17_6_91 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 4]

private theorem ref17_6_91 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 14, 2, 1, 4, 2, 4, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 2) (F3 := 1)
    (wits := wits17_6_91) (by decide)

private def wits17_6_92 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_92 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 14, 2, 1, 4, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_92) (by decide)

private def wits17_6_93 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_93 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 14, 2, 1, 4, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 3) (F3 := 1)
    (wits := wits17_6_93) (by decide)

private def wits17_6_94 : List ℕ :=
  [2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_94 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 14, 2, 1, 4, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_6_94) (by decide)

private def wits17_6_95 : List ℕ :=
  [2, 2, 2, 4, 2, 2, 2, 2, 2]

private theorem ref17_6_95 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 14, 2, 2, 4, 1, 4, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_95) (by decide)

private def wits17_6_96 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_96 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 14, 2, 2, 4, 1, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_6_96) (by decide)

private def wits17_6_97 : List ℕ :=
  [4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2]

private theorem ref17_6_97 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 14, 2, 2, 4, 4, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_6_97) (by decide)

private def wits17_6_98 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2]

private theorem ref17_6_98 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 14, 2, 2, 4, 8, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_6_98) (by decide)

private def wits17_6_99 : List ℕ :=
  [4, 2, 2, 2, 2]

private theorem ref17_6_99 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 14, 2, 4, 4, 1, 2, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_99) (by decide)

private def wits17_6_100 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_100 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 14, 2, 4, 4, 1, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_6_100) (by decide)

private def wits17_6_101 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_101 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 14, 2, 4, 4, 2, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_6_101) (by decide)

private def wits17_6_102 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_102 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 14, 2, 4, 4, 8, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_6_102) (by decide)

private def wits17_6_103 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_103 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 14, 2, 4, 8, 1, 2, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_103) (by decide)

private def wits17_6_104 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2]

private theorem ref17_6_104 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 14, 2, 4, 8, 1, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_6_104) (by decide)

private def wits17_6_105 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_105 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 9, 14, 2, 4, 8, 1, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_6_105) (by decide)

private def wits17_6_106 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2,
   22, 2, 2, 2, 2, 4, 2, 2, 2, 10, 2, 2, 2, 2, 2, 2, 10, 2, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 8, 2, 2, 2, 2, 10, 2, 2, 2, 2, 2, 2, 0x20f7358b52507314831040001, 2, 2, 12]

private theorem ref17_6_106 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 1, 2, 8, 4, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_6_106) (by decide)

private def wits17_6_107 : List ℕ :=
  [4, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_107 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 1, 2, 8, 8, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_107) (by decide)

private def wits17_6_108 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 6, 2,
   2, 2, 2, 4, 2, 2, 2, 10, 6, 2, 2, 6, 2, 2, 2, 2, 2, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 6, 2, 10, 2, 6, 2, 2, 2, 2, 6, 4, 6, 2, 2, 2, 2]

private theorem ref17_6_108 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 1, 4, 8, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_6_108) (by decide)

private def wits17_6_109 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 8, 2, 2, 2, 8, 6, 2, 2, 2, 2, 2, 0x1466a5cf3806c41562240221d,
   0x1c2324e50c06a03d0b2358017, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 10, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 10, 10, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 10, 2, 2, 2, 2, 8, 2, 2, 2, 2, 2]

private theorem ref17_6_109 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 1, 4, 8, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_6_109) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `6`, slice `2` (`[62, 110)`). -/
theorem ref17_S15_t6 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T6)
    (hpm : List.ofFn d.pm ∈ (canonMs17T6.drop 62).take 48) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, ((show ((canonMs17T6.drop 62).take 48).length = 48 from rfl) ▸
      (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_6_62 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_6_63 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_6_64 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_6_65 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_6_66 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_6_67 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_6_68 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_6_69 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_6_70 d hem (Option.some.inj h).symm
  | 9, _, h => exact ref17_6_71 d hem (Option.some.inj h).symm
  | 10, _, h => exact ref17_6_72 d hem (Option.some.inj h).symm
  | 11, _, h => exact ref17_6_73 d hem (Option.some.inj h).symm
  | 12, _, h => exact ref17_6_74 d hem (Option.some.inj h).symm
  | 13, _, h => exact ref17_6_75 d hem (Option.some.inj h).symm
  | 14, _, h => exact ref17_6_76 d hem (Option.some.inj h).symm
  | 15, _, h => exact ref17_6_77 d hem (Option.some.inj h).symm
  | 16, _, h => exact ref17_6_78 d hem (Option.some.inj h).symm
  | 17, _, h => exact ref17_6_79 d hem (Option.some.inj h).symm
  | 18, _, h => exact ref17_6_80 d hem (Option.some.inj h).symm
  | 19, _, h => exact ref17_6_81 d hem (Option.some.inj h).symm
  | 20, _, h => exact ref17_6_82 d hem (Option.some.inj h).symm
  | 21, _, h => exact ref17_6_83 d hem (Option.some.inj h).symm
  | 22, _, h => exact ref17_6_84 d hem (Option.some.inj h).symm
  | 23, _, h => exact ref17_6_85 d hem (Option.some.inj h).symm
  | 24, _, h => exact ref17_6_86 d hem (Option.some.inj h).symm
  | 25, _, h => exact ref17_6_87 d hem (Option.some.inj h).symm
  | 26, _, h => exact ref17_6_88 d hem (Option.some.inj h).symm
  | 27, _, h => exact ref17_6_89 d hem (Option.some.inj h).symm
  | 28, _, h => exact ref17_6_90 d hem (Option.some.inj h).symm
  | 29, _, h => exact ref17_6_91 d hem (Option.some.inj h).symm
  | 30, _, h => exact ref17_6_92 d hem (Option.some.inj h).symm
  | 31, _, h => exact ref17_6_93 d hem (Option.some.inj h).symm
  | 32, _, h => exact ref17_6_94 d hem (Option.some.inj h).symm
  | 33, _, h => exact ref17_6_95 d hem (Option.some.inj h).symm
  | 34, _, h => exact ref17_6_96 d hem (Option.some.inj h).symm
  | 35, _, h => exact ref17_6_97 d hem (Option.some.inj h).symm
  | 36, _, h => exact ref17_6_98 d hem (Option.some.inj h).symm
  | 37, _, h => exact ref17_6_99 d hem (Option.some.inj h).symm
  | 38, _, h => exact ref17_6_100 d hem (Option.some.inj h).symm
  | 39, _, h => exact ref17_6_101 d hem (Option.some.inj h).symm
  | 40, _, h => exact ref17_6_102 d hem (Option.some.inj h).symm
  | 41, _, h => exact ref17_6_103 d hem (Option.some.inj h).symm
  | 42, _, h => exact ref17_6_104 d hem (Option.some.inj h).symm
  | 43, _, h => exact ref17_6_105 d hem (Option.some.inj h).symm
  | 44, _, h => exact ref17_6_106 d hem (Option.some.inj h).symm
  | 45, _, h => exact ref17_6_107 d hem (Option.some.inj h).symm
  | 46, _, h => exact ref17_6_108 d hem (Option.some.inj h).symm
  | 47, _, h => exact ref17_6_109 d hem (Option.some.inj h).symm
  | _ + 48, hk, _ => omega

end

end PaperLib.PointConfiguration
