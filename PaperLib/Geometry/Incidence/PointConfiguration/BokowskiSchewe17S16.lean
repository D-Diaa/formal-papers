module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweDecomp
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M3

import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweSound

/-!
# Bokowski–Schewe `(17_4)` Stage-3 Refutation Shard `S16`

Leaf-witnessed Stage-3 backtrack refutations (`checkM17` / `checkM17Mask`) for `(17_4)`.
-/

namespace PaperLib.PointConfiguration

public section

private def wits17_6_110 : List ℕ :=
  [6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2, 2]

private theorem ref17_6_110 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 1, 4, 8, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_6_110) (by decide)

private def wits17_6_111 : List ℕ :=
  [2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2]

private theorem ref17_6_111 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 1, 8, 8, 2, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_6_111) (by decide)

private def wits17_6_112 : List ℕ :=
  [2, 2, 2, 8, 2, 2, 0xac7290d30de982c4101c8017, 2, 2, 2, 2, 8, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 6, 2, 2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 4]

private theorem ref17_6_112 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 1, 8, 8, 4, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_6_112) (by decide)

private def wits17_6_113 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 4, 0x1a7299c84a843091f00316017, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 12, 4, 2, 2, 4, 2, 2, 2, 4, 2, 4, 2, 4, 4, 2, 6, 4, 2, 2, 2, 4, 30, 10, 4, 2, 2, 4]

private theorem ref17_6_113 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 2, 1, 8, 4, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_113) (by decide)

private def wits17_6_114 : List ℕ :=
  [4, 2, 2, 4, 2, 2, 4, 4, 4, 4, 2, 2, 4, 4]

private theorem ref17_6_114 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 2, 1, 8, 8, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_6_114) (by decide)

private def wits17_6_115 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 4, 2, 2,
   28, 2, 6, 4, 4, 2, 2, 2, 8, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 6, 6, 2, 2, 2, 2, 4, 4, 4]

private theorem ref17_6_115 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 2, 4, 8, 1, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_115) (by decide)

private def wits17_6_116 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 4, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4]

private theorem ref17_6_116 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 2, 4, 8, 4, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_116) (by decide)

private def wits17_6_117 : List ℕ :=
  [4, 6, 4, 2, 4, 2, 2, 4, 10, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2,
   6, 2]

private theorem ref17_6_117 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 2, 4, 8, 8, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_117) (by decide)

private def wits17_6_118 : List ℕ :=
  [2, 2, 4, 6, 2, 2, 4, 2, 8, 4, 2, 4, 4, 4, 2, 2, 2, 2, 4, 2, 4, 4, 4]

private theorem ref17_6_118 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 2, 8, 8, 1, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_118) (by decide)

private def wits17_6_119 : List ℕ :=
  [0x149801e35b88c104c83b4a017, 12, 2, 2, 4, 4, 4, 2, 26, 2, 2, 4, 4, 10, 2, 2, 4, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 8, 2, 2, 4, 4, 4, 4, 4, 2, 2, 4, 2, 2, 2, 4, 4, 2, 2]

private theorem ref17_6_119 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 2, 8, 8, 4, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_119) (by decide)

private def wits17_6_120 : List ℕ :=
  [8, 2, 4, 8, 2, 2, 4, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 4, 6, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 4, 2, 4, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 10, 4, 2, 2, 6, 2, 2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2,
   2, 2, 2, 2, 2, 2, 4]

private theorem ref17_6_120 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 4, 1, 8, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_6_120) (by decide)

private def wits17_6_121 : List ℕ :=
  [2, 2, 2, 2, 6, 4, 2, 4, 4, 2, 8, 2, 2, 4, 4, 4, 4, 2, 4, 6, 2, 2, 2, 6, 2, 2, 4, 4, 4, 4, 6,
   4, 6, 2, 4, 6, 2, 4, 2, 4, 2, 2, 2, 4, 2, 4, 4, 2, 10, 6, 2, 4, 4, 8,
   0x1e938406140882b96c1b54017, 2, 4, 2, 2, 2, 4, 2, 2, 4, 2, 4, 4, 4]

private theorem ref17_6_121 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 4, 1, 8, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_121) (by decide)

private def wits17_6_122 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 4, 2, 4, 4, 4, 4, 4, 2, 4, 2, 2, 2, 4, 2, 2]

private theorem ref17_6_122 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 4, 1, 8, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_6_122) (by decide)

private def wits17_6_123 : List ℕ :=
  [2, 4, 4, 2, 6, 4, 4, 8, 8, 6, 2, 2, 2, 2, 6, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 10, 2, 2, 2, 16, 4, 4, 2, 2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 8, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 6, 6, 2, 2,
   2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 10, 2, 10, 2, 6, 2]

private theorem ref17_6_123 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 4, 2, 8, 1, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_6_123) (by decide)

private def wits17_6_124 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 4, 2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 10, 2, 2, 2, 2, 0x14969dee4148b30181140621b, 2, 2,
   0xa2c041625a35bc87720c21d, 2, 4, 2, 2, 2, 2, 2, 4, 2, 6, 4, 2, 2, 2, 2, 4, 6, 4, 4, 2, 2,
   0x88634ab7095079c693002017, 2, 2, 2, 2, 4, 2, 12, 2, 2, 2, 4, 4, 2, 4, 2, 2, 2, 2, 4, 2, 4, 2]

private theorem ref17_6_124 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 4, 2, 8, 4, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_6_124) (by decide)

private def wits17_6_125 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 4, 2,
   2, 2, 2]

private theorem ref17_6_125 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 4, 2, 8, 8, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_125) (by decide)

private def wits17_6_126 : List ℕ :=
  [2, 4, 2, 6, 4, 2, 4, 2, 2, 4, 2, 4, 2, 2, 4, 2, 2, 2, 2, 2, 4, 4, 2, 2, 2, 2, 2,
   0xc3004822ad4983d0d61dc21b, 6, 2, 2, 2, 2, 2, 8, 2, 4, 2, 6, 2, 6, 4, 2, 10, 8, 2, 2, 4, 2, 2,
   2, 2, 2, 10, 2, 4, 4, 6, 6, 4, 4, 4, 4, 4, 2, 4, 4]

private theorem ref17_6_126 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 4, 4, 8, 1, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_126) (by decide)

private def wits17_6_127 : List ℕ :=
  [4, 2, 2, 4, 2, 6, 2, 8, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 2, 2, 2, 2, 2, 4, 2, 2,
   8, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 4, 2, 4, 4, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_127 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 4, 4, 8, 2, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_6_127) (by decide)

private def wits17_6_128 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_128 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 4, 4, 8, 8, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_6_128) (by decide)

private def wits17_6_129 : List ℕ :=
  [2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 6, 8, 2, 2, 4, 4, 2, 4, 2, 4, 2, 2, 4, 4, 4, 2, 4, 2,
   2, 4, 2, 2, 2, 2, 2, 10, 2, 2, 4, 2, 6, 2, 4, 4]

private theorem ref17_6_129 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 4, 8, 8, 1, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_6_129) (by decide)

private def wits17_6_130 : List ℕ :=
  [2, 2, 4, 4, 2, 2, 2, 4, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 4, 2]

private theorem ref17_6_130 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 4, 8, 8, 2, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_6_130) (by decide)

private def wits17_6_131 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 10, 2, 2, 6, 2, 4, 2, 4, 2, 4, 4, 4, 2, 2]

private theorem ref17_6_131 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 4, 8, 8, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_6_131) (by decide)

private def wits17_6_132 : List ℕ :=
  [10, 0xad62e0a08ce47a1c0309221b, 2, 2, 2, 2, 2, 2, 4, 4, 8, 4, 2, 4, 4]

private theorem ref17_6_132 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 8, 1, 8, 2, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_132) (by decide)

private def wits17_6_133 : List ℕ :=
  [2, 2, 2, 6, 0x1a4418e972c2f0144a1b2021b, 4, 4, 6, 2, 2, 2, 6, 4, 2, 4, 6, 2, 4, 2, 2, 2, 2, 4]

private theorem ref17_6_133 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 8, 1, 8, 4, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_6_133) (by decide)

private def wits17_6_134 : List ℕ :=
  [10, 8, 2, 4, 2, 6, 2, 2, 4, 0x4c1c004485a55b9477990017]

private theorem ref17_6_134 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 8, 2, 8, 1, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_134) (by decide)

private def wits17_6_135 : List ℕ :=
  [2, 12, 10, 4, 2, 6, 2, 4, 4, 2, 2, 0x1a33a1267b04e0148a0ae021d, 2, 0xa2c023125a45bd86720e21b,
   4, 2, 2, 2, 4, 6, 2, 4, 4, 2, 2, 22, 4, 6, 2, 2, 2, 2, 4, 2, 2]

private theorem ref17_6_135 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 8, 2, 8, 4, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_6_135) (by decide)

private def wits17_6_136 : List ℕ :=
  [2, 2, 2, 2, 2, 8, 4, 4, 4, 6, 2, 2, 4, 2, 2, 2, 4, 6, 2, 2, 4]

private theorem ref17_6_136 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 8, 4, 8, 1, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_6_136) (by decide)

private def wits17_6_137 : List ℕ :=
  [2, 2, 2, 2, 4, 4, 2, 2, 4, 2, 0x1488002f5b44620d893b8a025, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2,
   2, 2, 2, 2, 2, 2, 6, 2, 6, 2, 2, 8, 4, 2, 2, 2, 2, 2, 6, 2, 2, 2, 2, 2]

private theorem ref17_6_137 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 8, 4, 8, 2, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_6_137) (by decide)

private def wits17_6_138 : List ℕ :=
  [6, 2, 2, 2, 2, 0xc3081225156783c8e621a017, 2, 2, 2, 2, 2, 6, 0x6b53590201c6415e23a42017, 2, 2,
   2, 2, 2, 2, 2, 4, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_138 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 7, 8, 4, 8, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_6_138) (by decide)

private def wits17_6_139 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2, 2, 2]

private theorem ref17_6_139 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 1, 2, 4, 2, 4, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_139) (by decide)

private def wits17_6_140 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 14, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_140 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 1, 2, 4, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_6_140) (by decide)

private def wits17_6_141 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 8, 8, 2, 2, 2, 4, 2, 2, 2, 10, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_141 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 1, 2, 8, 2, 4, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_141) (by decide)

private def wits17_6_142 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2,
   2, 2]

private theorem ref17_6_142 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 1, 2, 8, 2, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_6_142) (by decide)

private def wits17_6_143 : List ℕ :=
  [4, 2, 2, 2, 2, 2]

private theorem ref17_6_143 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 1, 4, 4, 2, 2, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_143) (by decide)

private def wits17_6_144 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 12, 2, 2]

private theorem ref17_6_144 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 1, 4, 4, 2, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_144) (by decide)

private def wits17_6_145 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 8, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 4, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2]

private theorem ref17_6_145 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 1, 4, 8, 2, 2, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_6_145) (by decide)

private def wits17_6_146 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_146 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 1, 4, 8, 2, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_6_146) (by decide)

private def wits17_6_147 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_147 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 1, 4, 8, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_6_147) (by decide)

private def wits17_6_148 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_148 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 1, 8, 8, 2, 2, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_6_148) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `6`, slice `3` (`[110, 149)`). -/
theorem ref17_S16_t6 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T6)
    (hpm : List.ofFn d.pm ∈ (canonMs17T6.drop 110).take 39) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, ((show ((canonMs17T6.drop 110).take 39).length = 39 from rfl) ▸
      (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_6_110 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_6_111 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_6_112 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_6_113 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_6_114 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_6_115 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_6_116 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_6_117 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_6_118 d hem (Option.some.inj h).symm
  | 9, _, h => exact ref17_6_119 d hem (Option.some.inj h).symm
  | 10, _, h => exact ref17_6_120 d hem (Option.some.inj h).symm
  | 11, _, h => exact ref17_6_121 d hem (Option.some.inj h).symm
  | 12, _, h => exact ref17_6_122 d hem (Option.some.inj h).symm
  | 13, _, h => exact ref17_6_123 d hem (Option.some.inj h).symm
  | 14, _, h => exact ref17_6_124 d hem (Option.some.inj h).symm
  | 15, _, h => exact ref17_6_125 d hem (Option.some.inj h).symm
  | 16, _, h => exact ref17_6_126 d hem (Option.some.inj h).symm
  | 17, _, h => exact ref17_6_127 d hem (Option.some.inj h).symm
  | 18, _, h => exact ref17_6_128 d hem (Option.some.inj h).symm
  | 19, _, h => exact ref17_6_129 d hem (Option.some.inj h).symm
  | 20, _, h => exact ref17_6_130 d hem (Option.some.inj h).symm
  | 21, _, h => exact ref17_6_131 d hem (Option.some.inj h).symm
  | 22, _, h => exact ref17_6_132 d hem (Option.some.inj h).symm
  | 23, _, h => exact ref17_6_133 d hem (Option.some.inj h).symm
  | 24, _, h => exact ref17_6_134 d hem (Option.some.inj h).symm
  | 25, _, h => exact ref17_6_135 d hem (Option.some.inj h).symm
  | 26, _, h => exact ref17_6_136 d hem (Option.some.inj h).symm
  | 27, _, h => exact ref17_6_137 d hem (Option.some.inj h).symm
  | 28, _, h => exact ref17_6_138 d hem (Option.some.inj h).symm
  | 29, _, h => exact ref17_6_139 d hem (Option.some.inj h).symm
  | 30, _, h => exact ref17_6_140 d hem (Option.some.inj h).symm
  | 31, _, h => exact ref17_6_141 d hem (Option.some.inj h).symm
  | 32, _, h => exact ref17_6_142 d hem (Option.some.inj h).symm
  | 33, _, h => exact ref17_6_143 d hem (Option.some.inj h).symm
  | 34, _, h => exact ref17_6_144 d hem (Option.some.inj h).symm
  | 35, _, h => exact ref17_6_145 d hem (Option.some.inj h).symm
  | 36, _, h => exact ref17_6_146 d hem (Option.some.inj h).symm
  | 37, _, h => exact ref17_6_147 d hem (Option.some.inj h).symm
  | 38, _, h => exact ref17_6_148 d hem (Option.some.inj h).symm
  | _ + 39, hk, _ => omega

end

end PaperLib.PointConfiguration
