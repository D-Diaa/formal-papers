module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweDecomp
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M2
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M3

import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweSound

/-!
# Bokowski–Schewe `(17_4)` Stage-3 Refutation Shard `S10`

Leaf-witnessed Stage-3 backtrack refutations (`checkM17` / `checkM17Mask`) for `(17_4)`.
-/

namespace PaperLib.PointConfiguration

public section

private def wits17_3_633 : List ℕ :=
  [2, 2, 18, 2, 12, 2, 2, 2, 2, 14, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2, 2, 4, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 10, 2, 2]

private theorem ref17_3_633 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 9, 2, 4, 1, 2, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_3_633) (by decide)

private def wits17_3_634 : List ℕ :=
  [2, 2, 2, 4, 2, 2, 2, 2, 2, 4, 2, 2, 4, 2, 2, 2, 2, 2, 4, 2, 2]

private theorem ref17_3_634 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 9, 2, 4, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_3_634) (by decide)

private def wits17_3_635 : List ℕ :=
  [30, 2, 2, 2, 4, 30, 2, 2, 2, 2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 10, 6, 6, 4, 10, 10]

private theorem ref17_3_635 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 9, 2, 8, 1, 2, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_3_635) (by decide)

private def wits17_3_636 : List ℕ :=
  [2, 2, 6, 2, 16, 20, 2, 4, 2, 2, 4, 8, 2, 2]

private theorem ref17_3_636 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 9, 2, 8, 2, 4, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_3_636) (by decide)

private def wits17_3_637 : List ℕ :=
  [2, 4, 2]

private theorem ref17_3_637 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 9, 4, 8, 1, 2, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_3_637) (by decide)

private def wits17_3_638 : List ℕ :=
  [2, 4, 4, 2, 2, 2, 6, 4, 2, 4]

private theorem ref17_3_638 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 9, 8, 4, 1, 2, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_638) (by decide)

private def wits17_3_639 : List ℕ :=
  [30, 30, 4]

private theorem ref17_3_639 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 10, 1, 2, 2, 4, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_3_639) (by decide)

private def wits17_3_640 : List ℕ :=
  [10, 22, 10, 10, 14, 4, 4, 18, 16, 2, 16, 6, 2, 16, 6, 2, 4, 4, 6, 2]

private theorem ref17_3_640 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 10, 1, 2, 2, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_3_640) (by decide)

private def wits17_3_641 : List ℕ :=
  [2, 2, 2, 2, 4, 2, 4, 4, 4]

private theorem ref17_3_641 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 10, 1, 4, 2, 2, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_3_641) (by decide)

private def wits17_3_642 : List ℕ :=
  [4, 4, 4, 10, 10, 10, 8, 18, 10, 10, 8, 2, 2, 2]

private theorem ref17_3_642 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 10, 1, 4, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_3_642) (by decide)

private def wits17_3_643 : List ℕ :=
  [12, 32, 2, 30, 20, 6, 10, 12, 10, 4, 2, 12, 12, 4]

private theorem ref17_3_643 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 10, 1, 8, 2, 2, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_3_643) (by decide)

private def wits17_3_644 : List ℕ :=
  [4, 6, 2, 4, 4, 4, 2, 6, 4, 2, 2]

private theorem ref17_3_644 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 10, 1, 8, 2, 4, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_3_644) (by decide)

private def wits17_3_645 : List ℕ :=
  [6, 30, 30, 4, 6, 2, 2, 4, 6, 2, 2, 4, 4, 2]

private theorem ref17_3_645 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 10, 2, 1, 2, 4, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_3_645) (by decide)

private def wits17_3_646 : List ℕ :=
  [4, 0xc57a46b801a4709476202877, 0xa64bd63692001390c3a82877, 14, 20, 10, 2]

private theorem ref17_3_646 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 10, 2, 1, 2, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_3_646) (by decide)

private def wits17_3_647 : List ℕ :=
  [18, 32, 2, 6, 6, 6, 6, 6, 4, 6, 6, 2, 12, 12, 30, 6, 12, 4, 12]

private theorem ref17_3_647 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 10, 2, 4, 1, 2, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_3_647) (by decide)

private def wits17_3_648 : List ℕ :=
  [2, 2, 2, 2, 10, 6]

private theorem ref17_3_648 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 10, 2, 4, 2, 8, 1, 1, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_3_648) (by decide)

private def wits17_3_649 : List ℕ :=
  [4, 26, 2, 2, 2, 6, 4, 32, 12, 2, 22, 24, 4, 16, 12]

private theorem ref17_3_649 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 10, 2, 8, 1, 2, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_3_649) (by decide)

private def wits17_3_650 : List ℕ :=
  [2, 2, 2, 2, 2]

private theorem ref17_3_650 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 10, 2, 8, 2, 4, 1, 1, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_3_650) (by decide)

private def wits17_3_651 : List ℕ :=
  [4, 16, 2, 2, 2, 4, 2, 6, 0x14448cc5409af02ce1839804f, 14, 0x8a1a4a67b448581d009d804f]

private theorem ref17_3_651 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 10, 4, 8, 1, 2, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_651) (by decide)

private def wits17_3_652 : List ℕ :=
  []

private theorem ref17_3_652 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 10, 4, 8, 2, 2, 1, 1, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_3_652) (by decide)

private def wits17_3_653 : List ℕ :=
  [10, 2, 18, 2, 2, 2, 24, 12, 2, 10, 2, 2]

private theorem ref17_3_653 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 10, 8, 4, 1, 2, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_653) (by decide)

private def wits17_3_654 : List ℕ :=
  [12, 12, 4, 6, 6, 6]

private theorem ref17_3_654 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 10, 8, 4, 2, 2, 1, 1, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_3_654) (by decide)

private def wits17_3_655 : List ℕ :=
  [2, 2, 2, 30, 2, 4, 2, 2, 2, 4, 2, 4, 2, 4, 4, 2, 4, 2, 2, 2, 4, 4, 4, 4, 4, 4, 16, 16, 2, 2,
   2, 6, 8, 30, 2, 2, 2, 6]

private theorem ref17_3_655 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 12, 1, 2, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_3_655) (by decide)

private def wits17_3_656 : List ℕ :=
  [6, 4, 30, 4, 4, 22, 0xe11200b1a9d0315246bd8293, 4, 4, 2, 2, 4, 6, 4, 4, 4, 4]

private theorem ref17_3_656 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 12, 1, 8, 2, 2, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_3_656) (by decide)

private def wits17_3_657 : List ℕ :=
  [4, 30, 4, 32, 2, 4, 4, 14, 4, 2, 4, 14, 4, 22, 10, 4, 4, 10, 30, 18, 16, 2, 2, 2, 2, 2, 14, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 10, 4, 6, 4, 2, 4, 6, 4, 4, 2, 4, 20, 4, 2, 4]

private theorem ref17_3_657 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 12, 2, 1, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_3_657) (by decide)

private def wits17_3_658 : List ℕ :=
  [6, 2, 46, 2, 2, 6, 6, 4, 4, 4, 18, 4, 10, 10, 0xe14080550e0f32d2473588ab, 8, 6, 6, 2, 12, 32,
   2, 14, 2, 22, 2, 6, 6, 12, 2]

private theorem ref17_3_658 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 12, 2, 8, 1, 2, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_3_658) (by decide)

private def wits17_3_659 : List ℕ :=
  [4, 4, 12, 4, 4, 4, 4, 4, 4, 2, 2, 2, 4, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 6, 4, 4, 6, 4, 6]

private theorem ref17_3_659 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 12, 8, 1, 2, 2, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_3_659) (by decide)

private def wits17_3_660 : List ℕ :=
  [2, 2, 2, 4, 30, 4, 4, 34, 2, 2, 10, 32, 4, 30, 12, 16, 12, 12, 12, 30, 6, 6, 4, 4, 18, 2, 4,
   4, 4, 2, 4, 2, 2, 4, 4, 4, 4, 4, 2, 2, 14, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4,
   4, 6, 4, 4, 4, 4, 6, 4]

private theorem ref17_3_660 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 12, 8, 2, 1, 2, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_3_660) (by decide)

private def wits17_3_661 : List ℕ :=
  [0x223a00620df02b14973569c7, 2, 12, 12, 2, 12, 0x4141c061920f6152a6b969c7,
   0x4141c0c1920f3152a6b9628f, 2, 2, 2, 2, 2, 2, 6, 6, 2, 2, 6, 6, 2, 2, 2, 2, 2, 2, 2, 2,
   0x2241c061920f6152a6b969c7, 6, 6, 6, 0x413a00620df02b14973569c7, 0x2241c0c1920f3152a6b9628f,
   6, 6, 2, 2, 2, 2, 6, 6, 6, 2, 6, 6, 2, 6, 2, 2, 2, 2, 12, 12, 2, 2, 12, 6, 2, 2,
   0x223a0c07c0832b1cd52569c7, 6, 8, 8, 6, 8, 0x4141cc083c64615ae4a969c7,
   0x4141d8083c64315ae4a9628f, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
   4, 4, 0x2241cc083c64615ae4a969c7, 4, 4, 4, 0x413a0c07c0832b1cd52569c7,
   0x2241d8083c64315ae4a9628f, 4, 4, 6, 4, 4, 4, 8, 8, 4, 4, 4, 4, 4, 4, 6, 4, 4, 4, 8, 4, 4, 4]

private theorem ref17_3_661 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 12, 12, 12, 12, 1, 2, 1, 2, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_3_661) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `3`, slice `6` (`[633, 662)`). -/
theorem ref17_S10_t3 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T3)
    (hpm : List.ofFn d.pm ∈ canonMs17T3S6) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, (canonMs17T3S6_length ▸ (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_3_633 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_3_634 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_3_635 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_3_636 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_3_637 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_3_638 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_3_639 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_3_640 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_3_641 d hem (Option.some.inj h).symm
  | 9, _, h => exact ref17_3_642 d hem (Option.some.inj h).symm
  | 10, _, h => exact ref17_3_643 d hem (Option.some.inj h).symm
  | 11, _, h => exact ref17_3_644 d hem (Option.some.inj h).symm
  | 12, _, h => exact ref17_3_645 d hem (Option.some.inj h).symm
  | 13, _, h => exact ref17_3_646 d hem (Option.some.inj h).symm
  | 14, _, h => exact ref17_3_647 d hem (Option.some.inj h).symm
  | 15, _, h => exact ref17_3_648 d hem (Option.some.inj h).symm
  | 16, _, h => exact ref17_3_649 d hem (Option.some.inj h).symm
  | 17, _, h => exact ref17_3_650 d hem (Option.some.inj h).symm
  | 18, _, h => exact ref17_3_651 d hem (Option.some.inj h).symm
  | 19, _, h => exact ref17_3_652 d hem (Option.some.inj h).symm
  | 20, _, h => exact ref17_3_653 d hem (Option.some.inj h).symm
  | 21, _, h => exact ref17_3_654 d hem (Option.some.inj h).symm
  | 22, _, h => exact ref17_3_655 d hem (Option.some.inj h).symm
  | 23, _, h => exact ref17_3_656 d hem (Option.some.inj h).symm
  | 24, _, h => exact ref17_3_657 d hem (Option.some.inj h).symm
  | 25, _, h => exact ref17_3_658 d hem (Option.some.inj h).symm
  | 26, _, h => exact ref17_3_659 d hem (Option.some.inj h).symm
  | 27, _, h => exact ref17_3_660 d hem (Option.some.inj h).symm
  | 28, _, h => exact ref17_3_661 d hem (Option.some.inj h).symm
  | _ + 29, hk, _ => omega

private def wits17_4_0 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_0 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 3, 5, 6, 12, 8, 8, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_0) (by decide)

private def wits17_4_1 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_1 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 3, 5, 6, 12, 8, 8, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_4_1) (by decide)

private def wits17_4_2 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_2 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 3, 5, 10, 12, 8, 4, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_2) (by decide)

private def wits17_4_3 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_3 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 3, 5, 12, 12, 8, 4, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_3) (by decide)

private def wits17_4_4 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_4 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 5, 6, 6, 8, 8, 8, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_4_4) (by decide)

private def wits17_4_5 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_5 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 5, 6, 10, 8, 8, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_5) (by decide)

private def wits17_4_6 : List ℕ :=
  [2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_6 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 5, 6, 10, 8, 8, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_6) (by decide)

private def wits17_4_7 : List ℕ :=
  [2, 2, 4, 2, 10, 2, 2]

private theorem ref17_4_7 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 5, 6, 12, 8, 8, 2, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_7) (by decide)

private def wits17_4_8 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_8 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 5, 6, 12, 8, 8, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_4_8) (by decide)

private def wits17_4_9 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2]

private theorem ref17_4_9 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 5, 10, 10, 8, 4, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_9) (by decide)

private def wits17_4_10 : List ℕ :=
  [4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2]

private theorem ref17_4_10 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 5, 10, 10, 8, 4, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_10) (by decide)

private def wits17_4_11 : List ℕ :=
  [2, 2, 2]

private theorem ref17_4_11 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 5, 10, 12, 8, 2, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_11) (by decide)

private def wits17_4_12 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_12 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 5, 10, 12, 8, 2, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_12) (by decide)

private def wits17_4_13 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_13 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 5, 10, 12, 8, 4, 2, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_13) (by decide)

private def wits17_4_14 : List ℕ :=
  [2, 2, 2, 2, 2, 2]

private theorem ref17_4_14 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 5, 10, 12, 8, 4, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_14) (by decide)

private def wits17_4_15 : List ℕ :=
  [4, 4, 2, 2, 2]

private theorem ref17_4_15 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 5, 10, 12, 8, 8, 2, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_15) (by decide)

private def wits17_4_16 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_16 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 5, 10, 12, 8, 8, 4, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_16) (by decide)

private def wits17_4_17 : List ℕ :=
  []

private theorem ref17_4_17 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 5, 12, 12, 8, 2, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_4_17) (by decide)

private def wits17_4_18 : List ℕ :=
  [2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 8, 2, 2, 2, 2,
   2, 2]

private theorem ref17_4_18 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 6, 3, 12, 8, 8, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_18) (by decide)

private def wits17_4_19 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2]

private theorem ref17_4_19 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 6, 5, 6, 8, 8, 8, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_4_19) (by decide)

private def wits17_4_20 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 4, 2, 2, 2, 2, 2, 2, 2,
   2, 2]

private theorem ref17_4_20 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 6, 5, 10, 8, 8, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_20) (by decide)

private def wits17_4_21 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_21 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 6, 5, 10, 8, 8, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_21) (by decide)

private def wits17_4_22 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_22 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 6, 5, 12, 8, 8, 2, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_22) (by decide)

private def wits17_4_23 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_23 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 6, 5, 12, 8, 8, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_4_23) (by decide)

private def wits17_4_24 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_24 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 6, 6, 9, 8, 8, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_4_24) (by decide)

private def wits17_4_25 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 4]

private theorem ref17_4_25 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 6, 6, 9, 8, 8, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_25) (by decide)

private def wits17_4_26 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_26 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 6, 6, 12, 8, 8, 8, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_26) (by decide)

private def wits17_4_27 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_27 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 6, 9, 10, 8, 4, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_27) (by decide)

private def wits17_4_28 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   4, 2]

private theorem ref17_4_28 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 6, 9, 10, 8, 4, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_28) (by decide)

private def wits17_4_29 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_29 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 6, 9, 10, 8, 8, 4, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_29) (by decide)

private def wits17_4_30 : List ℕ :=
  [2, 2]

private theorem ref17_4_30 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 6, 9, 12, 8, 2, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_30) (by decide)

private def wits17_4_31 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_31 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 6, 9, 12, 8, 2, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_31) (by decide)

private def wits17_4_32 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_32 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 6, 9, 12, 8, 4, 2, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_4_32) (by decide)

private def wits17_4_33 : List ℕ :=
  [2, 2, 2, 2]

private theorem ref17_4_33 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 6, 9, 12, 8, 4, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_33) (by decide)

private def wits17_4_34 : List ℕ :=
  [2, 2, 2, 2, 2, 2]

private theorem ref17_4_34 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 6, 9, 12, 8, 8, 2, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_34) (by decide)

private def wits17_4_35 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_35 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 6, 9, 12, 8, 8, 4, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_35) (by decide)

private def wits17_4_36 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2]

private theorem ref17_4_36 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 6, 10, 12, 8, 4, 8, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_36) (by decide)

private def wits17_4_37 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4]

private theorem ref17_4_37 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 6, 10, 12, 8, 8, 4, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_37) (by decide)

private def wits17_4_38 : List ℕ :=
  [2, 2, 2]

private theorem ref17_4_38 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 6, 12, 12, 8, 2, 8, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_4_38) (by decide)

private def wits17_4_39 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_39 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 9, 6, 6, 4, 8, 8, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_4_39) (by decide)

private def wits17_4_40 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_40 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 9, 6, 10, 4, 8, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_4_40) (by decide)

private def wits17_4_41 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_41 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 9, 6, 10, 4, 8, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_4_41) (by decide)

private def wits17_4_42 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_42 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 9, 6, 12, 4, 8, 2, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_4_42) (by decide)

private def wits17_4_43 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_43 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 9, 6, 12, 4, 8, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_43) (by decide)

private def wits17_4_44 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2]

private theorem ref17_4_44 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 9, 10, 10, 4, 4, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_4_44) (by decide)

private def wits17_4_45 : List ℕ :=
  [2, 2, 2, 2, 2, 4]

private theorem ref17_4_45 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 9, 10, 12, 4, 2, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_45) (by decide)

private def wits17_4_46 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 2, 2, 2, 2]

private theorem ref17_4_46 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 9, 10, 12, 4, 2, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_4_46) (by decide)

private def wits17_4_47 : List ℕ :=
  [2, 2, 2, 2, 2]

private theorem ref17_4_47 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 9, 10, 12, 4, 4, 2, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_47) (by decide)

private def wits17_4_48 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 4]

private theorem ref17_4_48 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 9, 10, 12, 4, 4, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_4_48) (by decide)

private def wits17_4_49 : List ℕ :=
  []

private theorem ref17_4_49 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 9, 10, 12, 4, 8, 2, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_49) (by decide)

private def wits17_4_50 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2]

private theorem ref17_4_50 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 9, 10, 12, 4, 8, 4, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_4_50) (by decide)

private def wits17_4_51 : List ℕ :=
  []

private theorem ref17_4_51 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 10, 3, 12, 4, 8, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_4_51) (by decide)

private def wits17_4_52 : List ℕ :=
  []

private theorem ref17_4_52 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 10, 3, 12, 4, 8, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_4_52) (by decide)

private def wits17_4_53 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_53 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 10, 5, 10, 4, 8, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_4_53) (by decide)

private def wits17_4_54 : List ℕ :=
  [2, 2, 2, 2, 2]

private theorem ref17_4_54 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 10, 5, 10, 4, 8, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_4_54) (by decide)

private def wits17_4_55 : List ℕ :=
  [2, 2]

private theorem ref17_4_55 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 10, 5, 12, 4, 8, 2, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_55) (by decide)

private def wits17_4_56 : List ℕ :=
  [2, 2, 4, 2, 2, 2, 2, 2]

private theorem ref17_4_56 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 10, 5, 12, 4, 8, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_56) (by decide)

private def wits17_4_57 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_57 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 10, 6, 9, 4, 8, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_4_57) (by decide)

private def wits17_4_58 : List ℕ :=
  [2, 2, 2, 2, 2]

private theorem ref17_4_58 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 10, 6, 9, 4, 8, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_4_58) (by decide)

private def wits17_4_59 : List ℕ :=
  [2, 2, 8, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_59 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 10, 6, 12, 4, 8, 8, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_59) (by decide)

private def wits17_4_60 : List ℕ :=
  [2, 2, 2]

private theorem ref17_4_60 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 10, 9, 12, 4, 2, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_60) (by decide)

private def wits17_4_61 : List ℕ :=
  [2, 2, 2, 2, 2]

private theorem ref17_4_61 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 10, 9, 12, 4, 2, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_61) (by decide)

private def wits17_4_62 : List ℕ :=
  [2]

private theorem ref17_4_62 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 10, 9, 12, 4, 4, 2, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_62) (by decide)

private def wits17_4_63 : List ℕ :=
  [2]

private theorem ref17_4_63 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 10, 9, 12, 4, 4, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_4_63) (by decide)

private def wits17_4_64 : List ℕ :=
  []

private theorem ref17_4_64 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 10, 9, 12, 4, 8, 2, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_64) (by decide)

private def wits17_4_65 : List ℕ :=
  [2, 2, 2, 2]

private theorem ref17_4_65 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 10, 9, 12, 4, 8, 4, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_4_65) (by decide)

private def wits17_4_66 : List ℕ :=
  [4, 2]

private theorem ref17_4_66 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 10, 12, 12, 4, 2, 8, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_66) (by decide)

private def wits17_4_67 : List ℕ :=
  [4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2]

private theorem ref17_4_67 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 3, 6, 4, 8, 8, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_67) (by decide)

private def wits17_4_68 : List ℕ :=
  [4, 4, 2, 2, 2, 2, 2, 2, 4, 2, 2, 4, 2, 4, 4, 2, 2]

private theorem ref17_4_68 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 3, 6, 8, 8, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_68) (by decide)

private def wits17_4_69 : List ℕ :=
  [2, 2, 2, 2, 2, 2]

private theorem ref17_4_69 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 3, 10, 4, 8, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_69) (by decide)

private def wits17_4_70 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_70 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 3, 10, 4, 8, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_70) (by decide)

private def wits17_4_71 : List ℕ :=
  [4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_71 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 3, 10, 8, 8, 4, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_71) (by decide)

private def wits17_4_72 : List ℕ :=
  [4, 4, 2, 4, 4, 2, 2]

private theorem ref17_4_72 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 3, 12, 2, 8, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_72) (by decide)

private def wits17_4_73 : List ℕ :=
  [2, 2, 4, 4, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_73 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 3, 12, 2, 8, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_73) (by decide)

private def wits17_4_74 : List ℕ :=
  [2, 2, 2, 2, 2]

private theorem ref17_4_74 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 5, 12, 3, 12, 4, 8, 2, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_74) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `4`, slice `0` (`[0, 75)`). -/
theorem ref17_S10_t4 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T4)
    (hpm : List.ofFn d.pm ∈ canonMs17T4.take 75) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k,
    ((show (canonMs17T4.take 75).length = 75 from rfl) ▸ (List.getElem?_eq_some_iff.mp hk_eq).1),
    hk_eq with
  | 0, _, h => exact ref17_4_0 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_4_1 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_4_2 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_4_3 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_4_4 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_4_5 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_4_6 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_4_7 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_4_8 d hem (Option.some.inj h).symm
  | 9, _, h => exact ref17_4_9 d hem (Option.some.inj h).symm
  | 10, _, h => exact ref17_4_10 d hem (Option.some.inj h).symm
  | 11, _, h => exact ref17_4_11 d hem (Option.some.inj h).symm
  | 12, _, h => exact ref17_4_12 d hem (Option.some.inj h).symm
  | 13, _, h => exact ref17_4_13 d hem (Option.some.inj h).symm
  | 14, _, h => exact ref17_4_14 d hem (Option.some.inj h).symm
  | 15, _, h => exact ref17_4_15 d hem (Option.some.inj h).symm
  | 16, _, h => exact ref17_4_16 d hem (Option.some.inj h).symm
  | 17, _, h => exact ref17_4_17 d hem (Option.some.inj h).symm
  | 18, _, h => exact ref17_4_18 d hem (Option.some.inj h).symm
  | 19, _, h => exact ref17_4_19 d hem (Option.some.inj h).symm
  | 20, _, h => exact ref17_4_20 d hem (Option.some.inj h).symm
  | 21, _, h => exact ref17_4_21 d hem (Option.some.inj h).symm
  | 22, _, h => exact ref17_4_22 d hem (Option.some.inj h).symm
  | 23, _, h => exact ref17_4_23 d hem (Option.some.inj h).symm
  | 24, _, h => exact ref17_4_24 d hem (Option.some.inj h).symm
  | 25, _, h => exact ref17_4_25 d hem (Option.some.inj h).symm
  | 26, _, h => exact ref17_4_26 d hem (Option.some.inj h).symm
  | 27, _, h => exact ref17_4_27 d hem (Option.some.inj h).symm
  | 28, _, h => exact ref17_4_28 d hem (Option.some.inj h).symm
  | 29, _, h => exact ref17_4_29 d hem (Option.some.inj h).symm
  | 30, _, h => exact ref17_4_30 d hem (Option.some.inj h).symm
  | 31, _, h => exact ref17_4_31 d hem (Option.some.inj h).symm
  | 32, _, h => exact ref17_4_32 d hem (Option.some.inj h).symm
  | 33, _, h => exact ref17_4_33 d hem (Option.some.inj h).symm
  | 34, _, h => exact ref17_4_34 d hem (Option.some.inj h).symm
  | 35, _, h => exact ref17_4_35 d hem (Option.some.inj h).symm
  | 36, _, h => exact ref17_4_36 d hem (Option.some.inj h).symm
  | 37, _, h => exact ref17_4_37 d hem (Option.some.inj h).symm
  | 38, _, h => exact ref17_4_38 d hem (Option.some.inj h).symm
  | 39, _, h => exact ref17_4_39 d hem (Option.some.inj h).symm
  | 40, _, h => exact ref17_4_40 d hem (Option.some.inj h).symm
  | 41, _, h => exact ref17_4_41 d hem (Option.some.inj h).symm
  | 42, _, h => exact ref17_4_42 d hem (Option.some.inj h).symm
  | 43, _, h => exact ref17_4_43 d hem (Option.some.inj h).symm
  | 44, _, h => exact ref17_4_44 d hem (Option.some.inj h).symm
  | 45, _, h => exact ref17_4_45 d hem (Option.some.inj h).symm
  | 46, _, h => exact ref17_4_46 d hem (Option.some.inj h).symm
  | 47, _, h => exact ref17_4_47 d hem (Option.some.inj h).symm
  | 48, _, h => exact ref17_4_48 d hem (Option.some.inj h).symm
  | 49, _, h => exact ref17_4_49 d hem (Option.some.inj h).symm
  | 50, _, h => exact ref17_4_50 d hem (Option.some.inj h).symm
  | 51, _, h => exact ref17_4_51 d hem (Option.some.inj h).symm
  | 52, _, h => exact ref17_4_52 d hem (Option.some.inj h).symm
  | 53, _, h => exact ref17_4_53 d hem (Option.some.inj h).symm
  | 54, _, h => exact ref17_4_54 d hem (Option.some.inj h).symm
  | 55, _, h => exact ref17_4_55 d hem (Option.some.inj h).symm
  | 56, _, h => exact ref17_4_56 d hem (Option.some.inj h).symm
  | 57, _, h => exact ref17_4_57 d hem (Option.some.inj h).symm
  | 58, _, h => exact ref17_4_58 d hem (Option.some.inj h).symm
  | 59, _, h => exact ref17_4_59 d hem (Option.some.inj h).symm
  | 60, _, h => exact ref17_4_60 d hem (Option.some.inj h).symm
  | 61, _, h => exact ref17_4_61 d hem (Option.some.inj h).symm
  | 62, _, h => exact ref17_4_62 d hem (Option.some.inj h).symm
  | 63, _, h => exact ref17_4_63 d hem (Option.some.inj h).symm
  | 64, _, h => exact ref17_4_64 d hem (Option.some.inj h).symm
  | 65, _, h => exact ref17_4_65 d hem (Option.some.inj h).symm
  | 66, _, h => exact ref17_4_66 d hem (Option.some.inj h).symm
  | 67, _, h => exact ref17_4_67 d hem (Option.some.inj h).symm
  | 68, _, h => exact ref17_4_68 d hem (Option.some.inj h).symm
  | 69, _, h => exact ref17_4_69 d hem (Option.some.inj h).symm
  | 70, _, h => exact ref17_4_70 d hem (Option.some.inj h).symm
  | 71, _, h => exact ref17_4_71 d hem (Option.some.inj h).symm
  | 72, _, h => exact ref17_4_72 d hem (Option.some.inj h).symm
  | 73, _, h => exact ref17_4_73 d hem (Option.some.inj h).symm
  | 74, _, h => exact ref17_4_74 d hem (Option.some.inj h).symm
  | _ + 75, hk, _ => omega

end

end PaperLib.PointConfiguration
