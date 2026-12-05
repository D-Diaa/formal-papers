module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweDecomp
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M2

import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweSound

/-!
# Bokowski–Schewe `(17_4)` Stage-3 Refutation Shard `S08`

Leaf-witnessed Stage-3 backtrack refutations (`checkM17` / `checkM17Mask`) for `(17_4)`.
-/

namespace PaperLib.PointConfiguration

public section

private def wits17_3_421 : List ℕ :=
  [2, 2, 4, 6, 2, 2, 16, 2, 2, 2, 4, 2, 2, 4, 16, 8, 2, 22, 4]

private theorem ref17_3_421 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 12, 8, 2, 2, 4, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_3_421) (by decide)

private def wits17_3_422 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_422 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 12, 8, 4, 2, 2, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_3_422) (by decide)

private def wits17_3_423 : List ℕ :=
  [2, 2, 4, 30, 2, 2]

private theorem ref17_3_423 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 12, 8, 4, 2, 4, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_3_423) (by decide)

private def wits17_3_424 : List ℕ :=
  [4, 4, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4]

private theorem ref17_3_424 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 10, 6, 4, 4, 2, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_424) (by decide)

private def wits17_3_425 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2]

private theorem ref17_3_425 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 10, 6, 4, 8, 2, 4, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_425) (by decide)

private def wits17_3_426 : List ℕ :=
  [2, 2, 2]

private theorem ref17_3_426 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 10, 12, 2, 4, 2, 4, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_3_426) (by decide)

private def wits17_3_427 : List ℕ :=
  [2, 2, 6, 4, 2, 2, 2, 2, 2, 2, 4, 4, 2, 4, 4, 2, 2]

private theorem ref17_3_427 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 10, 12, 2, 4, 2, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 0) (F3 := 3)
    (wits := wits17_3_427) (by decide)

private def wits17_3_428 : List ℕ :=
  [2, 2, 2, 4, 4, 2]

private theorem ref17_3_428 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 10, 12, 2, 8, 2, 4, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_3_428) (by decide)

private def wits17_3_429 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2]

private theorem ref17_3_429 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 10, 12, 4, 2, 2, 4, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_3_429) (by decide)

private def wits17_3_430 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 10,
   2, 2]

private theorem ref17_3_430 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 10, 12, 4, 2, 2, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 0) (F3 := 3)
    (wits := wits17_3_430) (by decide)

private def wits17_3_431 : List ℕ :=
  [2, 2, 4, 4, 2, 2, 2, 2]

private theorem ref17_3_431 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 10, 12, 4, 4, 2, 2, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_431) (by decide)

private def wits17_3_432 : List ℕ :=
  [2, 10, 4, 2, 2, 2, 8, 2, 2, 2, 2, 2, 2, 4, 4, 2, 2, 4, 2, 2, 4, 2, 2, 2]

private theorem ref17_3_432 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 10, 12, 4, 4, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_432) (by decide)

private def wits17_3_433 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_433 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 10, 12, 4, 8, 2, 2, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_3_433) (by decide)

private def wits17_3_434 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 6, 6, 4]

private theorem ref17_3_434 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 10, 12, 4, 8, 2, 4, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_434) (by decide)

private def wits17_3_435 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2]

private theorem ref17_3_435 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 10, 12, 8, 2, 2, 4, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_435) (by decide)

private def wits17_3_436 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 4, 2]

private theorem ref17_3_436 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 10, 12, 8, 4, 2, 2, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_3_436) (by decide)

private def wits17_3_437 : List ℕ :=
  [2, 6, 2, 2, 2, 10, 2, 2, 2, 2]

private theorem ref17_3_437 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 10, 12, 8, 4, 2, 4, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_3_437) (by decide)

private def wits17_3_438 : List ℕ :=
  [4, 2, 4, 2, 4, 2, 2, 2, 2, 2, 4, 4, 4, 2, 2, 2, 4, 2, 2, 4, 4, 2, 2, 4, 6, 2, 6, 4, 4, 2, 2,
   4, 4, 0x2241ccb83943281af2258737, 2, 2, 4, 2, 2]

private theorem ref17_3_438 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 12, 12, 2, 4, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_3_438) (by decide)

private def wits17_3_439 : List ℕ :=
  [22, 2, 4, 2, 4, 2, 2, 4, 4, 2, 2, 2, 2, 22, 12, 2, 2, 4, 2, 4, 4, 4, 4, 2]

private theorem ref17_3_439 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 12, 12, 2, 8, 2, 4, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_439) (by decide)

private def wits17_3_440 : List ℕ :=
  [4, 2, 2, 4, 6, 2, 4]

private theorem ref17_3_440 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 12, 12, 4, 8, 2, 2, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_3_440) (by decide)

private def wits17_3_441 : List ℕ :=
  [2, 2, 2, 2, 6, 2, 2]

private theorem ref17_3_441 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 12, 12, 8, 4, 2, 2, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_3_441) (by decide)

private def wits17_3_442 : List ℕ :=
  [2, 2, 2, 8, 8, 12, 2, 4, 6, 6]

private theorem ref17_3_442 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 5, 10, 8, 4, 1, 2, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_442) (by decide)

private def wits17_3_443 : List ℕ :=
  [8, 0x1e0424a4141476846c3396965, 14, 12, 14, 30, 20, 6, 14, 20, 14, 6, 4,
   0xf4a08551c500b5c660d6965]

private theorem ref17_3_443 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 5, 10, 8, 4, 1, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_443) (by decide)

private def wits17_3_444 : List ℕ :=
  [6, 14, 6, 2, 12, 18, 6, 6, 30, 10, 2, 12, 2, 12]

private theorem ref17_3_444 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 5, 10, 8, 4, 1, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_444) (by decide)

private def wits17_3_445 : List ℕ :=
  [14, 6, 14, 8, 12, 6, 6, 22, 8, 8, 26, 6, 4, 6, 4, 8, 6, 8, 4, 4, 6, 8, 18, 6, 4, 4, 4, 8]

private theorem ref17_3_445 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 5, 12, 8, 1, 2, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_445) (by decide)

private def wits17_3_446 : List ℕ :=
  [2, 4, 2, 2, 4, 8, 6, 6, 8, 6, 2, 10, 2, 4, 6, 2, 4, 12, 4, 6, 4, 2, 4, 14, 6, 6, 2, 2, 2, 4,
   4, 2]

private theorem ref17_3_446 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 5, 12, 8, 1, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_446) (by decide)

private def wits17_3_447 : List ℕ :=
  [8, 18, 8, 8, 6, 6, 6, 6, 6, 6]

private theorem ref17_3_447 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 5, 12, 8, 1, 4, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_447) (by decide)

private def wits17_3_448 : List ℕ :=
  [8, 4, 0xee1ae0163d2541140688c7bb, 14, 18, 6, 12, 18]

private theorem ref17_3_448 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 5, 12, 8, 2, 1, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_448) (by decide)

private def wits17_3_449 : List ℕ :=
  [12, 2, 2, 2, 10, 2, 8, 8, 10, 6, 6]

private theorem ref17_3_449 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 5, 12, 8, 2, 1, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_449) (by decide)

private def wits17_3_450 : List ℕ :=
  [4, 4, 12, 12, 14, 10, 8, 8, 4, 8, 6, 8, 4, 10]

private theorem ref17_3_450 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 5, 12, 8, 2, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_450) (by decide)

private def wits17_3_451 : List ℕ :=
  [6, 4, 12, 4, 4, 4, 4, 30, 8]

private theorem ref17_3_451 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 5, 12, 8, 4, 1, 2, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_451) (by decide)

private def wits17_3_452 : List ℕ :=
  [2, 6, 4, 2, 30, 6, 6, 2, 10, 10, 6]

private theorem ref17_3_452 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 5, 12, 8, 4, 1, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_452) (by decide)

private def wits17_3_453 : List ℕ :=
  [2, 4, 6, 6, 2, 4, 8, 18, 18, 14, 4, 2, 4, 4, 10, 4, 4, 4, 4, 8, 4, 4, 4, 4]

private theorem ref17_3_453 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 5, 12, 8, 4, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_453) (by decide)

private def wits17_3_454 : List ℕ :=
  [2, 4, 30, 4, 20, 2, 6, 6, 2, 2, 6]

private theorem ref17_3_454 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 5, 12, 8, 8, 1, 2, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_454) (by decide)

private def wits17_3_455 : List ℕ :=
  [8, 8, 8]

private theorem ref17_3_455 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 5, 12, 8, 8, 1, 4, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_455) (by decide)

private def wits17_3_456 : List ℕ :=
  [6, 6, 2, 4, 4, 4, 18, 12, 16, 22, 20, 10, 6, 4]

private theorem ref17_3_456 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 5, 12, 8, 8, 2, 4, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_456) (by decide)

private def wits17_3_457 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_457 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 6, 9, 8, 4, 1, 2, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_457) (by decide)

private def wits17_3_458 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2]

private theorem ref17_3_458 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 6, 9, 8, 4, 1, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_3_458) (by decide)

private def wits17_3_459 : List ℕ :=
  [2, 2, 4, 2, 2, 2, 2, 2, 6, 4, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 8, 2, 8]

private theorem ref17_3_459 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 6, 12, 8, 1, 2, 4, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_459) (by decide)

private def wits17_3_460 : List ℕ :=
  [2, 2, 2, 4, 2, 2, 4, 4, 2, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2]

private theorem ref17_3_460 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 6, 12, 8, 1, 2, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_460) (by decide)

private def wits17_3_461 : List ℕ :=
  [2, 2, 2, 2, 4, 4, 2, 4, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 6, 2, 6, 2, 10, 6, 2]

private theorem ref17_3_461 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 6, 12, 8, 1, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_461) (by decide)

private def wits17_3_462 : List ℕ :=
  [4, 2, 4, 2, 2, 2, 4, 6, 6, 4, 4, 4, 2, 2, 2, 2, 2, 2, 4, 6, 2, 4, 2, 2, 2, 2, 6, 2, 2, 2, 2, 2]

private theorem ref17_3_462 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 6, 12, 8, 2, 1, 4, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_462) (by decide)

private def wits17_3_463 : List ℕ :=
  [2, 4, 2, 10, 2, 2, 4, 2, 2, 4, 2, 2, 2, 2, 2, 2, 6]

private theorem ref17_3_463 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 6, 12, 8, 2, 1, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_463) (by decide)

private def wits17_3_464 : List ℕ :=
  [4, 2, 4, 2, 2, 2, 4, 8, 2]

private theorem ref17_3_464 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 6, 12, 8, 2, 4, 8, 1, 1, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_464) (by decide)

private def wits17_3_465 : List ℕ :=
  [2, 4, 2, 4, 2, 2, 2, 2, 4, 2]

private theorem ref17_3_465 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 6, 12, 8, 4, 1, 2, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_465) (by decide)

private def wits17_3_466 : List ℕ :=
  [2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 4, 4, 6, 6, 6, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_466 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 6, 12, 8, 4, 1, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_466) (by decide)

private def wits17_3_467 : List ℕ :=
  [2, 2, 2, 6, 2, 4, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_467 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 6, 12, 8, 4, 2, 8, 1, 1, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_467) (by decide)

private def wits17_3_468 : List ℕ :=
  [2, 2, 2, 6, 2, 4, 2, 2, 4, 2, 4]

private theorem ref17_3_468 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 6, 12, 8, 8, 1, 2, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_468) (by decide)

private def wits17_3_469 : List ℕ :=
  [2, 2, 8, 2, 2, 2, 2, 8, 2]

private theorem ref17_3_469 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 6, 12, 8, 8, 1, 4, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_469) (by decide)

private def wits17_3_470 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2]

private theorem ref17_3_470 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 6, 12, 8, 8, 2, 4, 1, 1, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_470) (by decide)

private def wits17_3_471 : List ℕ :=
  [8]

private theorem ref17_3_471 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 6, 1, 2, 4, 4, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_3_471) (by decide)

private def wits17_3_472 : List ℕ :=
  [8, 2, 2, 2, 4, 2, 2, 2, 2, 2, 4, 4, 0x20f7358b5250731483104013f, 8]

private theorem ref17_3_472 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 6, 1, 2, 4, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 1) (F3 := 3)
    (wits := wits17_3_472) (by decide)

private def wits17_3_473 : List ℕ :=
  [6, 6, 8]

private theorem ref17_3_473 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 6, 1, 4, 2, 4, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_3_473) (by decide)

private def wits17_3_474 : List ℕ :=
  [6, 6, 4, 4, 0x169134f02214e301e5604606f, 2, 2, 2, 8, 2, 2, 2, 2]

private theorem ref17_3_474 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 6, 1, 4, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_3_474) (by decide)

private def wits17_3_475 : List ℕ :=
  [2, 2, 6, 2, 10, 6]

private theorem ref17_3_475 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 6, 1, 4, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_475) (by decide)

private def wits17_3_476 : List ℕ :=
  [4, 4, 2, 2, 8]

private theorem ref17_3_476 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 6, 1, 4, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 1) (F3 := 2)
    (wits := wits17_3_476) (by decide)

private def wits17_3_477 : List ℕ :=
  []

private theorem ref17_3_477 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 6, 2, 1, 4, 4, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_477) (by decide)

private def wits17_3_478 : List ℕ :=
  [2, 2, 2, 2, 2, 0x20f7358b52507314831040141, 2, 2, 4, 4, 4, 2, 4, 2]

private theorem ref17_3_478 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 6, 2, 1, 4, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_478) (by decide)

private def wits17_3_479 : List ℕ :=
  [2, 2, 6, 2, 2]

private theorem ref17_3_479 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 6, 2, 4, 1, 4, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_479) (by decide)

private def wits17_3_480 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 10, 10, 2, 2, 2, 2, 2]

private theorem ref17_3_480 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 6, 2, 4, 1, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_480) (by decide)

private def wits17_3_481 : List ℕ :=
  [2, 2, 2, 4, 4, 2, 2, 6, 2, 8, 4, 2, 2, 4, 2, 4, 6, 10, 2, 2, 2, 6, 2, 6]

private theorem ref17_3_481 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 6, 2, 4, 4, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_481) (by decide)

private def wits17_3_482 : List ℕ :=
  [4, 2, 4, 4]

private theorem ref17_3_482 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 6, 2, 4, 8, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_482) (by decide)

private def wits17_3_483 : List ℕ :=
  [2, 4, 2]

private theorem ref17_3_483 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 6, 4, 4, 1, 2, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_483) (by decide)

private def wits17_3_484 : List ℕ :=
  [2, 4, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_484 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 6, 4, 4, 1, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_3_484) (by decide)

private def wits17_3_485 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 4, 2, 4, 2, 4, 2, 2, 2, 2, 6, 2, 2, 2, 2]

private theorem ref17_3_485 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 6, 4, 4, 2, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_3_485) (by decide)

private def wits17_3_486 : List ℕ :=
  [4, 2, 2, 2, 2, 2, 2, 8]

private theorem ref17_3_486 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 6, 4, 8, 1, 2, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_3_486) (by decide)

private def wits17_3_487 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 2, 2, 2, 4, 2, 2]

private theorem ref17_3_487 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 6, 4, 8, 1, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_487) (by decide)

private def wits17_3_488 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_488 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 6, 4, 8, 1, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_3_488) (by decide)

private def wits17_3_489 : List ℕ :=
  [2, 2, 2, 2, 4, 2, 4, 4, 2, 2, 4, 2, 4, 2, 2, 4, 2, 2, 2]

private theorem ref17_3_489 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 6, 4, 8, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_489) (by decide)

private def wits17_3_490 : List ℕ :=
  [8, 8]

private theorem ref17_3_490 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 1, 2, 4, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 1) (F3 := 3)
    (wits := wits17_3_490) (by decide)

private def wits17_3_491 : List ℕ :=
  [6, 6, 6, 2, 2, 2, 6, 12, 6, 2, 10]

private theorem ref17_3_491 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 1, 2, 4, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_3_491) (by decide)

private def wits17_3_492 : List ℕ :=
  [2, 30, 4, 8, 4, 6, 4, 8, 4]

private theorem ref17_3_492 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 1, 4, 2, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_3_492) (by decide)

private def wits17_3_493 : List ℕ :=
  [4, 2, 2, 2, 8, 6, 8, 2, 2, 8, 4, 10, 6, 2, 2, 2, 2, 8, 2]

private theorem ref17_3_493 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 1, 4, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 1) (F3 := 3)
    (wits := wits17_3_493) (by decide)

private def wits17_3_494 : List ℕ :=
  [6, 6, 4, 2, 6, 2, 2, 6, 4, 6, 6]

private theorem ref17_3_494 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 1, 4, 4, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_3_494) (by decide)

private def wits17_3_495 : List ℕ :=
  [4, 4, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_495 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 1, 8, 2, 4, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 1) (F3 := 3)
    (wits := wits17_3_495) (by decide)

private def wits17_3_496 : List ℕ :=
  [4, 6]

private theorem ref17_3_496 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 1, 8, 4, 4, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 1) (F3 := 3)
    (wits := wits17_3_496) (by decide)

private def wits17_3_497 : List ℕ :=
  [2, 10, 2]

private theorem ref17_3_497 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 2, 1, 4, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_497) (by decide)

private def wits17_3_498 : List ℕ :=
  [4, 4, 2, 2, 2, 2, 4, 8, 12, 10, 2, 2, 4, 4, 4, 2, 2, 2, 4, 2, 2, 4, 4, 4, 2, 2, 2, 2, 4, 2, 4]

private theorem ref17_3_498 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 2, 1, 4, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_3_498) (by decide)

private def wits17_3_499 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 8]

private theorem ref17_3_499 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 2, 4, 1, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_499) (by decide)

private def wits17_3_500 : List ℕ :=
  [2, 2, 2, 8, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_500 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 2, 4, 1, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_3_500) (by decide)

private def wits17_3_501 : List ℕ :=
  [2, 4, 4, 4, 6, 4, 4, 2, 2, 4, 2, 4, 4, 4, 2, 4, 4, 2, 2, 6, 4, 2, 10, 2, 12, 4, 2, 2, 8, 4, 2,
   2, 4]

private theorem ref17_3_501 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 2, 4, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_3_501) (by decide)

private def wits17_3_502 : List ℕ :=
  [2, 2, 4, 4, 2, 2, 2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4]

private theorem ref17_3_502 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 2, 8, 1, 4, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_502) (by decide)

private def wits17_3_503 : List ℕ :=
  [2, 8, 4, 4, 4]

private theorem ref17_3_503 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 2, 8, 4, 4, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_503) (by decide)

private def wits17_3_504 : List ℕ :=
  [2, 2, 4, 2, 2, 4, 6, 2, 2, 2, 2, 4, 4, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_504 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 4, 1, 2, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_3_504) (by decide)

private def wits17_3_505 : List ℕ :=
  [2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2, 2, 4]

private theorem ref17_3_505 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 4, 1, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_3_505) (by decide)

private def wits17_3_506 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4]

private theorem ref17_3_506 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 4, 1, 4, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_3_506) (by decide)

private def wits17_3_507 : List ℕ :=
  [6, 2, 8, 2, 6, 4, 2, 6, 2, 2, 2, 2]

private theorem ref17_3_507 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 4, 2, 1, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_507) (by decide)

private def wits17_3_508 : List ℕ :=
  [2, 4, 2, 2, 2, 4, 2, 2, 2, 2, 4, 2]

private theorem ref17_3_508 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 4, 2, 1, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_3_508) (by decide)

private def wits17_3_509 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 4, 4, 6, 2, 2, 4, 4, 4, 2, 4, 2, 2, 12, 2, 2, 2, 10]

private theorem ref17_3_509 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 4, 2, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_3_509) (by decide)

private def wits17_3_510 : List ℕ :=
  [4, 6, 2, 2, 2, 4, 2, 2, 6, 2, 4, 2]

private theorem ref17_3_510 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 4, 4, 1, 2, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_510) (by decide)

private def wits17_3_511 : List ℕ :=
  [2, 12, 2, 2, 4]

private theorem ref17_3_511 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 4, 4, 1, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_3_511) (by decide)

private def wits17_3_512 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 2, 2, 4, 4, 4, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4]

private theorem ref17_3_512 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 4, 4, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_3_512) (by decide)

private def wits17_3_513 : List ℕ :=
  [2, 2, 4, 2, 2, 2, 2, 2, 4]

private theorem ref17_3_513 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 4, 8, 1, 2, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_3_513) (by decide)

private def wits17_3_514 : List ℕ :=
  [2, 2, 2, 2, 2, 2]

private theorem ref17_3_514 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 4, 8, 1, 4, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_514) (by decide)

private def wits17_3_515 : List ℕ :=
  [2, 2, 4, 4, 2, 2, 4, 2, 2, 2]

private theorem ref17_3_515 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 4, 8, 2, 4, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_3_515) (by decide)

private def wits17_3_516 : List ℕ :=
  [2, 2, 2, 4, 2, 6, 4, 4, 2, 2, 12, 4, 2, 2, 2, 2, 8, 2]

private theorem ref17_3_516 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 8, 1, 2, 4, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_3_516) (by decide)

private def wits17_3_517 : List ℕ :=
  [2, 4]

private theorem ref17_3_517 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 8, 1, 4, 4, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_3_517) (by decide)

private def wits17_3_518 : List ℕ :=
  [2, 12, 2, 6, 2, 2, 6, 6, 2, 4, 2, 6, 12, 4, 2, 2, 4, 2]

private theorem ref17_3_518 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 8, 2, 1, 4, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_3_518) (by decide)

private def wits17_3_519 : List ℕ :=
  [4, 2]

private theorem ref17_3_519 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 8, 2, 4, 4, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_3_519) (by decide)

private def wits17_3_520 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 4, 4, 2, 2, 2, 2, 2, 6, 2, 6, 2]

private theorem ref17_3_520 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 8, 4, 1, 2, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_3_520) (by decide)

private def wits17_3_521 : List ℕ :=
  [2, 2, 2, 4, 2, 2, 2, 10, 4]

private theorem ref17_3_521 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 8, 4, 1, 4, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_3_521) (by decide)

private def wits17_3_522 : List ℕ :=
  [2, 4, 2, 2, 4, 2, 2, 6]

private theorem ref17_3_522 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 9, 12, 8, 4, 2, 4, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_3_522) (by decide)

private def wits17_3_523 : List ℕ :=
  [4]

private theorem ref17_3_523 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 5, 1, 2, 4, 4, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_523) (by decide)

private def wits17_3_524 : List ℕ :=
  [10, 2, 4, 2, 2, 2, 2, 2, 2, 4, 2, 4, 4, 4, 2, 2, 2]

private theorem ref17_3_524 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 5, 1, 2, 4, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_524) (by decide)

private def wits17_3_525 : List ℕ :=
  [4, 4, 4, 4, 4, 4, 4]

private theorem ref17_3_525 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 5, 1, 4, 2, 4, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_525) (by decide)

private def wits17_3_526 : List ℕ :=
  [6, 4, 2, 2, 2, 30, 2, 2, 2, 2, 8, 4, 2, 2, 2, 2, 2, 4, 2, 2, 10, 6, 10, 8, 2, 2, 8, 2, 6, 6,
   2, 10, 2, 4, 4]

private theorem ref17_3_526 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 5, 1, 4, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_526) (by decide)

private def wits17_3_527 : List ℕ :=
  [4, 18, 4, 4, 4, 2, 4, 2, 4, 4, 4, 2, 4, 4, 4, 2, 4, 4, 4, 4, 4, 6, 4, 4, 4, 6, 6, 4, 2, 2, 4,
   2, 4, 6]

private theorem ref17_3_527 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 5, 1, 4, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_527) (by decide)

private def wits17_3_528 : List ℕ :=
  [6, 10, 18, 6, 4, 6, 2, 4, 2]

private theorem ref17_3_528 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 5, 1, 4, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_528) (by decide)

private def wits17_3_529 : List ℕ :=
  [8, 2, 8, 18, 8, 4, 2, 2, 2, 2, 2, 2, 2, 6, 8, 16, 4, 4, 4, 4, 6, 2, 2, 4, 2, 2,
   0x143224a6121ed030e18396965, 2, 2, 2, 4, 2, 4, 2, 2]

private theorem ref17_3_529 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 5, 1, 8, 2, 4, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_529) (by decide)

private def wits17_3_530 : List ℕ :=
  [4, 2]

private theorem ref17_3_530 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 5, 1, 8, 2, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_530) (by decide)

private def wits17_3_531 : List ℕ :=
  [4, 4]

private theorem ref17_3_531 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 5, 1, 8, 4, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_531) (by decide)

private def wits17_3_532 : List ℕ :=
  [10, 4, 8, 2, 2, 4, 2, 4, 4, 32, 8, 30, 2, 2, 4, 6, 2, 2, 2, 12, 2,
   0x20b0a5e33b4402a18a219c0ff, 4, 2, 2, 2, 2]

private theorem ref17_3_532 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 5, 1, 8, 4, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_532) (by decide)

private def wits17_3_533 : List ℕ :=
  [4, 6, 4, 2]

private theorem ref17_3_533 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 5, 4, 4, 1, 2, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_533) (by decide)

private def wits17_3_534 : List ℕ :=
  [8, 4, 8, 8, 22, 2, 6, 4, 4, 2, 2, 6, 4, 4, 8, 2, 2, 2, 6, 2, 4, 4, 4, 4]

private theorem ref17_3_534 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 5, 4, 4, 1, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_534) (by decide)

private def wits17_3_535 : List ℕ :=
  [2, 2, 2, 6, 2, 0x20f7358b5250731483104003b, 2, 2, 2, 6, 8, 12, 2, 2, 4, 6]

private theorem ref17_3_535 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 5, 4, 8, 1, 2, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_535) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `3`, slice `4` (`[421, 536)`). -/
theorem ref17_S08_t3 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T3)
    (hpm : List.ofFn d.pm ∈ canonMs17T3S4) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, (canonMs17T3S4_length ▸ (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_3_421 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_3_422 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_3_423 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_3_424 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_3_425 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_3_426 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_3_427 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_3_428 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_3_429 d hem (Option.some.inj h).symm
  | 9, _, h => exact ref17_3_430 d hem (Option.some.inj h).symm
  | 10, _, h => exact ref17_3_431 d hem (Option.some.inj h).symm
  | 11, _, h => exact ref17_3_432 d hem (Option.some.inj h).symm
  | 12, _, h => exact ref17_3_433 d hem (Option.some.inj h).symm
  | 13, _, h => exact ref17_3_434 d hem (Option.some.inj h).symm
  | 14, _, h => exact ref17_3_435 d hem (Option.some.inj h).symm
  | 15, _, h => exact ref17_3_436 d hem (Option.some.inj h).symm
  | 16, _, h => exact ref17_3_437 d hem (Option.some.inj h).symm
  | 17, _, h => exact ref17_3_438 d hem (Option.some.inj h).symm
  | 18, _, h => exact ref17_3_439 d hem (Option.some.inj h).symm
  | 19, _, h => exact ref17_3_440 d hem (Option.some.inj h).symm
  | 20, _, h => exact ref17_3_441 d hem (Option.some.inj h).symm
  | 21, _, h => exact ref17_3_442 d hem (Option.some.inj h).symm
  | 22, _, h => exact ref17_3_443 d hem (Option.some.inj h).symm
  | 23, _, h => exact ref17_3_444 d hem (Option.some.inj h).symm
  | 24, _, h => exact ref17_3_445 d hem (Option.some.inj h).symm
  | 25, _, h => exact ref17_3_446 d hem (Option.some.inj h).symm
  | 26, _, h => exact ref17_3_447 d hem (Option.some.inj h).symm
  | 27, _, h => exact ref17_3_448 d hem (Option.some.inj h).symm
  | 28, _, h => exact ref17_3_449 d hem (Option.some.inj h).symm
  | 29, _, h => exact ref17_3_450 d hem (Option.some.inj h).symm
  | 30, _, h => exact ref17_3_451 d hem (Option.some.inj h).symm
  | 31, _, h => exact ref17_3_452 d hem (Option.some.inj h).symm
  | 32, _, h => exact ref17_3_453 d hem (Option.some.inj h).symm
  | 33, _, h => exact ref17_3_454 d hem (Option.some.inj h).symm
  | 34, _, h => exact ref17_3_455 d hem (Option.some.inj h).symm
  | 35, _, h => exact ref17_3_456 d hem (Option.some.inj h).symm
  | 36, _, h => exact ref17_3_457 d hem (Option.some.inj h).symm
  | 37, _, h => exact ref17_3_458 d hem (Option.some.inj h).symm
  | 38, _, h => exact ref17_3_459 d hem (Option.some.inj h).symm
  | 39, _, h => exact ref17_3_460 d hem (Option.some.inj h).symm
  | 40, _, h => exact ref17_3_461 d hem (Option.some.inj h).symm
  | 41, _, h => exact ref17_3_462 d hem (Option.some.inj h).symm
  | 42, _, h => exact ref17_3_463 d hem (Option.some.inj h).symm
  | 43, _, h => exact ref17_3_464 d hem (Option.some.inj h).symm
  | 44, _, h => exact ref17_3_465 d hem (Option.some.inj h).symm
  | 45, _, h => exact ref17_3_466 d hem (Option.some.inj h).symm
  | 46, _, h => exact ref17_3_467 d hem (Option.some.inj h).symm
  | 47, _, h => exact ref17_3_468 d hem (Option.some.inj h).symm
  | 48, _, h => exact ref17_3_469 d hem (Option.some.inj h).symm
  | 49, _, h => exact ref17_3_470 d hem (Option.some.inj h).symm
  | 50, _, h => exact ref17_3_471 d hem (Option.some.inj h).symm
  | 51, _, h => exact ref17_3_472 d hem (Option.some.inj h).symm
  | 52, _, h => exact ref17_3_473 d hem (Option.some.inj h).symm
  | 53, _, h => exact ref17_3_474 d hem (Option.some.inj h).symm
  | 54, _, h => exact ref17_3_475 d hem (Option.some.inj h).symm
  | 55, _, h => exact ref17_3_476 d hem (Option.some.inj h).symm
  | 56, _, h => exact ref17_3_477 d hem (Option.some.inj h).symm
  | 57, _, h => exact ref17_3_478 d hem (Option.some.inj h).symm
  | 58, _, h => exact ref17_3_479 d hem (Option.some.inj h).symm
  | 59, _, h => exact ref17_3_480 d hem (Option.some.inj h).symm
  | 60, _, h => exact ref17_3_481 d hem (Option.some.inj h).symm
  | 61, _, h => exact ref17_3_482 d hem (Option.some.inj h).symm
  | 62, _, h => exact ref17_3_483 d hem (Option.some.inj h).symm
  | 63, _, h => exact ref17_3_484 d hem (Option.some.inj h).symm
  | 64, _, h => exact ref17_3_485 d hem (Option.some.inj h).symm
  | 65, _, h => exact ref17_3_486 d hem (Option.some.inj h).symm
  | 66, _, h => exact ref17_3_487 d hem (Option.some.inj h).symm
  | 67, _, h => exact ref17_3_488 d hem (Option.some.inj h).symm
  | 68, _, h => exact ref17_3_489 d hem (Option.some.inj h).symm
  | 69, _, h => exact ref17_3_490 d hem (Option.some.inj h).symm
  | 70, _, h => exact ref17_3_491 d hem (Option.some.inj h).symm
  | 71, _, h => exact ref17_3_492 d hem (Option.some.inj h).symm
  | 72, _, h => exact ref17_3_493 d hem (Option.some.inj h).symm
  | 73, _, h => exact ref17_3_494 d hem (Option.some.inj h).symm
  | 74, _, h => exact ref17_3_495 d hem (Option.some.inj h).symm
  | 75, _, h => exact ref17_3_496 d hem (Option.some.inj h).symm
  | 76, _, h => exact ref17_3_497 d hem (Option.some.inj h).symm
  | 77, _, h => exact ref17_3_498 d hem (Option.some.inj h).symm
  | 78, _, h => exact ref17_3_499 d hem (Option.some.inj h).symm
  | 79, _, h => exact ref17_3_500 d hem (Option.some.inj h).symm
  | 80, _, h => exact ref17_3_501 d hem (Option.some.inj h).symm
  | 81, _, h => exact ref17_3_502 d hem (Option.some.inj h).symm
  | 82, _, h => exact ref17_3_503 d hem (Option.some.inj h).symm
  | 83, _, h => exact ref17_3_504 d hem (Option.some.inj h).symm
  | 84, _, h => exact ref17_3_505 d hem (Option.some.inj h).symm
  | 85, _, h => exact ref17_3_506 d hem (Option.some.inj h).symm
  | 86, _, h => exact ref17_3_507 d hem (Option.some.inj h).symm
  | 87, _, h => exact ref17_3_508 d hem (Option.some.inj h).symm
  | 88, _, h => exact ref17_3_509 d hem (Option.some.inj h).symm
  | 89, _, h => exact ref17_3_510 d hem (Option.some.inj h).symm
  | 90, _, h => exact ref17_3_511 d hem (Option.some.inj h).symm
  | 91, _, h => exact ref17_3_512 d hem (Option.some.inj h).symm
  | 92, _, h => exact ref17_3_513 d hem (Option.some.inj h).symm
  | 93, _, h => exact ref17_3_514 d hem (Option.some.inj h).symm
  | 94, _, h => exact ref17_3_515 d hem (Option.some.inj h).symm
  | 95, _, h => exact ref17_3_516 d hem (Option.some.inj h).symm
  | 96, _, h => exact ref17_3_517 d hem (Option.some.inj h).symm
  | 97, _, h => exact ref17_3_518 d hem (Option.some.inj h).symm
  | 98, _, h => exact ref17_3_519 d hem (Option.some.inj h).symm
  | 99, _, h => exact ref17_3_520 d hem (Option.some.inj h).symm
  | 100, _, h => exact ref17_3_521 d hem (Option.some.inj h).symm
  | 101, _, h => exact ref17_3_522 d hem (Option.some.inj h).symm
  | 102, _, h => exact ref17_3_523 d hem (Option.some.inj h).symm
  | 103, _, h => exact ref17_3_524 d hem (Option.some.inj h).symm
  | 104, _, h => exact ref17_3_525 d hem (Option.some.inj h).symm
  | 105, _, h => exact ref17_3_526 d hem (Option.some.inj h).symm
  | 106, _, h => exact ref17_3_527 d hem (Option.some.inj h).symm
  | 107, _, h => exact ref17_3_528 d hem (Option.some.inj h).symm
  | 108, _, h => exact ref17_3_529 d hem (Option.some.inj h).symm
  | 109, _, h => exact ref17_3_530 d hem (Option.some.inj h).symm
  | 110, _, h => exact ref17_3_531 d hem (Option.some.inj h).symm
  | 111, _, h => exact ref17_3_532 d hem (Option.some.inj h).symm
  | 112, _, h => exact ref17_3_533 d hem (Option.some.inj h).symm
  | 113, _, h => exact ref17_3_534 d hem (Option.some.inj h).symm
  | 114, _, h => exact ref17_3_535 d hem (Option.some.inj h).symm
  | _ + 115, hk, _ => omega

end

end PaperLib.PointConfiguration
