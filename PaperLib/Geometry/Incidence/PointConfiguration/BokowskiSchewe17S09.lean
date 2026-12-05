module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweDecomp
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M2

import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweSound

/-!
# Bokowski–Schewe `(17_4)` Stage-3 Refutation Shard `S09`

Leaf-witnessed Stage-3 backtrack refutations (`checkM17` / `checkM17Mask`) for `(17_4)`.
-/

namespace PaperLib.PointConfiguration

public section

private def wits17_3_536 : List ℕ :=
  [2, 8, 2, 2, 4, 6, 2, 2, 2, 2, 2]

private theorem ref17_3_536 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 5, 4, 8, 1, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_536) (by decide)

private def wits17_3_537 : List ℕ :=
  [2, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 8, 2, 6, 2, 2, 6, 6, 2, 4, 30, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_537 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 5, 4, 8, 1, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_537) (by decide)

private def wits17_3_538 : List ℕ :=
  [2, 14, 2, 2, 4, 2, 2, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 2, 4, 12, 2, 2, 2, 4, 2, 6, 6, 2, 2,
   4, 2, 4, 8, 4, 8, 2, 10, 2]

private theorem ref17_3_538 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 5, 4, 8, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_538) (by decide)

private def wits17_3_539 : List ℕ :=
  [16, 16]

private theorem ref17_3_539 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 1, 2, 4, 4, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_3_539) (by decide)

private def wits17_3_540 : List ℕ :=
  [10, 10, 4, 2, 2, 6, 2, 2, 2, 2, 8, 12, 32, 20, 4, 2]

private theorem ref17_3_540 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 1, 2, 4, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_3_540) (by decide)

private def wits17_3_541 : List ℕ :=
  [4, 4, 18, 18, 6, 4, 6]

private theorem ref17_3_541 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 1, 4, 2, 4, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_541) (by decide)

private def wits17_3_542 : List ℕ :=
  [8, 4, 4, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_542 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 1, 4, 2, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_542) (by decide)

private def wits17_3_543 : List ℕ :=
  [4, 4, 4, 4, 10, 4, 12, 2, 4, 4, 2, 4, 4, 6, 4, 2, 4, 2, 4, 4, 16, 2, 4, 6, 4]

private theorem ref17_3_543 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 1, 4, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_543) (by decide)

private def wits17_3_544 : List ℕ :=
  [8, 10, 4, 2, 4, 4]

private theorem ref17_3_544 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 1, 8, 2, 4, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_544) (by decide)

private def wits17_3_545 : List ℕ :=
  [12, 10, 6, 6]

private theorem ref17_3_545 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 1, 8, 4, 4, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_545) (by decide)

private def wits17_3_546 : List ℕ :=
  [24]

private theorem ref17_3_546 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 2, 1, 4, 4, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_546) (by decide)

private def wits17_3_547 : List ℕ :=
  [4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 6, 2, 2, 4, 12, 4, 4, 0x1c9415e16ac86530e300a0737, 32, 2,
   8, 4, 2, 4, 4, 6, 4, 6, 2, 2, 2, 4]

private theorem ref17_3_547 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 2, 1, 4, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_3_547) (by decide)

private def wits17_3_548 : List ℕ :=
  [4, 2, 4, 2, 4, 4, 4, 4, 4]

private theorem ref17_3_548 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 2, 4, 1, 4, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_548) (by decide)

private def wits17_3_549 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 8, 4, 18, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_549 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 2, 4, 1, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_3_549) (by decide)

private def wits17_3_550 : List ℕ :=
  [2, 18, 18, 2, 24, 14, 18, 6, 4, 2, 10, 2, 2, 2]

private theorem ref17_3_550 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 2, 4, 4, 8, 1, 1, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_3_550) (by decide)

private def wits17_3_551 : List ℕ :=
  [2, 2, 2, 10, 6, 2, 2, 6, 2, 2, 6, 2]

private theorem ref17_3_551 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 2, 8, 1, 4, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_3_551) (by decide)

private def wits17_3_552 : List ℕ :=
  [10]

private theorem ref17_3_552 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 2, 8, 4, 4, 1, 1, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_3_552) (by decide)

private def wits17_3_553 : List ℕ :=
  [4, 4, 4, 2, 4, 2, 4, 4, 6, 4, 6, 4, 12, 2, 4, 18, 2, 2, 2, 2, 4, 6, 2, 2, 2, 4, 2, 2]

private theorem ref17_3_553 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 4, 1, 2, 4, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_553) (by decide)

private def wits17_3_554 : List ℕ :=
  [4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2, 2, 2, 6, 2, 6, 2, 2, 2, 2, 6, 2]

private theorem ref17_3_554 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 4, 1, 2, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_3_554) (by decide)

private def wits17_3_555 : List ℕ :=
  [2, 2, 2, 2, 2, 8, 2, 2, 2, 2, 2, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 6, 6, 2, 2, 6, 2, 4, 8, 2, 6,
   4, 2, 4, 2, 6, 4]

private theorem ref17_3_555 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 4, 1, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_3_555) (by decide)

private def wits17_3_556 : List ℕ :=
  [8, 4, 4, 6, 6, 4, 10, 12, 6, 4, 6, 6, 2]

private theorem ref17_3_556 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 4, 2, 1, 4, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_556) (by decide)

private def wits17_3_557 : List ℕ :=
  [2, 14, 2, 2, 6, 10, 6, 6, 2, 2, 6, 2, 2, 10, 2, 2, 2, 2, 2]

private theorem ref17_3_557 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 4, 2, 1, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_3_557) (by decide)

private def wits17_3_558 : List ℕ :=
  [2, 2, 2, 8, 8]

private theorem ref17_3_558 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 4, 2, 4, 8, 1, 1, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_3_558) (by decide)

private def wits17_3_559 : List ℕ :=
  [4, 4, 6, 4, 4, 2, 2, 6, 4, 2, 4, 4, 4, 4]

private theorem ref17_3_559 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 4, 4, 1, 2, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_559) (by decide)

private def wits17_3_560 : List ℕ :=
  [4, 4, 4, 4, 10, 2, 4, 2, 2, 4, 2, 6, 4, 2, 16, 2, 4]

private theorem ref17_3_560 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 4, 4, 1, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_560) (by decide)

private def wits17_3_561 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 6, 2]

private theorem ref17_3_561 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 4, 4, 2, 8, 1, 1, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_3_561) (by decide)

private def wits17_3_562 : List ℕ :=
  [2, 2, 10, 8, 8]

private theorem ref17_3_562 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 4, 8, 1, 2, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_562) (by decide)

private def wits17_3_563 : List ℕ :=
  [6, 6, 2, 2]

private theorem ref17_3_563 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 4, 8, 1, 4, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_563) (by decide)

private def wits17_3_564 : List ℕ :=
  [2, 2, 2, 2, 12, 4]

private theorem ref17_3_564 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 4, 8, 2, 4, 1, 1, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_564) (by decide)

private def wits17_3_565 : List ℕ :=
  [2, 2, 4, 12, 4, 12, 2, 2, 2, 10, 12, 2, 2, 2, 4, 8, 8, 10, 2, 20, 10, 14, 6, 8, 2, 2, 2, 4, 2,
   2, 4, 2, 2, 2, 4, 4, 2, 2]

private theorem ref17_3_565 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 8, 1, 2, 4, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_565) (by decide)

private def wits17_3_566 : List ℕ :=
  [2, 4, 2, 2]

private theorem ref17_3_566 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 8, 1, 4, 4, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_3_566) (by decide)

private def wits17_3_567 : List ℕ :=
  [4, 4, 2, 2, 8, 2, 4, 0x188691c24bd471aca60402877, 6, 2, 2, 4, 6, 2, 6, 6, 8, 6, 6, 2, 2, 2]

private theorem ref17_3_567 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 8, 2, 1, 4, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_3_567) (by decide)

private def wits17_3_568 : List ℕ :=
  [4, 4, 6, 6]

private theorem ref17_3_568 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 8, 2, 4, 4, 1, 1, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_3_568) (by decide)

private def wits17_3_569 : List ℕ :=
  [4, 8, 4, 8, 8, 2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 6, 6, 4, 2, 2, 2, 2, 2]

private theorem ref17_3_569 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 8, 4, 1, 2, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_569) (by decide)

private def wits17_3_570 : List ℕ :=
  [4, 8, 10, 2, 2, 18, 6, 6, 10, 4, 4]

private theorem ref17_3_570 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 8, 4, 1, 4, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_3_570) (by decide)

private def wits17_3_571 : List ℕ :=
  [2, 4, 4, 4, 4, 10, 10, 4, 4, 4, 10, 4]

private theorem ref17_3_571 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 8, 4, 2, 4, 1, 1, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_571) (by decide)

private def wits17_3_572 : List ℕ :=
  [2, 6, 2, 6, 10]

private theorem ref17_3_572 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 12, 12, 1, 2, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_3_572) (by decide)

private def wits17_3_573 : List ℕ :=
  [6, 2, 6, 4, 4, 2, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 4, 8]

private theorem ref17_3_573 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 12, 12, 1, 4, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_3_573) (by decide)

private def wits17_3_574 : List ℕ :=
  [6, 2, 2, 2, 4, 2, 2, 2, 2, 4, 4, 12, 8]

private theorem ref17_3_574 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 12, 12, 1, 8, 2, 4, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_3_574) (by decide)

private def wits17_3_575 : List ℕ :=
  [6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 8, 6, 8, 4, 2, 2, 2, 2, 4, 8, 2, 4, 2, 2, 2, 2, 8,
   4, 2, 8, 2, 4, 2, 2, 2, 10, 6, 12, 2, 2, 14, 2, 2, 6, 6, 20]

private theorem ref17_3_575 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 12, 12, 2, 1, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_3_575) (by decide)

private def wits17_3_576 : List ℕ :=
  [6, 2, 2, 4, 4, 2, 2, 2, 2, 2, 6, 6, 6, 2, 2, 2, 2, 2, 2, 6, 6, 6, 16, 12, 2, 2, 4, 2, 12, 6,
   6, 4, 4, 2, 4, 4]

private theorem ref17_3_576 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 12, 12, 2, 4, 1, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_3_576) (by decide)

private def wits17_3_577 : List ℕ :=
  [4, 2, 6, 6, 2, 2, 2, 2, 6, 28, 2, 4, 2, 2, 2, 10, 2, 4, 6, 4, 6, 2, 4, 4, 2, 4, 4, 2, 4, 2, 2,
   12, 12, 6, 6, 2]

private theorem ref17_3_577 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 12, 12, 2, 8, 1, 4, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_3_577) (by decide)

private def wits17_3_578 : List ℕ :=
  [2, 30, 2, 4, 2, 4]

private theorem ref17_3_578 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 12, 12, 4, 8, 1, 2, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_3_578) (by decide)

private def wits17_3_579 : List ℕ :=
  [2, 2, 2, 6, 2, 2, 6, 4, 2, 2, 2, 4, 4, 2, 4, 4, 6, 10]

private theorem ref17_3_579 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 10, 12, 12, 8, 4, 1, 2, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_3_579) (by decide)

private def wits17_3_580 : List ℕ :=
  [2, 4, 4, 4, 26, 14, 2, 4, 4, 8, 0x8352406740e12b1ed4096137, 0x10209cab491ae3006a83d80f1, 2, 6,
   4, 4, 2, 4, 14, 2, 4, 2, 2, 12, 6, 4]

private theorem ref17_3_580 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 5, 12, 8, 1, 2, 2, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_580) (by decide)

private def wits17_3_581 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 4, 6, 22, 2, 28, 22, 2, 0x14448cac389ae3002883d63bd, 14, 20, 22, 4, 2, 2, 2,
   14, 2, 2, 4, 16, 4, 8, 4, 30, 2, 2, 2, 2, 2, 2, 2, 6, 6]

private theorem ref17_3_581 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 5, 12, 8, 2, 1, 2, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_3_581) (by decide)

private def wits17_3_582 : List ℕ :=
  [2, 2, 2, 2, 8, 12, 2, 8, 8, 2, 12]

private theorem ref17_3_582 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 5, 12, 8, 8, 1, 2, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_582) (by decide)

private def wits17_3_583 : List ℕ :=
  [2, 4, 16, 2, 2, 4, 2, 8, 4, 2, 4, 2, 2, 2, 16, 4, 2, 4, 2, 2, 6, 12, 8, 4, 6, 6]

private theorem ref17_3_583 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 6, 12, 8, 1, 2, 2, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_583) (by decide)

private def wits17_3_584 : List ℕ :=
  [2, 2, 8, 2, 2, 2, 4, 8, 8, 8, 4, 8, 2, 2, 4, 2, 2, 2, 2, 4, 2, 2, 2, 8, 2, 2, 2, 2, 8, 8, 2,
   4, 8, 2, 2, 4, 6, 2, 2, 4, 2, 4, 2, 2, 2, 4, 2, 4, 2, 2, 2, 14, 22, 4, 2]

private theorem ref17_3_584 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 6, 12, 8, 1, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_584) (by decide)

private def wits17_3_585 : List ℕ :=
  [2, 6, 8, 4, 2, 2, 2, 2, 2, 2, 2, 6, 2, 4, 2, 4, 2, 2, 2, 4, 2, 2, 2, 2, 8, 4, 2, 4, 2, 2]

private theorem ref17_3_585 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 6, 12, 8, 8, 1, 2, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_585) (by decide)

private def wits17_3_586 : List ℕ :=
  [4, 2, 2, 4]

private theorem ref17_3_586 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 6, 12, 8, 8, 2, 2, 1, 1, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_586) (by decide)

private def wits17_3_587 : List ℕ :=
  [30, 2, 6, 4, 10, 12, 6, 2, 2]

private theorem ref17_3_587 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 9, 12, 1, 2, 2, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_3_587) (by decide)

private def wits17_3_588 : List ℕ :=
  [30, 6, 30, 6, 14, 10, 8, 2, 4, 2, 2, 2, 6, 2, 2, 2, 4, 4, 2, 2, 6, 2, 4]

private theorem ref17_3_588 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 9, 12, 1, 2, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_3_588) (by decide)

private def wits17_3_589 : List ℕ :=
  [4, 4, 2, 32, 4, 4]

private theorem ref17_3_589 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 9, 12, 1, 4, 2, 2, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_3_589) (by decide)

private def wits17_3_590 : List ℕ :=
  [6, 14, 2, 0x456a50438de08196e53027bb, 2, 2, 14, 2, 6, 14, 4, 2]

private theorem ref17_3_590 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 9, 12, 1, 4, 2, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_3_590) (by decide)

private def wits17_3_591 : List ℕ :=
  [22, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 26, 4, 16, 2, 26, 4, 2, 30, 2, 30, 2, 16, 4, 4, 30, 22]

private theorem ref17_3_591 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 9, 12, 2, 1, 2, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_3_591) (by decide)

private def wits17_3_592 : List ℕ :=
  [2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 2, 4, 4, 4, 4, 4, 16, 2, 4, 4, 6, 2, 2, 4, 6,
   2, 2, 4, 4]

private theorem ref17_3_592 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 9, 12, 2, 1, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_3_592) (by decide)

private def wits17_3_593 : List ℕ :=
  [2, 2, 4, 6, 18, 18, 14, 2, 4, 6, 2, 6, 2, 2, 4]

private theorem ref17_3_593 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 9, 12, 2, 4, 1, 2, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_3_593) (by decide)

private def wits17_3_594 : List ℕ :=
  [2, 2, 2, 6, 2, 2, 2, 2, 10, 4, 4, 4, 6, 2, 2, 2, 6, 2, 4, 4, 4]

private theorem ref17_3_594 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 9, 12, 2, 4, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_3_594) (by decide)

private def wits17_3_595 : List ℕ :=
  [2, 2, 6, 2, 18, 4, 2, 6, 4, 8, 2]

private theorem ref17_3_595 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 9, 12, 4, 1, 2, 2, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_595) (by decide)

private def wits17_3_596 : List ℕ :=
  [2, 2, 2, 2, 6, 16, 2, 2, 10, 24, 16, 2, 2, 2, 2, 2, 2, 6]

private theorem ref17_3_596 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 9, 12, 4, 1, 2, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_3_596) (by decide)

private def wits17_3_597 : List ℕ :=
  [2, 2, 4, 12, 6, 2, 2, 2, 2, 6, 4, 24, 10, 16, 16, 2, 2, 4, 8, 2, 16, 2, 2]

private theorem ref17_3_597 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 9, 12, 4, 2, 1, 2, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_597) (by decide)

private def wits17_3_598 : List ℕ :=
  [2, 2, 6, 2, 2, 6, 30, 2, 4, 4, 2, 4, 2, 2, 2, 16, 4, 2, 20, 6, 2, 2, 2, 2, 2, 4, 4, 16, 4, 2,
   4, 4, 4, 4, 2]

private theorem ref17_3_598 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 9, 12, 4, 2, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_3_598) (by decide)

private def wits17_3_599 : List ℕ :=
  [2, 6, 6, 14, 2, 34, 2]

private theorem ref17_3_599 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 9, 12, 4, 8, 1, 2, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_3_599) (by decide)

private def wits17_3_600 : List ℕ :=
  [4, 4, 4, 4, 6, 4, 8, 2]

private theorem ref17_3_600 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 9, 12, 4, 8, 2, 2, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_600) (by decide)

private def wits17_3_601 : List ℕ :=
  [6, 4, 4, 6, 4, 4, 2, 2, 2, 4, 4, 2]

private theorem ref17_3_601 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 10, 12, 1, 2, 2, 4, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_3_601) (by decide)

private def wits17_3_602 : List ℕ :=
  [4, 2, 2, 4, 10, 4, 10, 6, 2, 4, 24, 4, 4, 2, 2, 6, 8, 20, 2, 2, 2, 2]

private theorem ref17_3_602 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 10, 12, 1, 2, 2, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_3_602) (by decide)

private def wits17_3_603 : List ℕ :=
  [4, 6, 4, 4, 4, 4, 4]

private theorem ref17_3_603 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 10, 12, 1, 4, 2, 2, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_3_603) (by decide)

private def wits17_3_604 : List ℕ :=
  [14, 14, 10, 2, 2, 2, 4, 4, 4, 4, 2]

private theorem ref17_3_604 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 10, 12, 1, 4, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_3_604) (by decide)

private def wits17_3_605 : List ℕ :=
  [2, 2, 2, 10, 4]

private theorem ref17_3_605 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 10, 12, 1, 8, 2, 2, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_3_605) (by decide)

private def wits17_3_606 : List ℕ :=
  [2, 4, 2, 2, 2, 4, 6, 4, 4]

private theorem ref17_3_606 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 10, 12, 1, 8, 2, 4, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_3_606) (by decide)

private def wits17_3_607 : List ℕ :=
  [4, 2, 14, 2, 2, 2, 2, 2, 4, 4, 2, 4, 2, 2]

private theorem ref17_3_607 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 10, 12, 4, 1, 2, 2, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_607) (by decide)

private def wits17_3_608 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 8, 2, 2, 2, 2, 2, 2, 14, 18, 4, 2, 4, 2, 2, 4, 2, 2, 2, 2, 6, 20, 6, 8, 8,
   6, 4, 4, 4]

private theorem ref17_3_608 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 10, 12, 4, 1, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_3_608) (by decide)

private def wits17_3_609 : List ℕ :=
  [4, 2, 4, 18, 14, 4, 4, 4, 2, 4, 32, 4, 4, 2, 12, 6, 4, 6, 2, 2, 4, 2, 4, 4, 2, 2, 4, 2, 4, 2,
   4, 2, 4]

private theorem ref17_3_609 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 10, 12, 4, 2, 1, 2, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_609) (by decide)

private def wits17_3_610 : List ℕ :=
  [4, 8, 4, 2, 4, 4, 2, 2, 4, 2, 12, 4, 4, 2, 2, 2, 2, 4, 4, 2, 4, 6, 10, 2, 6, 6]

private theorem ref17_3_610 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 10, 12, 4, 2, 2, 8, 1, 1, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_3_610) (by decide)

private def wits17_3_611 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 2, 2, 2, 4, 4, 6, 6, 2, 6, 2, 2, 2, 2, 2, 16, 2, 4, 2]

private theorem ref17_3_611 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 10, 12, 4, 8, 1, 2, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 3) (F3 := 1)
    (wits := wits17_3_611) (by decide)

private def wits17_3_612 : List ℕ :=
  [2, 4, 2, 6, 4, 2]

private theorem ref17_3_612 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 10, 12, 4, 8, 2, 2, 1, 1, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_612) (by decide)

private def wits17_3_613 : List ℕ :=
  [30, 4, 56, 14, 6, 8, 24, 14, 4, 2, 2, 4, 22, 14, 12, 4, 4, 4, 2, 2, 2, 2]

private theorem ref17_3_613 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 5, 1, 2, 2, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_613) (by decide)

private def wits17_3_614 : List ℕ :=
  [30, 30, 32, 0x1cb19cb02090d0a8c04b1e9d3, 2, 2, 0x14e31d648310f0b462024a965]

private theorem ref17_3_614 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 5, 1, 8, 2, 2, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_614) (by decide)

private def wits17_3_615 : List ℕ :=
  [10, 2, 2]

private theorem ref17_3_615 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 5, 1, 8, 2, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_615) (by decide)

private def wits17_3_616 : List ℕ :=
  [8, 2, 2, 2, 2, 2, 2, 2, 4, 4, 2, 2, 6, 4, 2, 4, 2, 6, 36, 4, 2, 4, 14, 2, 2, 10, 4, 4, 2]

private theorem ref17_3_616 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 5, 2, 8, 1, 2, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_616) (by decide)

private def wits17_3_617 : List ℕ :=
  [2, 2, 2, 16, 2, 10, 2, 2, 2, 2, 2, 14, 14, 2, 30, 2, 2, 2, 2, 16, 2, 2, 2, 12, 12, 2,
   0xc01102a4b0e32c10d5b9e9d3]

private theorem ref17_3_617 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 5, 2, 8, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_617) (by decide)

private def wits17_3_618 : List ℕ :=
  [2, 2, 2, 4, 2, 2]

private theorem ref17_3_618 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 5, 8, 8, 1, 2, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_618) (by decide)

private def wits17_3_619 : List ℕ :=
  [14, 14, 14, 14, 4, 4, 4, 2, 6, 4, 4]

private theorem ref17_3_619 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 6, 1, 2, 2, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_3_619) (by decide)

private def wits17_3_620 : List ℕ :=
  [10, 2, 4, 2, 4, 2, 2, 4, 4, 2]

private theorem ref17_3_620 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 6, 1, 8, 2, 2, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_3_620) (by decide)

private def wits17_3_621 : List ℕ :=
  [4, 4, 4, 8, 32, 30, 8, 2, 4, 2, 2, 4, 2, 6, 14, 2, 2, 14, 2, 10, 2, 14, 2, 2, 2, 22]

private theorem ref17_3_621 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 6, 1, 8, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_3_621) (by decide)

private def wits17_3_622 : List ℕ :=
  [4, 4, 2, 6, 2, 4, 4, 2, 2, 14, 12, 14, 14, 6, 14, 2, 6, 4, 4, 4, 10, 12, 2, 2, 12, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 6, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_622 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 6, 2, 1, 2, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_3_622) (by decide)

private def wits17_3_623 : List ℕ :=
  [2, 2, 4, 2, 12, 10, 12, 2, 30, 12, 4, 2, 2, 6, 2, 12, 4, 6, 4, 4, 2, 2]

private theorem ref17_3_623 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 6, 2, 8, 1, 2, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_3_623) (by decide)

private def wits17_3_624 : List ℕ :=
  [2, 4, 2, 2, 6, 2, 12, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_624 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 6, 2, 8, 2, 8, 1, 1, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_3_624) (by decide)

private def wits17_3_625 : List ℕ :=
  [10, 10, 12, 2, 2, 2, 2, 6, 6, 6, 2, 6, 2, 2, 2, 6, 2, 2, 4, 4, 4, 4, 2, 2, 4, 4, 4, 2, 2, 4,
   4, 2, 2, 2, 2, 2, 12]

private theorem ref17_3_625 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 6, 8, 8, 1, 2, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_3_625) (by decide)

private def wits17_3_626 : List ℕ :=
  [14, 14]

private theorem ref17_3_626 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 6, 8, 8, 2, 2, 1, 1, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_3_626) (by decide)

private def wits17_3_627 : List ℕ :=
  [2, 8, 14, 6, 12, 12, 30, 2, 2, 4, 4, 4, 10, 2, 2, 8, 4, 2, 2, 2]

private theorem ref17_3_627 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 9, 1, 2, 2, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_3_627) (by decide)

private def wits17_3_628 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 10, 6, 4, 2, 18, 2, 2, 2, 4, 4, 2, 4, 2, 2, 4, 2, 2, 2, 4, 2, 2, 2, 4, 2]

private theorem ref17_3_628 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 9, 1, 2, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_3_628) (by decide)

private def wits17_3_629 : List ℕ :=
  [2, 4, 2, 2, 2, 4, 16, 2, 4, 2, 2, 4, 4]

private theorem ref17_3_629 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 9, 1, 4, 2, 2, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_629) (by decide)

private def wits17_3_630 : List ℕ :=
  [2, 2, 2, 2, 24]

private theorem ref17_3_630 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 9, 1, 4, 2, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_3_630) (by decide)

private def wits17_3_631 : List ℕ :=
  [14, 14, 16, 16, 4, 4, 16, 2]

private theorem ref17_3_631 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 9, 1, 8, 2, 2, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_3_631) (by decide)

private def wits17_3_632 : List ℕ :=
  [6, 2, 30]

private theorem ref17_3_632 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 12, 12, 9, 1, 8, 2, 4, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_3_632) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `3`, slice `5` (`[536, 633)`). -/
theorem ref17_S09_t3 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T3)
    (hpm : List.ofFn d.pm ∈ canonMs17T3S5) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, (canonMs17T3S5_length ▸ (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_3_536 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_3_537 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_3_538 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_3_539 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_3_540 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_3_541 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_3_542 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_3_543 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_3_544 d hem (Option.some.inj h).symm
  | 9, _, h => exact ref17_3_545 d hem (Option.some.inj h).symm
  | 10, _, h => exact ref17_3_546 d hem (Option.some.inj h).symm
  | 11, _, h => exact ref17_3_547 d hem (Option.some.inj h).symm
  | 12, _, h => exact ref17_3_548 d hem (Option.some.inj h).symm
  | 13, _, h => exact ref17_3_549 d hem (Option.some.inj h).symm
  | 14, _, h => exact ref17_3_550 d hem (Option.some.inj h).symm
  | 15, _, h => exact ref17_3_551 d hem (Option.some.inj h).symm
  | 16, _, h => exact ref17_3_552 d hem (Option.some.inj h).symm
  | 17, _, h => exact ref17_3_553 d hem (Option.some.inj h).symm
  | 18, _, h => exact ref17_3_554 d hem (Option.some.inj h).symm
  | 19, _, h => exact ref17_3_555 d hem (Option.some.inj h).symm
  | 20, _, h => exact ref17_3_556 d hem (Option.some.inj h).symm
  | 21, _, h => exact ref17_3_557 d hem (Option.some.inj h).symm
  | 22, _, h => exact ref17_3_558 d hem (Option.some.inj h).symm
  | 23, _, h => exact ref17_3_559 d hem (Option.some.inj h).symm
  | 24, _, h => exact ref17_3_560 d hem (Option.some.inj h).symm
  | 25, _, h => exact ref17_3_561 d hem (Option.some.inj h).symm
  | 26, _, h => exact ref17_3_562 d hem (Option.some.inj h).symm
  | 27, _, h => exact ref17_3_563 d hem (Option.some.inj h).symm
  | 28, _, h => exact ref17_3_564 d hem (Option.some.inj h).symm
  | 29, _, h => exact ref17_3_565 d hem (Option.some.inj h).symm
  | 30, _, h => exact ref17_3_566 d hem (Option.some.inj h).symm
  | 31, _, h => exact ref17_3_567 d hem (Option.some.inj h).symm
  | 32, _, h => exact ref17_3_568 d hem (Option.some.inj h).symm
  | 33, _, h => exact ref17_3_569 d hem (Option.some.inj h).symm
  | 34, _, h => exact ref17_3_570 d hem (Option.some.inj h).symm
  | 35, _, h => exact ref17_3_571 d hem (Option.some.inj h).symm
  | 36, _, h => exact ref17_3_572 d hem (Option.some.inj h).symm
  | 37, _, h => exact ref17_3_573 d hem (Option.some.inj h).symm
  | 38, _, h => exact ref17_3_574 d hem (Option.some.inj h).symm
  | 39, _, h => exact ref17_3_575 d hem (Option.some.inj h).symm
  | 40, _, h => exact ref17_3_576 d hem (Option.some.inj h).symm
  | 41, _, h => exact ref17_3_577 d hem (Option.some.inj h).symm
  | 42, _, h => exact ref17_3_578 d hem (Option.some.inj h).symm
  | 43, _, h => exact ref17_3_579 d hem (Option.some.inj h).symm
  | 44, _, h => exact ref17_3_580 d hem (Option.some.inj h).symm
  | 45, _, h => exact ref17_3_581 d hem (Option.some.inj h).symm
  | 46, _, h => exact ref17_3_582 d hem (Option.some.inj h).symm
  | 47, _, h => exact ref17_3_583 d hem (Option.some.inj h).symm
  | 48, _, h => exact ref17_3_584 d hem (Option.some.inj h).symm
  | 49, _, h => exact ref17_3_585 d hem (Option.some.inj h).symm
  | 50, _, h => exact ref17_3_586 d hem (Option.some.inj h).symm
  | 51, _, h => exact ref17_3_587 d hem (Option.some.inj h).symm
  | 52, _, h => exact ref17_3_588 d hem (Option.some.inj h).symm
  | 53, _, h => exact ref17_3_589 d hem (Option.some.inj h).symm
  | 54, _, h => exact ref17_3_590 d hem (Option.some.inj h).symm
  | 55, _, h => exact ref17_3_591 d hem (Option.some.inj h).symm
  | 56, _, h => exact ref17_3_592 d hem (Option.some.inj h).symm
  | 57, _, h => exact ref17_3_593 d hem (Option.some.inj h).symm
  | 58, _, h => exact ref17_3_594 d hem (Option.some.inj h).symm
  | 59, _, h => exact ref17_3_595 d hem (Option.some.inj h).symm
  | 60, _, h => exact ref17_3_596 d hem (Option.some.inj h).symm
  | 61, _, h => exact ref17_3_597 d hem (Option.some.inj h).symm
  | 62, _, h => exact ref17_3_598 d hem (Option.some.inj h).symm
  | 63, _, h => exact ref17_3_599 d hem (Option.some.inj h).symm
  | 64, _, h => exact ref17_3_600 d hem (Option.some.inj h).symm
  | 65, _, h => exact ref17_3_601 d hem (Option.some.inj h).symm
  | 66, _, h => exact ref17_3_602 d hem (Option.some.inj h).symm
  | 67, _, h => exact ref17_3_603 d hem (Option.some.inj h).symm
  | 68, _, h => exact ref17_3_604 d hem (Option.some.inj h).symm
  | 69, _, h => exact ref17_3_605 d hem (Option.some.inj h).symm
  | 70, _, h => exact ref17_3_606 d hem (Option.some.inj h).symm
  | 71, _, h => exact ref17_3_607 d hem (Option.some.inj h).symm
  | 72, _, h => exact ref17_3_608 d hem (Option.some.inj h).symm
  | 73, _, h => exact ref17_3_609 d hem (Option.some.inj h).symm
  | 74, _, h => exact ref17_3_610 d hem (Option.some.inj h).symm
  | 75, _, h => exact ref17_3_611 d hem (Option.some.inj h).symm
  | 76, _, h => exact ref17_3_612 d hem (Option.some.inj h).symm
  | 77, _, h => exact ref17_3_613 d hem (Option.some.inj h).symm
  | 78, _, h => exact ref17_3_614 d hem (Option.some.inj h).symm
  | 79, _, h => exact ref17_3_615 d hem (Option.some.inj h).symm
  | 80, _, h => exact ref17_3_616 d hem (Option.some.inj h).symm
  | 81, _, h => exact ref17_3_617 d hem (Option.some.inj h).symm
  | 82, _, h => exact ref17_3_618 d hem (Option.some.inj h).symm
  | 83, _, h => exact ref17_3_619 d hem (Option.some.inj h).symm
  | 84, _, h => exact ref17_3_620 d hem (Option.some.inj h).symm
  | 85, _, h => exact ref17_3_621 d hem (Option.some.inj h).symm
  | 86, _, h => exact ref17_3_622 d hem (Option.some.inj h).symm
  | 87, _, h => exact ref17_3_623 d hem (Option.some.inj h).symm
  | 88, _, h => exact ref17_3_624 d hem (Option.some.inj h).symm
  | 89, _, h => exact ref17_3_625 d hem (Option.some.inj h).symm
  | 90, _, h => exact ref17_3_626 d hem (Option.some.inj h).symm
  | 91, _, h => exact ref17_3_627 d hem (Option.some.inj h).symm
  | 92, _, h => exact ref17_3_628 d hem (Option.some.inj h).symm
  | 93, _, h => exact ref17_3_629 d hem (Option.some.inj h).symm
  | 94, _, h => exact ref17_3_630 d hem (Option.some.inj h).symm
  | 95, _, h => exact ref17_3_631 d hem (Option.some.inj h).symm
  | 96, _, h => exact ref17_3_632 d hem (Option.some.inj h).symm
  | _ + 97, hk, _ => omega

end

end PaperLib.PointConfiguration
