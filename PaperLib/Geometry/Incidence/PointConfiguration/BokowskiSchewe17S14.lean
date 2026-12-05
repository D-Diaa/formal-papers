module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweDecomp
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M3

import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweSound

/-!
# Bokowski–Schewe `(17_4)` Stage-3 Refutation Shard `S14`

Leaf-witnessed Stage-3 backtrack refutations (`checkM17` / `checkM17Mask`) for `(17_4)`.
-/

namespace PaperLib.PointConfiguration

public section

private def w17_6_31_p0 : List ℕ :=
  [2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 8, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2]

private theorem chk17_6_31_p0 :
    checkM17Mask cat17 em17T6 [3, 3, 12, 7, 1, 4, 8, 4, 8, 2, 8, 0, 0]
      3 2 1 0 8388607 w17_6_31_p0 = true := by decide

private def w17_6_31_p1 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 8, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 8, 2, 4, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem chk17_6_31_p1 :
    checkM17Mask cat17 em17T6 [3, 3, 12, 7, 1, 4, 8, 4, 8, 2, 8, 0, 0]
      3 2 1 0 260046848 w17_6_31_p1 = true := by decide

private theorem ref17_6_31 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 12, 7, 1, 4, 8, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d := by
  refine not_decompGood_of_checkM17Split cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (parts := [
      (8388607, w17_6_31_p0),
      (260046848, w17_6_31_p1)
    ]) (by decide) (by decide) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | hp
  · exact chk17_6_31_p0
  subst hp; exact chk17_6_31_p1

private def wits17_6_32 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2]

private theorem ref17_6_32 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 12, 7, 1, 4, 8, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_6_32) (by decide)

private def wits17_6_33 : List ℕ :=
  [2, 2, 2, 8, 2, 2, 2, 2, 2, 2, 8, 2, 2, 2, 2, 4, 8, 2, 6, 2, 2, 2, 2, 2, 4, 2, 4, 6]

private theorem ref17_6_33 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 12, 7, 4, 1, 8, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_33) (by decide)

private def wits17_6_34 : List ℕ :=
  [4, 4, 4, 2, 2, 2, 2, 4, 2, 4, 2, 2, 6, 2, 2, 2, 2, 10, 4, 2, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 6, 4, 6, 6, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 4, 2, 2, 2, 4, 6, 2,
   2, 2, 2, 6, 2, 2, 2, 4, 2, 2, 2, 4, 4, 6, 2, 2, 2, 2, 4, 4, 2, 2, 8, 6, 2, 2, 6, 4, 2,
   0xc3004823960f4316d53927f3, 4, 2, 2, 2, 8, 8, 6, 4, 4, 4, 2, 4, 4, 4, 4, 2]

private theorem ref17_6_34 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 12, 7, 4, 1, 8, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_6_34) (by decide)

private def wits17_6_35 : List ℕ :=
  [2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 6, 6, 2, 2, 2, 2, 6, 4, 2, 2,
   6, 4, 6, 6, 4, 2, 2]

private theorem ref17_6_35 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 12, 7, 4, 1, 8, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_6_35) (by decide)

private def wits17_6_36 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 8, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 4, 6, 6, 2, 8, 2, 4, 2, 2, 6, 6, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 4, 6, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4]

private theorem ref17_6_36 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 12, 7, 4, 4, 8, 8, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_36) (by decide)

private def wits17_6_37 : List ℕ :=
  [2, 2, 6, 4, 2, 2, 4, 4, 6, 6, 6]

private theorem ref17_6_37 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 12, 7, 8, 1, 8, 2, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_37) (by decide)

private def wits17_6_38 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 6, 4, 2, 2, 2, 2, 8, 4, 0x20c189000bca74b8ca23567f3, 4,
   4, 4, 4, 4, 10, 6, 6, 2, 6]

private theorem ref17_6_38 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 12, 7, 8, 1, 8, 4, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_38) (by decide)

private def wits17_6_39 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 6, 6, 6, 4, 2, 2, 2, 6, 6, 2, 2, 2, 2, 4, 4, 6, 6, 2, 6, 6,
   4, 4, 6, 6, 2, 2, 2, 2, 6, 6, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 6, 4, 6, 2, 2, 6, 2, 2,
   4, 4, 6, 6, 6, 6, 2, 2, 6, 4, 2, 2, 6, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 6, 2, 2, 4, 6, 4, 6, 2, 4, 6, 6, 2, 4, 6, 6, 6, 4, 4, 4, 6, 2, 2, 6]

private theorem ref17_6_39 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 12, 7, 8, 4, 8, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_6_39) (by decide)

private def wits17_6_40 : List ℕ :=
  [2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 14, 2, 4, 2, 2, 8, 2, 2,
   2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 12, 4, 2, 4, 14, 2, 2, 12, 4, 2]

private theorem ref17_6_40 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 12, 13, 1, 2, 4, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_6_40) (by decide)

private def wits17_6_41 : List ℕ :=
  [2, 2, 2, 8, 4, 2, 4, 4, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_41 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 12, 13, 1, 2, 4, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_6_41) (by decide)

private def wits17_6_42 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_42 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 12, 13, 1, 4, 4, 8, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_42) (by decide)

private def wits17_6_43 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_43 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 12, 13, 1, 4, 8, 4, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_6_43) (by decide)

private def wits17_6_44 : List ℕ :=
  [2, 2, 6, 4, 4, 6, 4, 4, 4, 14, 4, 2, 4, 4, 4, 4, 4, 2, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 6, 4,
   4, 4, 2]

private theorem ref17_6_44 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 12, 13, 2, 1, 4, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_6_44) (by decide)

private def wits17_6_45 : List ℕ :=
  [4, 4, 0x170090603b44943d862b94017, 4, 2, 4, 2, 6, 4]

private theorem ref17_6_45 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 12, 13, 2, 1, 4, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_6_45) (by decide)

private def wits17_6_46 : List ℕ :=
  [6, 2, 6, 4, 4, 2]

private theorem ref17_6_46 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 12, 13, 2, 4, 4, 8, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_46) (by decide)

private def wits17_6_47 : List ℕ :=
  [2, 2, 4, 2, 2, 2, 4, 2, 2, 2, 2, 2, 4, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 4, 6, 2, 2,
   2, 2, 2, 4, 2, 4, 2, 2, 6, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 4, 6, 2, 4, 2, 6, 2, 2, 2, 2, 4, 2,
   2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 2, 2, 2]

private theorem ref17_6_47 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 12, 13, 2, 4, 8, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_6_47) (by decide)

private def wits17_6_48 : List ℕ :=
  [4, 6, 2, 2, 2, 2, 4, 2, 4, 4, 4, 4, 2, 2, 6, 4, 2, 2, 2, 2, 6, 4, 6, 4, 4, 2, 2, 2, 2, 4, 2,
   2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 4, 2, 2, 2, 2, 2, 2, 16, 2, 6, 2, 2, 2, 2, 6, 4]

private theorem ref17_6_48 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 12, 13, 4, 1, 2, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_6_48) (by decide)

private def wits17_6_49 : List ℕ :=
  [20, 2, 4, 8, 6, 2, 2, 2, 4, 4, 2, 6, 2, 2, 2, 6, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_49 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 12, 13, 4, 1, 2, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_6_49) (by decide)

private def wits17_6_50 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 2, 8, 2, 4, 2, 2, 2, 2, 6, 2, 8, 2, 2, 4, 2, 2, 2, 4, 4, 4, 4, 2, 6, 2, 6,
   6, 6, 2, 2, 2, 4, 4, 4]

private theorem ref17_6_50 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 12, 13, 4, 1, 4, 2, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_6_50) (by decide)

private def wits17_6_51 : List ℕ :=
  [2, 4, 4, 2, 2, 2, 4, 2, 2, 2, 4, 2, 2, 4, 4, 2, 4]

private theorem ref17_6_51 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 12, 13, 4, 1, 4, 8, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_6_51) (by decide)

private def wits17_6_52 : List ℕ :=
  [4, 4, 6, 2, 2, 2, 8, 6, 6, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 4, 2, 2,
   4, 4, 2, 2, 2, 4, 4, 2, 2, 6, 2, 2, 4, 2, 2, 2, 2]

private theorem ref17_6_52 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 12, 13, 4, 1, 8, 2, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_6_52) (by decide)

private def wits17_6_53 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 12, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 12, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 4, 2, 2, 2, 2, 2, 18, 2, 2, 2, 6, 6, 2, 6, 2, 4, 2, 6, 6, 4, 2, 2, 2, 2, 2, 2, 8, 8, 4,
   2, 2, 4, 6, 2, 4]

private theorem ref17_6_53 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 12, 13, 4, 1, 8, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_6_53) (by decide)

private def wits17_6_54 : List ℕ :=
  [4, 4, 2, 2, 4, 2, 2, 2, 2, 2, 2, 4, 2, 4, 2, 2, 4, 2, 4, 6, 4, 6, 4, 2, 2, 2, 2, 2, 2, 4, 2,
   2, 4, 6, 4, 4, 4, 2, 2, 2, 4, 2, 4, 4]

private theorem ref17_6_54 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 12, 13, 4, 1, 8, 4, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_6_54) (by decide)

private def wits17_6_55 : List ℕ :=
  [2, 2, 4, 2, 4, 2, 2, 6, 4, 2, 2, 2, 4, 2, 2, 2, 2, 2, 6, 2, 2, 14, 2, 2, 4, 6, 2, 2, 4, 2, 2,
   2, 6, 2, 2, 2, 2, 2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 6, 2, 2, 2, 2, 2, 6, 2, 2]

private theorem ref17_6_55 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 12, 13, 4, 2, 4, 8, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_55) (by decide)

private def wits17_6_56 : List ℕ :=
  [6, 2, 6, 2, 2, 2, 2, 2, 2, 6, 2, 2, 6, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 6, 2, 2, 2, 4, 2, 2,
   4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 2, 2, 6, 2, 18, 6, 2, 2, 2, 4, 2, 12, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 4, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 6, 2, 2, 4, 2, 6, 2, 2, 6, 2, 2, 6, 2, 4, 2, 4, 2, 2,
   2, 2, 2, 6, 2, 2, 2, 2, 2, 4, 4, 2, 2]

private theorem ref17_6_56 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 3, 12, 13, 4, 2, 8, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_6_56) (by decide)

private def wits17_6_57 : List ℕ :=
  []

private theorem ref17_6_57 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 6, 7, 8, 1, 8, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_6_57) (by decide)

private def wits17_6_58 : List ℕ :=
  []

private theorem ref17_6_58 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 6, 7, 8, 1, 8, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_6_58) (by decide)

private def wits17_6_59 : List ℕ :=
  []

private theorem ref17_6_59 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 6, 7, 8, 4, 8, 2, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_6_59) (by decide)

private def wits17_6_60 : List ℕ :=
  [2, 4, 2, 2, 2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 6, 4, 2, 2, 6, 4]

private theorem ref17_6_60 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 6, 11, 8, 1, 4, 2, 4, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_6_60) (by decide)

private def wits17_6_61 : List ℕ :=
  [6, 2, 2, 2, 4, 6, 2, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 4, 2, 2, 2, 2, 2, 6, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2, 2, 2, 4, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   6, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4]

private theorem ref17_6_61 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 6, 11, 8, 1, 4, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_6_61) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `6`, slice `1` (`[31, 62)`). -/
theorem ref17_S14_t6 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T6)
    (hpm : List.ofFn d.pm ∈ (canonMs17T6.drop 31).take 31) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, ((show ((canonMs17T6.drop 31).take 31).length = 31 from rfl) ▸
      (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_6_31 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_6_32 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_6_33 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_6_34 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_6_35 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_6_36 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_6_37 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_6_38 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_6_39 d hem (Option.some.inj h).symm
  | 9, _, h => exact ref17_6_40 d hem (Option.some.inj h).symm
  | 10, _, h => exact ref17_6_41 d hem (Option.some.inj h).symm
  | 11, _, h => exact ref17_6_42 d hem (Option.some.inj h).symm
  | 12, _, h => exact ref17_6_43 d hem (Option.some.inj h).symm
  | 13, _, h => exact ref17_6_44 d hem (Option.some.inj h).symm
  | 14, _, h => exact ref17_6_45 d hem (Option.some.inj h).symm
  | 15, _, h => exact ref17_6_46 d hem (Option.some.inj h).symm
  | 16, _, h => exact ref17_6_47 d hem (Option.some.inj h).symm
  | 17, _, h => exact ref17_6_48 d hem (Option.some.inj h).symm
  | 18, _, h => exact ref17_6_49 d hem (Option.some.inj h).symm
  | 19, _, h => exact ref17_6_50 d hem (Option.some.inj h).symm
  | 20, _, h => exact ref17_6_51 d hem (Option.some.inj h).symm
  | 21, _, h => exact ref17_6_52 d hem (Option.some.inj h).symm
  | 22, _, h => exact ref17_6_53 d hem (Option.some.inj h).symm
  | 23, _, h => exact ref17_6_54 d hem (Option.some.inj h).symm
  | 24, _, h => exact ref17_6_55 d hem (Option.some.inj h).symm
  | 25, _, h => exact ref17_6_56 d hem (Option.some.inj h).symm
  | 26, _, h => exact ref17_6_57 d hem (Option.some.inj h).symm
  | 27, _, h => exact ref17_6_58 d hem (Option.some.inj h).symm
  | 28, _, h => exact ref17_6_59 d hem (Option.some.inj h).symm
  | 29, _, h => exact ref17_6_60 d hem (Option.some.inj h).symm
  | 30, _, h => exact ref17_6_61 d hem (Option.some.inj h).symm
  | _ + 31, hk, _ => omega

end

end PaperLib.PointConfiguration
