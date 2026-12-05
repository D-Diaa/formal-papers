module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweDecomp
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M3

import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweSound

/-!
# Bokowski–Schewe `(17_4)` Stage-3 Refutation Shard `S17`

Leaf-witnessed Stage-3 backtrack refutations (`checkM17` / `checkM17Mask`) for `(17_4)`.
-/

namespace PaperLib.PointConfiguration

public section

private def wits17_6_149 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_149 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 1, 8, 8, 2, 4, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_6_149) (by decide)

private def wits17_6_150 : List ℕ :=
  [4, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_150 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 2, 1, 4, 2, 4, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_150) (by decide)

private def wits17_6_151 : List ℕ :=
  [2, 4, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2, 2, 2]

private theorem ref17_6_151 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 2, 1, 4, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_151) (by decide)

private def wits17_6_152 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 2, 2, 4, 10, 2, 2, 2, 4, 2, 8, 2, 2, 2]

private theorem ref17_6_152 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 2, 1, 8, 2, 4, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_152) (by decide)

private def wits17_6_153 : List ℕ :=
  [2, 2, 2, 2, 4, 6, 6, 2, 2, 2, 2, 2, 4]

private theorem ref17_6_153 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 2, 1, 8, 2, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_6_153) (by decide)

private def wits17_6_154 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_154 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 2, 4, 4, 1, 2, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_154) (by decide)

private def wits17_6_155 : List ℕ :=
  [2, 2, 4, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_155 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 2, 4, 4, 2, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_155) (by decide)

private def wits17_6_156 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 4, 4, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 4, 2]

private theorem ref17_6_156 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 2, 4, 8, 1, 2, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_156) (by decide)

private def wits17_6_157 : List ℕ :=
  [2, 2, 4, 2, 2, 2, 2, 2, 10, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_157 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 2, 4, 8, 2, 4, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_157) (by decide)

private def wits17_6_158 : List ℕ :=
  [2, 2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4,
   2, 2, 2, 2, 2, 2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 2, 2, 2, 2, 2]

private theorem ref17_6_158 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 2, 4, 8, 2, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_158) (by decide)

private def wits17_6_159 : List ℕ :=
  [2, 4, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_159 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 2, 8, 8, 1, 2, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_159) (by decide)

private def wits17_6_160 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 2, 2, 4]

private theorem ref17_6_160 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 2, 8, 8, 2, 4, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_160) (by decide)

private def wits17_6_161 : List ℕ :=
  [2, 2, 6, 4, 2, 2, 2, 2, 4, 4, 2, 2, 2, 2, 2]

private theorem ref17_6_161 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 4, 1, 2, 2, 4, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_6_161) (by decide)

private def wits17_6_162 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 2, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 2, 2, 2, 4, 2, 2,
   2, 2, 2, 2, 2, 4, 4, 4, 4, 2, 2, 2, 2, 2]

private theorem ref17_6_162 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 4, 1, 2, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_6_162) (by decide)

private def wits17_6_163 : List ℕ :=
  [4, 2, 2, 2, 2, 4, 6, 2, 2, 2, 4, 2, 2, 4, 2, 2]

private theorem ref17_6_163 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 4, 1, 4, 2, 2, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_6_163) (by decide)

private def wits17_6_164 : List ℕ :=
  [2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 6, 6, 2, 2, 2,
   2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_164 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 4, 1, 4, 2, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_164) (by decide)

private def wits17_6_165 : List ℕ :=
  [4, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2, 4, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2]

private theorem ref17_6_165 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 4, 1, 8, 2, 2, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_6_165) (by decide)

private def wits17_6_166 : List ℕ :=
  [2, 4, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 4, 4, 2, 2, 4, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 6, 4, 2, 4, 4, 2, 2, 2]

private theorem ref17_6_166 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 4, 1, 8, 2, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_6_166) (by decide)

private def wits17_6_167 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 2, 2, 2, 4, 4, 2, 2, 2, 4, 2, 4, 6, 2, 2, 2, 12, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2, 2, 2, 6, 2, 2, 6, 2, 4, 2, 2, 4, 4, 2, 2, 4, 2, 4, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 4, 4, 2, 2,
   2, 2, 2, 4]

private theorem ref17_6_167 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 4, 1, 8, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_6_167) (by decide)

private def wits17_6_168 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_168 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 4, 2, 4, 1, 2, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_168) (by decide)

private def wits17_6_169 : List ℕ :=
  [2, 2, 2, 4, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 14, 2, 2, 2, 2, 2, 2,
   2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2]

private theorem ref17_6_169 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 4, 2, 4, 2, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_6_169) (by decide)

private def wits17_6_170 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 6, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_170 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 4, 2, 8, 1, 2, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_170) (by decide)

private def wits17_6_171 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 8, 4,
   2, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 4, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_171 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 4, 2, 8, 2, 4, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_6_171) (by decide)

private def wits17_6_172 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2,
   2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_172 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 4, 2, 8, 2, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_6_172) (by decide)

private def wits17_6_173 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 8, 6, 2, 2, 2, 2, 2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 8, 2, 2]

private theorem ref17_6_173 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 4, 4, 8, 1, 2, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_173) (by decide)

private def wits17_6_174 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_174 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 4, 4, 8, 2, 2, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_6_174) (by decide)

private def wits17_6_175 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 4, 2, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4]

private theorem ref17_6_175 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 4, 4, 8, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_6_175) (by decide)

private def wits17_6_176 : List ℕ :=
  [4, 2, 4, 4, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_176 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 4, 8, 8, 1, 2, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_176) (by decide)

private def wits17_6_177 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 8, 2,
   2, 2, 2, 2, 2]

private theorem ref17_6_177 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 4, 8, 8, 2, 2, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_177) (by decide)

private def wits17_6_178 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 8, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2,
   2, 2]

private theorem ref17_6_178 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 4, 8, 8, 2, 4, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_6_178) (by decide)

private def wits17_6_179 : List ℕ :=
  [4, 2, 2, 10, 2, 4, 4, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 8, 2, 2, 2, 4, 2, 2, 2, 2, 2,
   2, 6, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 4, 2, 2]

private theorem ref17_6_179 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 8, 1, 2, 2, 4, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_179) (by decide)

private def wits17_6_180 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 4, 4, 2, 4, 2, 2, 4, 2, 2, 4, 2, 4, 4, 2, 4, 2, 4, 2, 6, 2, 4]

private theorem ref17_6_180 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 8, 1, 2, 2, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_6_180) (by decide)

private def wits17_6_181 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2, 2, 2, 6, 2, 2, 2, 2, 2, 6, 2, 4, 2, 2]

private theorem ref17_6_181 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 8, 1, 4, 2, 2, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_181) (by decide)

private def wits17_6_182 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 4, 2, 4, 6, 2, 2, 2, 2, 2, 2, 2, 2, 6, 6, 2, 2, 2]

private theorem ref17_6_182 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 8, 1, 4, 2, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_182) (by decide)

private def wits17_6_183 : List ℕ :=
  [2, 2, 2, 2, 2, 6, 4, 2, 2, 4, 2, 4, 6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 4, 2, 2, 4, 2, 2, 2, 4, 4, 4,
   4, 2, 2, 2, 2, 4]

private theorem ref17_6_183 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 8, 1, 4, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_6_183) (by decide)

private def wits17_6_184 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 4, 4, 2, 2, 2, 2, 2, 4]

private theorem ref17_6_184 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 8, 1, 8, 2, 2, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_184) (by decide)

private def wits17_6_185 : List ℕ :=
  [4, 2, 2, 2, 2, 4, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 4, 2, 2, 2, 2, 2, 4, 4, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 4, 2, 2, 2, 2, 2, 2, 2, 4,
   2, 4, 2]

private theorem ref17_6_185 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 8, 1, 8, 2, 4, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_185) (by decide)

private def wits17_6_186 : List ℕ :=
  [2, 2, 6, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2,
   2, 2, 2]

private theorem ref17_6_186 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 8, 2, 4, 1, 2, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_186) (by decide)

private def wits17_6_187 : List ℕ :=
  [4, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2,
   4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_187 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 8, 2, 4, 2, 4, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_187) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `6`, slice `4` (`[149, 188)`). -/
theorem ref17_S17_t6 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T6)
    (hpm : List.ofFn d.pm ∈ (canonMs17T6.drop 149).take 39) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, ((show ((canonMs17T6.drop 149).take 39).length = 39 from rfl) ▸
      (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_6_149 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_6_150 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_6_151 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_6_152 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_6_153 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_6_154 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_6_155 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_6_156 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_6_157 d hem (Option.some.inj h).symm
  | 9, _, h => exact ref17_6_158 d hem (Option.some.inj h).symm
  | 10, _, h => exact ref17_6_159 d hem (Option.some.inj h).symm
  | 11, _, h => exact ref17_6_160 d hem (Option.some.inj h).symm
  | 12, _, h => exact ref17_6_161 d hem (Option.some.inj h).symm
  | 13, _, h => exact ref17_6_162 d hem (Option.some.inj h).symm
  | 14, _, h => exact ref17_6_163 d hem (Option.some.inj h).symm
  | 15, _, h => exact ref17_6_164 d hem (Option.some.inj h).symm
  | 16, _, h => exact ref17_6_165 d hem (Option.some.inj h).symm
  | 17, _, h => exact ref17_6_166 d hem (Option.some.inj h).symm
  | 18, _, h => exact ref17_6_167 d hem (Option.some.inj h).symm
  | 19, _, h => exact ref17_6_168 d hem (Option.some.inj h).symm
  | 20, _, h => exact ref17_6_169 d hem (Option.some.inj h).symm
  | 21, _, h => exact ref17_6_170 d hem (Option.some.inj h).symm
  | 22, _, h => exact ref17_6_171 d hem (Option.some.inj h).symm
  | 23, _, h => exact ref17_6_172 d hem (Option.some.inj h).symm
  | 24, _, h => exact ref17_6_173 d hem (Option.some.inj h).symm
  | 25, _, h => exact ref17_6_174 d hem (Option.some.inj h).symm
  | 26, _, h => exact ref17_6_175 d hem (Option.some.inj h).symm
  | 27, _, h => exact ref17_6_176 d hem (Option.some.inj h).symm
  | 28, _, h => exact ref17_6_177 d hem (Option.some.inj h).symm
  | 29, _, h => exact ref17_6_178 d hem (Option.some.inj h).symm
  | 30, _, h => exact ref17_6_179 d hem (Option.some.inj h).symm
  | 31, _, h => exact ref17_6_180 d hem (Option.some.inj h).symm
  | 32, _, h => exact ref17_6_181 d hem (Option.some.inj h).symm
  | 33, _, h => exact ref17_6_182 d hem (Option.some.inj h).symm
  | 34, _, h => exact ref17_6_183 d hem (Option.some.inj h).symm
  | 35, _, h => exact ref17_6_184 d hem (Option.some.inj h).symm
  | 36, _, h => exact ref17_6_185 d hem (Option.some.inj h).symm
  | 37, _, h => exact ref17_6_186 d hem (Option.some.inj h).symm
  | 38, _, h => exact ref17_6_187 d hem (Option.some.inj h).symm
  | _ + 39, hk, _ => omega

end

end PaperLib.PointConfiguration
