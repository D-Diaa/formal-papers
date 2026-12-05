module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweDecomp
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M3

import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweSound

/-!
# Bokowski–Schewe `(17_4)` Stage-3 Refutation Shard `S12`

Leaf-witnessed Stage-3 backtrack refutations (`checkM17` / `checkM17Mask`) for `(17_4)`.
-/

namespace PaperLib.PointConfiguration

public section

private def wits17_4_154 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_154 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 9, 2, 8, 4, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_4_154) (by decide)

private def wits17_4_155 : List ℕ :=
  [2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_155 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 9, 4, 2, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_4_155) (by decide)

private def wits17_4_156 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_156 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 9, 4, 8, 2, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_4_156) (by decide)

private def wits17_4_157 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2]

private theorem ref17_4_157 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 10, 1, 2, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_4_157) (by decide)

private def wits17_4_158 : List ℕ :=
  [2, 2, 2, 2]

private theorem ref17_4_158 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 10, 1, 2, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_4_158) (by decide)

private def wits17_4_159 : List ℕ :=
  [4, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_159 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 10, 1, 4, 2, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_4_159) (by decide)

private def wits17_4_160 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 4]

private theorem ref17_4_160 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 10, 1, 4, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 3) (F3 := 1)
    (wits := wits17_4_160) (by decide)

private def wits17_4_161 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_161 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 10, 1, 8, 2, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_4_161) (by decide)

private def wits17_4_162 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2]

private theorem ref17_4_162 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 10, 1, 8, 4, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 3) (F3 := 1)
    (wits := wits17_4_162) (by decide)

private def wits17_4_163 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_163 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 10, 4, 1, 2, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_4_163) (by decide)

private def wits17_4_164 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_164 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 10, 4, 1, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 3) (F3 := 1)
    (wits := wits17_4_164) (by decide)

private def wits17_4_165 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2]

private theorem ref17_4_165 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 10, 4, 2, 1, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_4_165) (by decide)

private def wits17_4_166 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_166 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 10, 4, 2, 8, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_4_166) (by decide)

private def wits17_4_167 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4]

private theorem ref17_4_167 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 10, 4, 8, 1, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_4_167) (by decide)

private def wits17_4_168 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2]

private theorem ref17_4_168 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 10, 4, 8, 2, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_4_168) (by decide)

private def wits17_4_169 : List ℕ :=
  [4, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 4, 26, 4, 4, 4, 4, 4, 28, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 26, 2, 2, 2, 26, 2]

private theorem ref17_4_169 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 6, 5, 3, 8, 8, 8, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_4_169) (by decide)

private def wits17_4_170 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_170 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 6, 5, 9, 8, 8, 2, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_170) (by decide)

private def wits17_4_171 : List ℕ :=
  [2, 2, 2, 2]

private theorem ref17_4_171 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 6, 9, 10, 8, 1, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_4_171) (by decide)

private def wits17_4_172 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_172 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 6, 9, 10, 8, 1, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_4_172) (by decide)

private def wits17_4_173 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_173 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 6, 9, 10, 8, 4, 1, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_4_173) (by decide)

private def wits17_4_174 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_174 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 6, 9, 10, 8, 4, 8, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_4_174) (by decide)

private def wits17_4_175 : List ℕ :=
  [2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_175 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 6, 9, 10, 8, 8, 1, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_4_175) (by decide)

private def wits17_4_176 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_176 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 6, 9, 10, 8, 8, 4, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_4_176) (by decide)

private def wits17_4_177 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_177 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 6, 9, 12, 8, 1, 2, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_4_177) (by decide)

private def wits17_4_178 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_178 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 6, 9, 12, 8, 1, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_4_178) (by decide)

private def wits17_4_179 : List ℕ :=
  [2, 2, 2, 2, 2, 2]

private theorem ref17_4_179 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 6, 9, 12, 8, 2, 1, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_179) (by decide)

private def wits17_4_180 : List ℕ :=
  [2, 2]

private theorem ref17_4_180 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 6, 9, 12, 8, 2, 8, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_4_180) (by decide)

private def wits17_4_181 : List ℕ :=
  [4, 2, 2, 2, 2, 2, 2, 2, 4]

private theorem ref17_4_181 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 6, 9, 12, 8, 8, 1, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_181) (by decide)

private def wits17_4_182 : List ℕ :=
  [2, 2]

private theorem ref17_4_182 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 6, 9, 12, 8, 8, 2, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_182) (by decide)

private def wits17_4_183 : List ℕ :=
  []

private theorem ref17_4_183 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 6, 10, 12, 8, 1, 8, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_4_183) (by decide)

private def wits17_4_184 : List ℕ :=
  []

private theorem ref17_4_184 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 6, 12, 10, 8, 1, 8, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_4_184) (by decide)

private def wits17_4_185 : List ℕ :=
  []

private theorem ref17_4_185 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 9, 10, 12, 1, 2, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 0) (F3 := 3)
    (wits := wits17_4_185) (by decide)

private def wits17_4_186 : List ℕ :=
  [2, 2]

private theorem ref17_4_186 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 9, 10, 12, 1, 2, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_4_186) (by decide)

private def wits17_4_187 : List ℕ :=
  [2, 2]

private theorem ref17_4_187 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 9, 10, 12, 1, 4, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_187) (by decide)

private def wits17_4_188 : List ℕ :=
  []

private theorem ref17_4_188 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 9, 10, 12, 2, 1, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_188) (by decide)

private def wits17_4_189 : List ℕ :=
  []

private theorem ref17_4_189 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 9, 10, 12, 2, 4, 8, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_4_189) (by decide)

private def wits17_4_190 : List ℕ :=
  [2, 2]

private theorem ref17_4_190 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 10, 1, 2, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_4_190) (by decide)

private def wits17_4_191 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_191 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 10, 1, 2, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_4_191) (by decide)

private def wits17_4_192 : List ℕ :=
  [2, 4, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_192 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 10, 1, 4, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_4_192) (by decide)

private def wits17_4_193 : List ℕ :=
  [2, 2, 2, 2, 2]

private theorem ref17_4_193 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 10, 2, 1, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_4_193) (by decide)

private def wits17_4_194 : List ℕ :=
  [2, 2, 2]

private theorem ref17_4_194 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 10, 2, 4, 8, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_4_194) (by decide)

private def wits17_4_195 : List ℕ :=
  [2, 2, 2, 2]

private theorem ref17_4_195 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 10, 2, 8, 4, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_4_195) (by decide)

private def wits17_4_196 : List ℕ :=
  []

private theorem ref17_4_196 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 10, 8, 2, 4, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_4_196) (by decide)

private def wits17_4_197 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_197 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 9, 1, 2, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_4_197) (by decide)

private def wits17_4_198 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_198 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 9, 1, 2, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_4_198) (by decide)

private def wits17_4_199 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_199 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 9, 1, 4, 2, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_4_199) (by decide)

private def wits17_4_200 : List ℕ :=
  [2, 2, 2, 2]

private theorem ref17_4_200 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 9, 1, 4, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_4_200) (by decide)

private def wits17_4_201 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_201 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 9, 1, 8, 2, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_4_201) (by decide)

private def wits17_4_202 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_202 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 9, 2, 1, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_4_202) (by decide)

private def wits17_4_203 : List ℕ :=
  [2, 2, 2, 2]

private theorem ref17_4_203 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 9, 2, 4, 1, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_4_203) (by decide)

private def wits17_4_204 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_204 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 9, 2, 4, 8, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_204) (by decide)

private def wits17_4_205 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_205 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 9, 4, 1, 2, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_205) (by decide)

private def wits17_4_206 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_206 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 9, 4, 1, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_4_206) (by decide)

private def wits17_4_207 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_207 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 9, 6, 10, 12, 8, 4, 2, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_4_207) (by decide)

private def wits17_4_208 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_208 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 9, 6, 12, 10, 8, 2, 4, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_4_208) (by decide)

private def wits17_4_209 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 4, 2, 2, 2, 4, 2]

private theorem ref17_4_209 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 10, 2, 4, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_4_209) (by decide)

private def wits17_4_210 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_210 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 10, 2, 4, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_4_210) (by decide)

private def wits17_4_211 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 4, 2, 2, 2]

private theorem ref17_4_211 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 10, 2, 8, 4, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_4_211) (by decide)

private def wits17_4_212 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_212 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 10, 4, 2, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_4_212) (by decide)

private def wits17_4_213 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_213 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 10, 4, 2, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_4_213) (by decide)

private def wits17_4_214 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_214 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 10, 4, 4, 2, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_4_214) (by decide)

private def wits17_4_215 : List ℕ :=
  [2, 2, 2]

private theorem ref17_4_215 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 10, 4, 4, 8, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_4_215) (by decide)

private def wits17_4_216 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2,
   2, 2, 2, 2]

private theorem ref17_4_216 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 10, 4, 8, 2, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_4_216) (by decide)

private def wits17_4_217 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_217 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 10, 4, 8, 4, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_4_217) (by decide)

private def wits17_4_218 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2]

private theorem ref17_4_218 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 10, 8, 2, 4, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_4_218) (by decide)

private def wits17_4_219 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_219 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 10, 8, 4, 2, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_4_219) (by decide)

private def wits17_4_220 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_220 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 10, 8, 4, 4, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_4_220) (by decide)

private def wits17_4_221 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_221 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 9, 9, 12, 10, 2, 2, 4, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_4_221) (by decide)

private def wits17_4_222 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_222 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 9, 9, 12, 10, 2, 4, 4, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_4_222) (by decide)

private def wits17_4_223 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_223 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 9, 10, 12, 6, 2, 4, 8, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 0) (F3 := 3)
    (wits := wits17_4_223) (by decide)

private def wits17_4_224 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_224 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 9, 10, 12, 6, 2, 8, 4, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_4_224) (by decide)

private def wits17_4_225 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_225 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 9, 10, 12, 6, 4, 2, 8, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 0) (F3 := 3)
    (wits := wits17_4_225) (by decide)

private def wits17_4_226 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2]

private theorem ref17_4_226 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 9, 10, 12, 6, 8, 4, 2, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_4_226) (by decide)

private def wits17_4_227 : List ℕ :=
  [4, 2, 2, 2, 4, 2, 4, 12, 2, 2, 2, 2, 2, 2, 6, 2, 2, 2, 4, 2, 2, 2, 2, 2]

private theorem ref17_4_227 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 10, 10, 5, 3, 4, 4, 8, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_4_227) (by decide)

private def wits17_4_228 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 10, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_228 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 10, 10, 5, 3, 4, 8, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_228) (by decide)

private def wits17_4_229 : List ℕ :=
  [2, 2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_229 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 10, 10, 5, 6, 1, 4, 8, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_4_229) (by decide)

private def wits17_4_230 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 4, 2, 4, 2, 2]

private theorem ref17_4_230 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 10, 10, 5, 6, 1, 8, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_4_230) (by decide)

private def wits17_4_231 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_231 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 10, 10, 5, 6, 1, 8, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_4_231) (by decide)

private def wits17_4_232 : List ℕ :=
  [4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_232 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 10, 10, 5, 6, 4, 8, 1, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_4_232) (by decide)

private def wits17_4_233 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_233 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 10, 10, 5, 6, 4, 8, 8, 1, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_4_233) (by decide)

private def wits17_4_234 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 2, 2, 2, 2]

private theorem ref17_4_234 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 10, 10, 5, 12, 1, 2, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_234) (by decide)

private def wits17_4_235 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 4, 2, 2, 2, 4]

private theorem ref17_4_235 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 10, 10, 5, 12, 1, 4, 2, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_4_235) (by decide)

private def wits17_4_236 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2]

private theorem ref17_4_236 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 10, 10, 5, 12, 1, 8, 2, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_4_236) (by decide)

private def wits17_4_237 : List ℕ :=
  [2, 2, 4, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_237 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 10, 10, 5, 12, 1, 8, 4, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_4_237) (by decide)

private def wits17_4_238 : List ℕ :=
  [2, 4, 4, 2, 2, 4, 2, 2, 2]

private theorem ref17_4_238 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 10, 10, 5, 12, 4, 8, 1, 2, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_4_238) (by decide)

private def wits17_4_239 : List ℕ :=
  [4, 2, 2, 4, 2, 2, 2]

private theorem ref17_4_239 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 3, 1, 4, 4, 8, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_4_239) (by decide)

private def wits17_4_240 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_240 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 3, 1, 4, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_4_240) (by decide)

private def wits17_4_241 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_4_241 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T4 →
      List.ofFn d.pm = [3, 5, 10, 10, 12, 3, 4, 1, 8, 4, 0, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_4_241) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `4`, slice `2` (`[154, 242)`). -/
theorem ref17_S12_t4 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T4)
    (hpm : List.ofFn d.pm ∈ canonMs17T4.drop 154) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k,
    ((show (canonMs17T4.drop 154).length = 88 from rfl) ▸ (List.getElem?_eq_some_iff.mp hk_eq).1),
    hk_eq with
  | 0, _, h => exact ref17_4_154 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_4_155 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_4_156 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_4_157 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_4_158 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_4_159 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_4_160 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_4_161 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_4_162 d hem (Option.some.inj h).symm
  | 9, _, h => exact ref17_4_163 d hem (Option.some.inj h).symm
  | 10, _, h => exact ref17_4_164 d hem (Option.some.inj h).symm
  | 11, _, h => exact ref17_4_165 d hem (Option.some.inj h).symm
  | 12, _, h => exact ref17_4_166 d hem (Option.some.inj h).symm
  | 13, _, h => exact ref17_4_167 d hem (Option.some.inj h).symm
  | 14, _, h => exact ref17_4_168 d hem (Option.some.inj h).symm
  | 15, _, h => exact ref17_4_169 d hem (Option.some.inj h).symm
  | 16, _, h => exact ref17_4_170 d hem (Option.some.inj h).symm
  | 17, _, h => exact ref17_4_171 d hem (Option.some.inj h).symm
  | 18, _, h => exact ref17_4_172 d hem (Option.some.inj h).symm
  | 19, _, h => exact ref17_4_173 d hem (Option.some.inj h).symm
  | 20, _, h => exact ref17_4_174 d hem (Option.some.inj h).symm
  | 21, _, h => exact ref17_4_175 d hem (Option.some.inj h).symm
  | 22, _, h => exact ref17_4_176 d hem (Option.some.inj h).symm
  | 23, _, h => exact ref17_4_177 d hem (Option.some.inj h).symm
  | 24, _, h => exact ref17_4_178 d hem (Option.some.inj h).symm
  | 25, _, h => exact ref17_4_179 d hem (Option.some.inj h).symm
  | 26, _, h => exact ref17_4_180 d hem (Option.some.inj h).symm
  | 27, _, h => exact ref17_4_181 d hem (Option.some.inj h).symm
  | 28, _, h => exact ref17_4_182 d hem (Option.some.inj h).symm
  | 29, _, h => exact ref17_4_183 d hem (Option.some.inj h).symm
  | 30, _, h => exact ref17_4_184 d hem (Option.some.inj h).symm
  | 31, _, h => exact ref17_4_185 d hem (Option.some.inj h).symm
  | 32, _, h => exact ref17_4_186 d hem (Option.some.inj h).symm
  | 33, _, h => exact ref17_4_187 d hem (Option.some.inj h).symm
  | 34, _, h => exact ref17_4_188 d hem (Option.some.inj h).symm
  | 35, _, h => exact ref17_4_189 d hem (Option.some.inj h).symm
  | 36, _, h => exact ref17_4_190 d hem (Option.some.inj h).symm
  | 37, _, h => exact ref17_4_191 d hem (Option.some.inj h).symm
  | 38, _, h => exact ref17_4_192 d hem (Option.some.inj h).symm
  | 39, _, h => exact ref17_4_193 d hem (Option.some.inj h).symm
  | 40, _, h => exact ref17_4_194 d hem (Option.some.inj h).symm
  | 41, _, h => exact ref17_4_195 d hem (Option.some.inj h).symm
  | 42, _, h => exact ref17_4_196 d hem (Option.some.inj h).symm
  | 43, _, h => exact ref17_4_197 d hem (Option.some.inj h).symm
  | 44, _, h => exact ref17_4_198 d hem (Option.some.inj h).symm
  | 45, _, h => exact ref17_4_199 d hem (Option.some.inj h).symm
  | 46, _, h => exact ref17_4_200 d hem (Option.some.inj h).symm
  | 47, _, h => exact ref17_4_201 d hem (Option.some.inj h).symm
  | 48, _, h => exact ref17_4_202 d hem (Option.some.inj h).symm
  | 49, _, h => exact ref17_4_203 d hem (Option.some.inj h).symm
  | 50, _, h => exact ref17_4_204 d hem (Option.some.inj h).symm
  | 51, _, h => exact ref17_4_205 d hem (Option.some.inj h).symm
  | 52, _, h => exact ref17_4_206 d hem (Option.some.inj h).symm
  | 53, _, h => exact ref17_4_207 d hem (Option.some.inj h).symm
  | 54, _, h => exact ref17_4_208 d hem (Option.some.inj h).symm
  | 55, _, h => exact ref17_4_209 d hem (Option.some.inj h).symm
  | 56, _, h => exact ref17_4_210 d hem (Option.some.inj h).symm
  | 57, _, h => exact ref17_4_211 d hem (Option.some.inj h).symm
  | 58, _, h => exact ref17_4_212 d hem (Option.some.inj h).symm
  | 59, _, h => exact ref17_4_213 d hem (Option.some.inj h).symm
  | 60, _, h => exact ref17_4_214 d hem (Option.some.inj h).symm
  | 61, _, h => exact ref17_4_215 d hem (Option.some.inj h).symm
  | 62, _, h => exact ref17_4_216 d hem (Option.some.inj h).symm
  | 63, _, h => exact ref17_4_217 d hem (Option.some.inj h).symm
  | 64, _, h => exact ref17_4_218 d hem (Option.some.inj h).symm
  | 65, _, h => exact ref17_4_219 d hem (Option.some.inj h).symm
  | 66, _, h => exact ref17_4_220 d hem (Option.some.inj h).symm
  | 67, _, h => exact ref17_4_221 d hem (Option.some.inj h).symm
  | 68, _, h => exact ref17_4_222 d hem (Option.some.inj h).symm
  | 69, _, h => exact ref17_4_223 d hem (Option.some.inj h).symm
  | 70, _, h => exact ref17_4_224 d hem (Option.some.inj h).symm
  | 71, _, h => exact ref17_4_225 d hem (Option.some.inj h).symm
  | 72, _, h => exact ref17_4_226 d hem (Option.some.inj h).symm
  | 73, _, h => exact ref17_4_227 d hem (Option.some.inj h).symm
  | 74, _, h => exact ref17_4_228 d hem (Option.some.inj h).symm
  | 75, _, h => exact ref17_4_229 d hem (Option.some.inj h).symm
  | 76, _, h => exact ref17_4_230 d hem (Option.some.inj h).symm
  | 77, _, h => exact ref17_4_231 d hem (Option.some.inj h).symm
  | 78, _, h => exact ref17_4_232 d hem (Option.some.inj h).symm
  | 79, _, h => exact ref17_4_233 d hem (Option.some.inj h).symm
  | 80, _, h => exact ref17_4_234 d hem (Option.some.inj h).symm
  | 81, _, h => exact ref17_4_235 d hem (Option.some.inj h).symm
  | 82, _, h => exact ref17_4_236 d hem (Option.some.inj h).symm
  | 83, _, h => exact ref17_4_237 d hem (Option.some.inj h).symm
  | 84, _, h => exact ref17_4_238 d hem (Option.some.inj h).symm
  | 85, _, h => exact ref17_4_239 d hem (Option.some.inj h).symm
  | 86, _, h => exact ref17_4_240 d hem (Option.some.inj h).symm
  | 87, _, h => exact ref17_4_241 d hem (Option.some.inj h).symm
  | _ + 88, hk, _ => omega

private def wits17_5_0 : List ℕ :=
  [0x4d2a60053088785633b8c369, 0xa46a5ea03203599c74082643, 48, 0xea33528838ab63c440046927,
   0x666a0aa0b8827b1678240673, 0x10f02925698678102b1398959, 0x875390b7c12163466014460f,
   0x10f024657402a22c463b1a851, 0xef4820128c4c229c65b5067b, 0x8272d0901a0a68cec784a4c7,
   0xb81d42234a87052c78cc615, 0x1860c04b714ed03d0919141db, 40, 40, 0x2f329a24b86c5a00429e057f,
   0x180828ce595a3225e13a04393, 40, 0x1005416e13d813b4c3490a52d, 0xe36a92f01502339905848505,
   0x1c2224a3401700bd8a69cc7b9, 0x1a91140881dc3099445b1e57f, 0x1036ad8f0c0e92b944300455b]

private theorem ref17_5_0 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T5 →
      List.ofFn d.pm = [3, 3, 5, 8, 1, 4, 8, 2, 4, 8, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_5_0) (by decide)

private def wits17_5_1 : List ℕ :=
  [0x1ec0904e49ca6402035b5452d, 0x2070980a638654904f5a1b89b, 0x1c258ce4281ea0b2096a0c1db,
   0xef482060a88228dcc5b504a3, 0x160628e2305b04b8857a0767b, 0x16062865391b013909784d819,
   0x2080980c5a4827946e534f727, 0x1e80242b718705104561da861, 0x18e110ab6bc66480e182912ef,
   0xa45c14f025c66b06141c46df, 0x88635e259d50719251802041, 6, 6]

private theorem ref17_5_1 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T5 →
      List.ofFn d.pm = [3, 3, 5, 8, 1, 4, 8, 4, 4, 8, 2, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_5_1) (by decide)

private def wits17_5_2 : List ℕ :=
  [0xed2992e5bc8140143132052d, 0x1e3398454248e0297068594ff, 0x20a381047182f1152362da369,
   0xc46ad4078dcc8152740826f9, 0xa37a127035825b824828c3a1, 0x886b1c259d5079925180218b,
   0xef02a0911961195ac239041d, 0x1626400121d4d2b92f19908d5, 42, 0x130021ec1888b285a73394325,
   0xa62da913ca1720d021c787f, 0x1818250371daa23d602984941, 40, 0x1059dc24b4686182a215e7b9,
   0x10d38d2a73ca020566132087d, 40, 0x16e1142c69d2030de48215673, 40, 0xed290cc83843501090ade1db,
   0x12d099cb3b043401e524142ef, 0x4e2a9e862c8168cc9040e6bf, 0x1815b8f0191aa4bd062880519,
   0x2c8354f19d09589c4300b673, 0x6d419e461c09708ab0c14213, 0x1805c0af199c95348141c436f,
   0xe3640062250d5bc2e11542c3, 0xef3086e22c0a0c1054b1b67b, 0x1a82144e501300998359de7ad,
   0xe64b5cb11190521e51840201, 0x207480c172c851bc485358547, 0x6571d004c1816ac467a88851,
   0xa97216281da62046f62808d5, 0xb531e3339216951039054ff]

private theorem ref17_5_2 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T5 →
      List.ofFn d.pm = [3, 3, 5, 8, 2, 4, 8, 4, 4, 8, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_5_2) (by decide)

private def wits17_5_3 : List ℕ :=
  [0x20f7358b525073148310403d1, 0x20a3048569c0f1898942dc695, 0xe2794306990e62c0920d564d, 44, 6,
   0x1b00952740de61388b02997ef, 40, 0xcb0bcad140e0621c34a88369, 0x18d2192f5944138dd00214027,
   0x4b4b9a72bd8452203304052d, 0x1ab398041a5c22a1f00b1454b, 4, 0x14d111c3418293820c2bd671b,
   0x2679d40621c2235255c07211, 0x685b5ec09d3071544300487f]

private theorem ref17_5_3 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T5 →
      List.ofFn d.pm = [3, 3, 12, 1, 2, 4, 8, 4, 4, 8, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_5_3) (by decide)

private def wits17_5_4 : List ℕ :=
  [0x20901d6d1a8a2305e4439887f, 0x16f01dc81888a804ac33527a5, 0x1e7194ce4014b80489131b75b,
   0x875b8304a90d78d8031449d9, 14, 14, 0x170099aa201e72a06c125c4a3, 0x253bd8b0390323530518587f,
   0xa13bd6c035241b910508d87f, 0xe45ba0148d8f6a900308a9d9, 0x20b0994d22065381ec13924a3,
   0x14d1120929903780ec0b967a5, 0x1aa11130280ef1990c0adc7a5, 0xc46ad207aa051b988384475b,
   0x886a921731e33c165308099f, 0xcf11d0d2a5c15a803811940b, 0x10d215cc129e03242b19e0105,
   0x10a2b56e3c12663c4020469d9, 0x18172ce38250f235453004861, 0x2c72ce3835447a5053080861,
   0x1482b56e3bc4c3412020c29d9, 0x1046a921741671b1e5300499f, 0x866ad207b9832aa08388275b,
   0x1a8215cc12426029eb1c0e105, 0x1e611d0d2a80b0a5c3830940b, 0x1eb01d0e184b05088c325a7a5,
   0x13001dab185e6128a4431c87f, 0xef195c64049058149135975b]

private theorem ref17_5_4 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T5 →
      List.ofFn d.pm = [3, 3, 12, 1, 4, 4, 8, 4, 8, 8, 1, 2, 2] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_5_4) (by decide)

private def wits17_5_5 : List ℕ :=
  [0x8b7b5cc328b03a12110c1363, 0x2070254e1206b33c242b5855b, 0x12081ca8185c6129ec6ac873f,
   0x20748142719e140d642b1a55b, 0x1203c0a34094f0b8cc691673f, 0x20f7358b5250731483104000b,
   0x1e80248e1060a28ce65b1a99f, 0x1e848082714670c1465b5899f, 50, 50, 50, 48,
   0x1c64840878ce51416453583cb, 0x505b1a53a90f7192418023cb, 50, 50, 50,
   0xa74c1c642d8d0806f5088843, 0x456a5404418419dcb784c959, 0xc43dc512c30698e951066bf,
   0x95bda6239472851060c4027, 40, 0x8b6bdc661d09516011007363, 0xad40de41300a59dc14c0c393,
   0xad1a1e222cee6014149a0393, 0xa7825c8304035b1af5104843, 0x97ada431428728f06086027,
   0x454b54800cee8308b7982959, 42, 0x5062da72b8c9521e418403cb, 0x1c60a40f40a0b19ca4531a3cb,
   0x1605304649e041b4af7051533, 0x4a23d660a4106a06c71ca73f, 0xe2798306b1602b90922875c1,
   0x1e74804b712012a9061b1a93f, 0xcf605686c0e0289c41a5455b, 0xe979a0b629a22a1c1010666d,
   0x1e70244e59548240261b5893f, 0x1606284930da53c08f7203533, 0xcf0b16d4144e81c041a9255b,
   0xe933e0c5950e5344100c866d, 0x2482d491350363c0671ca87d, 0x436b14443ce05c0a6724267b,
   0x436354822e0579c06705267b, 0xa872da9129e761a032002561, 0x875b9a14b07043d4530802ef,
   0x941deb24142714616999689, 0x1070244e6157019941235f2ef, 0xe233c2d815c862c0920d55c1,
   0x4a79161335034820c714e73f, 0x1074804c70cca2ae0123db2ef, 0x93a1e45b8a3828416b0d689,
   0x8772da90a1ea60e0530042ef, 44, 44, 44, 40, 44, 44, 44, 0xc7a1c22b4c75860950c86bf]

private theorem ref17_5_5 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T5 →
      List.ofFn d.pm = [3, 3, 12, 4, 1, 4, 8, 2, 4, 8, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_5_5) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `5`, slice `0` (`[0, 6)`). -/
theorem ref17_S12_t5 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T5)
    (hpm : List.ofFn d.pm ∈ canonMs17T5.take 6) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k,
    ((show (canonMs17T5.take 6).length = 6 from rfl) ▸ (List.getElem?_eq_some_iff.mp hk_eq).1),
    hk_eq with
  | 0, _, h => exact ref17_5_0 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_5_1 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_5_2 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_5_3 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_5_4 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_5_5 d hem (Option.some.inj h).symm
  | _ + 6, hk, _ => omega

end

end PaperLib.PointConfiguration
