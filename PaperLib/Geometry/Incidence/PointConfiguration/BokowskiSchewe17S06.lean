module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweDecomp
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M2

import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweSound

/-!
# Bokowski–Schewe `(17_4)` Stage-3 Refutation Shard `S06`

Leaf-witnessed Stage-3 backtrack refutations (`checkM17` / `checkM17Mask`) for `(17_4)`.
-/

namespace PaperLib.PointConfiguration

public section

private def wits17_3_191 : List ℕ :=
  [2, 6]

private theorem ref17_3_191 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 1, 4, 8, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_191) (by decide)

private def wits17_3_192 : List ℕ :=
  [2, 6, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4]

private theorem ref17_3_192 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 1, 8, 2, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_3_192) (by decide)

private def wits17_3_193 : List ℕ :=
  [4, 2, 2, 4, 2, 2, 2, 10, 6, 2, 2, 2, 2, 2, 4, 26, 2, 10, 2, 2, 16, 10]

private theorem ref17_3_193 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 1, 8, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_193) (by decide)

private def wits17_3_194 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 6, 2, 2, 8, 2]

private theorem ref17_3_194 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 1, 8, 4, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_3_194) (by decide)

private def wits17_3_195 : List ℕ :=
  [2, 2, 6, 14, 2, 6, 4, 4, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_195 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 2, 1, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_3_195) (by decide)

private def wits17_3_196 : List ℕ :=
  [2, 2, 4, 2]

private theorem ref17_3_196 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 2, 1, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_196) (by decide)

private def wits17_3_197 : List ℕ :=
  [6, 2, 2, 8, 6, 2, 2, 14, 2, 2, 2, 2, 2]

private theorem ref17_3_197 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 2, 4, 1, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_3_197) (by decide)

private def wits17_3_198 : List ℕ :=
  [2, 2]

private theorem ref17_3_198 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 2, 4, 8, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_3_198) (by decide)

private def wits17_3_199 : List ℕ :=
  [14, 6, 6, 6, 2, 4, 8, 2, 2, 16, 2, 2, 2, 16, 2, 2, 16, 2, 6, 6, 6, 6]

private theorem ref17_3_199 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 2, 8, 1, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_3_199) (by decide)

private def wits17_3_200 : List ℕ :=
  [2, 2, 2, 6, 2, 2, 6, 2, 2, 4, 2, 2, 2, 6, 2, 6, 6, 6, 6, 6]

private theorem ref17_3_200 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 2, 8, 1, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_3_200) (by decide)

private def wits17_3_201 : List ℕ :=
  [2, 2, 2, 6, 2, 8, 2, 8, 2, 4, 2, 4, 8, 2, 2, 2, 2, 4, 2, 2, 2, 8, 4, 2]

private theorem ref17_3_201 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 2, 8, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_3_201) (by decide)

private def wits17_3_202 : List ℕ :=
  [4, 2, 2, 14, 2, 2, 2, 2, 2, 2, 14, 14, 2, 2, 2]

private theorem ref17_3_202 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 4, 1, 2, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_202) (by decide)

private def wits17_3_203 : List ℕ :=
  [2, 2, 2, 2]

private theorem ref17_3_203 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 4, 1, 8, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_203) (by decide)

private def wits17_3_204 : List ℕ :=
  [4, 2, 4, 4, 18, 2, 2, 14, 2, 30, 26, 16, 22, 8, 2, 14, 14, 6, 2, 2, 6, 6, 2, 2, 4, 10, 10, 2]

private theorem ref17_3_204 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 4, 2, 1, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_204) (by decide)

private def wits17_3_205 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 6, 6, 2, 4, 6, 2, 2, 2, 2, 2, 6, 2, 10, 4, 4, 2]

private theorem ref17_3_205 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 4, 2, 8, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_205) (by decide)

private def wits17_3_206 : List ℕ :=
  [2, 4, 8, 2, 2, 14, 16, 2, 2, 2, 2, 2, 2, 4, 2]

private theorem ref17_3_206 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 4, 8, 1, 2, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_206) (by decide)

private def wits17_3_207 : List ℕ :=
  [4, 6, 2, 2, 6, 2, 4, 2, 4, 2, 6, 6, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_207 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 4, 8, 1, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_207) (by decide)

private def wits17_3_208 : List ℕ :=
  [6, 4, 4, 8, 4, 2, 4, 4, 2, 0xc0208683b1212b94d5c1e0ff, 4, 10, 2, 8, 2, 2, 2, 2, 4, 4, 10, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 0x2015a46f3b0402b5ca21900f5, 2, 2, 2, 2, 2, 10, 2, 2, 6, 2, 2, 2, 4]

private theorem ref17_3_208 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 4, 8, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_208) (by decide)

private def wits17_3_209 : List ℕ :=
  [4, 14, 2, 4, 12, 2, 2, 12, 8, 8, 6, 2, 2, 2, 2, 2, 18, 2, 2, 6, 4, 2, 4, 2, 2, 4, 12, 2, 10,
   2, 2]

private theorem ref17_3_209 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 8, 1, 2, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_209) (by decide)

private def wits17_3_210 : List ℕ :=
  [6, 6, 2, 2, 2, 4, 2]

private theorem ref17_3_210 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 8, 1, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_210) (by decide)

private def wits17_3_211 : List ℕ :=
  [2, 2, 12, 2, 4, 2, 2, 2, 2, 2, 22, 30, 2, 2, 2, 2, 2]

private theorem ref17_3_211 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 8, 1, 4, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_211) (by decide)

private def wits17_3_212 : List ℕ :=
  [4, 6, 2, 4, 2, 8, 2, 2, 2, 4, 2, 4, 2, 2, 6, 6, 14, 2, 2, 2, 2, 2, 2, 4, 18]

private theorem ref17_3_212 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 8, 2, 1, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_212) (by decide)

private def wits17_3_213 : List ℕ :=
  [4, 4, 12, 2, 2, 2, 2, 8, 4, 6, 6, 8]

private theorem ref17_3_213 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 8, 2, 1, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_213) (by decide)

private def wits17_3_214 : List ℕ :=
  [2, 6, 30, 4, 6, 8, 8, 10, 2, 2, 4, 2, 2, 4, 6, 2, 4, 18, 8, 0x14448cab73447301f00a180ff, 6,
   14, 4, 6, 6, 2, 2, 4, 2, 30, 2, 4, 2, 2, 4, 8, 4, 0x1cb10ca4535278050603d80f5, 2, 10, 4, 2, 2,
   4, 6, 12, 4, 2, 10, 2, 10, 10, 4, 2, 4, 2, 2, 30, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_214 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 8, 2, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_214) (by decide)

private def wits17_3_215 : List ℕ :=
  [14, 2, 2, 12, 2, 2, 2, 2, 2, 8, 2, 8, 14, 4, 4, 26, 2, 2, 2]

private theorem ref17_3_215 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 8, 4, 1, 2, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_215) (by decide)

private def wits17_3_216 : List ℕ :=
  [6, 2, 4, 2, 4, 2, 4, 2]

private theorem ref17_3_216 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 8, 4, 1, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_216) (by decide)

private def wits17_3_217 : List ℕ :=
  [2, 4, 4, 2, 2, 22, 6, 2, 18, 2, 4, 8, 4, 4, 8, 2, 2, 2, 2, 2, 12, 2, 8, 6]

private theorem ref17_3_217 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 8, 4, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_217) (by decide)

private def wits17_3_218 : List ℕ :=
  [4, 2, 4, 32, 4, 18, 2, 22, 6, 2, 2]

private theorem ref17_3_218 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 8, 8, 1, 2, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_218) (by decide)

private def wits17_3_219 : List ℕ :=
  [12, 2, 6, 6, 2, 2, 2, 6, 4, 2, 2, 2, 2, 30, 4, 30, 2, 2]

private theorem ref17_3_219 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 8, 8, 1, 4, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_219) (by decide)

private def wits17_3_220 : List ℕ :=
  [8, 18, 14, 12, 2, 4, 6, 8, 6, 4, 4, 8, 2, 4, 4, 30, 2, 20, 2, 2, 4, 8, 6, 2, 2, 6, 4, 2, 4,
   30, 4, 6, 4, 8, 2, 2, 4, 2, 2, 4, 2, 2, 6]

private theorem ref17_3_220 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 5, 8, 8, 2, 4, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_220) (by decide)

private def wits17_3_221 : List ℕ :=
  [2, 12, 30, 2, 2, 4, 14, 12, 2, 30, 2, 4, 2, 20]

private theorem ref17_3_221 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 12, 1, 2, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_3_221) (by decide)

private def wits17_3_222 : List ℕ :=
  [4, 4, 24, 8, 8, 8, 8, 2, 2, 2, 6, 2, 30, 6, 2]

private theorem ref17_3_222 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 12, 1, 4, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_3_222) (by decide)

private def wits17_3_223 : List ℕ :=
  [4, 24, 4, 4, 4, 4, 20, 6, 6, 4, 6, 4, 4, 4, 10, 4, 4, 10, 24, 12, 14, 14, 2, 2, 4, 2, 4, 2, 2,
   2, 10, 10, 6, 6, 30, 4, 4, 4, 6, 6, 6, 4, 4, 6, 6, 6, 6, 20, 8, 4, 8, 4, 24, 24, 6, 10, 4, 2,
   2, 2, 18, 2, 6, 8, 2, 6, 4, 6, 6, 6, 6, 6, 6, 4, 4]

private theorem ref17_3_223 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 12, 4, 1, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_3_223) (by decide)

private def wits17_3_224 : List ℕ :=
  [4, 4, 4, 6, 4, 18, 4, 18, 8, 4, 4, 4, 6, 18, 2, 18, 2, 4]

private theorem ref17_3_224 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 12, 12, 12, 4, 8, 1, 2, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_3_224) (by decide)

private def wits17_3_225 : List ℕ :=
  [2, 0x20f7358b52507314831040365, 2, 2, 14, 10, 2, 44, 2, 2, 2, 2, 30, 4, 44, 2, 44, 4, 30, 46,
   2, 2]

private theorem ref17_3_225 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 5, 6, 8, 8, 2, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_225) (by decide)

private def wits17_3_226 : List ℕ :=
  [2, 2, 10, 4, 10, 10, 2, 2, 14, 2, 2, 8, 12, 8, 10, 14, 2, 2]

private theorem ref17_3_226 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 5, 10, 8, 2, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_226) (by decide)

private def wits17_3_227 : List ℕ :=
  [20, 8, 2, 4, 4, 2, 2]

private theorem ref17_3_227 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 5, 10, 8, 4, 2, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_227) (by decide)

private def wits17_3_228 : List ℕ :=
  [20, 2, 14, 2, 2, 8, 2, 12, 12, 4, 12, 12, 30, 30, 24, 6, 14, 22, 22, 6]

private theorem ref17_3_228 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 5, 10, 8, 8, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_228) (by decide)

private def wits17_3_229 : List ℕ :=
  [12, 12, 2, 2, 14, 14, 2, 2, 2, 12, 2, 2, 2]

private theorem ref17_3_229 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 5, 12, 8, 2, 2, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_229) (by decide)

private def wits17_3_230 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 10, 2, 22]

private theorem ref17_3_230 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 5, 12, 8, 8, 2, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_230) (by decide)

private def wits17_3_231 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 2, 2, 2, 2]

private theorem ref17_3_231 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 6, 6, 8, 8, 2, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_231) (by decide)

private def wits17_3_232 : List ℕ :=
  [10, 14, 2, 4, 14, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_232 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 6, 9, 8, 2, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_232) (by decide)

private def wits17_3_233 : List ℕ :=
  [2, 2, 2, 4, 2, 4, 8, 20, 12]

private theorem ref17_3_233 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 6, 9, 8, 4, 2, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_233) (by decide)

private def wits17_3_234 : List ℕ :=
  [2, 2, 2, 2, 2, 6, 2, 2, 2, 2, 2, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 6]

private theorem ref17_3_234 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 6, 9, 8, 8, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_234) (by decide)

private def wits17_3_235 : List ℕ :=
  [8, 10, 10, 30, 12, 10, 32, 10, 12]

private theorem ref17_3_235 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 6, 10, 8, 4, 2, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_235) (by decide)

private def wits17_3_236 : List ℕ :=
  [2, 2, 2, 12, 2, 4, 2, 6, 2, 2, 30, 0x20f7358b52507314831040737, 2, 2, 2, 12]

private theorem ref17_3_236 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 6, 10, 8, 8, 2, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_236) (by decide)

private def wits17_3_237 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 4, 2]

private theorem ref17_3_237 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 6, 12, 8, 2, 2, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_237) (by decide)

private def wits17_3_238 : List ℕ :=
  [2, 2, 2, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 30, 2, 2, 2, 6, 14, 12]

private theorem ref17_3_238 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 6, 12, 8, 8, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_238) (by decide)

private def wits17_3_239 : List ℕ :=
  [30, 30, 2, 4, 6, 10, 4, 4, 4, 30, 4, 10]

private theorem ref17_3_239 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 9, 10, 2, 4, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_239) (by decide)

private def wits17_3_240 : List ℕ :=
  [4, 4]

private theorem ref17_3_240 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 9, 10, 2, 8, 2, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_3_240) (by decide)

private def wits17_3_241 : List ℕ :=
  [2, 2, 14, 10, 6, 2]

private theorem ref17_3_241 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 9, 10, 4, 2, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_241) (by decide)

private def wits17_3_242 : List ℕ :=
  [2, 2, 2, 4, 20, 32, 20, 2, 2, 22]

private theorem ref17_3_242 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 9, 10, 4, 8, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_242) (by decide)

private def wits17_3_243 : List ℕ :=
  [4, 4, 4, 4]

private theorem ref17_3_243 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 9, 10, 8, 2, 2, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_243) (by decide)

private def wits17_3_244 : List ℕ :=
  [8]

private theorem ref17_3_244 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 9, 10, 8, 4, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_244) (by decide)

private def wits17_3_245 : List ℕ :=
  [14, 2, 26, 10, 2, 2, 2, 2, 2]

private theorem ref17_3_245 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 9, 12, 2, 4, 2, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_245) (by decide)

private def wits17_3_246 : List ℕ :=
  [4, 2, 2, 2, 2, 2, 4, 4, 2, 2, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_246 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 9, 12, 2, 8, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_3_246) (by decide)

private def wits17_3_247 : List ℕ :=
  [2, 2, 4, 2, 2, 8]

private theorem ref17_3_247 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 9, 12, 4, 2, 2, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_247) (by decide)

private def wits17_3_248 : List ℕ :=
  [12, 2, 8, 2, 2, 6, 2]

private theorem ref17_3_248 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 9, 12, 4, 8, 2, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_248) (by decide)

private def wits17_3_249 : List ℕ :=
  [2, 12, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 10, 2, 2, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_249 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 9, 12, 8, 2, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_249) (by decide)

private def wits17_3_250 : List ℕ :=
  [10, 14, 2, 2, 2]

private theorem ref17_3_250 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 9, 12, 8, 4, 2, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_250) (by decide)

private def wits17_3_251 : List ℕ :=
  [4, 30, 2, 32]

private theorem ref17_3_251 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 10, 10, 4, 8, 2, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_251) (by decide)

private def wits17_3_252 : List ℕ :=
  [12, 4, 30, 4]

private theorem ref17_3_252 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 10, 12, 2, 4, 2, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_252) (by decide)

private def wits17_3_253 : List ℕ :=
  [6, 6, 4, 4, 12, 2, 6, 16, 4, 4, 4, 4, 4]

private theorem ref17_3_253 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 10, 12, 2, 8, 2, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_253) (by decide)

private def wits17_3_254 : List ℕ :=
  [4, 4, 2, 4, 4, 8, 4, 2, 6, 10, 6, 8, 4, 4, 4, 6, 10, 4]

private theorem ref17_3_254 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 10, 12, 4, 2, 2, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_254) (by decide)

private def wits17_3_255 : List ℕ :=
  [6]

private theorem ref17_3_255 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 10, 12, 4, 8, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_255) (by decide)

private def wits17_3_256 : List ℕ :=
  [2, 6, 2, 6, 6, 2, 2, 6, 10, 2, 6, 10, 8, 4, 8, 4, 4, 6, 6, 6, 4, 6]

private theorem ref17_3_256 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 10, 12, 8, 2, 2, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_256) (by decide)

private def wits17_3_257 : List ℕ :=
  [2, 14, 24, 20, 8, 2, 6, 2]

private theorem ref17_3_257 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 10, 12, 8, 4, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_257) (by decide)

private def wits17_3_258 : List ℕ :=
  [4, 2, 2, 2, 4, 2, 2, 2, 2, 4, 8, 4, 2, 2, 8, 4, 2, 2, 22, 4, 12, 12, 4, 4, 4, 2]

private theorem ref17_3_258 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 5, 12, 12, 2, 8, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_258) (by decide)

private def wits17_3_259 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 4, 4, 10, 4, 8, 2]

private theorem ref17_3_259 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 5, 6, 8, 8, 1, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_259) (by decide)

private def wits17_3_260 : List ℕ :=
  [2, 4, 2, 2, 2, 30, 2, 6, 12, 2, 4]

private theorem ref17_3_260 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 5, 9, 8, 2, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_260) (by decide)

private def wits17_3_261 : List ℕ :=
  [2, 2, 2, 2, 2, 2]

private theorem ref17_3_261 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 5, 9, 8, 2, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_261) (by decide)

private def wits17_3_262 : List ℕ :=
  [2, 2, 18, 2, 2, 2, 6, 2, 4, 2, 2, 2, 8, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_262 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 5, 9, 8, 4, 2, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_262) (by decide)

private def wits17_3_263 : List ℕ :=
  [2, 2, 2]

private theorem ref17_3_263 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 5, 9, 8, 4, 8, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_263) (by decide)

private def wits17_3_264 : List ℕ :=
  [12, 2, 2, 8, 10, 4, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_264 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 5, 9, 8, 8, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_264) (by decide)

private def wits17_3_265 : List ℕ :=
  [2, 8, 6, 2, 4, 2, 2, 2, 2]

private theorem ref17_3_265 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 5, 9, 8, 8, 4, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_265) (by decide)

private def wits17_3_266 : List ℕ :=
  [16, 2, 18, 20, 2, 2, 6, 2, 2, 2, 2, 14, 10, 2, 4, 26, 32, 18, 2, 2, 4, 18]

private theorem ref17_3_266 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 5, 10, 8, 1, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_266) (by decide)

private def wits17_3_267 : List ℕ :=
  [8, 30, 14, 8, 4, 2, 2, 2, 30, 4, 4]

private theorem ref17_3_267 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 5, 10, 8, 1, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_267) (by decide)

private def wits17_3_268 : List ℕ :=
  [6, 30, 8, 2, 10, 2, 2]

private theorem ref17_3_268 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 5, 10, 8, 1, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_268) (by decide)

private def wits17_3_269 : List ℕ :=
  [2, 2, 2, 6, 4, 18, 14]

private theorem ref17_3_269 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 5, 10, 8, 2, 1, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_269) (by decide)

private def wits17_3_270 : List ℕ :=
  [4, 2, 30, 2, 4]

private theorem ref17_3_270 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 5, 10, 8, 2, 4, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_270) (by decide)

private def wits17_3_271 : List ℕ :=
  [30, 10, 2, 6, 44]

private theorem ref17_3_271 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 5, 10, 8, 2, 8, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_271) (by decide)

private def wits17_3_272 : List ℕ :=
  [14, 2, 2, 6, 2, 14, 2, 2, 10, 14, 30, 2, 2]

private theorem ref17_3_272 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 5, 10, 8, 4, 1, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_272) (by decide)

private def wits17_3_273 : List ℕ :=
  [2, 2, 2, 4, 30, 10, 2, 12, 2]

private theorem ref17_3_273 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 5, 10, 8, 4, 2, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_273) (by decide)

private def wits17_3_274 : List ℕ :=
  [6, 4, 2]

private theorem ref17_3_274 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 5, 10, 8, 4, 8, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_274) (by decide)

private def wits17_3_275 : List ℕ :=
  [6, 2, 2, 16, 8, 8, 2, 10, 2, 6, 2]

private theorem ref17_3_275 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 5, 10, 8, 8, 1, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_275) (by decide)

private def wits17_3_276 : List ℕ :=
  [4, 2, 8, 8, 10, 10, 30]

private theorem ref17_3_276 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 5, 10, 8, 8, 2, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_276) (by decide)

private def wits17_3_277 : List ℕ :=
  [4, 2, 2, 30, 2, 4, 8, 8]

private theorem ref17_3_277 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 5, 10, 8, 8, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_277) (by decide)

private def wits17_3_278 : List ℕ :=
  [2, 2, 2, 2, 4, 32, 2, 14, 2, 12, 14, 2, 14, 8, 6, 2, 2, 2, 4, 2, 2, 8, 6, 2, 8, 2, 2, 2, 2, 4,
   6, 8]

private theorem ref17_3_278 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 5, 12, 8, 1, 2, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_278) (by decide)

private def wits17_3_279 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 4, 12, 10, 10, 2]

private theorem ref17_3_279 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 5, 12, 8, 1, 8, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_279) (by decide)

private def wits17_3_280 : List ℕ :=
  [2, 2, 8, 2, 12, 8, 4, 2, 2, 2, 8, 8, 2]

private theorem ref17_3_280 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 5, 12, 8, 2, 1, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_280) (by decide)

private def wits17_3_281 : List ℕ :=
  [4, 2, 12, 2, 2]

private theorem ref17_3_281 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 5, 12, 8, 2, 8, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_281) (by decide)

private def wits17_3_282 : List ℕ :=
  [2, 2, 2, 2, 2, 0x20f7358b525073148310407bb, 2, 2, 2, 2, 2, 2, 10]

private theorem ref17_3_282 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 5, 12, 8, 8, 1, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_282) (by decide)

private def wits17_3_283 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 4, 10, 10, 4, 2, 4, 4, 4, 30]

private theorem ref17_3_283 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 5, 12, 8, 8, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_283) (by decide)

private def wits17_3_284 : List ℕ :=
  [4, 2, 14, 2, 2, 2, 2, 14, 10, 2, 8, 2, 2, 4, 14, 14]

private theorem ref17_3_284 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 6, 5, 8, 8, 1, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_284) (by decide)

private def wits17_3_285 : List ℕ :=
  [14, 8, 2, 4, 2, 2, 2, 2, 2]

private theorem ref17_3_285 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 6, 9, 8, 1, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_285) (by decide)

private def wits17_3_286 : List ℕ :=
  [8, 2, 2, 2, 2]

private theorem ref17_3_286 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 6, 9, 8, 1, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_3_286) (by decide)

private def wits17_3_287 : List ℕ :=
  [8, 2, 2, 4, 2]

private theorem ref17_3_287 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 6, 9, 8, 1, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_3_287) (by decide)

private def wits17_3_288 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 20, 32, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 8, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_288 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 6, 9, 8, 2, 1, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_288) (by decide)

private def wits17_3_289 : List ℕ :=
  [2, 2, 4, 2, 10, 2, 12, 2, 2, 4, 4, 4, 30, 20, 2, 2, 2]

private theorem ref17_3_289 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 6, 9, 8, 2, 4, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_289) (by decide)

private def wits17_3_290 : List ℕ :=
  [2, 4, 2, 2]

private theorem ref17_3_290 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 6, 9, 8, 2, 8, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_3_290) (by decide)

private def wits17_3_291 : List ℕ :=
  [2, 2, 2, 8, 2, 2, 12, 8, 4, 2, 2, 6, 2, 2, 4, 2, 2]

private theorem ref17_3_291 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 6, 9, 8, 4, 1, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_291) (by decide)

private def wits17_3_292 : List ℕ :=
  [2, 2, 2, 4, 4, 2, 12, 2, 4, 2, 4, 2, 2, 30, 2, 30]

private theorem ref17_3_292 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 6, 9, 8, 4, 2, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_292) (by decide)

private def wits17_3_293 : List ℕ :=
  [2, 2, 2, 4]

private theorem ref17_3_293 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 6, 9, 8, 4, 8, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_293) (by decide)

private def wits17_3_294 : List ℕ :=
  [4, 8, 2, 4, 4, 2, 4, 2, 4]

private theorem ref17_3_294 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 6, 9, 8, 8, 1, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_294) (by decide)

private def wits17_3_295 : List ℕ :=
  [2, 12, 4, 2, 2, 4, 10, 2, 4, 2, 2, 2, 6]

private theorem ref17_3_295 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 6, 9, 8, 8, 2, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_295) (by decide)

private def wits17_3_296 : List ℕ :=
  [2, 4, 2, 4, 4, 2, 2, 2, 2, 2, 4, 4, 2, 16, 4, 12, 4]

private theorem ref17_3_296 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 6, 9, 8, 8, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_296) (by decide)

private def wits17_3_297 : List ℕ :=
  [8, 28]

private theorem ref17_3_297 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 6, 10, 8, 1, 4, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_3_297) (by decide)

private def wits17_3_298 : List ℕ :=
  [4, 4, 12, 4]

private theorem ref17_3_298 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 6, 10, 8, 1, 8, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_3_298) (by decide)

private def wits17_3_299 : List ℕ :=
  [32, 8, 10, 12, 12, 4]

private theorem ref17_3_299 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 6, 10, 8, 4, 1, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_3_299) (by decide)

private def wits17_3_300 : List ℕ :=
  [4, 20]

private theorem ref17_3_300 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 6, 10, 8, 4, 8, 8, 1, 1, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_3_300) (by decide)

private def wits17_3_301 : List ℕ :=
  [4, 4, 4, 8, 8, 6, 4, 4, 8, 8, 8]

private theorem ref17_3_301 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 6, 10, 8, 8, 1, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_3_301) (by decide)

private def wits17_3_302 : List ℕ :=
  [6]

private theorem ref17_3_302 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 6, 10, 8, 8, 4, 8, 1, 1, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_3_302) (by decide)

private def wits17_3_303 : List ℕ :=
  [4, 4, 14, 8, 4, 2, 4, 6, 4]

private theorem ref17_3_303 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 6, 12, 8, 1, 2, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_303) (by decide)

private def wits17_3_304 : List ℕ :=
  [4, 10, 2, 4]

private theorem ref17_3_304 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 6, 12, 8, 1, 8, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_304) (by decide)

private def wits17_3_305 : List ℕ :=
  [2, 30, 10, 4, 10, 14, 8, 10, 14, 8, 2, 2, 6, 8, 4, 8, 8, 4, 2, 8, 2, 8]

private theorem ref17_3_305 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 6, 12, 8, 2, 1, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_305) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `3`, slice `2` (`[191, 306)`). -/
theorem ref17_S06_t3 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T3)
    (hpm : List.ofFn d.pm ∈ canonMs17T3S2) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, (canonMs17T3S2_length ▸ (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_3_191 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_3_192 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_3_193 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_3_194 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_3_195 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_3_196 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_3_197 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_3_198 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_3_199 d hem (Option.some.inj h).symm
  | 9, _, h => exact ref17_3_200 d hem (Option.some.inj h).symm
  | 10, _, h => exact ref17_3_201 d hem (Option.some.inj h).symm
  | 11, _, h => exact ref17_3_202 d hem (Option.some.inj h).symm
  | 12, _, h => exact ref17_3_203 d hem (Option.some.inj h).symm
  | 13, _, h => exact ref17_3_204 d hem (Option.some.inj h).symm
  | 14, _, h => exact ref17_3_205 d hem (Option.some.inj h).symm
  | 15, _, h => exact ref17_3_206 d hem (Option.some.inj h).symm
  | 16, _, h => exact ref17_3_207 d hem (Option.some.inj h).symm
  | 17, _, h => exact ref17_3_208 d hem (Option.some.inj h).symm
  | 18, _, h => exact ref17_3_209 d hem (Option.some.inj h).symm
  | 19, _, h => exact ref17_3_210 d hem (Option.some.inj h).symm
  | 20, _, h => exact ref17_3_211 d hem (Option.some.inj h).symm
  | 21, _, h => exact ref17_3_212 d hem (Option.some.inj h).symm
  | 22, _, h => exact ref17_3_213 d hem (Option.some.inj h).symm
  | 23, _, h => exact ref17_3_214 d hem (Option.some.inj h).symm
  | 24, _, h => exact ref17_3_215 d hem (Option.some.inj h).symm
  | 25, _, h => exact ref17_3_216 d hem (Option.some.inj h).symm
  | 26, _, h => exact ref17_3_217 d hem (Option.some.inj h).symm
  | 27, _, h => exact ref17_3_218 d hem (Option.some.inj h).symm
  | 28, _, h => exact ref17_3_219 d hem (Option.some.inj h).symm
  | 29, _, h => exact ref17_3_220 d hem (Option.some.inj h).symm
  | 30, _, h => exact ref17_3_221 d hem (Option.some.inj h).symm
  | 31, _, h => exact ref17_3_222 d hem (Option.some.inj h).symm
  | 32, _, h => exact ref17_3_223 d hem (Option.some.inj h).symm
  | 33, _, h => exact ref17_3_224 d hem (Option.some.inj h).symm
  | 34, _, h => exact ref17_3_225 d hem (Option.some.inj h).symm
  | 35, _, h => exact ref17_3_226 d hem (Option.some.inj h).symm
  | 36, _, h => exact ref17_3_227 d hem (Option.some.inj h).symm
  | 37, _, h => exact ref17_3_228 d hem (Option.some.inj h).symm
  | 38, _, h => exact ref17_3_229 d hem (Option.some.inj h).symm
  | 39, _, h => exact ref17_3_230 d hem (Option.some.inj h).symm
  | 40, _, h => exact ref17_3_231 d hem (Option.some.inj h).symm
  | 41, _, h => exact ref17_3_232 d hem (Option.some.inj h).symm
  | 42, _, h => exact ref17_3_233 d hem (Option.some.inj h).symm
  | 43, _, h => exact ref17_3_234 d hem (Option.some.inj h).symm
  | 44, _, h => exact ref17_3_235 d hem (Option.some.inj h).symm
  | 45, _, h => exact ref17_3_236 d hem (Option.some.inj h).symm
  | 46, _, h => exact ref17_3_237 d hem (Option.some.inj h).symm
  | 47, _, h => exact ref17_3_238 d hem (Option.some.inj h).symm
  | 48, _, h => exact ref17_3_239 d hem (Option.some.inj h).symm
  | 49, _, h => exact ref17_3_240 d hem (Option.some.inj h).symm
  | 50, _, h => exact ref17_3_241 d hem (Option.some.inj h).symm
  | 51, _, h => exact ref17_3_242 d hem (Option.some.inj h).symm
  | 52, _, h => exact ref17_3_243 d hem (Option.some.inj h).symm
  | 53, _, h => exact ref17_3_244 d hem (Option.some.inj h).symm
  | 54, _, h => exact ref17_3_245 d hem (Option.some.inj h).symm
  | 55, _, h => exact ref17_3_246 d hem (Option.some.inj h).symm
  | 56, _, h => exact ref17_3_247 d hem (Option.some.inj h).symm
  | 57, _, h => exact ref17_3_248 d hem (Option.some.inj h).symm
  | 58, _, h => exact ref17_3_249 d hem (Option.some.inj h).symm
  | 59, _, h => exact ref17_3_250 d hem (Option.some.inj h).symm
  | 60, _, h => exact ref17_3_251 d hem (Option.some.inj h).symm
  | 61, _, h => exact ref17_3_252 d hem (Option.some.inj h).symm
  | 62, _, h => exact ref17_3_253 d hem (Option.some.inj h).symm
  | 63, _, h => exact ref17_3_254 d hem (Option.some.inj h).symm
  | 64, _, h => exact ref17_3_255 d hem (Option.some.inj h).symm
  | 65, _, h => exact ref17_3_256 d hem (Option.some.inj h).symm
  | 66, _, h => exact ref17_3_257 d hem (Option.some.inj h).symm
  | 67, _, h => exact ref17_3_258 d hem (Option.some.inj h).symm
  | 68, _, h => exact ref17_3_259 d hem (Option.some.inj h).symm
  | 69, _, h => exact ref17_3_260 d hem (Option.some.inj h).symm
  | 70, _, h => exact ref17_3_261 d hem (Option.some.inj h).symm
  | 71, _, h => exact ref17_3_262 d hem (Option.some.inj h).symm
  | 72, _, h => exact ref17_3_263 d hem (Option.some.inj h).symm
  | 73, _, h => exact ref17_3_264 d hem (Option.some.inj h).symm
  | 74, _, h => exact ref17_3_265 d hem (Option.some.inj h).symm
  | 75, _, h => exact ref17_3_266 d hem (Option.some.inj h).symm
  | 76, _, h => exact ref17_3_267 d hem (Option.some.inj h).symm
  | 77, _, h => exact ref17_3_268 d hem (Option.some.inj h).symm
  | 78, _, h => exact ref17_3_269 d hem (Option.some.inj h).symm
  | 79, _, h => exact ref17_3_270 d hem (Option.some.inj h).symm
  | 80, _, h => exact ref17_3_271 d hem (Option.some.inj h).symm
  | 81, _, h => exact ref17_3_272 d hem (Option.some.inj h).symm
  | 82, _, h => exact ref17_3_273 d hem (Option.some.inj h).symm
  | 83, _, h => exact ref17_3_274 d hem (Option.some.inj h).symm
  | 84, _, h => exact ref17_3_275 d hem (Option.some.inj h).symm
  | 85, _, h => exact ref17_3_276 d hem (Option.some.inj h).symm
  | 86, _, h => exact ref17_3_277 d hem (Option.some.inj h).symm
  | 87, _, h => exact ref17_3_278 d hem (Option.some.inj h).symm
  | 88, _, h => exact ref17_3_279 d hem (Option.some.inj h).symm
  | 89, _, h => exact ref17_3_280 d hem (Option.some.inj h).symm
  | 90, _, h => exact ref17_3_281 d hem (Option.some.inj h).symm
  | 91, _, h => exact ref17_3_282 d hem (Option.some.inj h).symm
  | 92, _, h => exact ref17_3_283 d hem (Option.some.inj h).symm
  | 93, _, h => exact ref17_3_284 d hem (Option.some.inj h).symm
  | 94, _, h => exact ref17_3_285 d hem (Option.some.inj h).symm
  | 95, _, h => exact ref17_3_286 d hem (Option.some.inj h).symm
  | 96, _, h => exact ref17_3_287 d hem (Option.some.inj h).symm
  | 97, _, h => exact ref17_3_288 d hem (Option.some.inj h).symm
  | 98, _, h => exact ref17_3_289 d hem (Option.some.inj h).symm
  | 99, _, h => exact ref17_3_290 d hem (Option.some.inj h).symm
  | 100, _, h => exact ref17_3_291 d hem (Option.some.inj h).symm
  | 101, _, h => exact ref17_3_292 d hem (Option.some.inj h).symm
  | 102, _, h => exact ref17_3_293 d hem (Option.some.inj h).symm
  | 103, _, h => exact ref17_3_294 d hem (Option.some.inj h).symm
  | 104, _, h => exact ref17_3_295 d hem (Option.some.inj h).symm
  | 105, _, h => exact ref17_3_296 d hem (Option.some.inj h).symm
  | 106, _, h => exact ref17_3_297 d hem (Option.some.inj h).symm
  | 107, _, h => exact ref17_3_298 d hem (Option.some.inj h).symm
  | 108, _, h => exact ref17_3_299 d hem (Option.some.inj h).symm
  | 109, _, h => exact ref17_3_300 d hem (Option.some.inj h).symm
  | 110, _, h => exact ref17_3_301 d hem (Option.some.inj h).symm
  | 111, _, h => exact ref17_3_302 d hem (Option.some.inj h).symm
  | 112, _, h => exact ref17_3_303 d hem (Option.some.inj h).symm
  | 113, _, h => exact ref17_3_304 d hem (Option.some.inj h).symm
  | 114, _, h => exact ref17_3_305 d hem (Option.some.inj h).symm
  | _ + 115, hk, _ => omega

end

end PaperLib.PointConfiguration
