module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweDecomp
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M2

import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweSound

/-!
# Bokowski–Schewe `(17_4)` Stage-3 Refutation Shard `S07`

Leaf-witnessed Stage-3 backtrack refutations (`checkM17` / `checkM17Mask`) for `(17_4)`.
-/

namespace PaperLib.PointConfiguration

public section

private def wits17_3_306 : List ℕ :=
  [2, 20]

private theorem ref17_3_306 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 6, 12, 8, 2, 8, 8, 1, 1, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_306) (by decide)

private def wits17_3_307 : List ℕ :=
  [4, 14, 4, 8, 8, 4, 8, 8, 0x1ea600d04b46b090453b907bb]

private theorem ref17_3_307 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 6, 12, 8, 8, 1, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_307) (by decide)

private def wits17_3_308 : List ℕ :=
  [2, 4, 6]

private theorem ref17_3_308 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 6, 12, 8, 8, 2, 8, 1, 1, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_308) (by decide)

private def wits17_3_309 : List ℕ :=
  [14, 4, 14, 6, 6, 30, 16, 2, 16, 30]

private theorem ref17_3_309 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 10, 1, 2, 4, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_3_309) (by decide)

private def wits17_3_310 : List ℕ :=
  [0x20f6b98b5250729864088006f, 0x20f7356c4a8e831483104006f]

private theorem ref17_3_310 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 10, 1, 2, 8, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_3_310) (by decide)

private def wits17_3_311 : List ℕ :=
  [4, 6, 6, 10, 8, 2]

private theorem ref17_3_311 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 10, 1, 4, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_311) (by decide)

private def wits17_3_312 : List ℕ :=
  []

private theorem ref17_3_312 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 10, 1, 4, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_3_312) (by decide)

private def wits17_3_313 : List ℕ :=
  [14, 14]

private theorem ref17_3_313 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 10, 2, 1, 4, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_313) (by decide)

private def wits17_3_314 : List ℕ :=
  []

private theorem ref17_3_314 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 10, 2, 1, 8, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_314) (by decide)

private def wits17_3_315 : List ℕ :=
  [4, 2, 4, 6, 2]

private theorem ref17_3_315 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 10, 2, 4, 1, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_315) (by decide)

private def wits17_3_316 : List ℕ :=
  []

private theorem ref17_3_316 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 10, 2, 4, 8, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_316) (by decide)

private def wits17_3_317 : List ℕ :=
  [4, 4, 2, 2, 4, 8, 30, 8]

private theorem ref17_3_317 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 10, 4, 8, 1, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_317) (by decide)

private def wits17_3_318 : List ℕ :=
  [8, 4, 4, 4, 12, 6, 2, 8]

private theorem ref17_3_318 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 10, 4, 8, 2, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_3_318) (by decide)

private def wits17_3_319 : List ℕ :=
  [10, 6, 2, 6, 6, 12]

private theorem ref17_3_319 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 1, 2, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_319) (by decide)

private def wits17_3_320 : List ℕ :=
  [6, 10, 6, 18]

private theorem ref17_3_320 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 1, 2, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_3_320) (by decide)

private def wits17_3_321 : List ℕ :=
  [8, 2, 4, 6, 8, 2]

private theorem ref17_3_321 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 1, 4, 2, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_321) (by decide)

private def wits17_3_322 : List ℕ :=
  [4]

private theorem ref17_3_322 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 1, 4, 8, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 1) (F3 := 2)
    (wits := wits17_3_322) (by decide)

private def wits17_3_323 : List ℕ :=
  [4, 8]

private theorem ref17_3_323 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 1, 8, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_323) (by decide)

private def wits17_3_324 : List ℕ :=
  [4, 4, 4]

private theorem ref17_3_324 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 1, 8, 4, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_324) (by decide)

private def wits17_3_325 : List ℕ :=
  [2, 2, 2, 14, 4, 6, 2, 2, 4, 10, 2, 2, 4, 4, 2, 2, 6]

private theorem ref17_3_325 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 2, 1, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_325) (by decide)

private def wits17_3_326 : List ℕ :=
  [4, 4, 2, 6, 4, 2, 2, 12]

private theorem ref17_3_326 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 2, 1, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_326) (by decide)

private def wits17_3_327 : List ℕ :=
  [8, 2, 2, 8, 2, 2, 6, 2, 30, 2, 4]

private theorem ref17_3_327 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 2, 4, 1, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_327) (by decide)

private def wits17_3_328 : List ℕ :=
  [4, 4, 2, 4, 4, 4, 8, 2, 2, 2, 10, 4, 8, 2, 2]

private theorem ref17_3_328 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 2, 4, 8, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_328) (by decide)

private def wits17_3_329 : List ℕ :=
  [4, 4, 6, 4, 4, 2]

private theorem ref17_3_329 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 2, 8, 1, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_329) (by decide)

private def wits17_3_330 : List ℕ :=
  [4, 2, 2, 10, 6, 4, 4]

private theorem ref17_3_330 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 2, 8, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_330) (by decide)

private def wits17_3_331 : List ℕ :=
  [12, 2, 2, 8, 2, 4, 8, 2, 2, 2, 2, 4, 4, 4, 2, 2, 8, 4]

private theorem ref17_3_331 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 4, 1, 2, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_331) (by decide)

private def wits17_3_332 : List ℕ :=
  [8, 2, 2]

private theorem ref17_3_332 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 4, 1, 8, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_332) (by decide)

private def wits17_3_333 : List ℕ :=
  [6, 4, 6, 12, 8, 8, 8, 8, 2, 2]

private theorem ref17_3_333 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 4, 2, 1, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_333) (by decide)

private def wits17_3_334 : List ℕ :=
  [2, 2, 2]

private theorem ref17_3_334 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 4, 2, 8, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_334) (by decide)

private def wits17_3_335 : List ℕ :=
  [2, 4]

private theorem ref17_3_335 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 4, 8, 1, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_335) (by decide)

private def wits17_3_336 : List ℕ :=
  [2, 4, 8, 6, 4]

private theorem ref17_3_336 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 4, 8, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_336) (by decide)

private def wits17_3_337 : List ℕ :=
  [2, 2, 2, 2, 2, 6, 2, 18]

private theorem ref17_3_337 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 8, 1, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_337) (by decide)

private def wits17_3_338 : List ℕ :=
  [2, 8, 10]

private theorem ref17_3_338 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 8, 1, 4, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_338) (by decide)

private def wits17_3_339 : List ℕ :=
  [2, 2, 10, 12, 2, 2, 18, 2, 6, 6, 30, 2, 4]

private theorem ref17_3_339 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 8, 2, 1, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_339) (by decide)

private def wits17_3_340 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 4, 4, 2]

private theorem ref17_3_340 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 8, 2, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_340) (by decide)

private def wits17_3_341 : List ℕ :=
  [2, 6]

private theorem ref17_3_341 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 8, 4, 1, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_341) (by decide)

private def wits17_3_342 : List ℕ :=
  [2, 2, 4, 4, 4, 4, 2]

private theorem ref17_3_342 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 9, 12, 8, 4, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_342) (by decide)

private def wits17_3_343 : List ℕ :=
  [2, 4, 2, 4, 4, 2]

private theorem ref17_3_343 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 9, 1, 2, 4, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_343) (by decide)

private def wits17_3_344 : List ℕ :=
  [2, 2]

private theorem ref17_3_344 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 9, 1, 2, 8, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_344) (by decide)

private def wits17_3_345 : List ℕ :=
  [2, 4, 10, 4, 4, 2, 4, 2, 2, 2, 2, 2, 2, 6]

private theorem ref17_3_345 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 9, 1, 4, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_3_345) (by decide)

private def wits17_3_346 : List ℕ :=
  [2, 2, 2, 4, 4, 2]

private theorem ref17_3_346 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 9, 1, 4, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_346) (by decide)

private def wits17_3_347 : List ℕ :=
  [2, 2, 2, 2, 2, 2]

private theorem ref17_3_347 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 9, 1, 8, 2, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_347) (by decide)

private def wits17_3_348 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 4, 2, 6]

private theorem ref17_3_348 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 9, 1, 8, 4, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_348) (by decide)

private def wits17_3_349 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 2]

private theorem ref17_3_349 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 9, 4, 8, 1, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_349) (by decide)

private def wits17_3_350 : List ℕ :=
  [4, 12, 2, 10, 4, 8, 6, 2, 2, 2, 4, 4, 4, 30]

private theorem ref17_3_350 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 1, 2, 4, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_3_350) (by decide)

private def wits17_3_351 : List ℕ :=
  [2, 2, 2, 2, 10, 4, 6, 4]

private theorem ref17_3_351 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 1, 2, 8, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_3_351) (by decide)

private def wits17_3_352 : List ℕ :=
  [6, 2, 4, 4]

private theorem ref17_3_352 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 1, 4, 2, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_352) (by decide)

private def wits17_3_353 : List ℕ :=
  [2, 10, 4, 6, 6, 2]

private theorem ref17_3_353 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 1, 4, 8, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 2) (F3 := 1)
    (wits := wits17_3_353) (by decide)

private def wits17_3_354 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 4]

private theorem ref17_3_354 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 1, 8, 2, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_3_354) (by decide)

private def wits17_3_355 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 6, 2, 2]

private theorem ref17_3_355 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 1, 8, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_3_355) (by decide)

private def wits17_3_356 : List ℕ :=
  [8, 2, 2, 2, 6, 6, 6, 2, 8, 8, 4, 2, 2, 2, 2, 2]

private theorem ref17_3_356 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 2, 1, 4, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_356) (by decide)

private def wits17_3_357 : List ℕ :=
  [2, 2, 2, 2, 4, 4]

private theorem ref17_3_357 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 2, 1, 8, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_357) (by decide)

private def wits17_3_358 : List ℕ :=
  [2, 8, 2, 2, 2, 2, 4]

private theorem ref17_3_358 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 2, 4, 1, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_358) (by decide)

private def wits17_3_359 : List ℕ :=
  [2, 8, 2, 2, 2]

private theorem ref17_3_359 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 2, 4, 8, 8, 1, 1, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_359) (by decide)

private def wits17_3_360 : List ℕ :=
  [2, 2, 2, 8, 2, 6, 2, 2, 2, 2, 4, 4, 2, 8, 2]

private theorem ref17_3_360 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 2, 8, 1, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_360) (by decide)

private def wits17_3_361 : List ℕ :=
  [6, 2, 2, 2]

private theorem ref17_3_361 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 2, 8, 4, 8, 1, 1, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_361) (by decide)

private def wits17_3_362 : List ℕ :=
  [2, 6, 6, 2, 2, 2, 2, 6, 2, 2, 8, 8, 2, 2, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_362 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 4, 1, 2, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_362) (by decide)

private def wits17_3_363 : List ℕ :=
  [2, 8, 2, 2, 2, 2, 2, 6, 2, 2, 6]

private theorem ref17_3_363 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 4, 1, 8, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_363) (by decide)

private def wits17_3_364 : List ℕ :=
  [6, 2, 2, 8, 2, 2, 4, 2, 2, 2, 10, 6, 2]

private theorem ref17_3_364 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 4, 2, 1, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_364) (by decide)

private def wits17_3_365 : List ℕ :=
  [2, 2, 2]

private theorem ref17_3_365 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 4, 2, 8, 8, 1, 1, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_365) (by decide)

private def wits17_3_366 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 6, 2, 4, 2, 2, 2, 2, 2, 8]

private theorem ref17_3_366 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 4, 8, 1, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_366) (by decide)

private def wits17_3_367 : List ℕ :=
  [2, 2, 2, 2, 4, 2, 4, 4]

private theorem ref17_3_367 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 4, 8, 2, 8, 1, 1, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_367) (by decide)

private def wits17_3_368 : List ℕ :=
  [2, 2, 4, 2, 2, 2, 2, 2, 8, 4, 2, 2, 4, 2, 6, 2, 2, 6, 2]

private theorem ref17_3_368 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 8, 1, 2, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_3_368) (by decide)

private def wits17_3_369 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2]

private theorem ref17_3_369 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 8, 1, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_3_369) (by decide)

private def wits17_3_370 : List ℕ :=
  [2, 10, 6, 2, 2, 2, 2, 2, 2, 4]

private theorem ref17_3_370 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 8, 2, 1, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_3_370) (by decide)

private def wits17_3_371 : List ℕ :=
  [2, 2, 2, 2, 2, 2]

private theorem ref17_3_371 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 8, 2, 4, 8, 1, 1, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_3_371) (by decide)

private def wits17_3_372 : List ℕ :=
  [4, 4, 2]

private theorem ref17_3_372 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 8, 4, 1, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_372) (by decide)

private def wits17_3_373 : List ℕ :=
  [2, 2, 2, 4, 4, 2]

private theorem ref17_3_373 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 10, 12, 8, 4, 2, 8, 1, 1, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_3_373) (by decide)

private def wits17_3_374 : List ℕ :=
  [4, 10, 10, 4, 6, 2, 2, 4]

private theorem ref17_3_374 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 12, 12, 1, 2, 8, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_3_374) (by decide)

private def wits17_3_375 : List ℕ :=
  [4, 2, 4, 2, 2, 2, 2, 4, 2, 2]

private theorem ref17_3_375 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 12, 12, 1, 8, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_3_375) (by decide)

private def wits17_3_376 : List ℕ :=
  [2, 2, 2, 2, 8, 2, 4, 16, 16, 2, 4, 2, 2, 8, 2, 8, 2, 2, 2, 4, 2, 2, 6, 6, 6, 14, 14, 4, 14,
   14, 2, 2, 12, 4]

private theorem ref17_3_376 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 12, 12, 2, 1, 8, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_376) (by decide)

private def wits17_3_377 : List ℕ :=
  [2, 2, 2, 12, 8, 2, 2, 4, 6, 6, 6, 6, 2, 6, 6, 6, 12, 4, 6, 6, 2, 2, 8, 2, 2, 2, 2, 10, 2, 6,
   8, 2, 2]

private theorem ref17_3_377 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 6, 12, 12, 2, 8, 1, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_3_377) (by decide)

private def wits17_3_378 : List ℕ :=
  [2, 16, 4, 16, 2, 2, 6]

private theorem ref17_3_378 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 5, 10, 8, 4, 2, 2, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_3_378) (by decide)

private def wits17_3_379 : List ℕ :=
  [10, 2, 2, 10, 2, 2, 4, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 8, 4, 4]

private theorem ref17_3_379 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 5, 10, 8, 4, 2, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_3_379) (by decide)

private def wits17_3_380 : List ℕ :=
  [2, 4, 4, 4, 10, 2, 4, 2, 2, 4, 4, 22, 12, 4, 12, 4, 2]

private theorem ref17_3_380 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 5, 10, 8, 4, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_380) (by decide)

private def wits17_3_381 : List ℕ :=
  [14, 6, 4, 4, 2, 2, 16, 2, 2, 2, 2, 2, 2, 2, 4, 0x4141cc57412302ded51187bb, 4, 14, 2, 2, 2, 10,
   14, 4, 8, 4, 4, 2, 2, 2, 2]

private theorem ref17_3_381 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 5, 12, 8, 2, 2, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_3_381) (by decide)

private def wits17_3_382 : List ℕ :=
  [24, 24, 2, 2, 32, 2, 12, 10, 2, 6, 2, 2, 2, 2, 2, 20, 2, 2, 2, 2, 10, 8, 20, 6, 4, 2, 8]

private theorem ref17_3_382 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 5, 12, 8, 2, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_3_382) (by decide)

private def wits17_3_383 : List ℕ :=
  [6, 4, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_383 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 5, 12, 8, 4, 2, 2, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_3_383) (by decide)

private def wits17_3_384 : List ℕ :=
  [2, 2, 2, 2, 2, 10, 4, 10, 4, 32, 0x1a22a9243b0307006f32d0877]

private theorem ref17_3_384 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 5, 12, 8, 4, 2, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_384) (by decide)

private def wits17_3_385 : List ℕ :=
  [30, 2, 2, 4, 4, 2, 2]

private theorem ref17_3_385 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 5, 12, 8, 8, 2, 2, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_385) (by decide)

private def wits17_3_386 : List ℕ :=
  [28, 16, 14, 2, 18, 4, 4, 4, 2, 2, 4, 4, 4, 2]

private theorem ref17_3_386 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 5, 12, 8, 8, 2, 4, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_386) (by decide)

private def wits17_3_387 : List ℕ :=
  [8, 6, 2, 2, 4, 30, 32, 2, 2, 6]

private theorem ref17_3_387 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 6, 10, 8, 4, 2, 4, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_3_387) (by decide)

private def wits17_3_388 : List ℕ :=
  [2, 2, 4, 2, 2, 2, 8, 2, 2, 8, 2, 6, 2, 14, 4, 2, 2, 8, 4]

private theorem ref17_3_388 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 6, 12, 8, 2, 2, 4, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_3_388) (by decide)

private def wits17_3_389 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 2, 4, 4, 4, 2, 2, 4, 2, 2, 2, 2, 2]

private theorem ref17_3_389 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 6, 12, 8, 2, 2, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_389) (by decide)

private def wits17_3_390 : List ℕ :=
  [2, 2, 2, 4, 2, 4, 2]

private theorem ref17_3_390 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 6, 12, 8, 4, 2, 2, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_3_390) (by decide)

private def wits17_3_391 : List ℕ :=
  [2, 2, 2, 4, 2, 4, 2, 4, 2, 2, 4, 2, 2, 2, 2, 4]

private theorem ref17_3_391 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 6, 12, 8, 4, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_391) (by decide)

private def wits17_3_392 : List ℕ :=
  [4, 2, 4]

private theorem ref17_3_392 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 6, 12, 8, 8, 2, 2, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_392) (by decide)

private def wits17_3_393 : List ℕ :=
  [2, 30, 2, 0x20f7358b52507314831040459, 2, 2, 2, 4, 2, 12]

private theorem ref17_3_393 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 6, 12, 8, 8, 2, 4, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_393) (by decide)

private def wits17_3_394 : List ℕ :=
  [6, 4, 2, 2, 6, 4, 2, 6]

private theorem ref17_3_394 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 2, 4, 2, 4, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_3_394) (by decide)

private def wits17_3_395 : List ℕ :=
  [2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 18, 4, 2, 4, 2, 2, 2, 2, 2, 4, 2, 2, 4]

private theorem ref17_3_395 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 2, 4, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_3_395) (by decide)

private def wits17_3_396 : List ℕ :=
  [8, 2, 2, 2, 4, 4, 6, 4, 6, 2, 2, 14, 0x1647a1a9338ea2882c0406737, 8, 20, 2, 4, 4, 2, 4, 4, 2,
   8, 8, 2, 4, 4]

private theorem ref17_3_396 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 2, 8, 2, 4, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_3_396) (by decide)

private def wits17_3_397 : List ℕ :=
  [6, 4, 2, 6, 2, 2]

private theorem ref17_3_397 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 2, 8, 2, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_3_397) (by decide)

private def wits17_3_398 : List ℕ :=
  [4, 8]

private theorem ref17_3_398 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 4, 2, 2, 4, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_3_398) (by decide)

private def wits17_3_399 : List ℕ :=
  [2, 2, 10, 12, 2, 2, 4, 10, 2, 4, 4, 2, 2, 10, 2, 10]

private theorem ref17_3_399 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 4, 2, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_3_399) (by decide)

private def wits17_3_400 : List ℕ :=
  []

private theorem ref17_3_400 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 4, 4, 2, 2, 8, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_3_400) (by decide)

private def wits17_3_401 : List ℕ :=
  [8, 2, 2, 2, 28, 4, 2, 4, 2, 2, 2, 2, 4, 4, 2, 4]

private theorem ref17_3_401 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 4, 4, 2, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_401) (by decide)

private def wits17_3_402 : List ℕ :=
  [2, 4, 2, 4, 4]

private theorem ref17_3_402 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 4, 8, 2, 2, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_3_402) (by decide)

private def wits17_3_403 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 8, 4, 8, 2, 2, 2, 2, 4, 2, 2, 4, 6, 2, 4, 4, 4, 2]

private theorem ref17_3_403 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 4, 8, 2, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_3_403) (by decide)

private def wits17_3_404 : List ℕ :=
  [2, 8, 4, 4, 4, 8, 2, 6, 2, 2, 2, 2, 2, 2, 6, 4]

private theorem ref17_3_404 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 4, 8, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_3_404) (by decide)

private def wits17_3_405 : List ℕ :=
  [2, 2, 6, 2, 2, 12, 12, 2, 2, 2, 4, 2, 14, 2, 2, 4, 4, 4]

private theorem ref17_3_405 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 8, 2, 2, 4, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_3_405) (by decide)

private def wits17_3_406 : List ℕ :=
  [2]

private theorem ref17_3_406 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 8, 2, 2, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_3_406) (by decide)

private def wits17_3_407 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_407 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 8, 4, 2, 2, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_3_407) (by decide)

private def wits17_3_408 : List ℕ :=
  [2, 4, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_408 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 8, 4, 2, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_3_408) (by decide)

private def wits17_3_409 : List ℕ :=
  [2, 2, 2, 2, 4, 2, 2, 2, 2]

private theorem ref17_3_409 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 8, 4, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_3_409) (by decide)

private def wits17_3_410 : List ℕ :=
  [2, 2, 16, 4]

private theorem ref17_3_410 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 8, 8, 2, 2, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_3_410) (by decide)

private def wits17_3_411 : List ℕ :=
  [2, 2, 2, 2, 2, 10, 18, 2, 2, 2, 2, 2, 10, 6, 4, 2, 10, 14, 2]

private theorem ref17_3_411 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 6, 8, 8, 2, 4, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_3_411) (by decide)

private def wits17_3_412 : List ℕ :=
  [2, 2, 2, 2, 10, 2, 2, 2, 4, 26, 2, 10, 2, 2, 2, 14, 2]

private theorem ref17_3_412 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 12, 2, 4, 2, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_3_412) (by decide)

private def wits17_3_413 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_413 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 12, 2, 4, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_3_413) (by decide)

private def wits17_3_414 : List ℕ :=
  [2, 4, 14, 2, 18, 2, 2, 2, 2, 2]

private theorem ref17_3_414 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 12, 2, 8, 2, 4, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_3_414) (by decide)

private def wits17_3_415 : List ℕ :=
  [8, 6, 2, 2, 2, 2, 2, 2, 2, 12, 2, 2, 4, 2, 4]

private theorem ref17_3_415 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 12, 4, 2, 2, 4, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_3_415) (by decide)

private def wits17_3_416 : List ℕ :=
  [14, 4, 2, 16, 22, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 10, 4, 4]

private theorem ref17_3_416 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 12, 4, 2, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_3_416) (by decide)

private def wits17_3_417 : List ℕ :=
  [2, 18, 32, 2]

private theorem ref17_3_417 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 12, 4, 4, 2, 2, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_3_417) (by decide)

private def wits17_3_418 : List ℕ :=
  [2, 2, 2, 4, 2, 2]

private theorem ref17_3_418 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 12, 4, 4, 2, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_3_418) (by decide)

private def wits17_3_419 : List ℕ :=
  [32, 4, 2, 2]

private theorem ref17_3_419 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 12, 4, 8, 2, 2, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_3_419) (by decide)

private def wits17_3_420 : List ℕ :=
  [4]

private theorem ref17_3_420 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 5, 9, 9, 12, 4, 8, 2, 4, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_3_420) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `3`, slice `3` (`[306, 421)`). -/
theorem ref17_S07_t3 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T3)
    (hpm : List.ofFn d.pm ∈ canonMs17T3S3) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, (canonMs17T3S3_length ▸ (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_3_306 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_3_307 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_3_308 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_3_309 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_3_310 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_3_311 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_3_312 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_3_313 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_3_314 d hem (Option.some.inj h).symm
  | 9, _, h => exact ref17_3_315 d hem (Option.some.inj h).symm
  | 10, _, h => exact ref17_3_316 d hem (Option.some.inj h).symm
  | 11, _, h => exact ref17_3_317 d hem (Option.some.inj h).symm
  | 12, _, h => exact ref17_3_318 d hem (Option.some.inj h).symm
  | 13, _, h => exact ref17_3_319 d hem (Option.some.inj h).symm
  | 14, _, h => exact ref17_3_320 d hem (Option.some.inj h).symm
  | 15, _, h => exact ref17_3_321 d hem (Option.some.inj h).symm
  | 16, _, h => exact ref17_3_322 d hem (Option.some.inj h).symm
  | 17, _, h => exact ref17_3_323 d hem (Option.some.inj h).symm
  | 18, _, h => exact ref17_3_324 d hem (Option.some.inj h).symm
  | 19, _, h => exact ref17_3_325 d hem (Option.some.inj h).symm
  | 20, _, h => exact ref17_3_326 d hem (Option.some.inj h).symm
  | 21, _, h => exact ref17_3_327 d hem (Option.some.inj h).symm
  | 22, _, h => exact ref17_3_328 d hem (Option.some.inj h).symm
  | 23, _, h => exact ref17_3_329 d hem (Option.some.inj h).symm
  | 24, _, h => exact ref17_3_330 d hem (Option.some.inj h).symm
  | 25, _, h => exact ref17_3_331 d hem (Option.some.inj h).symm
  | 26, _, h => exact ref17_3_332 d hem (Option.some.inj h).symm
  | 27, _, h => exact ref17_3_333 d hem (Option.some.inj h).symm
  | 28, _, h => exact ref17_3_334 d hem (Option.some.inj h).symm
  | 29, _, h => exact ref17_3_335 d hem (Option.some.inj h).symm
  | 30, _, h => exact ref17_3_336 d hem (Option.some.inj h).symm
  | 31, _, h => exact ref17_3_337 d hem (Option.some.inj h).symm
  | 32, _, h => exact ref17_3_338 d hem (Option.some.inj h).symm
  | 33, _, h => exact ref17_3_339 d hem (Option.some.inj h).symm
  | 34, _, h => exact ref17_3_340 d hem (Option.some.inj h).symm
  | 35, _, h => exact ref17_3_341 d hem (Option.some.inj h).symm
  | 36, _, h => exact ref17_3_342 d hem (Option.some.inj h).symm
  | 37, _, h => exact ref17_3_343 d hem (Option.some.inj h).symm
  | 38, _, h => exact ref17_3_344 d hem (Option.some.inj h).symm
  | 39, _, h => exact ref17_3_345 d hem (Option.some.inj h).symm
  | 40, _, h => exact ref17_3_346 d hem (Option.some.inj h).symm
  | 41, _, h => exact ref17_3_347 d hem (Option.some.inj h).symm
  | 42, _, h => exact ref17_3_348 d hem (Option.some.inj h).symm
  | 43, _, h => exact ref17_3_349 d hem (Option.some.inj h).symm
  | 44, _, h => exact ref17_3_350 d hem (Option.some.inj h).symm
  | 45, _, h => exact ref17_3_351 d hem (Option.some.inj h).symm
  | 46, _, h => exact ref17_3_352 d hem (Option.some.inj h).symm
  | 47, _, h => exact ref17_3_353 d hem (Option.some.inj h).symm
  | 48, _, h => exact ref17_3_354 d hem (Option.some.inj h).symm
  | 49, _, h => exact ref17_3_355 d hem (Option.some.inj h).symm
  | 50, _, h => exact ref17_3_356 d hem (Option.some.inj h).symm
  | 51, _, h => exact ref17_3_357 d hem (Option.some.inj h).symm
  | 52, _, h => exact ref17_3_358 d hem (Option.some.inj h).symm
  | 53, _, h => exact ref17_3_359 d hem (Option.some.inj h).symm
  | 54, _, h => exact ref17_3_360 d hem (Option.some.inj h).symm
  | 55, _, h => exact ref17_3_361 d hem (Option.some.inj h).symm
  | 56, _, h => exact ref17_3_362 d hem (Option.some.inj h).symm
  | 57, _, h => exact ref17_3_363 d hem (Option.some.inj h).symm
  | 58, _, h => exact ref17_3_364 d hem (Option.some.inj h).symm
  | 59, _, h => exact ref17_3_365 d hem (Option.some.inj h).symm
  | 60, _, h => exact ref17_3_366 d hem (Option.some.inj h).symm
  | 61, _, h => exact ref17_3_367 d hem (Option.some.inj h).symm
  | 62, _, h => exact ref17_3_368 d hem (Option.some.inj h).symm
  | 63, _, h => exact ref17_3_369 d hem (Option.some.inj h).symm
  | 64, _, h => exact ref17_3_370 d hem (Option.some.inj h).symm
  | 65, _, h => exact ref17_3_371 d hem (Option.some.inj h).symm
  | 66, _, h => exact ref17_3_372 d hem (Option.some.inj h).symm
  | 67, _, h => exact ref17_3_373 d hem (Option.some.inj h).symm
  | 68, _, h => exact ref17_3_374 d hem (Option.some.inj h).symm
  | 69, _, h => exact ref17_3_375 d hem (Option.some.inj h).symm
  | 70, _, h => exact ref17_3_376 d hem (Option.some.inj h).symm
  | 71, _, h => exact ref17_3_377 d hem (Option.some.inj h).symm
  | 72, _, h => exact ref17_3_378 d hem (Option.some.inj h).symm
  | 73, _, h => exact ref17_3_379 d hem (Option.some.inj h).symm
  | 74, _, h => exact ref17_3_380 d hem (Option.some.inj h).symm
  | 75, _, h => exact ref17_3_381 d hem (Option.some.inj h).symm
  | 76, _, h => exact ref17_3_382 d hem (Option.some.inj h).symm
  | 77, _, h => exact ref17_3_383 d hem (Option.some.inj h).symm
  | 78, _, h => exact ref17_3_384 d hem (Option.some.inj h).symm
  | 79, _, h => exact ref17_3_385 d hem (Option.some.inj h).symm
  | 80, _, h => exact ref17_3_386 d hem (Option.some.inj h).symm
  | 81, _, h => exact ref17_3_387 d hem (Option.some.inj h).symm
  | 82, _, h => exact ref17_3_388 d hem (Option.some.inj h).symm
  | 83, _, h => exact ref17_3_389 d hem (Option.some.inj h).symm
  | 84, _, h => exact ref17_3_390 d hem (Option.some.inj h).symm
  | 85, _, h => exact ref17_3_391 d hem (Option.some.inj h).symm
  | 86, _, h => exact ref17_3_392 d hem (Option.some.inj h).symm
  | 87, _, h => exact ref17_3_393 d hem (Option.some.inj h).symm
  | 88, _, h => exact ref17_3_394 d hem (Option.some.inj h).symm
  | 89, _, h => exact ref17_3_395 d hem (Option.some.inj h).symm
  | 90, _, h => exact ref17_3_396 d hem (Option.some.inj h).symm
  | 91, _, h => exact ref17_3_397 d hem (Option.some.inj h).symm
  | 92, _, h => exact ref17_3_398 d hem (Option.some.inj h).symm
  | 93, _, h => exact ref17_3_399 d hem (Option.some.inj h).symm
  | 94, _, h => exact ref17_3_400 d hem (Option.some.inj h).symm
  | 95, _, h => exact ref17_3_401 d hem (Option.some.inj h).symm
  | 96, _, h => exact ref17_3_402 d hem (Option.some.inj h).symm
  | 97, _, h => exact ref17_3_403 d hem (Option.some.inj h).symm
  | 98, _, h => exact ref17_3_404 d hem (Option.some.inj h).symm
  | 99, _, h => exact ref17_3_405 d hem (Option.some.inj h).symm
  | 100, _, h => exact ref17_3_406 d hem (Option.some.inj h).symm
  | 101, _, h => exact ref17_3_407 d hem (Option.some.inj h).symm
  | 102, _, h => exact ref17_3_408 d hem (Option.some.inj h).symm
  | 103, _, h => exact ref17_3_409 d hem (Option.some.inj h).symm
  | 104, _, h => exact ref17_3_410 d hem (Option.some.inj h).symm
  | 105, _, h => exact ref17_3_411 d hem (Option.some.inj h).symm
  | 106, _, h => exact ref17_3_412 d hem (Option.some.inj h).symm
  | 107, _, h => exact ref17_3_413 d hem (Option.some.inj h).symm
  | 108, _, h => exact ref17_3_414 d hem (Option.some.inj h).symm
  | 109, _, h => exact ref17_3_415 d hem (Option.some.inj h).symm
  | 110, _, h => exact ref17_3_416 d hem (Option.some.inj h).symm
  | 111, _, h => exact ref17_3_417 d hem (Option.some.inj h).symm
  | 112, _, h => exact ref17_3_418 d hem (Option.some.inj h).symm
  | 113, _, h => exact ref17_3_419 d hem (Option.some.inj h).symm
  | 114, _, h => exact ref17_3_420 d hem (Option.some.inj h).symm
  | _ + 115, hk, _ => omega

end

end PaperLib.PointConfiguration
