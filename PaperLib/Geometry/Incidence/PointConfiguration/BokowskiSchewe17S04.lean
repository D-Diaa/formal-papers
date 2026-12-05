module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweDecomp
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M1
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M2

import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweSound

/-!
# Bokowski–Schewe `(17_4)` Stage-3 Refutation Shard `S04`

Leaf-witnessed Stage-3 backtrack refutations (`checkM17` / `checkM17Mask`) for `(17_4)`.
-/

namespace PaperLib.PointConfiguration

public section

private def wits17_2_327 : List ℕ :=
  [38, 6, 38, 32, 6, 38, 10, 2, 0x14b48c8e6bce801990104a337, 0x10f0b86d4896a314f003094d1,
   0x16a48d906bca03848e11903ff, 10, 0x12a58d8d7c0c03848e11508df, 0x853b448781c6640690ad450b,
   0x1a828d415b844031e6824e4e5, 6, 32, 0x14958d8f834053848e11902b7, 0x181818480248f195475b5d9b1,
   22, 32, 2, 2, 0x14b48c8f6b90730190104a409, 0x18568de1338e08284b42491ef, 12,
   0x1eb020e3698aa209cc80527bf, 12, 44, 0x14b48c8f6b8c540590100e54d, 12, 32, 32,
   0x12c1416d520ae005e621c6917, 0x20f7358b525073148310403cd, 0x20f7358b525073148310402a1,
   0x16a030a27213038da4305f29f, 14, 0xf42cee499a460ca112a090d, 34]

private theorem ref17_2_327 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 5, 2, 4, 8, 2, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_2_327) (by decide)

private def wits17_2_328 : List ℕ :=
  [2, 38, 32, 14, 10, 6, 2, 0x1435a58f740e13008d120a2bf, 0x14f321ae3ac8013125186076b, 38, 38, 6]

private theorem ref17_2_328 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 5, 2, 8, 8, 1, 2, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_328) (by decide)

private def wits17_2_329 : List ℕ :=
  [10, 0x10f5b8e21854963480818b2dd, 0x12801c6c808ce2a9a40adf92d, 48, 0x16c028c77946e0a5a222218d9,
   0x16c028c77946e121a12261591, 48, 0x16950c9073c282818d11cc867, 32, 32,
   0x49690ca0c1005b86563ce825, 2]

private theorem ref17_2_329 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 5, 2, 8, 8, 2, 4, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_2_329) (by decide)

private def wits17_2_330 : List ℕ :=
  [4]

private theorem ref17_2_330 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 6, 1, 2, 8, 2, 4, 1, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_2_330) (by decide)

private def wits17_2_331 : List ℕ :=
  [12, 0xc2430035a54e796043b43159, 62, 32, 48, 42, 46, 46, 4, 2, 32, 32, 30, 32, 30, 6]

private theorem ref17_2_331 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 6, 1, 2, 8, 2, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_331) (by decide)

private def wits17_2_332 : List ℕ :=
  [22, 14]

private theorem ref17_2_332 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 6, 1, 4, 8, 2, 2, 1, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_332) (by decide)

private def wits17_2_333 : List ℕ :=
  [4, 32, 14, 12, 32, 8, 14, 14, 14, 4, 0xb530cf19e08690450b9325b, 8, 32, 14,
   0x12a1ac8d740283018f11ca5df, 32, 4, 14, 32, 32, 8, 32]

private theorem ref17_2_333 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 6, 1, 4, 8, 2, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_333) (by decide)

private def wits17_2_334 : List ℕ :=
  [0x1c9330e45bd48008ad1c03333, 4, 10, 4, 14, 4, 4]

private theorem ref17_2_334 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 6, 1, 8, 8, 2, 2, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_334) (by decide)

private def wits17_2_335 : List ℕ :=
  [4, 6, 4, 0x20960820314683b96453db8bf, 0x8a689300ad0031dc57b068bf, 4, 32, 16, 32, 40, 10, 12]

private theorem ref17_2_335 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 6, 1, 8, 8, 2, 4, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_2_335) (by decide)

private def wits17_2_336 : List ℕ :=
  []

private theorem ref17_2_336 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 6, 2, 1, 8, 2, 4, 1, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_2_336) (by decide)

private def wits17_2_337 : List ℕ :=
  [4, 48, 4, 4, 32, 18, 6, 8, 32, 0x48711ed0a54029e0662c78bf, 8, 30, 4, 10, 30, 4]

private theorem ref17_2_337 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 6, 2, 1, 8, 2, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_2_337) (by decide)

private def wits17_2_338 : List ℕ :=
  [14]

private theorem ref17_2_338 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 6, 2, 4, 8, 1, 2, 1, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_2_338) (by decide)

private def wits17_2_339 : List ℕ :=
  [28, 32, 32, 32, 14, 4, 14, 0x20661d4008ca87b5225b898fd]

private theorem ref17_2_339 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 6, 2, 4, 8, 2, 8, 1, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_339) (by decide)

private def wits17_2_340 : List ℕ :=
  [4, 0x1ed590ac33822828e91811333, 0xa5b08e1a045834e64bc3799, 32, 32, 12, 6, 14, 32, 14,
   0x1235a98e6bcc040490114e777]

private theorem ref17_2_340 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 6, 2, 8, 8, 1, 2, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_340) (by decide)

private def wits17_2_341 : List ℕ :=
  [32, 50, 0x12b50c8e6c0c509d8f10108bf, 14, 12, 32, 32]

private theorem ref17_2_341 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 6, 2, 8, 8, 2, 4, 1, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_2_341) (by decide)

private def wits17_2_342 : List ℕ :=
  [4]

private theorem ref17_2_342 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 6, 4, 1, 8, 2, 2, 1, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_2_342) (by decide)

private def wits17_2_343 : List ℕ :=
  [32, 6, 2, 4]

private theorem ref17_2_343 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 6, 4, 1, 8, 2, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_2_343) (by decide)

private def wits17_2_344 : List ℕ :=
  [32, 0x6a5a48f834a041d8e1182323, 14]

private theorem ref17_2_344 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 6, 4, 2, 8, 1, 2, 1, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_2_344) (by decide)

private def wits17_2_345 : List ℕ :=
  [4, 8, 14, 2, 8, 4, 28, 4, 28, 42, 10, 8]

private theorem ref17_2_345 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 6, 4, 2, 8, 2, 8, 1, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_2_345) (by decide)

private def wits17_2_346 : List ℕ :=
  [2, 32, 10, 10, 0x12c1bc2e3a8805890d3161411, 32, 4, 34, 4, 32, 6, 0x676956803c2c140c95388765]

private theorem ref17_2_346 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 6, 4, 8, 8, 1, 2, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_2_346) (by decide)

private def wits17_2_347 : List ℕ :=
  [4, 4, 34, 14, 12]

private theorem ref17_2_347 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 6, 4, 8, 8, 2, 2, 1, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_347) (by decide)

private def wits17_2_348 : List ℕ :=
  [36, 0x14b0310619dee2a450091b0bd, 4, 10, 6, 6, 6, 0x16a030e3321cf2a450091b3ed, 56, 8, 18, 32,
   30, 18, 10, 4, 2, 2, 4, 4]

private theorem ref17_2_348 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 6, 8, 1, 8, 2, 2, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_2_348) (by decide)

private def wits17_2_349 : List ℕ :=
  [32, 0x14b1a48f6b8a640590100e575, 8, 6, 2, 0x860144b7a03060ced4a9d30b, 32, 32]

private theorem ref17_2_349 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 6, 8, 1, 8, 2, 4, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_2_349) (by decide)

private def wits17_2_350 : List ℕ :=
  [24, 32, 2, 8, 32, 46, 46, 32, 2, 8, 0xcc1c04848081595477b5d291, 0x20f7358b52507314831040295,
   0x14b0310619da923c50095d0fd, 14, 46, 6, 8, 60, 0x18a581071bc8d28446825d1d9, 10, 34, 2, 2, 8,
   32, 18, 32, 32, 30, 18, 6]

private theorem ref17_2_350 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 6, 8, 2, 8, 1, 2, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_2_350) (by decide)

private def wits17_2_351 : List ℕ :=
  [32, 14, 20, 20, 14, 2, 6, 12, 10, 26, 20, 10, 32, 10, 28, 32]

private theorem ref17_2_351 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 6, 8, 2, 8, 2, 4, 1, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_2_351) (by decide)

private def wits17_2_352 : List ℕ :=
  [0x10901c6582da20a88e331f1cf, 0x1207a0650c0cc138ea5b4895b, 8, 32, 0x1491ac8e83ca00a18d118e411,
   32, 0x18a580c71bc8d40445825d757, 32, 22, 0x16a1a490734e13018f120a295, 6, 36, 10, 32, 14]

private theorem ref17_2_352 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 6, 8, 4, 8, 1, 2, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_2_352) (by decide)

private def wits17_2_353 : List ℕ :=
  [16, 28, 4, 10, 6, 8, 14, 18]

private theorem ref17_2_353 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 6, 8, 4, 8, 2, 2, 1, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_353) (by decide)

private def wits17_2_354 : List ℕ :=
  [14, 0x207198406288e4950b0bdb0bd, 0xa5b0f01112168cae33d104d, 32, 4, 32, 20, 10]

private theorem ref17_2_354 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 10, 1, 2, 8, 2, 4, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_2_354) (by decide)

private def wits17_2_355 : List ℕ :=
  [6, 30, 32]

private theorem ref17_2_355 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 10, 1, 2, 8, 2, 8, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_2_355) (by decide)

private def wits17_2_356 : List ℕ :=
  [32, 32, 8, 32, 0x20719840629c44950b0bdb0fd, 32, 32, 14, 0x695a88e6bd013159011c095b, 14]

private theorem ref17_2_356 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 10, 1, 4, 8, 2, 2, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_356) (by decide)

private def wits17_2_357 : List ℕ :=
  [4, 32, 44, 4, 14, 32, 4, 48, 32, 42]

private theorem ref17_2_357 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 10, 1, 4, 8, 2, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_2_357) (by decide)

private def wits17_2_358 : List ℕ :=
  [56, 30]

private theorem ref17_2_358 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 10, 1, 8, 8, 2, 2, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_2_358) (by decide)

private def wits17_2_359 : List ℕ :=
  [32, 8, 12, 6, 6, 32, 6]

private theorem ref17_2_359 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 10, 1, 8, 8, 2, 4, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_2_359) (by decide)

private def wits17_2_360 : List ℕ :=
  [8, 8, 32, 32]

private theorem ref17_2_360 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 10, 2, 1, 8, 2, 4, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 1) (F3 := 3)
    (wits := wits17_2_360) (by decide)

private def wits17_2_361 : List ℕ :=
  [16, 0x1434ad906bc272808e120c9cf, 30, 30, 32]

private theorem ref17_2_361 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 10, 2, 1, 8, 2, 8, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_2_361) (by decide)

private def wits17_2_362 : List ℕ :=
  [8, 32, 32, 16, 32, 32, 32, 4]

private theorem ref17_2_362 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 10, 2, 4, 8, 1, 2, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_362) (by decide)

private def wits17_2_363 : List ℕ :=
  [0x20f7358b4a907314831040291, 32, 36, 20, 32, 42, 18, 0x14b48c8f839072818d104c291, 8]

private theorem ref17_2_363 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 10, 2, 4, 8, 2, 8, 1, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_363) (by decide)

private def wits17_2_364 : List ℕ :=
  [0x664388b502093bc4c0b4b3db]

private theorem ref17_2_364 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 10, 2, 8, 8, 1, 2, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_2_364) (by decide)

private def wits17_2_365 : List ℕ :=
  [28, 54, 32]

private theorem ref17_2_365 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 10, 2, 8, 8, 2, 4, 1, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_2_365) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `2`, slice `3` (`[327, 366)`). -/
theorem ref17_S04_t2 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T2)
    (hpm : List.ofFn d.pm ∈ canonMs17T2S3) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, (canonMs17T2S3_length ▸ (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_2_327 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_2_328 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_2_329 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_2_330 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_2_331 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_2_332 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_2_333 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_2_334 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_2_335 d hem (Option.some.inj h).symm
  | 9, _, h => exact ref17_2_336 d hem (Option.some.inj h).symm
  | 10, _, h => exact ref17_2_337 d hem (Option.some.inj h).symm
  | 11, _, h => exact ref17_2_338 d hem (Option.some.inj h).symm
  | 12, _, h => exact ref17_2_339 d hem (Option.some.inj h).symm
  | 13, _, h => exact ref17_2_340 d hem (Option.some.inj h).symm
  | 14, _, h => exact ref17_2_341 d hem (Option.some.inj h).symm
  | 15, _, h => exact ref17_2_342 d hem (Option.some.inj h).symm
  | 16, _, h => exact ref17_2_343 d hem (Option.some.inj h).symm
  | 17, _, h => exact ref17_2_344 d hem (Option.some.inj h).symm
  | 18, _, h => exact ref17_2_345 d hem (Option.some.inj h).symm
  | 19, _, h => exact ref17_2_346 d hem (Option.some.inj h).symm
  | 20, _, h => exact ref17_2_347 d hem (Option.some.inj h).symm
  | 21, _, h => exact ref17_2_348 d hem (Option.some.inj h).symm
  | 22, _, h => exact ref17_2_349 d hem (Option.some.inj h).symm
  | 23, _, h => exact ref17_2_350 d hem (Option.some.inj h).symm
  | 24, _, h => exact ref17_2_351 d hem (Option.some.inj h).symm
  | 25, _, h => exact ref17_2_352 d hem (Option.some.inj h).symm
  | 26, _, h => exact ref17_2_353 d hem (Option.some.inj h).symm
  | 27, _, h => exact ref17_2_354 d hem (Option.some.inj h).symm
  | 28, _, h => exact ref17_2_355 d hem (Option.some.inj h).symm
  | 29, _, h => exact ref17_2_356 d hem (Option.some.inj h).symm
  | 30, _, h => exact ref17_2_357 d hem (Option.some.inj h).symm
  | 31, _, h => exact ref17_2_358 d hem (Option.some.inj h).symm
  | 32, _, h => exact ref17_2_359 d hem (Option.some.inj h).symm
  | 33, _, h => exact ref17_2_360 d hem (Option.some.inj h).symm
  | 34, _, h => exact ref17_2_361 d hem (Option.some.inj h).symm
  | 35, _, h => exact ref17_2_362 d hem (Option.some.inj h).symm
  | 36, _, h => exact ref17_2_363 d hem (Option.some.inj h).symm
  | 37, _, h => exact ref17_2_364 d hem (Option.some.inj h).symm
  | 38, _, h => exact ref17_2_365 d hem (Option.some.inj h).symm
  | _ + 39, hk, _ => omega

private def wits17_3_0 : List ℕ :=
  [2, 2, 8, 8, 2, 2, 2, 2, 2, 8, 8, 8, 2, 2, 2, 2, 2, 8, 8, 2]

private theorem ref17_3_0 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 3, 5, 6, 8, 8, 4, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_0) (by decide)

private def wits17_3_1 : List ℕ :=
  [30, 30, 2, 2, 30, 2, 16, 30, 30, 14, 8, 2]

private theorem ref17_3_1 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 3, 5, 10, 8, 4, 4, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_1) (by decide)

private def wits17_3_2 : List ℕ :=
  [22, 16, 2, 4, 18, 2, 14, 2, 2, 18, 2, 14, 2, 2, 2, 2]

private theorem ref17_3_2 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 3, 5, 12, 8, 4, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_2) (by decide)

private def wits17_3_3 : List ℕ :=
  [2, 10, 16, 14, 2, 2, 2, 4, 4, 10, 8, 2, 14, 4, 2, 10, 14, 2, 14]

private theorem ref17_3_3 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 3, 5, 12, 8, 8, 4, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_3) (by decide)

private def wits17_3_4 : List ℕ :=
  [6, 6, 16, 16, 6, 0x20f7358b5250731483104072d, 14, 14, 12, 12, 14, 14,
   0x1f07358b524e829864088072d, 16, 6, 16, 12, 12, 30, 30, 6, 6, 30, 30]

private theorem ref17_3_4 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 3, 12, 12, 4, 8, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_4) (by decide)

private def wits17_3_5 : List ℕ :=
  [2, 8, 16, 2, 2, 8, 2, 2, 4, 4, 8, 8, 14, 2, 2, 8]

private theorem ref17_3_5 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 5, 6, 8, 8, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_5) (by decide)

private def wits17_3_6 : List ℕ :=
  [2, 2, 2, 2, 4, 8, 2, 2, 2, 2, 2, 2, 2, 2, 30, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 14, 2, 2, 2]

private theorem ref17_3_6 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 5, 6, 8, 8, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_6) (by decide)

private def wits17_3_7 : List ℕ :=
  [14, 2, 2, 2]

private theorem ref17_3_7 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 5, 10, 8, 2, 4, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_7) (by decide)

private def wits17_3_8 : List ℕ :=
  [2]

private theorem ref17_3_8 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 5, 10, 8, 2, 8, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_8) (by decide)

private def wits17_3_9 : List ℕ :=
  [2, 2, 4]

private theorem ref17_3_9 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 5, 10, 8, 4, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_9) (by decide)

private def wits17_3_10 : List ℕ :=
  [8, 2, 8, 2, 2, 2, 2, 8, 8, 4, 30, 0x1c47846249cad598086415135, 0x20f7358b52507314831040263, 2,
   8, 2, 6, 4, 2, 2, 2, 2, 2]

private theorem ref17_3_10 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 5, 10, 8, 4, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_10) (by decide)

private def wits17_3_11 : List ℕ :=
  [2, 2, 2, 4, 8, 18, 2]

private theorem ref17_3_11 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 5, 10, 8, 4, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_11) (by decide)

private def wits17_3_12 : List ℕ :=
  [4, 6]

private theorem ref17_3_12 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 5, 10, 8, 8, 2, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_12) (by decide)

private def wits17_3_13 : List ℕ :=
  [2, 14, 2, 2, 2, 2, 2, 2, 10, 8, 2, 4, 2, 6, 2, 6, 2, 6]

private theorem ref17_3_13 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 5, 10, 8, 8, 4, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_13) (by decide)

private def wits17_3_14 : List ℕ :=
  [10, 10, 2, 2]

private theorem ref17_3_14 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 5, 12, 8, 2, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_14) (by decide)

private def wits17_3_15 : List ℕ :=
  [30, 20]

private theorem ref17_3_15 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 5, 12, 8, 2, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_15) (by decide)

private def wits17_3_16 : List ℕ :=
  [4, 2, 2]

private theorem ref17_3_16 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 5, 12, 8, 4, 2, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_16) (by decide)

private def wits17_3_17 : List ℕ :=
  [8, 4]

private theorem ref17_3_17 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 5, 12, 8, 4, 8, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_17) (by decide)

private def wits17_3_18 : List ℕ :=
  [32, 2, 22, 22, 2, 16, 6]

private theorem ref17_3_18 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 5, 12, 8, 8, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_18) (by decide)

private def wits17_3_19 : List ℕ :=
  [2, 2, 8, 4]

private theorem ref17_3_19 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 5, 12, 8, 8, 4, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_19) (by decide)

private def wits17_3_20 : List ℕ :=
  [2, 2, 20, 2, 2, 2, 2, 2, 2, 8, 2, 2, 2, 20, 8, 8, 2, 2, 2, 30, 2, 2, 2, 2, 2, 2, 14, 30, 14,
   8, 2, 2]

private theorem ref17_3_20 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 6, 3, 8, 8, 4, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_20) (by decide)

private def wits17_3_21 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 16, 2, 2, 2, 4, 2, 2, 2, 12, 14]

private theorem ref17_3_21 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 6, 5, 8, 8, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_21) (by decide)

private def wits17_3_22 : List ℕ :=
  [30, 2, 2, 2, 2, 10, 10, 2, 6, 2, 2, 2, 6, 2, 2, 2, 2, 10, 6, 10, 2]

private theorem ref17_3_22 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 6, 5, 8, 8, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_22) (by decide)

private def wits17_3_23 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 4, 2, 2, 4, 2, 4, 2, 4, 4, 16, 4, 2, 4, 4, 4, 2, 4, 4, 2,
   2, 2, 2, 4]

private theorem ref17_3_23 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 6, 6, 8, 8, 4, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_3_23) (by decide)

private def wits17_3_24 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 4, 10, 4, 8, 2, 2, 12]

private theorem ref17_3_24 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 6, 9, 8, 2, 4, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_24) (by decide)

private def wits17_3_25 : List ℕ :=
  [2, 2]

private theorem ref17_3_25 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 6, 9, 8, 2, 8, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_25) (by decide)

private def wits17_3_26 : List ℕ :=
  [8, 8, 2, 2, 2, 14, 2, 2, 2, 2, 2, 6, 2, 14, 2, 2, 2]

private theorem ref17_3_26 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 6, 9, 8, 4, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_26) (by decide)

private def wits17_3_27 : List ℕ :=
  [4, 6, 2, 6, 6, 2, 2, 2, 2, 8, 2, 6, 2, 2, 2, 2, 2]

private theorem ref17_3_27 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 6, 9, 8, 4, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_27) (by decide)

private def wits17_3_28 : List ℕ :=
  [2, 2, 2, 2, 4, 2]

private theorem ref17_3_28 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 6, 9, 8, 4, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_28) (by decide)

private def wits17_3_29 : List ℕ :=
  [2, 2, 2]

private theorem ref17_3_29 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 6, 9, 8, 8, 2, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_29) (by decide)

private def wits17_3_30 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 18, 2, 2, 2, 6, 2, 6, 2]

private theorem ref17_3_30 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 6, 9, 8, 8, 4, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_30) (by decide)

private def wits17_3_31 : List ℕ :=
  [2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 4, 4, 2, 2, 2, 6]

private theorem ref17_3_31 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 6, 10, 8, 4, 4, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_31) (by decide)

private def wits17_3_32 : List ℕ :=
  [2, 2, 2, 8, 2]

private theorem ref17_3_32 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 6, 10, 8, 4, 8, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_32) (by decide)

private def wits17_3_33 : List ℕ :=
  [2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_33 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 6, 10, 8, 8, 4, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_33) (by decide)

private def wits17_3_34 : List ℕ :=
  [2, 8, 14, 2, 8, 2, 2, 2]

private theorem ref17_3_34 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 6, 12, 8, 2, 4, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_34) (by decide)

private def wits17_3_35 : List ℕ :=
  [6, 2, 2]

private theorem ref17_3_35 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 6, 12, 8, 2, 8, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_35) (by decide)

private def wits17_3_36 : List ℕ :=
  [4, 4]

private theorem ref17_3_36 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 6, 12, 8, 4, 2, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_36) (by decide)

private def wits17_3_37 : List ℕ :=
  [2, 2, 6, 2, 12, 6]

private theorem ref17_3_37 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 6, 12, 8, 4, 8, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_37) (by decide)

private def wits17_3_38 : List ℕ :=
  [6, 2, 2, 2, 2, 2]

private theorem ref17_3_38 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 6, 12, 8, 8, 2, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_38) (by decide)

private def wits17_3_39 : List ℕ :=
  [2, 6, 2, 6, 2, 2, 2, 4, 12, 2, 14, 6, 6, 2, 4, 2, 2, 4, 2, 2]

private theorem ref17_3_39 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 6, 12, 8, 8, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_3_39) (by decide)

private def wits17_3_40 : List ℕ :=
  [2, 2, 2, 14, 2, 4, 8]

private theorem ref17_3_40 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 9, 6, 4, 8, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_40) (by decide)

private def wits17_3_41 : List ℕ :=
  [2, 2, 2, 2, 4, 2, 2, 6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_41 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 9, 6, 4, 8, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_41) (by decide)

private def wits17_3_42 : List ℕ :=
  [2, 2, 2, 8]

private theorem ref17_3_42 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 9, 6, 4, 8, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_42) (by decide)

private def wits17_3_43 : List ℕ :=
  [2, 2, 8, 2, 26, 2, 8, 18]

private theorem ref17_3_43 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 9, 10, 4, 2, 4, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_43) (by decide)

private def wits17_3_44 : List ℕ :=
  [2, 2]

private theorem ref17_3_44 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 9, 10, 4, 2, 8, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_44) (by decide)

private def wits17_3_45 : List ℕ :=
  [2, 2, 2, 2, 4, 8]

private theorem ref17_3_45 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 9, 10, 4, 4, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_45) (by decide)

private def wits17_3_46 : List ℕ :=
  [2, 2, 2, 2, 2, 2]

private theorem ref17_3_46 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 9, 10, 4, 4, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_46) (by decide)

private def wits17_3_47 : List ℕ :=
  [2, 2]

private theorem ref17_3_47 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 9, 10, 4, 8, 2, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_47) (by decide)

private def wits17_3_48 : List ℕ :=
  [2, 4, 2, 14, 8, 20, 2, 2, 4]

private theorem ref17_3_48 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 9, 10, 4, 8, 4, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_48) (by decide)

private def wits17_3_49 : List ℕ :=
  [8, 6, 4, 16, 2, 4, 4, 4, 32, 14]

private theorem ref17_3_49 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 9, 12, 4, 2, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_49) (by decide)

private def wits17_3_50 : List ℕ :=
  [4, 16, 4]

private theorem ref17_3_50 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 9, 12, 4, 2, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_50) (by decide)

private def wits17_3_51 : List ℕ :=
  [2, 4, 4, 2, 4]

private theorem ref17_3_51 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 9, 12, 4, 4, 2, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_51) (by decide)

private def wits17_3_52 : List ℕ :=
  [2, 4]

private theorem ref17_3_52 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 9, 12, 4, 4, 8, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_52) (by decide)

private def wits17_3_53 : List ℕ :=
  [4, 14, 2, 8, 2, 4, 2, 18, 2, 4]

private theorem ref17_3_53 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 9, 12, 4, 8, 2, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_53) (by decide)

private def wits17_3_54 : List ℕ :=
  [12, 2, 4]

private theorem ref17_3_54 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 9, 12, 4, 8, 4, 8, 2, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_54) (by decide)

private def wits17_3_55 : List ℕ :=
  []

private theorem ref17_3_55 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 10, 3, 4, 8, 4, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_55) (by decide)

private def wits17_3_56 : List ℕ :=
  []

private theorem ref17_3_56 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 10, 3, 4, 8, 8, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_56) (by decide)

private def wits17_3_57 : List ℕ :=
  [2, 2, 2, 6, 16]

private theorem ref17_3_57 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 10, 5, 4, 8, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_57) (by decide)

private def wits17_3_58 : List ℕ :=
  [2, 0x1a730c900b04a015e95b903bd, 44, 14, 12, 2, 6, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_3_58 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 10, 5, 4, 8, 4, 8, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_58) (by decide)

private def wits17_3_59 : List ℕ :=
  [2, 6, 10, 8, 6]

private theorem ref17_3_59 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 10, 5, 4, 8, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_59) (by decide)

private def wits17_3_60 : List ℕ :=
  [2, 4, 2, 2, 2, 2, 2, 2, 4, 2, 2]

private theorem ref17_3_60 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 10, 6, 4, 8, 4, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_60) (by decide)

private def wits17_3_61 : List ℕ :=
  [30, 14, 4, 4]

private theorem ref17_3_61 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 10, 6, 4, 8, 8, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_3_61) (by decide)

private def wits17_3_62 : List ℕ :=
  [8, 4, 6, 8, 6, 2, 8]

private theorem ref17_3_62 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 10, 9, 4, 2, 4, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_62) (by decide)

private def wits17_3_63 : List ℕ :=
  [6, 6, 6]

private theorem ref17_3_63 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 10, 9, 4, 2, 8, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_63) (by decide)

private def wits17_3_64 : List ℕ :=
  [2, 8, 2, 2]

private theorem ref17_3_64 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 10, 9, 4, 4, 2, 8, 4, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_64) (by decide)

private def wits17_3_65 : List ℕ :=
  [2, 2, 6, 6, 2, 10]

private theorem ref17_3_65 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 10, 9, 4, 4, 8, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_65) (by decide)

private def wits17_3_66 : List ℕ :=
  [10, 22]

private theorem ref17_3_66 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 10, 9, 4, 8, 2, 8, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_66) (by decide)

private def wits17_3_67 : List ℕ :=
  [2, 2]

private theorem ref17_3_67 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 10, 9, 4, 8, 4, 8, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_67) (by decide)

private def wits17_3_68 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 20, 16]

private theorem ref17_3_68 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 10, 10, 4, 4, 8, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_3_68) (by decide)

private def wits17_3_69 : List ℕ :=
  [2, 2, 2]

private theorem ref17_3_69 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 10, 10, 4, 8, 4, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_3_69) (by decide)

private def wits17_3_70 : List ℕ :=
  [30, 6, 6, 2, 14, 2]

private theorem ref17_3_70 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 10, 12, 4, 2, 4, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_70) (by decide)

private def wits17_3_71 : List ℕ :=
  [14]

private theorem ref17_3_71 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 10, 12, 4, 2, 8, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_71) (by decide)

private def wits17_3_72 : List ℕ :=
  [4, 28, 4, 26, 2, 2, 2, 2]

private theorem ref17_3_72 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 10, 12, 4, 4, 2, 8, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_3_72) (by decide)

private def wits17_3_73 : List ℕ :=
  [2, 30, 6, 6]

private theorem ref17_3_73 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 10, 12, 4, 4, 8, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_73) (by decide)

private def wits17_3_74 : List ℕ :=
  [14, 14, 30, 22]

private theorem ref17_3_74 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 10, 12, 4, 8, 2, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_3_74) (by decide)

private def wits17_3_75 : List ℕ :=
  [2, 6, 6, 2, 14, 26, 2, 14, 30, 14, 2]

private theorem ref17_3_75 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T3 →
      List.ofFn d.pm = [3, 3, 5, 10, 12, 4, 8, 4, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_3_75) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `3`, slice `0` (`[0, 76)`). -/
theorem ref17_S04_t3 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T3)
    (hpm : List.ofFn d.pm ∈ canonMs17T3S0) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, (canonMs17T3S0_length ▸ (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_3_0 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_3_1 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_3_2 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_3_3 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_3_4 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_3_5 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_3_6 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_3_7 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_3_8 d hem (Option.some.inj h).symm
  | 9, _, h => exact ref17_3_9 d hem (Option.some.inj h).symm
  | 10, _, h => exact ref17_3_10 d hem (Option.some.inj h).symm
  | 11, _, h => exact ref17_3_11 d hem (Option.some.inj h).symm
  | 12, _, h => exact ref17_3_12 d hem (Option.some.inj h).symm
  | 13, _, h => exact ref17_3_13 d hem (Option.some.inj h).symm
  | 14, _, h => exact ref17_3_14 d hem (Option.some.inj h).symm
  | 15, _, h => exact ref17_3_15 d hem (Option.some.inj h).symm
  | 16, _, h => exact ref17_3_16 d hem (Option.some.inj h).symm
  | 17, _, h => exact ref17_3_17 d hem (Option.some.inj h).symm
  | 18, _, h => exact ref17_3_18 d hem (Option.some.inj h).symm
  | 19, _, h => exact ref17_3_19 d hem (Option.some.inj h).symm
  | 20, _, h => exact ref17_3_20 d hem (Option.some.inj h).symm
  | 21, _, h => exact ref17_3_21 d hem (Option.some.inj h).symm
  | 22, _, h => exact ref17_3_22 d hem (Option.some.inj h).symm
  | 23, _, h => exact ref17_3_23 d hem (Option.some.inj h).symm
  | 24, _, h => exact ref17_3_24 d hem (Option.some.inj h).symm
  | 25, _, h => exact ref17_3_25 d hem (Option.some.inj h).symm
  | 26, _, h => exact ref17_3_26 d hem (Option.some.inj h).symm
  | 27, _, h => exact ref17_3_27 d hem (Option.some.inj h).symm
  | 28, _, h => exact ref17_3_28 d hem (Option.some.inj h).symm
  | 29, _, h => exact ref17_3_29 d hem (Option.some.inj h).symm
  | 30, _, h => exact ref17_3_30 d hem (Option.some.inj h).symm
  | 31, _, h => exact ref17_3_31 d hem (Option.some.inj h).symm
  | 32, _, h => exact ref17_3_32 d hem (Option.some.inj h).symm
  | 33, _, h => exact ref17_3_33 d hem (Option.some.inj h).symm
  | 34, _, h => exact ref17_3_34 d hem (Option.some.inj h).symm
  | 35, _, h => exact ref17_3_35 d hem (Option.some.inj h).symm
  | 36, _, h => exact ref17_3_36 d hem (Option.some.inj h).symm
  | 37, _, h => exact ref17_3_37 d hem (Option.some.inj h).symm
  | 38, _, h => exact ref17_3_38 d hem (Option.some.inj h).symm
  | 39, _, h => exact ref17_3_39 d hem (Option.some.inj h).symm
  | 40, _, h => exact ref17_3_40 d hem (Option.some.inj h).symm
  | 41, _, h => exact ref17_3_41 d hem (Option.some.inj h).symm
  | 42, _, h => exact ref17_3_42 d hem (Option.some.inj h).symm
  | 43, _, h => exact ref17_3_43 d hem (Option.some.inj h).symm
  | 44, _, h => exact ref17_3_44 d hem (Option.some.inj h).symm
  | 45, _, h => exact ref17_3_45 d hem (Option.some.inj h).symm
  | 46, _, h => exact ref17_3_46 d hem (Option.some.inj h).symm
  | 47, _, h => exact ref17_3_47 d hem (Option.some.inj h).symm
  | 48, _, h => exact ref17_3_48 d hem (Option.some.inj h).symm
  | 49, _, h => exact ref17_3_49 d hem (Option.some.inj h).symm
  | 50, _, h => exact ref17_3_50 d hem (Option.some.inj h).symm
  | 51, _, h => exact ref17_3_51 d hem (Option.some.inj h).symm
  | 52, _, h => exact ref17_3_52 d hem (Option.some.inj h).symm
  | 53, _, h => exact ref17_3_53 d hem (Option.some.inj h).symm
  | 54, _, h => exact ref17_3_54 d hem (Option.some.inj h).symm
  | 55, _, h => exact ref17_3_55 d hem (Option.some.inj h).symm
  | 56, _, h => exact ref17_3_56 d hem (Option.some.inj h).symm
  | 57, _, h => exact ref17_3_57 d hem (Option.some.inj h).symm
  | 58, _, h => exact ref17_3_58 d hem (Option.some.inj h).symm
  | 59, _, h => exact ref17_3_59 d hem (Option.some.inj h).symm
  | 60, _, h => exact ref17_3_60 d hem (Option.some.inj h).symm
  | 61, _, h => exact ref17_3_61 d hem (Option.some.inj h).symm
  | 62, _, h => exact ref17_3_62 d hem (Option.some.inj h).symm
  | 63, _, h => exact ref17_3_63 d hem (Option.some.inj h).symm
  | 64, _, h => exact ref17_3_64 d hem (Option.some.inj h).symm
  | 65, _, h => exact ref17_3_65 d hem (Option.some.inj h).symm
  | 66, _, h => exact ref17_3_66 d hem (Option.some.inj h).symm
  | 67, _, h => exact ref17_3_67 d hem (Option.some.inj h).symm
  | 68, _, h => exact ref17_3_68 d hem (Option.some.inj h).symm
  | 69, _, h => exact ref17_3_69 d hem (Option.some.inj h).symm
  | 70, _, h => exact ref17_3_70 d hem (Option.some.inj h).symm
  | 71, _, h => exact ref17_3_71 d hem (Option.some.inj h).symm
  | 72, _, h => exact ref17_3_72 d hem (Option.some.inj h).symm
  | 73, _, h => exact ref17_3_73 d hem (Option.some.inj h).symm
  | 74, _, h => exact ref17_3_74 d hem (Option.some.inj h).symm
  | 75, _, h => exact ref17_3_75 d hem (Option.some.inj h).symm
  | _ + 76, hk, _ => omega

end

end PaperLib.PointConfiguration
