module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweDecomp
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M4

import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweSound

/-!
# Bokowski–Schewe `(17_4)` Stage-3 Refutation Shard `S19`

Leaf-witnessed Stage-3 backtrack refutations (`checkM17` / `checkM17Mask`) for `(17_4)`.
-/

namespace PaperLib.PointConfiguration

public section

private def wits17_8_9 : List ℕ :=
  [8, 8, 26, 8, 8, 38, 2, 0x8d0c1c94146b608c703d519f, 28, 4, 18, 0x16a0c0696bcec70805418824b,
   0x12a20c07094cc5b5c813e0153, 0xa62d100946f3b48e324524b]

private theorem ref17_8_9 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 5, 9, 4, 8, 2, 8, 4, 4, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_8_9) (by decide)

private def wits17_8_10 : List ℕ :=
  [8, 0xe80242270d458116663db055, 8, 8, 8, 2, 8, 2, 6, 4, 6, 26, 2, 4, 2, 2, 2, 2, 26,
   0x18573d6a219a119d3012010a9, 26]

private theorem ref17_8_10 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 5, 9, 4, 8, 2, 8, 4, 8, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_8_10) (by decide)

private def wits17_8_11 : List ℕ :=
  [26, 26, 8, 4, 2, 26, 2, 26, 26, 2, 2, 26, 4, 26, 2, 26, 2, 0xe80880452d862ba034bda0a9, 50, 4,
   2, 26, 0xa16c0461a0ee22d497819153, 2, 4, 4, 26, 4, 26, 0x256c046191c74296f4b01153, 26,
   0x10708804514cc5c1c91b5e0a9, 48]

private theorem ref17_8_11 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 5, 9, 4, 8, 4, 8, 4, 8, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_8_11) (by decide)

private def wits17_8_12 : List ℕ :=
  [8, 8, 26, 4, 8, 10, 16, 26, 2]

private theorem ref17_8_12 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 5, 9, 4, 8, 8, 8, 4, 4, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_8_12) (by decide)

private def wits17_8_13 : List ℕ :=
  [36, 0x20661d4f6b8a92004858c3197, 34, 0xd03b14d7a48e2880b4047197, 8, 2, 2, 2, 2]

private theorem ref17_8_13 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 5, 10, 4, 8, 1, 8, 2, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_13) (by decide)

private def wits17_8_14 : List ℕ :=
  [2, 0x14c71df049468698415808607, 2, 26, 2, 0x1070254478963304ae641b193, 44,
   0x10b7b54c3b92430c30288116d, 0x12a20c07094cb635c813e028b, 18]

private theorem ref17_8_14 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 5, 10, 4, 8, 1, 8, 4, 4, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_8_14) (by decide)

private def wits17_8_15 : List ℕ :=
  [0x2c7a8661390b83524014e59b, 2, 2, 8, 2, 34, 2, 2, 0x12a20c07098ab635c813e0155, 18]

private theorem ref17_8_15 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 5, 10, 4, 8, 1, 8, 4, 8, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_8_15) (by decide)

private def wits17_8_16 : List ℕ :=
  [2, 4, 0xe940163531a4098457c1d0f9, 8, 6, 6, 2, 2, 2, 2, 2, 0x1270216a1902c688cf2ba10f9, 2, 6, 2]

private theorem ref17_8_16 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 5, 10, 4, 8, 2, 8, 1, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_8_16) (by decide)

private def wits17_8_17 : List ℕ :=
  [2, 6, 2, 6, 6, 2, 8, 8, 4, 40, 0xad0c0474186b5388903d91ab, 2, 2, 2, 6, 2, 6,
   0x6e12cc8201276c02f2b14183, 0x676acae518900a1e260121bb]

private theorem ref17_8_17 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 5, 10, 4, 8, 2, 8, 4, 4, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_8_17) (by decide)

private def wits17_8_18 : List ℕ :=
  [10, 50, 2, 28, 0xc3634880aa0e2ade71012153, 0xcd131e582c6a21c0e0a511e3, 10, 8, 2, 2, 2, 2, 2,
   2, 2, 48, 0xe810563230062ba0953da0ad, 26]

private theorem ref17_8_18 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 5, 10, 4, 8, 2, 8, 4, 8, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_8_18) (by decide)

private def wits17_8_19 : List ℕ :=
  [26, 6, 26, 6, 2, 4, 2, 2, 2, 2, 26, 2, 0xcd40c8c73c2549c0a12e0755, 2, 2, 2, 2, 2,
   0x1a61a08e624a1780e25416755, 2, 2, 26]

private theorem ref17_8_19 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 5, 10, 4, 8, 4, 8, 4, 8, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_8_19) (by decide)

private def wits17_8_20 : List ℕ :=
  [8, 6, 2, 2, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_8_20 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 5, 10, 4, 8, 8, 8, 4, 4, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_8_20) (by decide)

private def wits17_8_21 : List ℕ :=
  [48, 44, 0xe463a0a12163019ed2a4282f, 26, 2, 42, 0x1cc10d246a140804c53bd619b,
   0x143224c5635c70817013d0203]

private theorem ref17_8_21 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 5, 12, 4, 8, 1, 8, 2, 4, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_8_21) (by decide)

private def wits17_8_22 : List ℕ :=
  [0x6a225805b5e2098b03b901ff, 0x18473dab32505508278007215, 8, 44, 8, 0xad4c10111ccb5388303d959b,
   14, 48]

private theorem ref17_8_22 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 5, 12, 4, 8, 1, 8, 2, 8, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_8_22) (by decide)

private def wits17_8_23 : List ℕ :=
  [12, 10, 26, 12, 26, 26, 26, 4, 0x1cc10d2d51100804c53bd616d, 8, 18, 0xe20a0cd730a05a46f8114111,
   4, 0x1cc10d2d51100804c53bd69df, 26]

private theorem ref17_8_23 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 5, 12, 4, 8, 1, 8, 4, 8, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_8_23) (by decide)

private def wits17_8_24 : List ℕ :=
  [38, 46, 28, 16, 4, 26, 42, 0x6272d28028d009daf614819f]

private theorem ref17_8_24 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 5, 12, 4, 8, 2, 8, 1, 4, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_24) (by decide)

private def wits17_8_25 : List ℕ :=
  [28, 26, 2, 38, 2, 2, 18, 0x107104ca181855c1c923da09d, 0x1653840a825a61b9e2411924b]

private theorem ref17_8_25 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 5, 12, 4, 8, 2, 8, 1, 8, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_8_25) (by decide)

private def wits17_8_26 : List ℕ :=
  [36, 26, 6, 56, 4, 36, 0xec3040a2160f68d2243971b9, 2, 42, 2, 6, 2, 4, 8, 2, 36, 44, 66, 26, 4]

private theorem ref17_8_26 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 5, 12, 4, 8, 2, 8, 4, 8, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_26) (by decide)

private def wits17_8_27 : List ℕ :=
  [0xc179dab04083425ca608b17b, 26, 28, 4, 14, 28, 0x223a00f715865a54d8106053, 26,
   0x8c73d6a324ed2886880031d3, 4]

private theorem ref17_8_27 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 5, 12, 4, 8, 4, 8, 1, 2, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_8_27) (by decide)

private def wits17_8_28 : List ℕ :=
  [26, 12, 4, 4, 2, 26, 26, 12, 26, 12, 0x1ac21e0878462524c0595c191, 2]

private theorem ref17_8_28 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 5, 12, 4, 8, 4, 8, 1, 8, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_8_28) (by decide)

private def wits17_8_29 : List ℕ :=
  [48, 14, 8, 2, 26, 0x1b02844b524e478cc0621d169, 0x1cf090483ad43316004b1b11b, 26, 26, 4,
   0x107088045196c2c1e34b9a287, 14, 2, 2, 2, 48, 2, 26, 10, 0x1861c00f525a4704eb289014b,
   0x8d125ee81ca81a80132d924b, 10]

private theorem ref17_8_29 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 5, 12, 4, 8, 4, 8, 2, 8, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_29) (by decide)

private def wits17_8_30 : List ℕ :=
  [2, 46, 6, 28, 28]

private theorem ref17_8_30 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 5, 12, 4, 8, 8, 8, 1, 2, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_8_30) (by decide)

private def wits17_8_31 : List ℕ :=
  [2, 38, 8, 16, 8, 12, 6]

private theorem ref17_8_31 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 5, 12, 4, 8, 8, 8, 1, 4, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_8_31) (by decide)

private def wits17_8_32 : List ℕ :=
  [26, 42, 0x1c332045231a0485e782962cd, 0x30530ef2980d4b8644096183, 26, 2,
   0x1441a58b035c1118b03bd023b, 0x274080b2912e6b0ca78e014b]

private theorem ref17_8_32 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 5, 12, 4, 8, 8, 8, 2, 4, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_8_32) (by decide)

private def wits17_8_33 : List ℕ :=
  [0x10710403214cb641ea4b5c27b, 0x10710403218ab641ea4b5c80d, 0xcc70d2a7b4808044559d0975, 18, 14,
   0x6e619220c0046bd483aca975, 6, 0xe810403214cb63e0a4b5c80d, 14, 0x18670d2a791a08082559d0975,
   0x1c361922082046a9e83aca975, 18, 6, 0xe810403218ab63e0a4b5c27b, 4, 4]

private theorem ref17_8_33 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 12, 12, 4, 8, 1, 2, 4, 8, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_8_33) (by decide)

private def wits17_8_34 : List ℕ :=
  [44, 56, 44, 44, 0x1c462da24006f4aa01394c973, 0x18b711aa80c0978905304e973, 42, 42, 54, 42]

private theorem ref17_8_34 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 12, 12, 4, 8, 1, 4, 2, 8, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 1) (F3 := 3)
    (wits := wits17_8_34) (by decide)

private def wits17_8_35 : List ℕ :=
  [0x4e52e060a48f434e3015807d, 40, 0x101388a65c1a32018e53d207b, 40, 26, 28, 6, 2, 4, 6, 4, 26, 2,
   2, 28, 2, 0xe8088a058c8e7b0c9829a08f, 0x1a232461782053910a62dc091]

private theorem ref17_8_35 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 3, 2, 8, 2, 8, 4, 8, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_35) (by decide)

private def wits17_8_36 : List ℕ :=
  [26, 26, 26, 28, 28, 26, 26, 26, 26, 26, 26, 28, 28, 4, 28, 28, 2, 26, 26, 26, 26, 26, 26, 26,
   26, 26, 26, 26, 26, 26, 26, 4, 6, 26]

private theorem ref17_8_36 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 3, 2, 8, 4, 8, 4, 8, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_36) (by decide)

private def wits17_8_37 : List ℕ :=
  [4, 4, 36, 36, 12, 8, 12, 10, 2, 12, 12]

private theorem ref17_8_37 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 6, 1, 8, 2, 8, 2, 8, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_37) (by decide)

private def wits17_8_38 : List ℕ :=
  [2, 34, 2, 34, 8, 2, 48, 56]

private theorem ref17_8_38 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 6, 1, 8, 2, 8, 4, 8, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_38) (by decide)

private def wits17_8_39 : List ℕ :=
  [50, 2, 2, 2, 2, 8, 2, 2, 4, 2, 8, 2, 2, 2, 2, 2, 36, 2, 2, 2, 2, 2, 2, 2, 52, 28]

private theorem ref17_8_39 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 6, 1, 8, 4, 8, 2, 8, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_8_39) (by decide)

private def wits17_8_40 : List ℕ :=
  [8, 8, 8, 8, 2, 8, 12, 6, 2, 2, 2, 2, 8, 4, 2, 2, 2, 2, 2, 12, 2, 2, 26, 26, 2, 2, 26, 26, 10,
   26, 10, 2, 8]

private theorem ref17_8_40 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 6, 2, 8, 4, 8, 1, 8, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_8_40) (by decide)

private def wits17_8_41 : List ℕ :=
  [8, 2, 2, 2, 2, 2, 52, 28, 44, 26, 2, 0x12450c0c5a04d814c179dc41f, 0x1235100d814cc5a04e79c241f]

private theorem ref17_8_41 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 6, 2, 8, 4, 8, 2, 8, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_41) (by decide)

private def wits17_8_42 : List ℕ :=
  [4, 22, 14, 8, 8, 6, 2, 26, 2, 26, 6, 8, 2, 4, 28, 18, 28, 18, 10, 6, 2, 28, 6]

private theorem ref17_8_42 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 9, 2, 8, 4, 8, 2, 4, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_42) (by decide)

private def wits17_8_43 : List ℕ :=
  [4, 4, 6, 8, 4, 2, 10, 6, 4, 4, 6, 2, 6, 2, 10, 10, 4, 2, 8, 6, 8, 2]

private theorem ref17_8_43 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 9, 2, 8, 4, 8, 2, 8, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_43) (by decide)

private def wits17_8_44 : List ℕ :=
  [0x1a6605ea141c900c8542cf793, 0x14448c0b335c80b0af3c0417b, 2, 28, 0xe2404ab33a041b00d53d23e5,
   0x1a50c04742d43311c04b1f1d3, 2, 44, 0x12a20c01430a65b5c23c1e193, 2, 6, 6, 6, 4]

private theorem ref17_8_44 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 9, 2, 8, 8, 8, 2, 4, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_8_44) (by decide)

private def wits17_8_45 : List ℕ :=
  [2, 8, 8, 8, 26, 18, 4, 36, 36, 6]

private theorem ref17_8_45 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 9, 4, 8, 8, 8, 2, 2, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_45) (by decide)

private def wits17_8_46 : List ℕ :=
  []

private theorem ref17_8_46 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 9, 4, 8, 8, 8, 2, 4, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_8_46) (by decide)

private def wits17_8_47 : List ℕ :=
  [12, 28, 6, 8, 2]

private theorem ref17_8_47 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 10, 1, 8, 2, 8, 2, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_8_47) (by decide)

private def wits17_8_48 : List ℕ :=
  [28, 10, 28, 2, 14, 2]

private theorem ref17_8_48 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 10, 1, 8, 2, 8, 2, 8, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_48) (by decide)

private def wits17_8_49 : List ℕ :=
  [44, 2, 2]

private theorem ref17_8_49 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 10, 1, 8, 2, 8, 4, 4, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_49) (by decide)

private def wits17_8_50 : List ℕ :=
  [2, 2, 2, 2, 12, 0xc93b48f5410b7142c10069dd, 2, 14, 4]

private theorem ref17_8_50 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 10, 1, 8, 2, 8, 4, 8, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_8_50) (by decide)

private def wits17_8_51 : List ℕ :=
  [8, 2, 14, 2]

private theorem ref17_8_51 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 10, 1, 8, 4, 8, 2, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_51) (by decide)

private def wits17_8_52 : List ℕ :=
  [46, 36, 8, 18, 2, 18, 2, 2, 10]

private theorem ref17_8_52 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 10, 1, 8, 4, 8, 2, 4, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_52) (by decide)

private def wits17_8_53 : List ℕ :=
  [0xe20a0af730c058c8d8292793, 48, 2, 2, 4, 4, 2]

private theorem ref17_8_53 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 10, 1, 8, 4, 8, 2, 8, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_53) (by decide)

private def wits17_8_54 : List ℕ :=
  [8, 2, 2, 2, 10]

private theorem ref17_8_54 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 10, 1, 8, 4, 8, 4, 8, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_54) (by decide)

private def wits17_8_55 : List ℕ :=
  [4, 4]

private theorem ref17_8_55 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 10, 1, 8, 8, 8, 2, 2, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_55) (by decide)

private def wits17_8_56 : List ℕ :=
  [44, 38, 0x6a490cc0044f6aca7821c115, 2, 0x4b4ba08310ec78c0d514215d, 16,
   0xe20a0b0730c05906d7a54607, 0x20619c2a6b96522002625e111, 0x1a649d10629c0091e21aca225, 34, 4,
   2, 4, 6, 6, 4, 4]

private theorem ref17_8_56 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 10, 1, 8, 8, 8, 2, 4, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_56) (by decide)

private def wits17_8_57 : List ℕ :=
  []

private theorem ref17_8_57 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 10, 1, 8, 8, 8, 4, 4, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_8_57) (by decide)

private def wits17_8_58 : List ℕ :=
  [2, 8, 2, 8, 4, 4, 4, 2, 8, 6, 2, 2, 6]

private theorem ref17_8_58 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 10, 2, 8, 2, 8, 1, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_8_58) (by decide)

private def wits17_8_59 : List ℕ :=
  [10, 48, 4, 36, 4, 4, 10, 2, 10, 10, 4]

private theorem ref17_8_59 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 10, 2, 8, 2, 8, 1, 8, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_8_59) (by decide)

private def wits17_8_60 : List ℕ :=
  [2, 34, 8, 10, 6, 0x107088a321960641aa4b9e079, 40, 8, 0xe36402a6808b7b926408a0e9, 36, 12, 14,
   2, 2, 2, 2, 4, 4, 2, 2, 10, 2, 8, 40, 2, 4, 2, 2, 2, 8]

private theorem ref17_8_60 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 10, 2, 8, 4, 8, 1, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_8_60) (by decide)

private def wits17_8_61 : List ℕ :=
  [26, 26, 12, 36, 26, 26, 8, 2, 2, 28, 12, 2, 8, 8, 2, 10, 8]

private theorem ref17_8_61 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 10, 2, 8, 4, 8, 1, 4, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_8_61) (by decide)

private def wits17_8_62 : List ℕ :=
  [26, 10, 2, 4, 4, 4, 4, 10, 2, 2, 2, 2, 8, 2, 10, 4, 4, 4, 2, 2, 2, 2, 2, 2, 4, 2]

private theorem ref17_8_62 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 10, 2, 8, 4, 8, 1, 8, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_8_62) (by decide)

private def wits17_8_63 : List ℕ :=
  [8, 8, 2, 4, 18, 4, 2, 14, 8, 4, 10, 2, 4, 8, 2, 8, 18, 8, 2]

private theorem ref17_8_63 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 10, 2, 8, 4, 8, 2, 4, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_63) (by decide)

private def wits17_8_64 : List ℕ :=
  [54, 2, 2, 2, 2]

private theorem ref17_8_64 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 10, 2, 8, 4, 8, 2, 8, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_64) (by decide)

private def wits17_8_65 : List ℕ :=
  [26, 26, 10, 2, 18, 26, 26, 26, 26, 4, 4, 6, 2, 18, 2, 2, 26, 2, 2, 18, 12, 8, 8, 2, 8]

private theorem ref17_8_65 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 10, 2, 8, 4, 8, 4, 8, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_8_65) (by decide)

private def wits17_8_66 : List ℕ :=
  [14, 0x1ea0b1703b4a410dc9020c637, 8, 50, 12, 6, 2, 36, 6, 2, 0x1a2619ee2c144080e35a131dd, 40,
   8, 2, 2, 8, 2, 12, 2]

private theorem ref17_8_66 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 10, 2, 8, 8, 8, 1, 2, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_66) (by decide)

private def wits17_8_67 : List ℕ :=
  [10, 2, 26, 12, 26, 8, 4, 2, 6]

private theorem ref17_8_67 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 10, 2, 8, 8, 8, 1, 4, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_67) (by decide)

private def wits17_8_68 : List ℕ :=
  [8, 4, 8, 2, 2, 6, 0xe2404cf72c0560d306a8820d, 8, 36, 4, 8, 2, 10, 10]

private theorem ref17_8_68 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 10, 2, 8, 8, 8, 2, 4, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_68) (by decide)

private def wits17_8_69 : List ℕ :=
  [8, 26, 26, 26, 2, 8, 2]

private theorem ref17_8_69 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 10, 2, 8, 8, 8, 4, 4, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_69) (by decide)

private def wits17_8_70 : List ℕ :=
  [0xa40184773d6148d8d5221793, 4, 4, 46, 28, 2, 2, 2, 4, 2]

private theorem ref17_8_70 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 10, 4, 8, 4, 8, 1, 2, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_8_70) (by decide)

private def wits17_8_71 : List ℕ :=
  [4, 2, 36, 8, 8, 2]

private theorem ref17_8_71 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 10, 4, 8, 4, 8, 1, 8, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_71) (by decide)

private def wits17_8_72 : List ℕ :=
  [34, 10, 6, 8, 2, 4, 18, 2, 6, 4, 38]

private theorem ref17_8_72 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 10, 4, 8, 8, 8, 1, 2, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_72) (by decide)

private def wits17_8_73 : List ℕ :=
  []

private theorem ref17_8_73 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 10, 4, 8, 8, 8, 1, 4, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_8_73) (by decide)

private def wits17_8_74 : List ℕ :=
  [2, 8, 8, 8]

private theorem ref17_8_74 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 10, 4, 8, 8, 8, 2, 2, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_74) (by decide)

private def wits17_8_75 : List ℕ :=
  [2, 4, 2, 44, 2, 2, 8, 6, 26]

private theorem ref17_8_75 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 10, 4, 8, 8, 8, 2, 4, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_8_75) (by decide)

private def wits17_8_76 : List ℕ :=
  [0x12a1900b3090e6b0a181de087, 22, 2, 36, 18, 8, 0x644a80d715865a04f81c2087, 2, 14, 4, 36, 8]

private theorem ref17_8_76 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 12, 1, 8, 2, 8, 2, 4, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_76) (by decide)

private def wits17_8_77 : List ℕ :=
  [38, 22, 2, 36, 36, 8, 36, 8]

private theorem ref17_8_77 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 12, 1, 8, 2, 8, 2, 8, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_77) (by decide)

private def wits17_8_78 : List ℕ :=
  [36, 28, 46, 0x941c2e2286d2c16f61851c3, 0xef1980d4396a131242860057, 28, 28, 18, 14, 4]

private theorem ref17_8_78 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 12, 1, 8, 4, 8, 2, 2, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_78) (by decide)

private def wits17_8_79 : List ℕ :=
  [28, 0x1673040d63a0878d222915057, 0x2004a0cf094e46886a6396179, 0x2241cac036045196f4b8608b,
   0x101388ac30c90701696a9e271, 14, 36]

private theorem ref17_8_79 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 12, 1, 8, 4, 8, 2, 8, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_79) (by decide)

private def wits17_8_80 : List ℕ :=
  []

private theorem ref17_8_80 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 12, 1, 8, 8, 8, 2, 2, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_80) (by decide)

private def wits17_8_81 : List ℕ :=
  []

private theorem ref17_8_81 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 12, 1, 8, 8, 8, 2, 4, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_8_81) (by decide)

private def wits17_8_82 : List ℕ :=
  [2, 44, 28, 28, 2, 2, 28, 36, 28, 36, 2, 2, 28, 2, 14, 28, 28, 42, 8]

private theorem ref17_8_82 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 12, 2, 8, 4, 8, 1, 2, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_82) (by decide)

private def wits17_8_83 : List ℕ :=
  [2, 28, 0x2241d6533a041b00d53d21b9, 0x1a12a5ee818433814822d9079, 14, 14,
   0x2241d662ba041b00d53d2171, 0x10708964181862c1c953da171, 2, 2, 14, 2,
   0x1070896418185341c953da1b9, 0xa9685e33a80e808cc22d1079, 26, 8]

private theorem ref17_8_83 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 12, 2, 8, 4, 8, 2, 8, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_83) (by decide)

private def wits17_8_84 : List ℕ :=
  []

private theorem ref17_8_84 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 12, 4, 8, 8, 8, 1, 2, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_8_84) (by decide)

private def wits17_8_85 : List ℕ :=
  [26, 36, 36]

private theorem ref17_8_85 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 5, 12, 4, 8, 8, 8, 2, 2, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_8_85) (by decide)

private def wits17_8_86 : List ℕ :=
  [8, 0x4b5388d41e0f314696002243, 2, 2, 8, 4]

private theorem ref17_8_86 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 1, 8, 2, 8, 2, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_8_86) (by decide)

private def wits17_8_87 : List ℕ :=
  [2, 2]

private theorem ref17_8_87 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 1, 8, 2, 8, 2, 8, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_87) (by decide)

private def wits17_8_88 : List ℕ :=
  [2, 2, 2, 2, 8, 0x6b721e750522334b003081ed, 12, 6, 0x1a12b2067b963200e252511f9, 4, 28, 12]

private theorem ref17_8_88 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 1, 8, 4, 8, 2, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_8_88) (by decide)

private def wits17_8_89 : List ℕ :=
  [2, 8, 10, 4, 2, 0x8a1a4cd7016561c2f82041d5, 28, 2]

private theorem ref17_8_89 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 1, 8, 4, 8, 2, 4, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_8_89) (by decide)

private def wits17_8_90 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 36, 4, 8]

private theorem ref17_8_90 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 1, 8, 4, 8, 2, 8, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_90) (by decide)

private def wits17_8_91 : List ℕ :=
  [2, 0x12763a0a78cad40881580c133, 2, 0xe902046541ac22c61795d175, 0xeb68dca424262160f0304175, 40,
   40]

private theorem ref17_8_91 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 1, 8, 8, 8, 2, 2, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_91) (by decide)

private def wits17_8_92 : List ℕ :=
  [2, 2, 2, 2, 2, 12, 28, 2, 2]

private theorem ref17_8_92 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 1, 8, 8, 8, 2, 4, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_8_92) (by decide)

private def wits17_8_93 : List ℕ :=
  [2, 2, 2, 32, 26, 8, 2, 2, 2]

private theorem ref17_8_93 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 2, 8, 1, 8, 2, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_8_93) (by decide)

private def wits17_8_94 : List ℕ :=
  [8, 2, 4, 2, 4, 2, 2, 14, 2]

private theorem ref17_8_94 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 2, 8, 1, 8, 2, 8, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_8_94) (by decide)

private def wits17_8_95 : List ℕ :=
  [0x10111cc558d30701846a9e1c9, 8, 2, 0xac6a5f050dc62202b01c488f, 2, 10, 14, 4, 4, 2, 4]

private theorem ref17_8_95 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 2, 8, 4, 8, 1, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_8_95) (by decide)

private def wits17_8_96 : List ℕ :=
  [28, 8, 32, 8, 26, 4, 2, 26, 14, 2]

private theorem ref17_8_96 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 2, 8, 4, 8, 2, 4, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_8_96) (by decide)

private def wits17_8_97 : List ℕ :=
  [2, 2, 36, 4, 2, 2, 2, 2, 2, 8, 2, 2]

private theorem ref17_8_97 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 2, 8, 4, 8, 2, 8, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_97) (by decide)

private def wits17_8_98 : List ℕ :=
  [2, 2, 2, 0x20901c4f0b56819944615c1f3, 8, 0xad3a86012e0e425e62058189, 6,
   0x1a50c04942d43311c03b1f185]

private theorem ref17_8_98 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 2, 8, 8, 8, 1, 2, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_8_98) (by decide)

private def wits17_8_99 : List ℕ :=
  [2, 2, 2, 18, 4, 40, 30, 0xe1409662b6032300e53d2097, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_8_99 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 2, 8, 8, 8, 2, 4, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_8_99) (by decide)

private def wits17_8_100 : List ℕ :=
  [8, 2, 2, 8, 8, 4, 4, 26, 2, 12, 2, 2, 2, 2, 2, 2, 2, 28, 2, 12, 6]

private theorem ref17_8_100 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 4, 8, 1, 8, 2, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_8_100) (by decide)

private def wits17_8_101 : List ℕ :=
  [2, 2, 38, 38, 12, 2, 2, 2, 2]

private theorem ref17_8_101 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 4, 8, 1, 8, 2, 4, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_8_101) (by decide)

private def wits17_8_102 : List ℕ :=
  [2, 2, 2, 4, 2, 28, 2, 2, 14, 2, 18, 8, 4, 26]

private theorem ref17_8_102 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 4, 8, 1, 8, 2, 8, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_8_102) (by decide)

private def wits17_8_103 : List ℕ :=
  [4, 16, 0x7061d4d7a44e0940b410d1cd, 2, 0x16f4354e490c7604458007181,
   0x103818096902e530eb13ca10b, 2, 26, 8]

private theorem ref17_8_103 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 4, 8, 2, 8, 1, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_8_103) (by decide)

private def wits17_8_104 : List ℕ :=
  [8]

private theorem ref17_8_104 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 4, 8, 2, 8, 2, 4, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_8_104) (by decide)

private def wits17_8_105 : List ℕ :=
  [4, 4, 2, 2, 2, 18]

private theorem ref17_8_105 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 4, 8, 2, 8, 2, 8, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_105) (by decide)

private def wits17_8_106 : List ℕ :=
  [2, 2, 2, 2, 2, 2]

private theorem ref17_8_106 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 4, 8, 4, 8, 1, 2, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_8_106) (by decide)

private def wits17_8_107 : List ℕ :=
  [12, 8, 2, 2, 8, 2, 30, 12, 6]

private theorem ref17_8_107 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 4, 8, 4, 8, 2, 2, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_8_107) (by decide)

private def wits17_8_108 : List ℕ :=
  [2, 2, 28, 6, 2, 2, 4]

private theorem ref17_8_108 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 4, 8, 4, 8, 2, 8, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_8_108) (by decide)

private def wits17_8_109 : List ℕ :=
  [2, 2, 8, 2, 0x1241a8ce6ac05604ef82041f3, 2, 8]

private theorem ref17_8_109 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 4, 8, 8, 8, 1, 2, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_8_109) (by decide)

private def wits17_8_110 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 18, 2, 2, 2]

private theorem ref17_8_110 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 4, 8, 8, 8, 2, 2, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_8_110) (by decide)

private def wits17_8_111 : List ℕ :=
  [2, 2, 2, 2, 2, 8, 6, 2]

private theorem ref17_8_111 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 4, 8, 8, 8, 2, 4, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_8_111) (by decide)

private def wits17_8_112 : List ℕ :=
  [8, 2, 2, 2, 14]

private theorem ref17_8_112 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 8, 8, 1, 8, 2, 2, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_112) (by decide)

private def wits17_8_113 : List ℕ :=
  [2, 14, 26, 2, 2, 2, 2, 2, 2, 2, 4, 8, 14, 2]

private theorem ref17_8_113 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 8, 8, 1, 8, 2, 4, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_8_113) (by decide)

private def wits17_8_114 : List ℕ :=
  [4, 0x1270418523462585e871941d7, 2, 2]

private theorem ref17_8_114 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 8, 8, 2, 8, 1, 2, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_8_114) (by decide)

private def wits17_8_115 : List ℕ :=
  [26, 6, 0xe473050335251bd4b0a00237, 2, 2, 2, 2, 48, 2]

private theorem ref17_8_115 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 8, 8, 2, 8, 2, 4, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_8_115) (by decide)

private def wits17_8_116 : List ℕ :=
  [8, 0x127040a463462585e871941d5, 2, 2, 2]

private theorem ref17_8_116 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 8, 8, 4, 8, 1, 2, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_8_116) (by decide)

private def wits17_8_117 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_8_117 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 8, 8, 4, 8, 2, 2, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_117) (by decide)

private def wits17_8_118 : List ℕ :=
  [42, 2, 2, 2, 6, 2, 2, 2, 14, 18, 0x10111cac31150701636a5e167, 2, 2]

private theorem ref17_8_118 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 9, 8, 8, 4, 8, 2, 4, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_8_118) (by decide)

private def wits17_8_119 : List ℕ :=
  [0x1cb1894181da041924615e133, 0xec2352e121e68146a58021df, 44]

private theorem ref17_8_119 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 12, 1, 8, 2, 8, 2, 4, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_8_119) (by decide)

private def wits17_8_120 : List ℕ :=
  [2, 14, 12, 28, 10, 28, 28, 28, 0x103ac2d619ea1b84821521b1, 28]

private theorem ref17_8_120 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 12, 1, 8, 4, 8, 2, 2, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_8_120) (by decide)

private def wits17_8_121 : List ℕ :=
  [0x1847852371440820cb3b5485d, 38, 2, 0x644a806635c83acb00bc4045, 38, 10]

private theorem ref17_8_121 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 12, 1, 8, 4, 8, 2, 8, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_8_121) (by decide)

private def wits17_8_122 : List ℕ :=
  [2, 28, 28]

private theorem ref17_8_122 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 12, 1, 8, 8, 8, 2, 2, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 1) (F3 := 2)
    (wits := wits17_8_122) (by decide)

private def wits17_8_123 : List ℕ :=
  [0x444280e81ccd63d2b08cb2cf, 44]

private theorem ref17_8_123 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 12, 1, 8, 8, 8, 2, 4, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_8_123) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `8`, slice `1` (`[9, 124)`). -/
theorem ref17_S19_t8 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T8)
    (hpm : List.ofFn d.pm ∈ canonMs17T8S1) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, (canonMs17T8S1_length ▸ (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_8_9 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_8_10 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_8_11 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_8_12 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_8_13 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_8_14 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_8_15 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_8_16 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_8_17 d hem (Option.some.inj h).symm
  | 9, _, h => exact ref17_8_18 d hem (Option.some.inj h).symm
  | 10, _, h => exact ref17_8_19 d hem (Option.some.inj h).symm
  | 11, _, h => exact ref17_8_20 d hem (Option.some.inj h).symm
  | 12, _, h => exact ref17_8_21 d hem (Option.some.inj h).symm
  | 13, _, h => exact ref17_8_22 d hem (Option.some.inj h).symm
  | 14, _, h => exact ref17_8_23 d hem (Option.some.inj h).symm
  | 15, _, h => exact ref17_8_24 d hem (Option.some.inj h).symm
  | 16, _, h => exact ref17_8_25 d hem (Option.some.inj h).symm
  | 17, _, h => exact ref17_8_26 d hem (Option.some.inj h).symm
  | 18, _, h => exact ref17_8_27 d hem (Option.some.inj h).symm
  | 19, _, h => exact ref17_8_28 d hem (Option.some.inj h).symm
  | 20, _, h => exact ref17_8_29 d hem (Option.some.inj h).symm
  | 21, _, h => exact ref17_8_30 d hem (Option.some.inj h).symm
  | 22, _, h => exact ref17_8_31 d hem (Option.some.inj h).symm
  | 23, _, h => exact ref17_8_32 d hem (Option.some.inj h).symm
  | 24, _, h => exact ref17_8_33 d hem (Option.some.inj h).symm
  | 25, _, h => exact ref17_8_34 d hem (Option.some.inj h).symm
  | 26, _, h => exact ref17_8_35 d hem (Option.some.inj h).symm
  | 27, _, h => exact ref17_8_36 d hem (Option.some.inj h).symm
  | 28, _, h => exact ref17_8_37 d hem (Option.some.inj h).symm
  | 29, _, h => exact ref17_8_38 d hem (Option.some.inj h).symm
  | 30, _, h => exact ref17_8_39 d hem (Option.some.inj h).symm
  | 31, _, h => exact ref17_8_40 d hem (Option.some.inj h).symm
  | 32, _, h => exact ref17_8_41 d hem (Option.some.inj h).symm
  | 33, _, h => exact ref17_8_42 d hem (Option.some.inj h).symm
  | 34, _, h => exact ref17_8_43 d hem (Option.some.inj h).symm
  | 35, _, h => exact ref17_8_44 d hem (Option.some.inj h).symm
  | 36, _, h => exact ref17_8_45 d hem (Option.some.inj h).symm
  | 37, _, h => exact ref17_8_46 d hem (Option.some.inj h).symm
  | 38, _, h => exact ref17_8_47 d hem (Option.some.inj h).symm
  | 39, _, h => exact ref17_8_48 d hem (Option.some.inj h).symm
  | 40, _, h => exact ref17_8_49 d hem (Option.some.inj h).symm
  | 41, _, h => exact ref17_8_50 d hem (Option.some.inj h).symm
  | 42, _, h => exact ref17_8_51 d hem (Option.some.inj h).symm
  | 43, _, h => exact ref17_8_52 d hem (Option.some.inj h).symm
  | 44, _, h => exact ref17_8_53 d hem (Option.some.inj h).symm
  | 45, _, h => exact ref17_8_54 d hem (Option.some.inj h).symm
  | 46, _, h => exact ref17_8_55 d hem (Option.some.inj h).symm
  | 47, _, h => exact ref17_8_56 d hem (Option.some.inj h).symm
  | 48, _, h => exact ref17_8_57 d hem (Option.some.inj h).symm
  | 49, _, h => exact ref17_8_58 d hem (Option.some.inj h).symm
  | 50, _, h => exact ref17_8_59 d hem (Option.some.inj h).symm
  | 51, _, h => exact ref17_8_60 d hem (Option.some.inj h).symm
  | 52, _, h => exact ref17_8_61 d hem (Option.some.inj h).symm
  | 53, _, h => exact ref17_8_62 d hem (Option.some.inj h).symm
  | 54, _, h => exact ref17_8_63 d hem (Option.some.inj h).symm
  | 55, _, h => exact ref17_8_64 d hem (Option.some.inj h).symm
  | 56, _, h => exact ref17_8_65 d hem (Option.some.inj h).symm
  | 57, _, h => exact ref17_8_66 d hem (Option.some.inj h).symm
  | 58, _, h => exact ref17_8_67 d hem (Option.some.inj h).symm
  | 59, _, h => exact ref17_8_68 d hem (Option.some.inj h).symm
  | 60, _, h => exact ref17_8_69 d hem (Option.some.inj h).symm
  | 61, _, h => exact ref17_8_70 d hem (Option.some.inj h).symm
  | 62, _, h => exact ref17_8_71 d hem (Option.some.inj h).symm
  | 63, _, h => exact ref17_8_72 d hem (Option.some.inj h).symm
  | 64, _, h => exact ref17_8_73 d hem (Option.some.inj h).symm
  | 65, _, h => exact ref17_8_74 d hem (Option.some.inj h).symm
  | 66, _, h => exact ref17_8_75 d hem (Option.some.inj h).symm
  | 67, _, h => exact ref17_8_76 d hem (Option.some.inj h).symm
  | 68, _, h => exact ref17_8_77 d hem (Option.some.inj h).symm
  | 69, _, h => exact ref17_8_78 d hem (Option.some.inj h).symm
  | 70, _, h => exact ref17_8_79 d hem (Option.some.inj h).symm
  | 71, _, h => exact ref17_8_80 d hem (Option.some.inj h).symm
  | 72, _, h => exact ref17_8_81 d hem (Option.some.inj h).symm
  | 73, _, h => exact ref17_8_82 d hem (Option.some.inj h).symm
  | 74, _, h => exact ref17_8_83 d hem (Option.some.inj h).symm
  | 75, _, h => exact ref17_8_84 d hem (Option.some.inj h).symm
  | 76, _, h => exact ref17_8_85 d hem (Option.some.inj h).symm
  | 77, _, h => exact ref17_8_86 d hem (Option.some.inj h).symm
  | 78, _, h => exact ref17_8_87 d hem (Option.some.inj h).symm
  | 79, _, h => exact ref17_8_88 d hem (Option.some.inj h).symm
  | 80, _, h => exact ref17_8_89 d hem (Option.some.inj h).symm
  | 81, _, h => exact ref17_8_90 d hem (Option.some.inj h).symm
  | 82, _, h => exact ref17_8_91 d hem (Option.some.inj h).symm
  | 83, _, h => exact ref17_8_92 d hem (Option.some.inj h).symm
  | 84, _, h => exact ref17_8_93 d hem (Option.some.inj h).symm
  | 85, _, h => exact ref17_8_94 d hem (Option.some.inj h).symm
  | 86, _, h => exact ref17_8_95 d hem (Option.some.inj h).symm
  | 87, _, h => exact ref17_8_96 d hem (Option.some.inj h).symm
  | 88, _, h => exact ref17_8_97 d hem (Option.some.inj h).symm
  | 89, _, h => exact ref17_8_98 d hem (Option.some.inj h).symm
  | 90, _, h => exact ref17_8_99 d hem (Option.some.inj h).symm
  | 91, _, h => exact ref17_8_100 d hem (Option.some.inj h).symm
  | 92, _, h => exact ref17_8_101 d hem (Option.some.inj h).symm
  | 93, _, h => exact ref17_8_102 d hem (Option.some.inj h).symm
  | 94, _, h => exact ref17_8_103 d hem (Option.some.inj h).symm
  | 95, _, h => exact ref17_8_104 d hem (Option.some.inj h).symm
  | 96, _, h => exact ref17_8_105 d hem (Option.some.inj h).symm
  | 97, _, h => exact ref17_8_106 d hem (Option.some.inj h).symm
  | 98, _, h => exact ref17_8_107 d hem (Option.some.inj h).symm
  | 99, _, h => exact ref17_8_108 d hem (Option.some.inj h).symm
  | 100, _, h => exact ref17_8_109 d hem (Option.some.inj h).symm
  | 101, _, h => exact ref17_8_110 d hem (Option.some.inj h).symm
  | 102, _, h => exact ref17_8_111 d hem (Option.some.inj h).symm
  | 103, _, h => exact ref17_8_112 d hem (Option.some.inj h).symm
  | 104, _, h => exact ref17_8_113 d hem (Option.some.inj h).symm
  | 105, _, h => exact ref17_8_114 d hem (Option.some.inj h).symm
  | 106, _, h => exact ref17_8_115 d hem (Option.some.inj h).symm
  | 107, _, h => exact ref17_8_116 d hem (Option.some.inj h).symm
  | 108, _, h => exact ref17_8_117 d hem (Option.some.inj h).symm
  | 109, _, h => exact ref17_8_118 d hem (Option.some.inj h).symm
  | 110, _, h => exact ref17_8_119 d hem (Option.some.inj h).symm
  | 111, _, h => exact ref17_8_120 d hem (Option.some.inj h).symm
  | 112, _, h => exact ref17_8_121 d hem (Option.some.inj h).symm
  | 113, _, h => exact ref17_8_122 d hem (Option.some.inj h).symm
  | 114, _, h => exact ref17_8_123 d hem (Option.some.inj h).symm
  | _ + 115, hk, _ => omega

end

end PaperLib.PointConfiguration
