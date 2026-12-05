module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweDecomp
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M1

import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweSound

/-!
# Bokowski–Schewe `(17_4)` Stage-3 Refutation Shard `S03`

Leaf-witnessed Stage-3 backtrack refutations (`checkM17` / `checkM17Mask`) for `(17_4)`.
-/

namespace PaperLib.PointConfiguration

public section

private def wits17_2_212 : List ℕ :=
  [32, 4, 0x8f5b58a818e9714414007885, 4, 32, 40, 4, 8, 32, 38, 16, 10, 8, 4, 8, 32, 8, 32,
   0x20f7358b52507314831040855, 42, 42, 32]

private theorem ref17_2_212 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 1, 4, 8, 2, 4, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_2_212) (by decide)

private def wits17_2_213 : List ℕ :=
  []

private theorem ref17_2_213 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 1, 4, 8, 2, 8, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_2_213) (by decide)

private def wits17_2_214 : List ℕ :=
  [38, 4, 32, 32, 4, 40, 4, 0x16d23d466404171527181150b, 4, 0xc778c041356c8250a0b8a885, 4, 32,
   40, 40, 10, 0x1e87046d1254c290f002cd381, 38, 38, 16, 4, 12, 16, 12,
   0x1a4129657a0100b0c349dc8c5, 0xcf129d06150058c2d3a49283, 32]

private theorem ref17_2_214 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 1, 4, 8, 4, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_2_214) (by decide)

private def wits17_2_215 : List ℕ :=
  [32, 14, 64, 4, 8, 20, 2, 16, 2, 4, 4, 6, 30, 4, 4, 8, 0xce48a012a14019ded62c90e7, 32, 8, 32,
   32, 2, 32, 16]

private theorem ref17_2_215 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 2, 1, 4, 4, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_2_215) (by decide)

private def wits17_2_216 : List ℕ :=
  []

private theorem ref17_2_216 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 2, 1, 4, 8, 8, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_2_216) (by decide)

private def wits17_2_217 : List ℕ :=
  [0x6b4a9907b8e10148d120c725, 0x20f7358b5250731483104039d, 0x20f7358b5250731483104039b,
   0x20f7358b52507314831040399, 32, 8, 30, 4, 4, 2, 4, 4]

private theorem ref17_2_217 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 2, 4, 4, 1, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_2_217) (by decide)

private def wits17_2_218 : List ℕ :=
  [32, 36, 18, 10, 4, 18, 36]

private theorem ref17_2_218 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 2, 4, 4, 8, 8, 1, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_218) (by decide)

private def wits17_2_219 : List ℕ :=
  [8, 32, 8, 6, 14, 32, 32, 32, 4, 2, 38, 4, 4, 0x6b525907b4c04048e114e917,
   0x1c6485008288f1b0a712da855, 0x1226b20159dc87a806190b8ed, 0x695a8906b8a63858f101085b, 32, 32,
   32, 32, 14, 32, 32, 4, 2, 4]

private theorem ref17_2_219 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 2, 4, 8, 1, 4, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_2_219) (by decide)

private def wits17_2_220 : List ℕ :=
  [0x1635258d839010188f11ca873, 36, 0x1635258d839010188f11ca8d7]

private theorem ref17_2_220 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 2, 4, 8, 1, 8, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_220) (by decide)

private def wits17_2_221 : List ℕ :=
  [32, 0x8d5bd8554041718e918118ef, 14, 8, 14, 66, 0x14b48c907b9010198d11ca8ad, 14, 20, 32, 40,
   32, 0x20f7358b52507314831040389, 48, 0x12b50c907b9012818d11cc735, 20, 20, 6, 4, 16, 4, 4,
   0x2a2c007199a26392f5910917, 8, 4, 10]

private theorem ref17_2_221 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 2, 4, 8, 4, 8, 1, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_2_221) (by decide)

private def wits17_2_222 : List ℕ :=
  [0x6b4a9907b8e12808d120c9d1, 0x20f7358b52507314831040381, 20, 0x20f7358b5250731483104037f, 38,
   6, 0x695a88e6bd012999011c08d1, 0x20f7358b525073148310404d1, 60, 32, 20, 34, 32,
   0x6952d8d741010188f11ca717, 4, 32, 32, 8, 32, 4, 32, 16, 6, 32, 20, 38, 20, 2, 32, 32, 32, 32,
   38]

private theorem ref17_2_222 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 4, 1, 4, 2, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_2_222) (by decide)

private def wits17_2_223 : List ℕ :=
  [0x16a1a48f6b90701990104a515, 0xef309c86948302e0162554c3, 0x1ea28c226340732c904a1d07f,
   0x610088c814c95a0ed7a9d2e1, 0xc40156282123604ed7a9d8d9, 22, 22, 0x1e172126290676894082d98f9,
   0x18978a0008d0a3b8c42b56509, 0x20f7358b52507314831040373, 0x7043040315ae7a56451c3221,
   0xce0ad036949001d4c489e3e9, 2, 38, 2, 2, 32, 6, 2]

private theorem ref17_2_223 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 4, 1, 4, 8, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_2_223) (by decide)

private def wits17_2_224 : List ℕ :=
  [0x1a7729030898f5c080494d315, 0x6a4ad8f740a04048d118e99d, 0x6a5a48e7b4a640590100e3e3,
   0xcf19d09111c1028ad5c19751, 0xe848022335701a88c2b9f37d, 32, 0x20f7358b52507314831040367, 30,
   32, 32, 0x6952c8e6c0e12998f1200931, 4, 0x6a5a48d7b8a640590100e40f, 0x83520096b1c53be0112cd389,
   8, 32, 0x12a0940e20da8341ec588f3cd, 0x6a4ad8f740c00a08d114e7b7, 4, 32, 32, 32, 32, 32,
   0x16e095e61b04d828072251445, 6, 32, 6, 6, 2, 6]

private theorem ref17_2_224 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 4, 2, 4, 1, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_2_224) (by decide)

private def wits17_2_225 : List ℕ :=
  [60, 0x14b48c8f838280158d11cc389, 0x20f7358b5250731483104035f]

private theorem ref17_2_225 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 4, 2, 4, 8, 8, 1, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_2_225) (by decide)

private def wits17_2_226 : List ℕ :=
  [32, 0x1ca69d643152f820206087309, 0x8d509700250f604a730dc6db, 0x20f7358b52507314831040701, 32,
   4, 2, 32, 32, 56, 32, 20, 32, 4, 0x86280291c16f130ea435d67f, 52, 32, 40, 4, 6, 38]

private theorem ref17_2_226 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 4, 4, 8, 1, 2, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_2_226) (by decide)

private def wits17_2_227 : List ℕ :=
  [8, 0x20f7358b5250731483104050f, 8, 0xcb0b90568d2720a0c7814939, 8, 0x1491ad8e6c0064048f114e52b,
   20, 38, 32, 32, 20, 32, 4, 12, 10, 0xce0ad03696072094c481e835, 0x85300491bd4e5850c3b612b3, 32,
   20, 16, 16, 12, 32, 2, 32]

private theorem ref17_2_227 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 4, 4, 8, 1, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_2_227) (by decide)

private def wits17_2_228 : List ℕ :=
  [8, 14, 20, 14, 0x20f7358b52507314831040357, 40, 54, 32, 0x14b48c9073d013018d11ca5b1, 48,
   0x145824ed22c403218f185d8ef]

private theorem ref17_2_228 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 4, 4, 8, 2, 8, 1, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_2_228) (by decide)

private def wits17_2_229 : List ℕ :=
  [8, 8, 0xed5396f430a44c043300329b, 12, 4, 2, 2, 0xeb0404c28c2e7914d4990917, 10, 4, 38, 38,
   0x6b5248e834c00a18f114e93d, 46, 0x695a88d73d0730190104a8a1, 0x6b4a8907b80509d8d11908c5, 52,
   34, 52, 24, 44, 12, 8, 4, 8, 8, 2, 12]

private theorem ref17_2_229 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 8, 1, 4, 2, 4, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_2_229) (by decide)

private def wits17_2_230 : List ℕ :=
  [50, 14, 36, 0x12352d8f6c0a03848e119051d, 12, 32, 0x1c34902d2a00b79cd062853c3, 12]

private theorem ref17_2_230 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 8, 1, 4, 2, 8, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_2_230) (by decide)

private def wits17_2_231 : List ℕ :=
  [32, 18, 0x1ea40c22634044b8f0315788d, 0x1e760c22434055b950311337f, 24,
   0x14b1a5906b9010148f11cc7b5, 46, 32, 36, 32, 4, 0x1691a98d73c283009011ca955, 38, 38, 32, 2,
   38, 0x20f7358b5250731483104034b, 32, 32]

private theorem ref17_2_231 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 8, 1, 4, 4, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_2_231) (by decide)

private def wits17_2_232 : List ℕ :=
  [0x695a88f6b8a640590100e6f1, 32, 4, 20, 14, 0x12d111e51a0c702a0e6057275, 32, 32,
   0x6b4a8907b8270158d120c8c9, 48, 34, 60, 2, 6, 4, 4, 2, 12]

private theorem ref17_2_232 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 8, 2, 4, 1, 4, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_2_232) (by decide)

private def wits17_2_233 : List ℕ :=
  [0x1434ad8f6c0a04048e118e801, 6, 50, 0xa3c02260dc57916d4a0c653]

private theorem ref17_2_233 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 8, 2, 4, 1, 8, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_2_233) (by decide)

private def wits17_2_234 : List ℕ :=
  [0x14062c9011d0f684662b9362d, 0x1e05b0ce4906d540e22a0249f, 14, 4, 46,
   0x8e488e05be011a0cc2a9a49f, 20, 22, 2, 4, 0x8e488c05be011a0ec2a9a445, 54]

private theorem ref17_2_234 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 8, 2, 4, 4, 8, 1, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_2_234) (by decide)

private def wits17_2_235 : List ℕ :=
  [36, 0x695a88e6bc283159011c06d5, 0x695a88f6b8283159011c0745, 0x20f7358b5250731483104084d, 38,
   2, 0x1cc7a146290eb6a44080c3835]

private theorem ref17_2_235 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 8, 4, 4, 1, 2, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_2_235) (by decide)

private def wits17_2_236 : List ℕ :=
  [0x6f2a970605c601c8d4093445, 0x18f1888172c10515063a5a72b, 56, 18, 0x20f7358b52507314831040345,
   0xa401822825835a14e79db119, 6, 4, 12, 38, 32, 38, 24, 2, 2]

private theorem ref17_2_236 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 8, 4, 4, 1, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_2_236) (by decide)

private def wits17_2_237 : List ℕ :=
  [32, 20, 32, 36, 32, 14, 0x8f489815ba00195063a9a6b3, 36, 0x12b50c8f838a009d8d1190357, 18,
   0x12b50c8f838c00a18d114e35f, 0x8f488c15ba0028d0c3a9a6e1, 18, 48, 20,
   0xce38c20441eb4954c209a9b1, 4, 4, 38, 0x2f32ca88014410da971d867f, 2]

private theorem ref17_2_237 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 8, 4, 4, 2, 8, 1, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_2_237) (by decide)

private def wits17_2_238 : List ℕ :=
  [56, 0x1635258e835010188f11ca969, 0x1635258e835010188f11ca967, 0x1435a58e8340509c8f11908cb,
   0x20f7358b52507314831040341, 0x1e412927801a82b02b199c85b]

private theorem ref17_2_238 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 8, 4, 8, 1, 2, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_238) (by decide)

private def wits17_2_239 : List ℕ :=
  [44, 32, 0x1691a88d7b8a60a190100e7bf, 32, 0x18b789c8534a9200e60c06935, 32,
   0x1491ad8d83cc04048e114e835, 16, 32, 2, 32, 0x1e33b1cb0a5a88280611495d1,
   0x16a1a48f6b90701990104a773, 0x1691a88e6bcc50a190100e8bb, 0x1681418d5388048c27315f613, 32, 32,
   6, 32, 32, 48, 4, 4, 18, 2]

private theorem ref17_2_239 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 8, 4, 8, 1, 4, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_2_239) (by decide)

private def wits17_2_240 : List ℕ :=
  [44, 56, 0xf011860531c80a48b2bdb62d, 4, 44, 4, 4, 4, 40, 4, 20]

private theorem ref17_2_240 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 10, 8, 4, 8, 2, 4, 1, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_2_240) (by decide)

private def wits17_2_241 : List ℕ :=
  [2, 8, 32, 4, 4, 16, 32, 4, 16, 4, 30, 4, 4]

private theorem ref17_2_241 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 1, 2, 4, 4, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_2_241) (by decide)

private def wits17_2_242 : List ℕ :=
  [0x1235a8907b8282818d11cc9d5, 14, 2, 32]

private theorem ref17_2_242 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 1, 2, 4, 8, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_2_242) (by decide)

private def wits17_2_243 : List ℕ :=
  [2, 16, 14, 32, 54, 16, 12, 0x467a9cc8110058c2d3a4b353, 4, 32]

private theorem ref17_2_243 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 1, 4, 4, 2, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_2_243) (by decide)

private def wits17_2_244 : List ℕ :=
  [14, 16, 14]

private theorem ref17_2_244 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 1, 4, 4, 8, 8, 1, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_2_244) (by decide)

private def wits17_2_245 : List ℕ :=
  [28, 28, 16, 12, 56, 8, 4, 32, 4, 42, 28, 22, 0x6b4a88e6bca640590100e95d, 2, 4, 12, 22, 2]

private theorem ref17_2_245 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 1, 4, 8, 2, 4, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_2_245) (by decide)

private def wits17_2_246 : List ℕ :=
  [32, 8, 32, 0x1235a8907b8a009d8d1190407, 2, 8, 16, 32, 32, 32, 8]

private theorem ref17_2_246 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 1, 4, 8, 2, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_2_246) (by decide)

private def wits17_2_247 : List ℕ :=
  [8, 2, 32, 14, 66]

private theorem ref17_2_247 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 1, 4, 8, 4, 8, 1, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_2_247) (by decide)

private def wits17_2_248 : List ℕ :=
  [30, 30, 4, 20, 2, 2, 16, 2, 32, 30, 18, 4, 2, 2, 32, 6, 20, 20, 32, 32, 30, 16, 8, 16, 16, 10,
   30]

private theorem ref17_2_248 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 2, 1, 4, 4, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_2_248) (by decide)

private def wits17_2_249 : List ℕ :=
  [2, 24, 0x20f7358b52507314831040333, 14, 14]

private theorem ref17_2_249 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 2, 1, 4, 8, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 3) (F3 := 1)
    (wits := wits17_2_249) (by decide)

private def wits17_2_250 : List ℕ :=
  [32, 22, 6, 4, 6, 16, 10, 10, 6, 0x20f7358b52507314831040331, 2, 4, 32]

private theorem ref17_2_250 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 2, 4, 4, 1, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 3) (F3 := 1)
    (wits := wits17_2_250) (by decide)

private def wits17_2_251 : List ℕ :=
  [2, 14, 12]

private theorem ref17_2_251 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 2, 4, 4, 8, 8, 1, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_2_251) (by decide)

private def wits17_2_252 : List ℕ :=
  [32, 0x8a484086b1e7716021997333, 8, 0x6b4a88e6bcc540590100e765, 2, 4,
   0x695a9907b8a04048d118e587, 32, 2, 28, 2, 2, 32, 2, 20, 10, 2, 18, 18, 12, 26, 10]

private theorem ref17_2_252 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 2, 4, 8, 1, 4, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 1) (F3 := 3)
    (wits := wits17_2_252) (by decide)

private def wits17_2_253 : List ℕ :=
  [20, 2, 2, 14, 32, 4, 4, 4, 6, 2, 32, 50, 2, 16]

private theorem ref17_2_253 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 2, 4, 8, 1, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 1) (F3 := 3)
    (wits := wits17_2_253) (by decide)

private def wits17_2_254 : List ℕ :=
  [8, 4, 32, 14]

private theorem ref17_2_254 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 2, 4, 8, 4, 8, 1, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_2_254) (by decide)

private def wits17_2_255 : List ℕ :=
  [4, 10, 32, 10, 10, 10]

private theorem ref17_2_255 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 4, 1, 4, 2, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 1) (F3 := 3)
    (wits := wits17_2_255) (by decide)

private def wits17_2_256 : List ℕ :=
  []

private theorem ref17_2_256 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 4, 1, 4, 8, 8, 1, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_2_256) (by decide)

private def wits17_2_257 : List ℕ :=
  [4, 6, 2, 2, 6, 6]

private theorem ref17_2_257 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 4, 2, 4, 1, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_2_257) (by decide)

private def wits17_2_258 : List ℕ :=
  []

private theorem ref17_2_258 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 4, 2, 4, 8, 8, 1, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_2_258) (by decide)

private def wits17_2_259 : List ℕ :=
  [2, 2, 2, 2, 10, 2, 2, 2, 8, 28, 0x6b5248d7b9013159011c077d, 2, 6, 32, 2, 28]

private theorem ref17_2_259 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 4, 4, 8, 1, 2, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 1) (F3 := 3)
    (wits := wits17_2_259) (by decide)

private def wits17_2_260 : List ℕ :=
  [2, 2, 14, 32]

private theorem ref17_2_260 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 4, 4, 8, 1, 8, 1, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 1) (F3 := 3)
    (wits := wits17_2_260) (by decide)

private def wits17_2_261 : List ℕ :=
  []

private theorem ref17_2_261 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 4, 4, 8, 2, 8, 1, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_2_261) (by decide)

private def wits17_2_262 : List ℕ :=
  [2, 32, 8, 2, 6, 32, 26, 4, 10, 6, 0xc379c4b031a97150a81031d9]

private theorem ref17_2_262 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 8, 1, 4, 2, 4, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_2_262) (by decide)

private def wits17_2_263 : List ℕ :=
  [2, 10, 10, 0x255c1ca1118038d2d7a0c8bf, 32, 0x1634a8906b8064058f114e333, 32, 32, 32, 4, 4, 2,
   4, 4]

private theorem ref17_2_263 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 8, 1, 4, 2, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_2_263) (by decide)

private def wits17_2_264 : List ℕ :=
  [6, 2, 0x20f7358b52507314831040323, 2, 32, 16, 14, 32]

private theorem ref17_2_264 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 8, 1, 4, 4, 8, 1, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 1) (F3 := 3)
    (wits := wits17_2_264) (by decide)

private def wits17_2_265 : List ℕ :=
  [2, 32, 32, 32, 6, 12, 46, 32, 0x1a61a0e18148b5380913d84df, 60]

private theorem ref17_2_265 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 8, 2, 4, 1, 4, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_2_265) (by decide)

private def wits17_2_266 : List ℕ :=
  [6, 6, 12, 2, 10, 22, 10, 2, 2]

private theorem ref17_2_266 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 8, 2, 4, 1, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_2_266) (by decide)

private def wits17_2_267 : List ℕ :=
  [22, 32, 2]

private theorem ref17_2_267 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 8, 2, 4, 4, 8, 1, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_2_267) (by decide)

private def wits17_2_268 : List ℕ :=
  [2, 6, 18, 6, 24, 10, 10, 6, 8]

private theorem ref17_2_268 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 8, 4, 4, 1, 2, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_2_268) (by decide)

private def wits17_2_269 : List ℕ :=
  [32, 8, 6, 2, 2, 10, 32, 28]

private theorem ref17_2_269 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 8, 4, 4, 1, 8, 1, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 3) (F3 := 1)
    (wits := wits17_2_269) (by decide)

private def wits17_2_270 : List ℕ :=
  [8, 2, 0x16980d0a3b4c01302e291f109]

private theorem ref17_2_270 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 8, 4, 4, 2, 8, 1, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_2_270) (by decide)

private def wits17_2_271 : List ℕ :=
  [2, 6, 2, 8, 2, 52, 2, 2, 0x12c340a11816f71c826a15157, 8, 2, 22, 18]

private theorem ref17_2_271 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 8, 4, 8, 1, 2, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_2_271) (by decide)

private def wits17_2_272 : List ℕ :=
  [10, 2, 2, 2, 32, 10, 16, 32, 32, 4, 4, 10, 16, 0x6922c02416016b9ec518f12b, 32, 20, 2, 10, 2]

private theorem ref17_2_272 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 8, 4, 8, 1, 4, 1, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 3) (F3 := 1)
    (wits := wits17_2_272) (by decide)

private def wits17_2_273 : List ℕ :=
  [4, 32, 2, 8, 6]

private theorem ref17_2_273 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 5, 10, 12, 8, 4, 8, 2, 4, 1, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_2_273) (by decide)

private def wits17_2_274 : List ℕ :=
  [0xcd40a0778c24501c56257663, 36, 10, 0x190324a1181eb3b8826a157b3, 0x6b5258d740c04048f114e979,
   0x6b5258e6c0c04048f114e921, 20]

private theorem ref17_2_274 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 3, 3, 1, 4, 8, 2, 4, 4, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_2_274) (by decide)

private def wits17_2_275 : List ℕ :=
  [0x16a1a48f740280198d11ca4d7, 32, 0x1cb221a379c065052c28a094f, 0x16a1a49073c280198d11ca50d,
   0x14b1a48e7c0270158d120c9a9, 32, 0x1491ac8f6b8c540590100e4f9, 32, 0x14b1a48e83d013018d11ca50d,
   0x16a1a48f740e12818d120c9a9, 0x12a1ac8d7b8a60a190100e4f9, 0x16e221af19cc00a92c28a094f, 32,
   0x14b1a48e7c1013018d11ca4d7]

private theorem ref17_2_275 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 3, 3, 1, 4, 8, 4, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_2_275) (by decide)

private def wits17_2_276 : List ℕ :=
  [0x187819a82b84f0814b2246351, 0x20f7358b52507314831040305, 0xea7b2096a0645b845080c8bd,
   0xa87b9ac52d243984080c391f, 22, 0x6952c8f7340541d90118266f, 0x1017b9ac5a84919c80818b66f, 16,
   0x695a88d73c0641d90114290b, 6, 0x20f6b98b524e8314831040305, 0x187341a82b9e20814b2246351,
   0xea63e096a0835b845080c8bd, 0x695a88f734a041d90118266f, 0x6952c8d73cc041d90114290b, 22,
   0x10173dac5a92219c80818b66f, 6, 0xa873dac52c893984080c391f, 16]

private theorem ref17_2_276 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 3, 3, 4, 4, 8, 1, 2, 4, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_2_276) (by decide)

private def wits17_2_277 : List ℕ :=
  [2, 2, 0x12a1ad8d7b9013009011ca8fb, 0x20f7358b52507314831040303, 24, 2, 2, 2, 2, 44,
   0x2873ced1258a2187002cb8af, 32, 32, 32, 24, 24, 32, 0x1491ac8f6b90701590104c6c1,
   0x12b1a98e834c04048f114e433, 0x1057b8866a54c188f002c34af, 32, 0x1691a88f6c0060a18e114e82d, 32,
   24, 24, 24, 32, 0x190304490206523d475b9b697, 32, 0x941c2e609a4815465bc73a9,
   0x2200c885bd262b0ed829d0c1, 0x1491ac8f6b8c540590100e901, 0x14133c024c105635641b8e59d,
   0x19019429020c223d475b9b4af, 0x110511ab714c7181e90b05355, 0x16a1a5907b8060a08d114e97b, 32,
   0x1691a890734c509d8f10103e1, 0x1691a890734282818f11cc565, 0x20f7358b525073148310407d3,
   0x20f7358b525073148310402f9, 0x12f0a9cc19da25c004414d43b, 0x10c73da53114959c608083441, 18, 18,
   56, 0x1491ac8f734a63859010107bd, 32, 32, 32, 32, 64, 0x1691a9906b8c00a08f114e92f, 32, 64, 32,
   0x10269a0b5002e2bcec4907419, 44, 0xc86a84f2a58e20e070ac031b, 64, 14,
   0x1805a865724c83c1e11349339, 0x1a9116060a067029ee591956d, 0x107481461b02f2ac4d71210c9, 2, 2,
   0x16a1a48f7400509d8d11908c1]

private theorem ref17_2_277 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 3, 3, 4, 4, 8, 1, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_2_277) (by decide)

private def wits17_2_278 : List ℕ :=
  [52, 2, 32]

private theorem ref17_2_278 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 3, 5, 1, 4, 8, 2, 4, 2, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_2_278) (by decide)

private def wits17_2_279 : List ℕ :=
  [32, 2, 0x1a648d00530b00bceb70890fb, 0x6c4b5c713e0a5a005090d50b, 2, 2, 2,
   0x20f7358b525073148310402f1, 42, 0xc16a5ee40960396046287887]

private theorem ref17_2_279 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 3, 5, 1, 4, 8, 2, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_279) (by decide)

private def wits17_2_280 : List ℕ :=
  [0x4c72d0d515e6192070a40691, 2, 32, 2, 2, 2, 28, 44, 44, 32, 10, 14, 28, 2, 32, 32, 32, 28,
   0x20b1a180215e13b846525b5ab]

private theorem ref17_2_280 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 3, 5, 1, 4, 8, 4, 8, 2, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_280) (by decide)

private def wits17_2_281 : List ℕ :=
  [14, 52, 2, 10, 44, 10]

private theorem ref17_2_281 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 3, 5, 2, 4, 8, 1, 4, 2, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_281) (by decide)

private def wits17_2_282 : List ℕ :=
  [40, 6, 2, 0x163525906bcc00a08e114e8dd, 2, 0x1235a98d83cc00a08e114e7d1, 2, 2, 14, 64, 36, 2]

private theorem ref17_2_282 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 3, 5, 2, 4, 8, 1, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_282) (by decide)

private def wits17_2_283 : List ℕ :=
  [32, 22, 2, 2, 28, 28, 32, 28, 0x20a3044f6adc50258440cf885, 0x14b48d8f6b9012809011cc381, 4, 32,
   2, 16, 14, 0x14b48c8e6bd0730190104a691, 14, 2, 44, 14, 16, 2, 0x16950d907b8a009c8d11906cf, 28,
   8, 48, 54, 28, 66, 16, 2, 0x14b48d8f735012809011cc5eb, 8, 32, 32, 0x14b48c8f734c509d9010109b1,
   6]

private theorem ref17_2_283 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 3, 5, 2, 4, 8, 4, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_283) (by decide)

private def wits17_2_284 : List ℕ :=
  [2, 0x695a88e6c0273158f1200825, 0xb530ad8048979c481b8d96d, 0x107480433298d2ac2f811d151, 14, 6,
   0x20f7358b525073148310402e1, 0x16e29db013126428037848445]

private theorem ref17_2_284 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 3, 5, 4, 4, 8, 1, 2, 2, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_2_284) (by decide)

private def wits17_2_285 : List ℕ :=
  [28, 0x1203c1851bc26135485b88863, 32, 0x85300491ac2f3a910731b6bd, 28]

private theorem ref17_2_285 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 3, 5, 4, 4, 8, 1, 8, 2, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_285) (by decide)

private def wits17_2_286 : List ℕ :=
  [28, 0x12a58d8d7c0c04048e114e53f, 6, 32, 32, 32, 0x20f7358b52507314831040867,
   0x20f7358b525073148310402dd, 18, 2, 0xad641683a5c451860784514f, 0x20f7358b525073148310402db,
   32, 32, 28]

private theorem ref17_2_286 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 3, 5, 4, 4, 8, 2, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_286) (by decide)

private def wits17_2_287 : List ℕ :=
  [0x4e32d840a9e3401b03953417, 44, 10, 0x1074814c1984d2ac2f811d953, 0x1691100563da70c0c353910e5,
   52, 4, 36, 64, 14, 52, 0x1235a88d83c063a18e11425fb, 0x20f7358b525073148310402d3, 48, 52, 52]

private theorem ref17_2_287 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 3, 5, 8, 4, 8, 1, 2, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_2_287) (by decide)

private def wits17_2_288 : List ℕ :=
  [18, 0x6461c0d2a50f5ba01128d885, 42, 0x1691a98f740c04048d114e50b, 28,
   0x209381e25102b1950d71989e7, 20, 14, 16, 14, 28, 32, 32, 32, 66, 14, 32, 32,
   0x20f7358b525073148310402c9, 28, 44, 2, 28]

private theorem ref17_2_288 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 3, 5, 8, 4, 8, 1, 4, 2, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_288) (by decide)

private def wits17_2_289 : List ℕ :=
  [0x14958c8e7c0a03858d11909e7, 0x12a58d8d7c0c03848e11503cf, 66, 36, 2,
   0x20c391af2a92b00dc8098596d, 32, 66, 0x12b50c8e7b4e830190104a417, 32,
   0xe333c098044c239655350795, 28, 6, 32, 32, 28, 32, 2, 44, 0x18a02d0968c8f114e670610fb, 32, 54,
   2, 32, 2]

private theorem ref17_2_289 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 3, 5, 8, 4, 8, 2, 4, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_289) (by decide)

private def wits17_2_290 : List ℕ :=
  [32, 0x6b4a98d73cc040490114e6f5, 0x6952d8f740a04048d118e2e7, 0x6b4a98d73ca040490118e999, 2,
   0x12081c6133d48138ac235674b, 44, 0x695a88f838c04058d114e2e9, 16, 32]

private theorem ref17_2_290 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 3, 12, 1, 4, 8, 2, 4, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_2_290) (by decide)

private def wits17_2_291 : List ℕ :=
  [32, 32]

private theorem ref17_2_291 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 3, 12, 1, 4, 8, 4, 8, 1, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_2_291) (by decide)

private def wits17_2_292 : List ℕ :=
  [32, 32, 0x189140662814742c24735f2d1, 58, 0x6b5248e7b5013159011c0361, 32,
   0x16d29cc87a58e80860504846b, 0x6b4a88d73ce12999012006f7, 32, 0x13001c2f60dc541962511a925,
   0x258344e790c341d6c4a8118d, 32, 0x256c04e23c6641d6c4a8118d, 0x16d394c84bdcc80860504846b,
   0x6b5248e7b5013159011c07cd, 0x18980866014ea42c24735f2d1, 0x6b4a88d73c2729990120065d, 32, 32,
   32, 0x6b5248d7b8272999012006f7, 0x1303802f1b0ae41962511a925, 0x6b5248d7b8e129990120065d, 32,
   58, 0x6b4a88e6bc283159011c0361, 0x6b4a88e6bc283159011c07cd, 32]

private theorem ref17_2_292 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 3, 12, 4, 4, 8, 1, 2, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_2_292) (by decide)

private def wits17_2_293 : List ℕ :=
  [32, 44, 0xa15b8f040183534c913c8429, 0x20f7358b525073148310402c1, 32, 28, 32, 32, 32, 32, 28,
   0x62902c1a5c78096f5351467, 32, 10, 6, 32]

private theorem ref17_2_293 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 3, 12, 4, 4, 8, 1, 8, 1, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_2_293) (by decide)

private def wits17_2_294 : List ℕ :=
  [0x695a88f8340541d8e1182315, 0x256a60823960389e3628d87b]

private theorem ref17_2_294 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 3, 1, 2, 8, 2, 4, 4, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_294) (by decide)

private def wits17_2_295 : List ℕ :=
  [14, 32, 0x12352c8e6bc283159011c02e1, 0x1634a9907b4280148e11cc5bd, 10, 2,
   0xac4b60a220ef72c0130877dd, 0x1235a98e6c1013008f11ca887, 32]

private theorem ref17_2_295 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 3, 1, 2, 8, 2, 8, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_295) (by decide)

private def wits17_2_296 : List ℕ :=
  [32, 14, 54, 46, 18]

private theorem ref17_2_296 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 3, 1, 4, 8, 2, 2, 4, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_296) (by decide)

private def wits17_2_297 : List ℕ :=
  [64, 0x16a1a4907b8283018d11ca997, 0x1c36152a818e103da44096327, 0x16a1a48f740064058d114e3c5, 2,
   4, 56, 64, 14, 0x4f62d0d2a5c6192070a80417, 0x14b1a48e7c0283018d11ca5d3,
   0x16a1a49073c272818d120c6dd, 36, 16, 0x1a50a5e3720c702e0460953f1, 2,
   0x1691a9906b8280188f11ca405, 2, 46, 10]

private theorem ref17_2_297 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 3, 1, 4, 8, 2, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_297) (by decide)

private def wits17_2_298 : List ℕ :=
  [32, 16, 24, 32, 10, 0x1634a98e83ca009c8d119032b, 4, 6]

private theorem ref17_2_298 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 3, 1, 8, 8, 2, 2, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_298) (by decide)

private def wits17_2_299 : List ℕ :=
  [0x2c699e7480825954874072d5, 2, 0x20f7358b52507314831040961, 0x14b1a48e7c0060a18d114e7fb,
   0x4a23ce9041865b4680b8a2c9, 0x1a60b20372d44481e5408f5d3, 0x12b1a88e834a609d8f10102d3]

private theorem ref17_2_299 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 3, 1, 8, 8, 2, 4, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_299) (by decide)

private def wits17_2_300 : List ℕ :=
  [6, 48, 8, 48]

private theorem ref17_2_300 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 3, 2, 1, 8, 2, 4, 4, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_300) (by decide)

private def wits17_2_301 : List ℕ :=
  [22, 0x644ac066214e78a013b4b0cd, 0xe0424456c1841ad4173cd3d7]

private theorem ref17_2_301 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 3, 2, 1, 8, 2, 8, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_301) (by decide)

private def wits17_2_302 : List ℕ :=
  [50, 10, 18, 0x6b5248f6c0053a18e11822c9, 22, 0x1a222909040ac0ade770cc9e7, 18]

private theorem ref17_2_302 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 3, 2, 4, 8, 1, 2, 4, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_2_302) (by decide)

private def wits17_2_303 : List ℕ :=
  [4, 38, 38, 8, 8, 38, 0x18172a0979d0322ca0698435f, 0x1a9305c27948802a0760d75bd, 16, 18, 8, 8,
   8, 0x20f7358b525073148310402bf, 8, 8, 0x16e395a6520248092f181876b, 54,
   0x107480656344a20570799d14f, 54, 0x16a48c9073ce80158d104c2db, 50, 10]

private theorem ref17_2_303 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 3, 2, 4, 8, 2, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_303) (by decide)

private def wits17_2_304 : List ℕ :=
  [32, 32, 6, 32, 32, 22, 32, 32, 0x15030c2901dc42896863db1bf]

private theorem ref17_2_304 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 3, 2, 8, 8, 1, 2, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_2_304) (by decide)

private def wits17_2_305 : List ℕ :=
  [48, 0x12272dec385501b405410d31f, 0x14958d8e6bc0640490114e46f, 0x1a64860379d04601c550973c5]

private theorem ref17_2_305 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 3, 2, 8, 8, 2, 4, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_305) (by decide)

private def wits17_2_306 : List ℕ :=
  [14, 6, 6]

private theorem ref17_2_306 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 3, 4, 1, 8, 2, 2, 4, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_306) (by decide)

private def wits17_2_307 : List ℕ :=
  [0xa02186b80588125a77b9585f, 2, 40, 14, 10, 0x20f7358b525073148310402b9, 16,
   0x12d0b20a1a16e79c04118b4ab, 2, 0x20f7358b525073148310402b7, 0xd0524a100da8730e27ac920f]

private theorem ref17_2_307 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 3, 4, 1, 8, 2, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_307) (by decide)

private def wits17_2_308 : List ℕ :=
  [14, 56, 0x695a8907b4a041d8e1182317, 14, 14, 10, 16, 64, 2, 16, 64, 12]

private theorem ref17_2_308 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 3, 4, 2, 8, 1, 2, 4, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_2_308) (by decide)

private def wits17_2_309 : List ℕ :=
  [0x12a58c8e7b50730190104a57b, 32, 8, 2, 0x1a92154333c48041cc38563f9,
   0x14958d8e6c00509c8f119032d, 14, 0x20f7358b525073148310402b5, 0x41180885bd26614ed829d0bb, 32,
   0xe04258382881309c56bd72b3, 0x20f7358b52507314831040589, 32]

private theorem ref17_2_309 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 3, 4, 2, 8, 2, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_309) (by decide)

private def wits17_2_310 : List ℕ :=
  [0x16079d90484a3111c66a14399, 2, 0x144805a612c0928d8e3a1f417, 16, 16,
   0x1e5429b03b166101c40a4796d, 0x20f7358b525073148310402b3, 54, 54, 42, 42,
   0x1491ad8f6b8c00a090114e39d, 0x1074804a1982e590b07b1b529, 20, 0x1691a8906b9010158f11cc5a3, 2,
   0x4f4b0b051da872c2030c886f, 24, 0x248344b531e57190019d37b1, 0x20f7358b52507314831040513, 2,
   0x1691a8906b8c53858f1010439, 0x1c2511805bc2538da8824c8d3, 0x28740ed1246f62c865141261,
   0x1491ad8e6bd010189011ca9d7, 52]

private theorem ref17_2_310 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 3, 4, 8, 8, 1, 2, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_310) (by decide)

private def wits17_2_311 : List ℕ :=
  [48, 16, 8, 16, 0x18914066281470a164735f317, 0x6263c86728076a1215c0a3c3, 32,
   0x20f7358b525073148310402af, 32, 0x1444346e6056f30a0929c05f9, 20]

private theorem ref17_2_311 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 3, 4, 8, 8, 2, 2, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_2_311) (by decide)

private def wits17_2_312 : List ℕ :=
  [32, 26, 22, 4, 8, 16, 4, 30, 30, 30, 30, 4, 14]

private theorem ref17_2_312 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 3, 8, 1, 8, 2, 2, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_2_312) (by decide)

private def wits17_2_313 : List ℕ :=
  [0x14b1a48f8380509d8d1190885, 32, 0xad3a60f12c045190c08dc417, 46, 0x1491ac8f6b8a640590100e84d,
   0x107024255c04d1a88e331f1d1, 58, 18, 2, 40, 20, 0x12b1a88d83c272818e120c445, 4, 16, 46, 46,
   46, 0x12b1a88d7c0063858e115096d, 0x1686bce110dcc4a880814d0bb]

private theorem ref17_2_313 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 3, 8, 1, 8, 2, 4, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_313) (by decide)

private def wits17_2_314 : List ℕ :=
  [6, 32, 32, 2, 2, 2, 14, 2, 16, 2, 0x1635258f839010148d11cc8ef, 2, 32,
   0x288344a62dc93bca0190d96d, 26, 16, 22, 16, 22, 16, 16, 32, 0xa182cea6990060dc47a44967, 32, 2,
   36, 32, 32, 32, 32, 32]

private theorem ref17_2_314 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 3, 8, 2, 8, 1, 2, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_2_314) (by decide)

private def wits17_2_315 : List ℕ :=
  [0xc16a60e4118078ce252cb27d, 0xc16a60e4118038de25a8b571, 32, 0x12b50d8d838270148f120c9ad, 10,
   0x6653d6740181714898345205, 32, 0x6563550581e4718474a02917, 32, 32, 58,
   0x20f7358b525073148310402ad, 32, 8, 0x12a58c8d73ce128190120c31f, 0xd019c2c5004d7212f590a67f,
   2, 16, 28, 0x203515803a162791c969832b3, 32, 0x161741a253d832992821c14b9, 32]

private theorem ref17_2_315 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 3, 8, 2, 8, 2, 4, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_2_315) (by decide)

private def wits17_2_316 : List ℕ :=
  [46, 0x1686bce110d2a730a0810d659, 0x10c1bc4d728a00a567312129b, 6, 0x1a911200531c833c6b094f319,
   2, 0x6679c2a58124720ac1361147, 46, 0x12b1a88d839010158f11cc6e1, 2, 54, 2,
   0xf0519cd5940160928191e9eb, 0xaf49e0d508044196c185c8b7, 0x2b6386d410c2541e9014e8b7,
   0x94406a13d86694e40b962c9, 0x12a1ac8e7b50730190104a4b5, 46, 14, 2, 2, 54, 2, 12, 10, 2, 26,
   10, 20, 20, 18, 2, 0x14b1a48f835012818e11cc513, 0x8530023624503a90f72db13b,
   0x12b1a88d83cc04058e114e49f, 0x14b1a48f834c04058e114e8db, 2, 0x12b1a88d83cc04058e114e435, 4,
   2, 2]

private theorem ref17_2_316 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 3, 8, 4, 8, 1, 2, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_2_316) (by decide)

private def wits17_2_317 : List ℕ :=
  [36, 32, 10, 62, 46, 8, 32, 4, 0x1c42a86063dab4c04831c28b7, 8, 0x14f31d282ba0c005ab18888ad,
   0x1e7285a05b12e808ca20d1591, 0x853004863c6b0a54e81db835]

private theorem ref17_2_317 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 3, 8, 4, 8, 2, 2, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_2_317) (by decide)

private def wits17_2_318 : List ℕ :=
  [32, 0x6a5a58f839013008d11ca309]

private theorem ref17_2_318 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 5, 1, 2, 8, 2, 4, 2, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_2_318) (by decide)

private def wits17_2_319 : List ℕ :=
  [0x28696077994020dc262d3735, 32, 32, 32, 2, 32, 2, 46, 0x1634a9906b9010148f11cc2f1, 32]

private theorem ref17_2_319 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 5, 1, 2, 8, 2, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_2_319) (by decide)

private def wits17_2_320 : List ℕ :=
  [0xed22c6a7310f30a01024a95f, 0x941c2f69143730ab340572b, 36]

private theorem ref17_2_320 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 5, 1, 4, 8, 2, 2, 2, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_2_320) (by decide)

private def wits17_2_321 : List ℕ :=
  [0x2a338e51c16c6900813d27b5, 56, 56, 14, 32, 32, 2, 2]

private theorem ref17_2_321 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 5, 1, 4, 8, 2, 8, 2, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_2_321) (by decide)

private def wits17_2_322 : List ℕ :=
  []

private theorem ref17_2_322 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 5, 1, 8, 8, 2, 2, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_2_322) (by decide)

private def wits17_2_323 : List ℕ :=
  [0x12b1a88d740c54058f100e341, 32, 0x644280d2b1cb79e01124d367, 32]

private theorem ref17_2_323 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 5, 1, 8, 8, 2, 4, 2, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_2_323) (by decide)

private def wits17_2_324 : List ℕ :=
  [32, 0x446a4ab704c353cec4400797, 22, 32, 0x17001c227a8cd615241a1c85b]

private theorem ref17_2_324 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 5, 2, 1, 8, 2, 4, 2, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_2_324) (by decide)

private def wits17_2_325 : List ℕ :=
  [32, 32, 0x1435a48f6c0c00a18e114e795, 32, 2, 32, 0x12352c8d8380541d8f11826bb,
   0xae43c8a5b12d398608045495, 32, 32, 32, 0x1cb099432b4ec111e880128d9,
   0x1435a58e7c0a04048d118e2dd, 0x1cb099432b4ec111e88012591, 32, 32, 32,
   0x1235a98d83cc04048e114e8e1, 30, 32, 32, 32, 32, 32, 2, 6, 32, 48, 32, 48, 32]

private theorem ref17_2_325 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 5, 2, 1, 8, 2, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_2_325) (by decide)

private def wits17_2_326 : List ℕ :=
  [0x256b20450ccf5b80811d3367, 0x11028c0a7052d62ce6111e7b5, 0x6a4ac8e6bce131590120091b, 62, 2]

private theorem ref17_2_326 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T2 →
      List.ofFn d.pm = [3, 12, 5, 5, 2, 4, 8, 1, 2, 2, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_2_326) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `2`, slice `2` (`[212, 327)`). -/
theorem ref17_S03_t2 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T2)
    (hpm : List.ofFn d.pm ∈ canonMs17T2S2) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, (canonMs17T2S2_length ▸ (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_2_212 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_2_213 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_2_214 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_2_215 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_2_216 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_2_217 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_2_218 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_2_219 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_2_220 d hem (Option.some.inj h).symm
  | 9, _, h => exact ref17_2_221 d hem (Option.some.inj h).symm
  | 10, _, h => exact ref17_2_222 d hem (Option.some.inj h).symm
  | 11, _, h => exact ref17_2_223 d hem (Option.some.inj h).symm
  | 12, _, h => exact ref17_2_224 d hem (Option.some.inj h).symm
  | 13, _, h => exact ref17_2_225 d hem (Option.some.inj h).symm
  | 14, _, h => exact ref17_2_226 d hem (Option.some.inj h).symm
  | 15, _, h => exact ref17_2_227 d hem (Option.some.inj h).symm
  | 16, _, h => exact ref17_2_228 d hem (Option.some.inj h).symm
  | 17, _, h => exact ref17_2_229 d hem (Option.some.inj h).symm
  | 18, _, h => exact ref17_2_230 d hem (Option.some.inj h).symm
  | 19, _, h => exact ref17_2_231 d hem (Option.some.inj h).symm
  | 20, _, h => exact ref17_2_232 d hem (Option.some.inj h).symm
  | 21, _, h => exact ref17_2_233 d hem (Option.some.inj h).symm
  | 22, _, h => exact ref17_2_234 d hem (Option.some.inj h).symm
  | 23, _, h => exact ref17_2_235 d hem (Option.some.inj h).symm
  | 24, _, h => exact ref17_2_236 d hem (Option.some.inj h).symm
  | 25, _, h => exact ref17_2_237 d hem (Option.some.inj h).symm
  | 26, _, h => exact ref17_2_238 d hem (Option.some.inj h).symm
  | 27, _, h => exact ref17_2_239 d hem (Option.some.inj h).symm
  | 28, _, h => exact ref17_2_240 d hem (Option.some.inj h).symm
  | 29, _, h => exact ref17_2_241 d hem (Option.some.inj h).symm
  | 30, _, h => exact ref17_2_242 d hem (Option.some.inj h).symm
  | 31, _, h => exact ref17_2_243 d hem (Option.some.inj h).symm
  | 32, _, h => exact ref17_2_244 d hem (Option.some.inj h).symm
  | 33, _, h => exact ref17_2_245 d hem (Option.some.inj h).symm
  | 34, _, h => exact ref17_2_246 d hem (Option.some.inj h).symm
  | 35, _, h => exact ref17_2_247 d hem (Option.some.inj h).symm
  | 36, _, h => exact ref17_2_248 d hem (Option.some.inj h).symm
  | 37, _, h => exact ref17_2_249 d hem (Option.some.inj h).symm
  | 38, _, h => exact ref17_2_250 d hem (Option.some.inj h).symm
  | 39, _, h => exact ref17_2_251 d hem (Option.some.inj h).symm
  | 40, _, h => exact ref17_2_252 d hem (Option.some.inj h).symm
  | 41, _, h => exact ref17_2_253 d hem (Option.some.inj h).symm
  | 42, _, h => exact ref17_2_254 d hem (Option.some.inj h).symm
  | 43, _, h => exact ref17_2_255 d hem (Option.some.inj h).symm
  | 44, _, h => exact ref17_2_256 d hem (Option.some.inj h).symm
  | 45, _, h => exact ref17_2_257 d hem (Option.some.inj h).symm
  | 46, _, h => exact ref17_2_258 d hem (Option.some.inj h).symm
  | 47, _, h => exact ref17_2_259 d hem (Option.some.inj h).symm
  | 48, _, h => exact ref17_2_260 d hem (Option.some.inj h).symm
  | 49, _, h => exact ref17_2_261 d hem (Option.some.inj h).symm
  | 50, _, h => exact ref17_2_262 d hem (Option.some.inj h).symm
  | 51, _, h => exact ref17_2_263 d hem (Option.some.inj h).symm
  | 52, _, h => exact ref17_2_264 d hem (Option.some.inj h).symm
  | 53, _, h => exact ref17_2_265 d hem (Option.some.inj h).symm
  | 54, _, h => exact ref17_2_266 d hem (Option.some.inj h).symm
  | 55, _, h => exact ref17_2_267 d hem (Option.some.inj h).symm
  | 56, _, h => exact ref17_2_268 d hem (Option.some.inj h).symm
  | 57, _, h => exact ref17_2_269 d hem (Option.some.inj h).symm
  | 58, _, h => exact ref17_2_270 d hem (Option.some.inj h).symm
  | 59, _, h => exact ref17_2_271 d hem (Option.some.inj h).symm
  | 60, _, h => exact ref17_2_272 d hem (Option.some.inj h).symm
  | 61, _, h => exact ref17_2_273 d hem (Option.some.inj h).symm
  | 62, _, h => exact ref17_2_274 d hem (Option.some.inj h).symm
  | 63, _, h => exact ref17_2_275 d hem (Option.some.inj h).symm
  | 64, _, h => exact ref17_2_276 d hem (Option.some.inj h).symm
  | 65, _, h => exact ref17_2_277 d hem (Option.some.inj h).symm
  | 66, _, h => exact ref17_2_278 d hem (Option.some.inj h).symm
  | 67, _, h => exact ref17_2_279 d hem (Option.some.inj h).symm
  | 68, _, h => exact ref17_2_280 d hem (Option.some.inj h).symm
  | 69, _, h => exact ref17_2_281 d hem (Option.some.inj h).symm
  | 70, _, h => exact ref17_2_282 d hem (Option.some.inj h).symm
  | 71, _, h => exact ref17_2_283 d hem (Option.some.inj h).symm
  | 72, _, h => exact ref17_2_284 d hem (Option.some.inj h).symm
  | 73, _, h => exact ref17_2_285 d hem (Option.some.inj h).symm
  | 74, _, h => exact ref17_2_286 d hem (Option.some.inj h).symm
  | 75, _, h => exact ref17_2_287 d hem (Option.some.inj h).symm
  | 76, _, h => exact ref17_2_288 d hem (Option.some.inj h).symm
  | 77, _, h => exact ref17_2_289 d hem (Option.some.inj h).symm
  | 78, _, h => exact ref17_2_290 d hem (Option.some.inj h).symm
  | 79, _, h => exact ref17_2_291 d hem (Option.some.inj h).symm
  | 80, _, h => exact ref17_2_292 d hem (Option.some.inj h).symm
  | 81, _, h => exact ref17_2_293 d hem (Option.some.inj h).symm
  | 82, _, h => exact ref17_2_294 d hem (Option.some.inj h).symm
  | 83, _, h => exact ref17_2_295 d hem (Option.some.inj h).symm
  | 84, _, h => exact ref17_2_296 d hem (Option.some.inj h).symm
  | 85, _, h => exact ref17_2_297 d hem (Option.some.inj h).symm
  | 86, _, h => exact ref17_2_298 d hem (Option.some.inj h).symm
  | 87, _, h => exact ref17_2_299 d hem (Option.some.inj h).symm
  | 88, _, h => exact ref17_2_300 d hem (Option.some.inj h).symm
  | 89, _, h => exact ref17_2_301 d hem (Option.some.inj h).symm
  | 90, _, h => exact ref17_2_302 d hem (Option.some.inj h).symm
  | 91, _, h => exact ref17_2_303 d hem (Option.some.inj h).symm
  | 92, _, h => exact ref17_2_304 d hem (Option.some.inj h).symm
  | 93, _, h => exact ref17_2_305 d hem (Option.some.inj h).symm
  | 94, _, h => exact ref17_2_306 d hem (Option.some.inj h).symm
  | 95, _, h => exact ref17_2_307 d hem (Option.some.inj h).symm
  | 96, _, h => exact ref17_2_308 d hem (Option.some.inj h).symm
  | 97, _, h => exact ref17_2_309 d hem (Option.some.inj h).symm
  | 98, _, h => exact ref17_2_310 d hem (Option.some.inj h).symm
  | 99, _, h => exact ref17_2_311 d hem (Option.some.inj h).symm
  | 100, _, h => exact ref17_2_312 d hem (Option.some.inj h).symm
  | 101, _, h => exact ref17_2_313 d hem (Option.some.inj h).symm
  | 102, _, h => exact ref17_2_314 d hem (Option.some.inj h).symm
  | 103, _, h => exact ref17_2_315 d hem (Option.some.inj h).symm
  | 104, _, h => exact ref17_2_316 d hem (Option.some.inj h).symm
  | 105, _, h => exact ref17_2_317 d hem (Option.some.inj h).symm
  | 106, _, h => exact ref17_2_318 d hem (Option.some.inj h).symm
  | 107, _, h => exact ref17_2_319 d hem (Option.some.inj h).symm
  | 108, _, h => exact ref17_2_320 d hem (Option.some.inj h).symm
  | 109, _, h => exact ref17_2_321 d hem (Option.some.inj h).symm
  | 110, _, h => exact ref17_2_322 d hem (Option.some.inj h).symm
  | 111, _, h => exact ref17_2_323 d hem (Option.some.inj h).symm
  | 112, _, h => exact ref17_2_324 d hem (Option.some.inj h).symm
  | 113, _, h => exact ref17_2_325 d hem (Option.some.inj h).symm
  | 114, _, h => exact ref17_2_326 d hem (Option.some.inj h).symm
  | _ + 115, hk, _ => omega

end

end PaperLib.PointConfiguration
