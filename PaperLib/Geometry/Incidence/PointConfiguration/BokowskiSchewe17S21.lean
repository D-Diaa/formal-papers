module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweDecomp
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M4

import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweSound

/-!
# Bokowski–Schewe `(17_4)` Stage-3 Refutation Shard `S21`

Leaf-witnessed Stage-3 backtrack refutations (`checkM17` / `checkM17Mask`) for `(17_4)`.
-/

namespace PaperLib.PointConfiguration

public section

private def wits17_9_28 : List ℕ :=
  [2, 6, 2, 2, 6, 10, 2, 2, 2, 6, 2, 0x4a5b88d3b1e8818a3480222d, 4, 24, 2, 4, 8, 2, 2, 4, 4, 2,
   2, 12, 4, 10, 2, 16, 6, 16, 12, 18, 6, 32, 18, 32, 8, 2, 42, 26, 52, 18, 32, 32, 40,
   0x186789641c1206b8253a15259, 12, 12, 24, 2, 8, 20, 26, 2, 0x2a6386f595a83c0824980085, 8, 32,
   0xcd2a86c239e908970400e79f, 8, 2, 10, 18, 12, 22, 2, 2, 2, 0x1a732500194907a84e0b161e1, 2, 6,
   2, 2, 24, 24, 4, 10, 2, 10, 8, 16, 10, 2, 2, 6]

private theorem ref17_9_28 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 1, 8, 4, 4, 2, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_28) (by decide)

private def wits17_9_29 : List ℕ :=
  [2, 2, 6, 18, 8, 4, 26, 32, 2, 0x17048c40219017b0ed2a9d107, 32, 0x12428d48580e1734c27b20883,
   16, 0x140640ce1ace14b5e4120a117, 4, 2, 0x10b7b4e9541cc1048519810cf, 6]

private theorem ref17_9_29 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 1, 8, 4, 4, 8, 8, 2, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_29) (by decide)

private def wits17_9_30 : List ℕ :=
  [14, 4, 12, 6, 2, 2, 2, 18, 32, 2, 8, 2, 8, 2, 2, 0x1807a6066a8850a06b3b841e5, 8,
   0x1cb19e002090d4942c329e723, 8]

private theorem ref17_9_30 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 1, 8, 4, 8, 2, 2, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_30) (by decide)

private def wits17_9_31 : List ℕ :=
  [8, 8, 4, 2, 2, 4, 64, 0xc40090a0b20d19ca973d6085, 0x65004825b10a83ce9719a1e1, 12, 2, 2, 2, 2,
   40, 6, 16, 10, 16, 16, 2, 4, 12, 2, 2, 4, 4, 2, 10, 6, 4, 4, 18, 0x4a5b88d3b2067a060484a19d,
   42, 2, 8, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0x1657a5a03120341d4e1302085, 4, 2, 8, 2, 2, 2, 12, 2,
   2, 2, 4, 0xc50104b43d4e4858369e11cb, 2, 8, 6, 6, 6, 2, 6]

private theorem ref17_9_31 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 1, 8, 4, 8, 2, 4, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_31) (by decide)

private def wits17_9_32 : List ℕ :=
  [2, 2, 2, 2, 0xb6288638dc8685e281531c1, 4, 10, 0x10e291a049d4b188cf8058285, 4, 2, 2,
   0x65080c25a5047c0ea731a229, 2, 2, 2, 0x531029609ca7a20369d779f, 10, 16,
   0x14c71de5186093090d02c812f, 2, 2, 2, 2, 2]

private theorem ref17_9_32 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 1, 8, 4, 8, 2, 8, 2, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_32) (by decide)

private def wits17_9_33 : List ℕ :=
  [0x849c4a28dcc6920678571f1, 2, 54, 4, 26, 42, 10, 2, 2, 12, 2, 2, 0x65080825a8e67c109731a22f,
   2, 32, 0xad21c4343a093058a581e259, 10, 2, 2, 2, 2, 2, 0x1686a5e5184f03114e0304107, 2,
   0x1048092b031cd28c2651df79f, 22, 4, 8, 18, 2, 14, 2, 2, 2, 2, 2, 2]

private theorem ref17_9_33 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 1, 8, 4, 8, 4, 8, 2, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_33) (by decide)

private def wits17_9_34 : List ℕ :=
  [6, 22, 8, 6, 22, 12, 0x14f01ca18104d1acc8625c13d, 26, 2, 46, 32, 8, 8, 2,
   0x1267a9656b1c8390208087527, 2, 2]

private theorem ref17_9_34 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 2, 8, 1, 4, 2, 4, 4, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_34) (by decide)

private def wits17_9_35 : List ℕ :=
  [24, 42, 2, 2, 4, 10, 6, 8, 4, 2, 10, 4, 0x2a6386f415ab81c86488006b, 4, 4, 2, 4, 4]

private theorem ref17_9_35 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 2, 8, 1, 4, 2, 8, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_35) (by decide)

private def wits17_9_36 : List ℕ :=
  [0xc52cee209a5485e3820d05d, 2, 8, 16, 2, 0x1ec020c53b4830c04e52561b3, 8, 10, 18, 54, 2, 2, 2,
   4, 2, 32, 12, 4, 32, 2, 32, 24, 2, 10, 32, 4, 28, 0x10708803510a662e0e4bda723,
   0x1e339850711056a40b0a99107, 32, 18, 32, 4, 2, 4, 2, 0xf4288e38da90996560a06af, 8, 2, 2, 4,
   32, 18, 4, 8, 8, 2, 2, 10, 16, 20, 16, 2, 10, 22, 32, 2, 6]

private theorem ref17_9_36 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 2, 8, 1, 4, 4, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_36) (by decide)

private def wits17_9_37 : List ℕ :=
  [0x107088a32240b3320e53da933, 12, 0x1ac0a5e2428c08386729170cf, 4, 2, 12]

private theorem ref17_9_37 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 2, 8, 1, 4, 8, 8, 2, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_37) (by decide)

private def wits17_9_38 : List ℕ :=
  [8, 26, 2, 0x16153c69435c7640c029041e5, 2, 8, 32, 8, 0xe3794c1235c94098082d53d5, 6, 2, 6, 6]

private theorem ref17_9_38 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 2, 8, 2, 4, 1, 4, 4, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_9_38) (by decide)

private def wits17_9_39 : List ℕ :=
  [2, 2, 0xed3158e10d100912a581e313, 18, 2, 6, 10, 2, 18, 4, 2, 2, 2, 2, 6]

private theorem ref17_9_39 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 2, 8, 2, 4, 1, 8, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_9_39) (by decide)

private def wits17_9_40 : List ℕ :=
  [2, 4, 2, 6, 24, 2, 2, 14, 10, 2, 6, 26, 0x41181283408b3a9856bdd107,
   0xea6b9f04ad88088a41981257, 2, 8, 4, 6, 6, 18, 2, 2, 2, 2, 4, 4, 2, 4, 6, 8, 6, 2, 14, 42,
   0x14920ca111d8602dd0435e083, 2, 2, 6, 2, 2, 4, 8, 2, 2, 2, 4, 2, 8,
   0x16153c6969d0e640c02904425, 8, 6]

private theorem ref17_9_40 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 2, 8, 2, 4, 4, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_9_40) (by decide)

private def wits17_9_41 : List ℕ :=
  [2, 14, 2, 2, 2, 2, 0x2a7b1103952d011c332c40cf, 6, 6]

private theorem ref17_9_41 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 2, 8, 2, 4, 8, 8, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_41) (by decide)

private def wits17_9_42 : List ℕ :=
  [18, 2, 12, 22, 12, 16, 2, 6, 6, 8, 16, 6, 12, 6, 0x12081c817b1035b4453394277, 18, 44, 10, 8,
   6, 8, 4, 0xad220ce10dea48567602002d]

private theorem ref17_9_42 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 2, 8, 4, 4, 1, 2, 4, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_9_42) (by decide)

private def wits17_9_43 : List ℕ :=
  [2, 8, 24, 10, 2, 12, 2, 16, 8, 16, 0x692280d73d8532ce880821e9, 26, 2, 4, 12, 8, 4, 18, 10, 8,
   32, 26, 32, 2, 12, 2, 20, 26, 18, 12, 10, 12, 8, 8, 12, 2, 26, 26, 2, 4, 2, 8, 2, 24, 4, 2, 2]

private theorem ref17_9_43 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 2, 8, 4, 4, 1, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_9_43) (by decide)

private def wits17_9_44 : List ℕ :=
  [8, 20, 0xa3004cb1288883ce9731a19d, 20, 0x183808293b964334082bd4527, 4, 4, 8, 26, 24, 10, 4, 4,
   10, 20, 34, 26, 12, 6, 4, 2, 4, 12, 36, 2, 10, 2, 42, 26, 42, 2, 2, 26, 14, 18, 14, 2, 6, 8,
   2, 6, 4, 2, 4, 6, 8, 8, 4, 8, 12, 8, 8, 32, 18, 4, 2, 4, 8, 2, 2, 2, 2, 2, 2, 2, 8, 2, 6, 2,
   2, 2, 2]

private theorem ref17_9_44 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 2, 8, 4, 4, 2, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_9_44) (by decide)

private def wits17_9_45 : List ℕ :=
  [48, 0xa15200c7996e6a4e31409259, 0x1267a96d4148e61c208087063, 44, 0x1405c12e29041635e63a061b7,
   42, 12, 4, 26, 26, 6, 8, 22, 20, 14, 20, 18, 26, 6, 6, 32, 16, 16, 6,
   0x1070898448c0b29a0e53da987, 2, 6, 2, 32, 4, 56, 14, 0x14920cce7b4ab60028808e107, 40, 8, 2, 2,
   2, 0xcc81dcd5910a2a420788705b, 6, 8, 64, 8, 4]

private theorem ref17_9_45 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 2, 8, 4, 4, 8, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_9_45) (by decide)

private def wits17_9_46 : List ℕ :=
  [2, 10, 12, 4, 8, 12, 12, 2, 8, 42, 22, 2, 8, 26, 6, 4, 6, 6, 42, 0x1a660a0372caf01c244a9105d,
   32, 4, 16, 8, 8, 4, 8, 4, 16, 24, 2, 8, 2, 42, 16, 2, 4, 6, 2, 2]

private theorem ref17_9_46 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 2, 8, 4, 8, 1, 2, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_9_46) (by decide)

private def wits17_9_47 : List ℕ :=
  [2, 10, 2, 64, 0x10708803228ab3320e4bda5ed, 2, 2, 22, 6, 10, 8, 0x10f5b54e8244361ca4080d267, 8,
   0xb5312e090a26a1e381cd107, 8, 20, 42, 6, 8, 12, 8, 2, 2, 8, 2, 10, 22, 10, 24, 10,
   0x12a190c1408ac581cd3be0063, 12, 2, 16, 8, 2, 62, 12, 4, 2, 16, 4, 2, 8, 12, 4]

private theorem ref17_9_47 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 2, 8, 4, 8, 1, 4, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_9_47) (by decide)

private def wits17_9_48 : List ℕ :=
  [0x10e111a05b209098a750df285, 0x1805a85069126438e30bcb3d5, 26, 2, 6, 6, 2, 10, 4, 2, 12, 6, 10,
   26, 0xad22123139ea305875820933, 2, 4, 2, 2, 26, 2, 2, 8, 2, 2, 2]

private theorem ref17_9_48 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 2, 8, 4, 8, 1, 8, 2, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_9_48) (by decide)

private def wits17_9_49 : List ℕ :=
  [8, 8, 2, 26, 26, 6, 0x12a190c24040c2adcd3c1e0ef, 12, 26, 16, 8, 8, 42, 2, 4, 2, 52, 2, 2, 6,
   6, 8, 2, 2, 24, 2, 2, 4, 6, 2, 4, 6, 8, 2, 4, 4, 2, 2, 2, 2, 2, 2, 6, 4, 4, 8, 4, 8, 2]

private theorem ref17_9_49 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 2, 8, 4, 8, 2, 4, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_9_49) (by decide)

private def wits17_9_50 : List ℕ :=
  [4, 10, 2, 0x107088a448c0b61a0e53da1c1, 4, 6, 10, 4, 26, 0x189140cd3914f0056e2a0605b, 2, 2, 2,
   6, 2, 0x65080c25a5047c0ea731a90f, 4, 2, 2, 2, 2, 6, 4, 6, 4, 2, 4]

private theorem ref17_9_50 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 2, 8, 4, 8, 2, 8, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_50) (by decide)

private def wits17_9_51 : List ℕ :=
  [2, 2, 2, 10, 2, 2, 16, 2, 50, 2, 4, 2, 26, 26, 16, 26, 4, 0x14163d0d2a4045ba07118610d, 66, 26,
   2, 2, 12, 2, 8, 8, 2, 8, 2, 8, 8, 6, 2, 8, 8, 2, 26, 2, 26, 2, 8, 4, 2, 8, 8, 8, 4, 2, 14, 4,
   4, 26, 8, 8, 18, 4, 2, 2, 4, 2, 24, 6, 6, 10, 4, 4, 6, 2, 6, 4, 4, 40, 4, 24, 4, 10, 4, 32,
   44, 26, 32, 4, 6, 12, 6, 12, 8, 44, 2, 4, 0x1814c06a720ed5bc062904231,
   0x6500448591897c0ea699c0ef, 24, 0x8e2a1a260ce9099ea80161f5, 0xe8088a322560619cf541a231, 2, 26,
   2, 26, 6, 6, 4, 18, 2, 18, 2, 8, 4, 18, 8, 4, 8, 8, 4, 12, 2, 6, 2, 2]

private theorem ref17_9_51 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 2, 8, 4, 8, 4, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_51) (by decide)

private def wits17_9_52 : List ℕ :=
  [26, 6, 8, 8, 26, 32, 2, 2, 0x16409c027254f6c0c828d9257, 26, 0x1803c02b139e64a8ad1a08933,
   0x12450d820a00b299cd3be00cf, 4]

private theorem ref17_9_52 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 4, 8, 1, 4, 2, 2, 4, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_52) (by decide)

private def wits17_9_53 : List ℕ :=
  [20, 32, 12, 4, 18, 0xe57982e58944634101a506d9, 6, 8, 48, 12, 2, 50, 16, 4, 4, 8, 4, 26, 10,
   18, 32, 32, 48, 2, 32, 26, 2, 6, 4, 8, 8, 2, 2, 2, 32, 0x2200d85440ee591266a9f063,
   0x1e052cc3640276a48e120a1f5, 12, 6, 26, 2, 32, 32, 26, 2, 2, 20, 6, 50, 20]

private theorem ref17_9_53 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 4, 8, 1, 4, 2, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_53) (by decide)

private def wits17_9_54 : List ℕ :=
  [6, 32, 4, 18, 18, 2, 24, 32, 0x1253388c1bc28801ab389405b, 24, 26, 0x143490c80880c5960d3bdc895,
   2, 20, 14]

private theorem ref17_9_54 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 4, 8, 1, 4, 8, 8, 2, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_54) (by decide)

private def wits17_9_55 : List ℕ :=
  [26, 2, 8, 6, 14, 2, 18, 2, 2, 6, 18, 2, 26, 26, 0x1e802c23491a7538502998883, 28,
   0x163721272b4301194f2300259]

private theorem ref17_9_55 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 4, 8, 2, 4, 1, 2, 4, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_55) (by decide)

private def wits17_9_56 : List ℕ :=
  [26, 54, 20, 0x123510c8104ab601b03b9e1c5, 10, 26, 8, 2, 2, 28, 26, 26, 26, 18,
   0x4a5b88d431e60953019c09b3, 26, 2, 12, 26, 10, 2, 2, 12, 26, 6, 26, 26, 2]

private theorem ref17_9_56 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 4, 8, 2, 4, 1, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_56) (by decide)

private def wits17_9_57 : List ℕ :=
  [26, 26, 2, 4, 32, 2, 2, 2, 6, 0x1cc116060a8097b46441d70db, 14, 22, 26,
   0xe222c0663a087a82d195310d, 4, 26, 4, 6, 26, 2, 2, 16, 10, 2, 2, 10, 6, 2, 4, 2, 32,
   0x483840e834a65b1437a485a5, 12, 12, 26, 8, 26, 2, 6, 2]

private theorem ref17_9_57 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 4, 8, 2, 4, 2, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_57) (by decide)

private def wits17_9_58 : List ℕ :=
  [32, 56, 2, 52, 26, 0x130304e42b44e1ac08629e107, 0x102384a32280c59a0e4bda065, 48, 2, 26, 16,
   56, 10, 8, 10, 36, 6, 18, 22, 6, 18, 26, 26, 6, 32, 6, 4, 16, 4, 4]

private theorem ref17_9_58 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 4, 8, 2, 4, 8, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_58) (by decide)

private def wits17_9_59 : List ℕ :=
  [26, 8, 2, 0x101388c3228ab0320e4b5e267, 16, 2, 12, 4, 50, 2, 4, 2, 16, 26, 26, 26, 2, 2, 2, 26,
   6, 4, 16, 4, 12, 8, 0x2200d245bdca414cc69e105b, 26]

private theorem ref17_9_59 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 4, 8, 4, 8, 1, 2, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_59) (by decide)

private def wits17_9_60 : List ℕ :=
  [2, 2, 4, 4, 10, 2, 10, 2, 2, 2, 10, 0x12053c8e58c28830ed114c313, 8,
   0x65004874b1067c1626a9c257, 2, 2, 2, 18, 16, 4, 4, 2, 2, 2]

private theorem ref17_9_60 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 4, 8, 4, 8, 1, 8, 2, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_60) (by decide)

private def wits17_9_61 : List ℕ :=
  [16, 8, 26, 0xab4840e3b4cf1c18252094f5, 26, 32, 8, 2, 4, 4, 2, 4, 6, 2, 8, 26, 4]

private theorem ref17_9_61 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 4, 8, 4, 8, 2, 2, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_61) (by decide)

private def wits17_9_62 : List ℕ :=
  [2, 20, 12, 10, 4, 8, 4, 2, 26, 4, 2, 4, 2, 4, 26, 16, 2, 2, 2, 4, 26, 26, 8, 2, 2,
   0x65080c25a9047c0e9731a22d, 2, 8, 2, 0x41180c54c18451d6873db22d, 26, 2, 2, 12, 4, 2, 2, 2, 4,
   10, 4, 4, 4, 26, 2, 2, 12, 4, 2, 18, 10, 26, 0x65080c252d047c0e9731a223, 8, 4, 4, 4]

private theorem ref17_9_62 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 4, 8, 4, 8, 2, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_62) (by decide)

private def wits17_9_63 : List ℕ :=
  [26, 4, 4, 4, 0x223a0ad838cc5808978d403f, 24, 2, 2, 4, 2, 4, 26, 4, 2, 2, 2]

private theorem ref17_9_63 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 8, 8, 1, 4, 2, 2, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_9_63) (by decide)

private def wits17_9_64 : List ℕ :=
  [16, 16, 4, 2, 4, 8, 24, 8, 4, 4, 24, 2, 2, 2, 16, 4, 2, 2, 2, 2]

private theorem ref17_9_64 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 8, 8, 1, 4, 2, 4, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_64) (by decide)

private def wits17_9_65 : List ℕ :=
  [2, 4, 6, 0x8d140261b94b2bd09600f0cf, 4, 2, 8]

private theorem ref17_9_65 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 8, 8, 1, 4, 2, 8, 2, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_65) (by decide)

private def wits17_9_66 : List ℕ :=
  [4, 2, 4, 4, 42, 4, 2, 2, 2, 18, 6, 2, 2, 0x1c928a0409c0a7b4c35b11257, 2, 18, 4, 12, 4, 4, 4, 4]

private theorem ref17_9_66 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 8, 8, 1, 4, 4, 8, 2, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_66) (by decide)

private def wits17_9_67 : List ℕ :=
  [24, 6, 16, 4, 14, 24, 0x50438ed0a48578d4b301910f, 12, 0xa971c6b6a02f11a0a230010f, 2, 2,
   0x6772c2d628047a608118a03f, 4, 6, 6, 6, 12, 4, 12, 24, 4, 0xc94358a708603c16f28480dd, 4, 4, 4,
   4, 8, 26, 4, 28, 4, 12]

private theorem ref17_9_67 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 8, 8, 2, 4, 1, 2, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_9_67) (by decide)

private def wits17_9_68 : List ℕ :=
  [8, 16, 6, 26, 24, 6, 12, 0xcf40c8e0a92d3816560a01f1, 2, 20, 2, 12, 16, 12, 24, 6]

private theorem ref17_9_68 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 8, 8, 2, 4, 1, 4, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_9_68) (by decide)

private def wits17_9_69 : List ℕ :=
  [8, 6, 0xe063c2d4188972e051a841a9, 2, 8, 2, 12, 16, 12]

private theorem ref17_9_69 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 8, 8, 2, 4, 1, 8, 2, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 0) (F3 := 3)
    (wits := wits17_9_69) (by decide)

private def wits17_9_70 : List ℕ :=
  [26, 8, 24, 26, 6, 26, 2, 0x1805a868819c46a4e20bcb12f, 2, 10, 2, 12, 10, 4, 4, 4, 2, 18, 26, 4,
   16, 2, 4, 4, 4, 26, 2, 2, 8, 2, 0x2982c6d3b0027a1ca218a117, 4, 2, 2]

private theorem ref17_9_70 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 8, 8, 2, 4, 2, 4, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_70) (by decide)

private def wits17_9_71 : List ℕ :=
  [2, 2, 0x16e189440c0cd020a7625e12f, 2, 0x41180c54c1843a90b73db22b, 2, 6,
   0xcf485021ba0021d855a9a195, 2, 0x2a5c062019cc79da9220a229, 2, 6]

private theorem ref17_9_71 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 8, 8, 2, 4, 2, 8, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_71) (by decide)

private def wits17_9_72 : List ℕ :=
  [0x8d2a1e05a9820a4ee80cc25f, 2, 2, 2, 2, 2, 0xcd1242473d05028f060d722d, 2, 10, 2, 6, 42, 2,
   0x283896a20d80315af4c1c957, 66, 2, 12, 36, 12, 18, 6, 16, 4, 2, 0xca3bd10488606356e284805d, 2,
   0x877304500de9819a80ad4811, 16, 0x1cb124e153c04835032999723, 52, 6, 2, 4, 2, 12, 2, 2, 2,
   0x93a04a28dac599ee8103117, 10, 2, 2, 2, 4, 4, 2, 2, 2, 2]

private theorem ref17_9_72 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 8, 8, 2, 4, 4, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_72) (by decide)

private def wits17_9_73 : List ℕ :=
  [10, 8, 12, 6, 26, 6, 8, 14, 8, 0xad4104f1994e3818958605b9, 10, 42, 6, 2, 24, 8,
   0x1874ba08534445bca33002259]

private theorem ref17_9_73 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 8, 8, 4, 4, 1, 2, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_73) (by decide)

private def wits17_9_74 : List ℕ :=
  [2, 2, 0xed19840441c92058a595e0e1, 4, 4, 6, 12, 2, 8, 24, 2, 4, 12, 12, 6, 4, 8, 8]

private theorem ref17_9_74 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 8, 8, 4, 4, 1, 8, 2, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 1) (F2 := 3) (F3 := 0)
    (wits := wits17_9_74) (by decide)

private def wits17_9_75 : List ℕ :=
  [4, 2, 6, 4, 8, 32, 6, 2, 4, 2, 2, 2, 16, 2, 2, 2, 16, 8, 18, 2]

private theorem ref17_9_75 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 8, 8, 4, 4, 2, 2, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_75) (by decide)

private def wits17_9_76 : List ℕ :=
  [8, 2, 2, 2, 2, 8, 2, 4, 8, 10, 2, 0xcd1aca47312f08a0a400e223, 8, 16, 2, 2, 2, 2, 12, 2, 8, 4,
   2, 2, 2, 4, 2, 2, 2, 4, 0x2200d077288f615266ae1083, 0xa3080c25a9047c127731a79f,
   0x22180a64c18451d0b73db79f, 2, 2]

private theorem ref17_9_76 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 8, 8, 4, 4, 2, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_76) (by decide)

private def wits17_9_77 : List ℕ :=
  [16, 2, 2, 16, 4, 4]

private theorem ref17_9_77 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 8, 8, 4, 8, 1, 2, 2, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_77) (by decide)

private def wits17_9_78 : List ℕ :=
  [8, 10, 2, 2, 8]

private theorem ref17_9_78 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 8, 8, 4, 8, 1, 4, 2, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_78) (by decide)

private def wits17_9_79 : List ℕ :=
  [4, 6, 2]

private theorem ref17_9_79 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 8, 8, 4, 8, 2, 2, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_79) (by decide)

private def wits17_9_80 : List ℕ :=
  [8, 16, 12, 10, 8, 4, 42, 6, 2, 26, 2, 4, 4, 2, 2, 2]

private theorem ref17_9_80 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 8, 8, 4, 8, 2, 4, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_80) (by decide)

private def wits17_9_81 : List ℕ :=
  []

private theorem ref17_9_81 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 1, 8, 2, 2, 4, 4, 1, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_9_81) (by decide)

private def wits17_9_82 : List ℕ :=
  [16, 2, 6, 10, 10, 6, 6, 2, 2, 2, 8, 2, 2]

private theorem ref17_9_82 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 1, 8, 2, 2, 4, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_9_82) (by decide)

private def wits17_9_83 : List ℕ :=
  [2]

private theorem ref17_9_83 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 1, 8, 2, 2, 8, 8, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_9_83) (by decide)

private def wits17_9_84 : List ℕ :=
  [26, 26, 4, 12, 10, 4]

private theorem ref17_9_84 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 1, 8, 2, 4, 2, 4, 1, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 1) (F3 := 2)
    (wits := wits17_9_84) (by decide)

private def wits17_9_85 : List ℕ :=
  [14, 14, 2, 2, 2, 2, 2, 26, 4, 2, 4, 2, 10, 10, 14]

private theorem ref17_9_85 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 1, 8, 2, 4, 2, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 1) (F3 := 2)
    (wits := wits17_9_85) (by decide)

private def wits17_9_86 : List ℕ :=
  [2, 14, 2, 26, 2, 2, 2, 10, 2]

private theorem ref17_9_86 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 1, 8, 2, 4, 4, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 1) (F3 := 2)
    (wits := wits17_9_86) (by decide)

private def wits17_9_87 : List ℕ :=
  [2, 2, 14, 2, 4, 22, 22, 2, 2]

private theorem ref17_9_87 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 1, 8, 2, 4, 8, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 1) (F3 := 2)
    (wits := wits17_9_87) (by decide)

private def wits17_9_88 : List ℕ :=
  [2, 2, 26, 2, 12, 2, 2, 14, 2]

private theorem ref17_9_88 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 1, 8, 2, 8, 2, 8, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 2) (F3 := 1)
    (wits := wits17_9_88) (by decide)

private def wits17_9_89 : List ℕ :=
  [2, 12, 2, 18, 2, 2, 2, 2]

private theorem ref17_9_89 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 1, 8, 2, 8, 4, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_9_89) (by decide)

private def wits17_9_90 : List ℕ :=
  [18, 12]

private theorem ref17_9_90 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 1, 8, 4, 4, 2, 2, 1, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_9_90) (by decide)

private def wits17_9_91 : List ℕ :=
  [18, 12, 26, 2, 26, 26, 2, 14, 2, 12, 2, 2]

private theorem ref17_9_91 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 1, 8, 4, 4, 2, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_9_91) (by decide)

private def wits17_9_92 : List ℕ :=
  [2]

private theorem ref17_9_92 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 1, 8, 4, 4, 8, 8, 1, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_9_92) (by decide)

private def wits17_9_93 : List ℕ :=
  [24, 2, 2, 2, 6, 22, 12, 2, 24, 2, 2, 2, 2, 8, 8, 2, 2, 2, 12, 20, 4, 2, 14, 14, 2, 2]

private theorem ref17_9_93 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 1, 8, 4, 8, 2, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_9_93) (by decide)

private def wits17_9_94 : List ℕ :=
  [8, 4, 2, 2]

private theorem ref17_9_94 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 1, 2, 4, 4, 1, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_94) (by decide)

private def wits17_9_95 : List ℕ :=
  [6, 26, 2, 2, 2, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 8, 8, 8, 2, 2, 2, 2]

private theorem ref17_9_95 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 1, 2, 4, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 2) (F3 := 1)
    (wits := wits17_9_95) (by decide)

private def wits17_9_96 : List ℕ :=
  [4, 2, 2, 2]

private theorem ref17_9_96 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 1, 2, 8, 8, 1, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_9_96) (by decide)

private def wits17_9_97 : List ℕ :=
  [2, 4, 4, 6, 2]

private theorem ref17_9_97 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 14, 2, 8, 1, 4, 2, 4, 1, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 2) (F3 := 1)
    (wits := wits17_9_97) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `9`, slice `1` (`[28, 98)`). -/
theorem ref17_S21_t9 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T9)
    (hpm : List.ofFn d.pm ∈ canonMs17T9S1) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, (canonMs17T9S1_length ▸ (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_9_28 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_9_29 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_9_30 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_9_31 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_9_32 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_9_33 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_9_34 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_9_35 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_9_36 d hem (Option.some.inj h).symm
  | 9, _, h => exact ref17_9_37 d hem (Option.some.inj h).symm
  | 10, _, h => exact ref17_9_38 d hem (Option.some.inj h).symm
  | 11, _, h => exact ref17_9_39 d hem (Option.some.inj h).symm
  | 12, _, h => exact ref17_9_40 d hem (Option.some.inj h).symm
  | 13, _, h => exact ref17_9_41 d hem (Option.some.inj h).symm
  | 14, _, h => exact ref17_9_42 d hem (Option.some.inj h).symm
  | 15, _, h => exact ref17_9_43 d hem (Option.some.inj h).symm
  | 16, _, h => exact ref17_9_44 d hem (Option.some.inj h).symm
  | 17, _, h => exact ref17_9_45 d hem (Option.some.inj h).symm
  | 18, _, h => exact ref17_9_46 d hem (Option.some.inj h).symm
  | 19, _, h => exact ref17_9_47 d hem (Option.some.inj h).symm
  | 20, _, h => exact ref17_9_48 d hem (Option.some.inj h).symm
  | 21, _, h => exact ref17_9_49 d hem (Option.some.inj h).symm
  | 22, _, h => exact ref17_9_50 d hem (Option.some.inj h).symm
  | 23, _, h => exact ref17_9_51 d hem (Option.some.inj h).symm
  | 24, _, h => exact ref17_9_52 d hem (Option.some.inj h).symm
  | 25, _, h => exact ref17_9_53 d hem (Option.some.inj h).symm
  | 26, _, h => exact ref17_9_54 d hem (Option.some.inj h).symm
  | 27, _, h => exact ref17_9_55 d hem (Option.some.inj h).symm
  | 28, _, h => exact ref17_9_56 d hem (Option.some.inj h).symm
  | 29, _, h => exact ref17_9_57 d hem (Option.some.inj h).symm
  | 30, _, h => exact ref17_9_58 d hem (Option.some.inj h).symm
  | 31, _, h => exact ref17_9_59 d hem (Option.some.inj h).symm
  | 32, _, h => exact ref17_9_60 d hem (Option.some.inj h).symm
  | 33, _, h => exact ref17_9_61 d hem (Option.some.inj h).symm
  | 34, _, h => exact ref17_9_62 d hem (Option.some.inj h).symm
  | 35, _, h => exact ref17_9_63 d hem (Option.some.inj h).symm
  | 36, _, h => exact ref17_9_64 d hem (Option.some.inj h).symm
  | 37, _, h => exact ref17_9_65 d hem (Option.some.inj h).symm
  | 38, _, h => exact ref17_9_66 d hem (Option.some.inj h).symm
  | 39, _, h => exact ref17_9_67 d hem (Option.some.inj h).symm
  | 40, _, h => exact ref17_9_68 d hem (Option.some.inj h).symm
  | 41, _, h => exact ref17_9_69 d hem (Option.some.inj h).symm
  | 42, _, h => exact ref17_9_70 d hem (Option.some.inj h).symm
  | 43, _, h => exact ref17_9_71 d hem (Option.some.inj h).symm
  | 44, _, h => exact ref17_9_72 d hem (Option.some.inj h).symm
  | 45, _, h => exact ref17_9_73 d hem (Option.some.inj h).symm
  | 46, _, h => exact ref17_9_74 d hem (Option.some.inj h).symm
  | 47, _, h => exact ref17_9_75 d hem (Option.some.inj h).symm
  | 48, _, h => exact ref17_9_76 d hem (Option.some.inj h).symm
  | 49, _, h => exact ref17_9_77 d hem (Option.some.inj h).symm
  | 50, _, h => exact ref17_9_78 d hem (Option.some.inj h).symm
  | 51, _, h => exact ref17_9_79 d hem (Option.some.inj h).symm
  | 52, _, h => exact ref17_9_80 d hem (Option.some.inj h).symm
  | 53, _, h => exact ref17_9_81 d hem (Option.some.inj h).symm
  | 54, _, h => exact ref17_9_82 d hem (Option.some.inj h).symm
  | 55, _, h => exact ref17_9_83 d hem (Option.some.inj h).symm
  | 56, _, h => exact ref17_9_84 d hem (Option.some.inj h).symm
  | 57, _, h => exact ref17_9_85 d hem (Option.some.inj h).symm
  | 58, _, h => exact ref17_9_86 d hem (Option.some.inj h).symm
  | 59, _, h => exact ref17_9_87 d hem (Option.some.inj h).symm
  | 60, _, h => exact ref17_9_88 d hem (Option.some.inj h).symm
  | 61, _, h => exact ref17_9_89 d hem (Option.some.inj h).symm
  | 62, _, h => exact ref17_9_90 d hem (Option.some.inj h).symm
  | 63, _, h => exact ref17_9_91 d hem (Option.some.inj h).symm
  | 64, _, h => exact ref17_9_92 d hem (Option.some.inj h).symm
  | 65, _, h => exact ref17_9_93 d hem (Option.some.inj h).symm
  | 66, _, h => exact ref17_9_94 d hem (Option.some.inj h).symm
  | 67, _, h => exact ref17_9_95 d hem (Option.some.inj h).symm
  | 68, _, h => exact ref17_9_96 d hem (Option.some.inj h).symm
  | 69, _, h => exact ref17_9_97 d hem (Option.some.inj h).symm
  | _ + 70, hk, _ => omega

end

end PaperLib.PointConfiguration
