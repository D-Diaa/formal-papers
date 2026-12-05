module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweDecomp
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M4

import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweSound

/-!
# Bokowski–Schewe `(17_4)` Stage-3 Refutation Shard `S20`

Leaf-witnessed Stage-3 backtrack refutations (`checkM17` / `checkM17Mask`) for `(17_4)`.
-/

namespace PaperLib.PointConfiguration

public section

private def wits17_8_124 : List ℕ :=
  [14, 2, 54, 0x223a0ae82ccc0288d78d21b1, 32, 38, 0x10708964194c0641aa4b9e069]

private theorem ref17_8_124 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 12, 2, 8, 1, 8, 2, 4, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_8_124) (by decide)

private def wits17_8_125 : List ℕ :=
  [4, 8, 14, 30, 6, 8, 16, 0x143491862b5c11016f440e1b1, 14, 14, 4, 14]

private theorem ref17_8_125 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 12, 2, 8, 4, 8, 1, 2, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_8_125) (by decide)

private def wits17_8_126 : List ℕ :=
  [6, 2, 0x16d19890531e2095c03a50071, 0x2963a071a8af410cd5880073, 6, 6, 28,
   0x495b607228cf4146e6040081, 26, 0x107104095158b341c41b5e6c7]

private theorem ref17_8_126 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 12, 2, 8, 4, 8, 2, 8, 1, 1, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_8_126) (by decide)

private def wits17_8_127 : List ℕ :=
  [36, 30, 6, 28, 4, 6, 12, 0xc381c2d4a00a7308b13ca89f, 26, 54, 0xe38180d5902a7250c13ca423]

private theorem ref17_8_127 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 12, 2, 8, 8, 8, 1, 2, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_8_127) (by decide)

private def wits17_8_128 : List ℕ :=
  [2, 6, 2, 0x1901a1c4029a90ace2315e145, 8, 0x2022a9c1335690306f39110a1,
   0x10708809519855c1c323da1e7]

private theorem ref17_8_128 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 12, 2, 8, 8, 8, 2, 4, 1, 1, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_8_128) (by decide)

private def wits17_8_129 : List ℕ :=
  [0x14448cc05b9e1415903b44121, 46, 0x1a429dc64ad431010183d84bf, 42, 28]

private theorem ref17_8_129 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 12, 4, 8, 8, 8, 1, 2, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_8_129) (by decide)

private def wits17_8_130 : List ℕ :=
  [6, 26, 28, 26, 0x1ee0904a59d1028cc0625b129]

private theorem ref17_8_130 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 6, 12, 4, 8, 8, 8, 2, 2, 1, 1, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_8_130) (by decide)

private def wits17_8_131 : List ℕ :=
  [10, 16, 0x1e5600686a8f0089262396929, 4, 2, 4, 16, 0x1ec28068686075092432dc929, 10, 2]

private theorem ref17_8_131 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 10, 12, 1, 8, 2, 4, 2, 4, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_8_131) (by decide)

private def wits17_8_132 : List ℕ :=
  [10, 10, 4, 4]

private theorem ref17_8_132 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 10, 12, 1, 8, 2, 4, 2, 8, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_8_132) (by decide)

private def wits17_8_133 : List ℕ :=
  [12, 28, 28, 18]

private theorem ref17_8_133 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 10, 12, 1, 8, 4, 4, 2, 2, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_8_133) (by decide)

private def wits17_8_134 : List ℕ :=
  [4, 0x4141ca063a0a22ccf4b46077, 18, 28, 10, 0x1ac115c9505e8300e41ae0121]

private theorem ref17_8_134 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 10, 12, 1, 8, 4, 4, 2, 8, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_8_134) (by decide)

private def wits17_8_135 : List ℕ :=
  [0x1cb1892568606501043b1e18f, 28, 0x16e10d21815a04194461de18f, 26]

private theorem ref17_8_135 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 10, 12, 2, 8, 1, 4, 2, 8, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 1) (F3 := 3)
    (wits := wits17_8_135) (by decide)

private def wits17_8_136 : List ℕ :=
  [48, 32, 44, 28]

private theorem ref17_8_136 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 10, 12, 2, 8, 4, 4, 2, 8, 1, 1, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_8_136) (by decide)

private def wits17_8_137 : List ℕ :=
  [44, 0x10710403230cb2c1e9539a8b3, 32, 30, 30, 26, 28, 26, 4, 26, 32, 28]

private theorem ref17_8_137 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 10, 12, 2, 8, 4, 8, 1, 2, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_8_137) (by decide)

private def wits17_8_138 : List ℕ :=
  [6, 0x18768de882424328ab0384047, 0x18d38df0410c90a8a0589c047]

private theorem ref17_8_138 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 10, 12, 8, 8, 4, 4, 2, 2, 1, 1, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_8_138) (by decide)

private def wits17_8_139 : List ℕ :=
  []

private theorem ref17_8_139 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 12, 10, 1, 8, 2, 2, 4, 4, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_139) (by decide)

private def wits17_8_140 : List ℕ :=
  [0x1003a4ad0b1c258d4483cd181, 6, 10, 0x1c540df0698e4101814ad51c9, 6]

private theorem ref17_8_140 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 12, 10, 1, 8, 2, 2, 4, 8, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_8_140) (by decide)

private def wits17_8_141 : List ℕ :=
  [12, 2, 10, 2, 4, 12, 6, 2, 2, 2, 6, 4, 18, 4, 4, 2, 8, 4, 4, 18]

private theorem ref17_8_141 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 12, 10, 1, 8, 2, 4, 2, 4, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_8_141) (by decide)

private def wits17_8_142 : List ℕ :=
  [10, 4, 2, 0x4a2c0803a5c15b46c7a0c1a7, 8, 4, 4, 2, 2]

private theorem ref17_8_142 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 12, 10, 1, 8, 2, 4, 2, 8, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_8_142) (by decide)

private def wits17_8_143 : List ℕ :=
  [10, 12, 14, 14]

private theorem ref17_8_143 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 12, 10, 1, 8, 2, 4, 4, 8, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_8_143) (by decide)

private def wits17_8_144 : List ℕ :=
  []

private theorem ref17_8_144 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 12, 10, 1, 8, 4, 4, 2, 8, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 3) (F3 := 1)
    (wits := wits17_8_144) (by decide)

private def wits17_8_145 : List ℕ :=
  [2, 2, 0x68639ea0b4a9388cb81001f3, 2, 2, 6, 0x8d59d801c04a7b9050a4c167, 18, 10]

private theorem ref17_8_145 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 12, 10, 2, 8, 1, 2, 4, 8, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_8_145) (by decide)

private def wits17_8_146 : List ℕ :=
  [2, 2, 4, 4, 4, 28, 4, 2]

private theorem ref17_8_146 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 12, 10, 2, 8, 1, 4, 2, 8, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_8_146) (by decide)

private def wits17_8_147 : List ℕ :=
  [2, 4, 18, 18, 4, 4, 2, 4, 4, 2, 10, 4, 2, 2, 12, 12, 12, 18, 16, 18]

private theorem ref17_8_147 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 12, 10, 2, 8, 1, 4, 4, 8, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_8_147) (by decide)

private def wits17_8_148 : List ℕ :=
  [8, 20, 30, 36, 30, 40, 2, 2]

private theorem ref17_8_148 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 12, 10, 2, 8, 1, 8, 2, 4, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_8_148) (by decide)

private def wits17_8_149 : List ℕ :=
  [8, 10, 6, 8]

private theorem ref17_8_149 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 12, 10, 2, 8, 1, 8, 4, 4, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_8_149) (by decide)

private def wits17_8_150 : List ℕ :=
  [4, 2, 14, 6, 4, 8, 4, 10]

private theorem ref17_8_150 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 12, 10, 2, 8, 2, 4, 1, 8, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_8_150) (by decide)

private def wits17_8_151 : List ℕ :=
  [2, 2, 4, 4, 4, 4, 6, 6, 2, 2, 2, 6, 4, 6, 6]

private theorem ref17_8_151 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 12, 10, 2, 8, 2, 4, 4, 8, 1, 1, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_8_151) (by decide)

private def wits17_8_152 : List ℕ :=
  [8, 2, 26]

private theorem ref17_8_152 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 12, 10, 2, 8, 2, 8, 4, 4, 1, 1, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 1) (F3 := 3)
    (wits := wits17_8_152) (by decide)

private def wits17_8_153 : List ℕ :=
  [2, 4, 4, 2]

private theorem ref17_8_153 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 12, 10, 2, 8, 4, 4, 2, 8, 1, 1, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_8_153) (by decide)

private def wits17_8_154 : List ℕ :=
  [4, 0x101388c05b9e321590535288f, 2, 2, 2, 4, 10, 12, 12, 2, 12, 2, 12, 4, 8, 4, 8, 8, 10, 4]

private theorem ref17_8_154 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 12, 10, 2, 8, 4, 8, 1, 4, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_8_154) (by decide)

private def wits17_8_155 : List ℕ :=
  [2, 4, 2, 2, 2, 4, 6, 18]

private theorem ref17_8_155 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 12, 10, 2, 8, 4, 8, 2, 4, 1, 1, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_8_155) (by decide)

private def wits17_8_156 : List ℕ :=
  []

private theorem ref17_8_156 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 12, 10, 8, 8, 2, 2, 4, 4, 1, 1, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_8_156) (by decide)

private def wits17_8_157 : List ℕ :=
  [2, 2, 4, 4, 8, 2, 6, 2, 6, 26, 10, 26, 24, 4, 8, 4, 4, 2, 8]

private theorem ref17_8_157 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 5, 12, 10, 8, 8, 2, 4, 2, 4, 1, 1, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_8_157) (by decide)

private def wits17_8_158 : List ℕ :=
  []

private theorem ref17_8_158 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 12, 12, 3, 1, 1, 2, 2, 4, 4, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_8_158) (by decide)

private def wits17_8_159 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_8_159 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 12, 12, 3, 1, 1, 2, 2, 4, 8, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_8_159) (by decide)

private def wits17_8_160 : List ℕ :=
  [12]

private theorem ref17_8_160 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 12, 12, 3, 1, 1, 2, 4, 2, 4, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_8_160) (by decide)

private def wits17_8_161 : List ℕ :=
  [2, 18]

private theorem ref17_8_161 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 12, 12, 3, 1, 1, 2, 4, 2, 8, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_8_161) (by decide)

private def wits17_8_162 : List ℕ :=
  [2, 2, 2, 2, 2, 50, 2, 2, 2, 2]

private theorem ref17_8_162 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 12, 12, 3, 1, 1, 2, 4, 4, 8, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_8_162) (by decide)

private def wits17_8_163 : List ℕ :=
  [2, 2, 36, 10, 2]

private theorem ref17_8_163 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 12, 12, 3, 1, 1, 2, 4, 8, 8, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_8_163) (by decide)

private def wits17_8_164 : List ℕ :=
  [2, 2]

private theorem ref17_8_164 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 12, 12, 3, 1, 1, 4, 4, 8, 8, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_8_164) (by decide)

private def wits17_8_165 : List ℕ :=
  []

private theorem ref17_8_165 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 12, 12, 3, 1, 1, 4, 8, 2, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_8_165) (by decide)

private def wits17_8_166 : List ℕ :=
  [46, 2, 2, 28, 2, 2, 16, 2, 2, 2]

private theorem ref17_8_166 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 12, 12, 3, 1, 1, 4, 8, 2, 4, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_8_166) (by decide)

private def wits17_8_167 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_8_167 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 12, 12, 3, 1, 1, 4, 8, 4, 8, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_8_167) (by decide)

private def wits17_8_168 : List ℕ :=
  [2, 4, 2, 4, 2, 2, 2, 2, 2, 8, 2, 8, 2, 8, 2, 8, 2, 8, 2, 8, 2, 4, 2, 2, 2, 4, 2, 2, 2, 8, 2, 8]

private theorem ref17_8_168 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 12, 12, 3, 1, 2, 1, 2, 4, 8, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_8_168) (by decide)

private def wits17_8_169 : List ℕ :=
  [4, 4, 2, 4, 2, 2, 4, 4, 14]

private theorem ref17_8_169 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 12, 12, 3, 1, 2, 1, 4, 2, 8, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_8_169) (by decide)

private def wits17_8_170 : List ℕ :=
  [4, 18, 28, 4, 2, 26, 2, 2, 4, 2, 12, 2, 6, 2, 2, 2, 2]

private theorem ref17_8_170 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 12, 12, 3, 1, 2, 1, 4, 4, 8, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_8_170) (by decide)

private def wits17_8_171 : List ℕ :=
  [14, 18, 16, 16, 26, 26, 26, 26, 26, 26, 14, 26, 26, 14, 26, 26, 26, 26, 14, 14, 18, 14, 26,
   26, 26, 26, 26, 26, 14, 2, 26, 26, 26, 4, 2, 2, 2, 2, 2, 14, 18, 14, 14, 4, 2, 4, 2, 2, 2, 2,
   14, 2, 2, 14, 2, 6, 2, 14, 16, 4, 4, 6, 14, 16, 16, 14, 18, 2, 2, 2, 4, 14, 2, 2, 2, 4, 2, 26,
   14, 26, 26, 26, 26, 26, 26, 2, 2, 2, 2, 2, 26, 26, 2, 4, 6, 14, 2, 16, 2, 4, 6, 14, 4, 14]

private theorem ref17_8_171 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 12, 12, 3, 1, 2, 4, 8, 4, 8, 1, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_8_171) (by decide)

private def wits17_8_172 : List ℕ :=
  [4, 2, 2, 0x1054b4ea7418f19801590408f, 2, 2, 2, 0x43539ab2b08801c267c12091, 2, 2, 2, 6, 2, 2,
   10, 10, 0xa86a4e603c70629c222c208f, 8, 8, 8, 0x62729a70a00c22ca983cc091, 8, 2, 4, 2, 2, 4, 4,
   2, 2, 8, 8, 2, 2, 8, 8, 4, 4]

private theorem ref17_8_172 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 12, 12, 3, 1, 4, 1, 4, 2, 8, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_8_172) (by decide)

private def wits17_8_173 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 8, 10, 2, 2, 2, 2, 4]

private theorem ref17_8_173 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 12, 12, 3, 1, 4, 1, 8, 2, 4, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_8_173) (by decide)

private def wits17_8_174 : List ℕ :=
  [4, 18, 6, 24, 10, 24, 10, 18, 2, 2, 2, 4, 4, 10, 4, 8, 2, 2, 2, 4, 2, 2, 2, 4, 4, 2, 4]

private theorem ref17_8_174 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 12, 12, 3, 1, 4, 1, 8, 2, 8, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_8_174) (by decide)

private def wits17_8_175 : List ℕ :=
  [2, 2, 2, 2, 6, 14, 14, 8, 8, 14, 14, 4, 4, 2, 12, 2, 12, 6]

private theorem ref17_8_175 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 12, 12, 3, 1, 4, 2, 4, 1, 8, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_8_175) (by decide)

private def wits17_8_176 : List ℕ :=
  [2, 2, 14, 28, 2, 2, 8, 6, 8, 6, 14, 2, 14, 2, 14, 2, 2, 4, 4, 26, 2, 2, 2, 2, 2, 26, 4, 4, 4,
   2, 28, 8, 4, 4, 28, 4, 10, 2, 2, 26]

private theorem ref17_8_176 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 12, 12, 3, 1, 4, 2, 4, 2, 8, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_8_176) (by decide)

private def wits17_8_177 : List ℕ :=
  [28, 26, 26, 26, 28, 2, 4, 28, 26, 26, 26, 28, 28, 28, 26, 26, 26, 26, 2, 26, 26, 4, 26, 26,
   26, 26, 26, 26, 26, 26, 26, 26, 2, 16, 2, 26, 4, 14, 4, 14, 28, 4, 10, 16, 28, 8, 2]

private theorem ref17_8_177 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 12, 12, 3, 1, 4, 2, 8, 2, 8, 1, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_8_177) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `8`, slice `2` (`[124, 178)`). -/
theorem ref17_S20_t8 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T8)
    (hpm : List.ofFn d.pm ∈ canonMs17T8S2) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, (canonMs17T8S2_length ▸ (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_8_124 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_8_125 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_8_126 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_8_127 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_8_128 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_8_129 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_8_130 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_8_131 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_8_132 d hem (Option.some.inj h).symm
  | 9, _, h => exact ref17_8_133 d hem (Option.some.inj h).symm
  | 10, _, h => exact ref17_8_134 d hem (Option.some.inj h).symm
  | 11, _, h => exact ref17_8_135 d hem (Option.some.inj h).symm
  | 12, _, h => exact ref17_8_136 d hem (Option.some.inj h).symm
  | 13, _, h => exact ref17_8_137 d hem (Option.some.inj h).symm
  | 14, _, h => exact ref17_8_138 d hem (Option.some.inj h).symm
  | 15, _, h => exact ref17_8_139 d hem (Option.some.inj h).symm
  | 16, _, h => exact ref17_8_140 d hem (Option.some.inj h).symm
  | 17, _, h => exact ref17_8_141 d hem (Option.some.inj h).symm
  | 18, _, h => exact ref17_8_142 d hem (Option.some.inj h).symm
  | 19, _, h => exact ref17_8_143 d hem (Option.some.inj h).symm
  | 20, _, h => exact ref17_8_144 d hem (Option.some.inj h).symm
  | 21, _, h => exact ref17_8_145 d hem (Option.some.inj h).symm
  | 22, _, h => exact ref17_8_146 d hem (Option.some.inj h).symm
  | 23, _, h => exact ref17_8_147 d hem (Option.some.inj h).symm
  | 24, _, h => exact ref17_8_148 d hem (Option.some.inj h).symm
  | 25, _, h => exact ref17_8_149 d hem (Option.some.inj h).symm
  | 26, _, h => exact ref17_8_150 d hem (Option.some.inj h).symm
  | 27, _, h => exact ref17_8_151 d hem (Option.some.inj h).symm
  | 28, _, h => exact ref17_8_152 d hem (Option.some.inj h).symm
  | 29, _, h => exact ref17_8_153 d hem (Option.some.inj h).symm
  | 30, _, h => exact ref17_8_154 d hem (Option.some.inj h).symm
  | 31, _, h => exact ref17_8_155 d hem (Option.some.inj h).symm
  | 32, _, h => exact ref17_8_156 d hem (Option.some.inj h).symm
  | 33, _, h => exact ref17_8_157 d hem (Option.some.inj h).symm
  | 34, _, h => exact ref17_8_158 d hem (Option.some.inj h).symm
  | 35, _, h => exact ref17_8_159 d hem (Option.some.inj h).symm
  | 36, _, h => exact ref17_8_160 d hem (Option.some.inj h).symm
  | 37, _, h => exact ref17_8_161 d hem (Option.some.inj h).symm
  | 38, _, h => exact ref17_8_162 d hem (Option.some.inj h).symm
  | 39, _, h => exact ref17_8_163 d hem (Option.some.inj h).symm
  | 40, _, h => exact ref17_8_164 d hem (Option.some.inj h).symm
  | 41, _, h => exact ref17_8_165 d hem (Option.some.inj h).symm
  | 42, _, h => exact ref17_8_166 d hem (Option.some.inj h).symm
  | 43, _, h => exact ref17_8_167 d hem (Option.some.inj h).symm
  | 44, _, h => exact ref17_8_168 d hem (Option.some.inj h).symm
  | 45, _, h => exact ref17_8_169 d hem (Option.some.inj h).symm
  | 46, _, h => exact ref17_8_170 d hem (Option.some.inj h).symm
  | 47, _, h => exact ref17_8_171 d hem (Option.some.inj h).symm
  | 48, _, h => exact ref17_8_172 d hem (Option.some.inj h).symm
  | 49, _, h => exact ref17_8_173 d hem (Option.some.inj h).symm
  | 50, _, h => exact ref17_8_174 d hem (Option.some.inj h).symm
  | 51, _, h => exact ref17_8_175 d hem (Option.some.inj h).symm
  | 52, _, h => exact ref17_8_176 d hem (Option.some.inj h).symm
  | 53, _, h => exact ref17_8_177 d hem (Option.some.inj h).symm
  | _ + 54, hk, _ => omega

private def wits17_9_0 : List ℕ :=
  [0x12a190020a0a65b1d03bda149, 0xf4288e19da9585823160597, 50, 40, 4,
   0x12f115061c0246b9803ad5823, 40, 10, 6, 4, 0x12f2890680dae091803a97823,
   0x12a20c024056c299d03b5e149, 0xf5208e38d616a582340a597, 4, 40, 10, 46, 40, 6, 10]

private theorem ref17_9_0 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 3, 7, 4, 8, 1, 8, 2, 8, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_9_0) (by decide)

private def wits17_9_1 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 12, 10, 2, 26, 0x10979890608015396d28ce823, 18, 52, 26, 10, 12, 10, 12,
   0xa021988804ed5886f72930b7, 0x850186b43c2c3a8496c1d219, 0x4a6390d3257079061380a0a5, 6, 2, 26,
   0x10209cd07340b615237a882f3, 6, 24, 4, 2, 2, 0x1a7199622c08e0a40a621e17f, 52, 26, 10, 12, 4,
   4, 12, 10, 8, 36, 40, 8, 24, 2, 12, 0x107088c91900c2ae0e53da0a7, 12,
   0x1e748022814ca2386b6350645, 24, 0xc0290417b0ed5a130728705f, 16, 0xe808809190a662df0535c507,
   26, 24, 0x10710403225653320f539a28d, 14, 14, 4, 2, 8, 0xa3004c912df04114773581af, 8,
   0x16479d2c808015390d28cc17d, 0xe808803510a662dd04bda0b3, 50, 0xb3c0cc0bd236a1c2228a269, 24,
   32, 14, 14, 0x123228ae6c0cc02c48784e0f7, 26, 40, 0xf5206e21d826a5612c0c05f,
   0x1847954668c280416e38928c7, 6, 26]

private theorem ref17_9_1 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 3, 7, 4, 8, 1, 8, 4, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_9_1) (by decide)

private def w17_9_2_p0 : List ℕ :=
  [26, 0x107088032258b3160f539a289, 10, 12, 10, 26, 14, 4, 2, 2, 2, 2, 2, 2, 26, 10, 26, 10, 10,
   40, 26, 0xa30812459c4c83cc86a9c139, 8, 26, 4, 26, 24, 14, 6, 26, 4, 4, 2, 52, 14, 26,
   0x10710403490c562e0f535c289, 8, 26, 8, 8, 16, 8, 8, 8, 10, 4, 6, 4, 26,
   0xb7a02c141a7511c519927e5, 8, 26, 8, 8, 26, 2, 40, 4, 4, 4, 26, 26, 0xb43c2c8094469dc51a4c7e5,
   26, 2, 2, 2, 26, 8, 26, 26, 2, 2, 0xa3005243ae0f130c86b94139, 2, 24, 26, 26, 54, 12, 10, 16,
   16, 26, 8]

private theorem chk17_9_2_p0 :
    checkM17Mask cat17 em17T9 [3, 3, 7, 4, 8, 4, 8, 4, 8, 1, 2, 8, 0]
      3 2 0 1 8388607 w17_9_2_p0 = true := by decide

private def w17_9_2_p1 : List ℕ :=
  [14, 8, 8, 8, 10, 8, 4, 4, 6, 26, 26, 8, 0x107104034918b3160f539a289, 8, 26, 40, 4, 26, 4, 4,
   24, 26, 26, 54, 12, 10, 14, 14, 26, 26, 26, 8, 2, 2, 0xa3005243ac4c83cc86a9c139, 2,
   0x10708803224c562e0f535c289, 26, 2, 2, 2, 2, 4, 16, 2, 2, 10, 26, 10, 12,
   0xb43c2c809a7511c519927e5, 26, 2, 2, 2, 26, 8, 40, 26, 10, 26, 10, 10, 8, 26, 2,
   0xb7a02c1414469dc51a4c7e5, 8, 26, 8, 0xa30812459e0f130c86b94139, 26, 8, 24, 2, 52, 16, 6, 16,
   26, 26, 4, 26, 4, 4, 26]

private theorem chk17_9_2_p1 :
    checkM17Mask cat17 em17T9 [3, 3, 7, 4, 8, 4, 8, 4, 8, 1, 2, 8, 0]
      3 2 0 1 260046848 w17_9_2_p1 = true := by decide

private theorem ref17_9_2 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 3, 7, 4, 8, 4, 8, 4, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d := by
  refine not_decompGood_of_checkM17Split cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (parts := [
      (8388607, w17_9_2_p0),
      (260046848, w17_9_2_p1)
    ]) (by decide) (by decide) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | hp
  · exact chk17_9_2_p0
  subst hp; exact chk17_9_2_p1

private def wits17_9_3 : List ℕ :=
  [6, 12]

private theorem ref17_9_3 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 3, 13, 4, 8, 1, 2, 4, 4, 2, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_3) (by decide)

private def wits17_9_4 : List ℕ :=
  [4, 24, 6, 4, 14, 42, 26, 4, 4, 4, 32, 2, 6, 2, 6, 4, 8, 4, 6, 26, 40, 6, 4, 2, 8, 6, 2, 18, 2,
   16, 6, 2, 6, 2, 4, 32, 2, 2]

private theorem ref17_9_4 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 3, 13, 4, 8, 1, 2, 4, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_4) (by decide)

private def wits17_9_5 : List ℕ :=
  [6, 26, 6, 12, 8, 8, 4, 2, 6, 6]

private theorem ref17_9_5 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 3, 13, 4, 8, 1, 4, 2, 4, 2, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_5) (by decide)

private def wits17_9_6 : List ℕ :=
  [2, 8, 2, 26, 6, 6, 6, 6, 4, 2, 8, 8, 2, 8, 2, 6, 4, 2, 2, 8, 2, 6, 6, 6]

private theorem ref17_9_6 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 3, 13, 4, 8, 1, 4, 2, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_9_6) (by decide)

private def wits17_9_7 : List ℕ :=
  [4, 4, 26, 12, 4, 26, 4, 8, 4, 26, 26, 18, 2, 4, 6, 2, 6, 2, 10, 2, 2, 2, 2, 2, 2, 6, 24]

private theorem ref17_9_7 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 3, 13, 4, 8, 1, 4, 4, 8, 2, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_7) (by decide)

private def wits17_9_8 : List ℕ :=
  [4, 2, 8, 4, 4, 6, 10, 6]

private theorem ref17_9_8 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 3, 13, 4, 8, 1, 4, 8, 8, 2, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_8) (by decide)

private def wits17_9_9 : List ℕ :=
  [4, 4, 16, 8, 2, 2, 26, 4, 4, 12, 2, 6, 6, 2, 8, 4, 24, 4, 2, 2, 6, 2, 2, 26, 10, 2, 8, 6, 2,
   2, 8, 6, 2, 2, 10, 26, 2, 4, 4, 2, 4, 10, 40, 8, 26, 8, 2, 4, 2, 6, 6]

private theorem ref17_9_9 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 3, 13, 4, 8, 2, 4, 4, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_9_9) (by decide)

private def wits17_9_10 : List ℕ :=
  [2, 2, 4, 6, 6, 2, 6, 6, 4, 0x1a43b110498035bc4e0954267, 4, 8, 4, 8, 4, 6, 6, 6, 4, 2, 6, 2]

private theorem ref17_9_10 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 3, 13, 4, 8, 2, 4, 8, 8, 1, 2, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_9_10) (by decide)

private def wits17_9_11 : List ℕ :=
  [2, 4, 4, 2]

private theorem ref17_9_11 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 3, 13, 4, 8, 4, 4, 8, 8, 1, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_11) (by decide)

private def wits17_9_12 : List ℕ :=
  [4, 2, 2, 8, 8, 4, 4, 4, 4, 2, 4, 4, 4, 2, 2, 0x10710569190c50320e535e9b3, 2, 2,
   0xe81056919180299d053da9b3, 0x107105691900c3160e53da9b3, 2, 8, 8, 2, 2, 2, 2,
   0xe810563490a6601d0535e9b3]

private theorem ref17_9_12 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 3, 13, 4, 8, 4, 8, 4, 8, 1, 2, 2, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_12) (by decide)

private def wits17_9_13 : List ℕ :=
  [0x169435ea71d90110a33040067, 0x1c6220e3140ad0a80962de01b, 0x12520c013b20d4184b7b9401d,
   0x2b53d0e60cc04c1a7110a1fd, 8, 2, 2, 10, 52, 14, 0x124194e162a0d020467b96143,
   0x495b48a43a0c79ca03046033, 66, 0x8763448539eb824a030c29e5, 10, 26,
   0x4a6b0c97a20728dc402c203d, 0x1a341c86808ab03c2a639200d, 10, 0x687302b540467a5a5010e051,
   0x1a2495007a82b23866640e125]

private theorem ref17_9_13 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 7, 1, 8, 2, 8, 2, 8, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_9_13) (by decide)

private def wits17_9_14 : List ℕ :=
  [0x123228ce8340b6144179d044b, 0x1232280e6c0a662c477a02255, 56, 8, 2, 2, 26,
   0x1241a80e8358b298477850255, 2, 6, 46, 2, 2, 0x1241a8ce6c18502c417a0e44b, 6, 26, 56, 50, 12,
   2, 8, 34, 8, 2, 2, 0xd06356e794e9510224007051, 14, 0xcc8356e2bd443a42240c1051,
   0x170025e61b4226288541dc0d5, 14, 2, 0x160825e668d8a08885438e0d5, 2, 36, 2, 2]

private theorem ref17_9_14 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 7, 1, 8, 2, 8, 4, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_9_14) (by decide)

private def wits17_9_15 : List ℕ :=
  [16, 0xa3081043b0c983c4a6adc273, 42, 8, 0xa11810461e0f3244a6b96273,
   0x1241a80d7b8cb2b1078044787, 0xa3004ec128887c0c972da1bd, 10, 0x1232280d73cac32d078082787, 26,
   42, 14, 26, 0xa0184ec509f0220c973561bd, 4, 0x8601441640ee5a0696a9f207, 14, 4, 32, 8, 34, 12,
   54, 8, 14, 10, 2, 2, 4, 2, 2, 8, 0x8031441831683b8696bd5207, 10, 10, 4, 2, 52, 2, 2, 14, 32,
   12, 2, 36, 2, 8, 8, 8, 2]

private theorem ref17_9_15 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 7, 1, 8, 4, 8, 2, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_9_15) (by decide)

private def wits17_9_16 : List ℕ :=
  [2, 0x146438826ad8f81c234940033, 0x12a190a20a00c32dcf3c1a6c3, 2, 26,
   0x1e81a9a76060e0192b208b033, 2, 8, 0xa1180476120f3292b7350321, 10, 0xa7a08d3952172d82340683d,
   0xa5b06d4920679dc1120b247, 10, 2, 0x1a619e01624880284e7956233, 0x1a7199205404e0b088595e889,
   0x2f62a0928ce06a1cb208c143, 0x1c260d017a926040855b4e1fd, 0x12a20d624040c299cd3c1e0bf, 4,
   0xd019d0a601a44882e5bcb033, 0x1c1591066a8451c00963ce981, 2, 2, 0x165140276980f4918e52063eb]

private theorem ref17_9_16 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 7, 2, 8, 1, 8, 2, 8, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_9_16) (by decide)

private def wits17_9_17 : List ℕ :=
  [10, 0x4b728c5185e84c1a4030e273, 12, 12, 46, 26, 0x10111c106b8ac32d2a79063eb, 66, 46, 50, 6,
   26, 4, 26, 6, 46, 26, 0x18f09d06138a40416d48d4019, 0x10209cb0734cb0308a78d2067, 26, 10, 8,
   0x6d5aa08094e0725ec110c021, 4, 14, 0x4d4ad8f29c6171150301000d, 4, 4, 66, 26, 46, 26, 16,
   0xa5b03021de5721a21a4d241, 2, 4, 4, 4, 0x14920c0609cb07b44c5b910d5, 2,
   0x10a0418b139e120ccd49ca9ab, 10, 4, 4, 2, 2]

private theorem ref17_9_17 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 7, 2, 8, 1, 8, 4, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_17) (by decide)

private def wits17_9_18 : List ℕ :=
  [46, 46, 46, 8, 50, 0x1e7308281920d0292e6157095, 0x14920c01121862add03b5e3a5,
   0x1071040322966615d04b5e035, 46, 4, 0xa62c6e4120679da1124b6e7, 4, 2, 4, 14, 10,
   0x6c4394d395e15c04449808f7, 0x10f5b54c3c02372485100d1fd, 12, 6]

private theorem ref17_9_18 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 7, 2, 8, 2, 8, 1, 8, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_9_18) (by decide)

private def wits17_9_19 : List ℕ :=
  [0xb4bd4e311a72859040c401b, 8, 4, 0x10238410734cb614697a88095, 8, 4, 6, 26, 4, 26, 2, 26, 18,
   8, 6, 52, 0x6a4100b29cd073da20a59067, 0x8d5a127340a1709ea181897d, 0x1207ac876994e0a2032b04021,
   0x4e5aa09290c06a1ec184e01d, 50, 40, 0x101388b06b8cb030647a921c7, 26, 44, 32, 46,
   0x209505c361deb01502234d3a5, 14, 2, 32, 2, 14, 66, 36, 32, 0x1e149c836acae4004653209ab, 8, 6,
   8, 6, 26, 8, 8, 4, 2, 4, 4, 0x10e2a9a4009e919d6c3060125, 4, 26, 4, 4, 6, 4, 10, 4, 8, 4, 6, 8,
   26, 0xf5a02c1414469dc51a4c649, 4, 0x4e5aa09214c06a1ec184e30f, 0x1c92888043c660c0ec5b54207, 2,
   2, 0x1c249a0321d0f028a15b591fd, 14, 0x12b114040b0d0735e838d5033, 4, 46,
   0x12450cce7b58502c41820e9e5, 26, 8, 26, 6, 46, 14]

private theorem ref17_9_19 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 7, 2, 8, 2, 8, 4, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_9_19) (by decide)

private def wits17_9_20 : List ℕ :=
  [14, 66, 32, 66, 0x14920c0810586595d03b5e0e3, 0x1e548c405b2043b426521d1ad, 50, 10, 8, 26, 4,
   26, 26, 26, 66, 2, 2, 2, 0xa3004444316983cea699c127, 32, 26, 12, 12, 26, 12,
   0xc163c45721235b600228e281, 14, 26, 26, 4, 2, 44, 2, 2, 2, 2, 2, 8, 2, 10, 2, 2, 2, 2, 12, 12,
   66, 26, 6, 6, 2, 14, 14, 4, 4, 4, 12, 0x1607a6066a8850a1833b84763,
   0x1a4394c34382913c0a6416051, 2, 4]

private theorem ref17_9_20 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 7, 2, 8, 4, 8, 1, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_9_20) (by decide)

private def wits17_9_21 : List ℕ :=
  [14, 4, 26, 8, 8, 26, 10, 2, 26, 50, 26, 56, 50, 26, 16, 26, 6, 8, 2, 2, 26,
   0xc57a9b0481840a1633b840cb, 8, 10, 6, 18, 26, 0x6a4bd04300eb709ac2861207, 8, 4, 4, 2, 12, 26,
   2, 0xec6aa0b43c61219c90144207, 2, 2, 14, 0xa1180472320f3292b7350233,
   0xa1180472320f3292b7350889, 2, 14, 0xa7a08d2a56171d82340614d, 2, 2,
   0x1a719a004b0880a84e7956321, 2, 4, 6, 8, 44, 42, 2, 2, 14, 32, 2, 16, 6, 6,
   0xe2404ce83560614837a92033]

private theorem ref17_9_21 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 7, 2, 8, 4, 8, 2, 8, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_9_21) (by decide)

private def wits17_9_22 : List ℕ :=
  [2, 8, 4, 4, 2, 8, 8, 6, 12, 0x107088c32240b6160e53da233, 14, 0xca639af591024c0a3384032f, 2, 4,
   8, 2, 4, 10, 8, 8, 8, 26, 2, 0xa3005264298283c876adc8f7, 16, 2, 8, 16, 6, 8, 2, 2, 2,
   0xa30804c49c8b83cca6a1c97d, 8, 26, 54, 8, 0x6a8104c7b9a6594e00a130f3, 8, 4, 8, 2, 10,
   0x22181266416451d056bdd051, 14, 6, 6, 14, 8, 26, 4, 16, 6, 4, 10, 4, 2, 26, 2, 26, 6,
   0xe8088c3224ab601cd541e029, 0x1e32a430111063b40c72d5067, 2, 0x12a20ccf7356503101808e3eb, 46,
   2, 0x1057a5d00b147011633344029, 0x1070898920c0b29a0e53da787, 66, 0x1070898448ca602e0d539e061,
   14, 12, 26]

private theorem ref17_9_22 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 7, 2, 8, 4, 8, 4, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_9_22) (by decide)

private def wits17_9_23 : List ℕ :=
  [2, 8, 8, 26, 6, 26, 4, 0x1432c0c1239ab609207a0f117, 4, 2, 8, 8, 2, 2,
   0xb3c04e604cf48da85148693, 2, 2, 4, 4]

private theorem ref17_9_23 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 1, 8, 2, 4, 2, 4, 4, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_23) (by decide)

private def wits17_9_24 : List ℕ :=
  [2, 10, 2, 2, 4, 0x644a8ad7418658102784e117, 2, 16, 0xb5412e30d8f105a4395025f, 46, 2, 2, 12,
   0x12064045729e66ac272206003, 0x18f498a100d0482ced129d12f, 2]

private theorem ref17_9_24 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 1, 8, 2, 4, 2, 8, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_24) (by decide)

private def wits17_9_25 : List ℕ :=
  [66, 0x8d2b16f028e21ba09404c107, 8, 26, 16, 2, 2, 12, 12, 6, 2, 26, 10, 32, 10, 4, 2, 16, 2,
   0x147735f05a50c088a4198122f, 24, 0x4a5b88d3b1e881865480279f, 0x2f515ac198e08116e4245723,
   0x4809c0e834a662d237a88693, 0x16263a076988a7a0a148c01cb, 4, 42, 2, 4, 64, 18, 2, 2, 2,
   0xf4288e38da90996560a0871, 8, 12, 2, 4, 0x16263a0669c8a7a0a148c01e1]

private theorem ref17_9_25 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 1, 8, 2, 4, 4, 8, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_25) (by decide)

private def wits17_9_26 : List ℕ :=
  [32, 0xe063c2d4192472e051a843d5, 2, 2, 0x4773130505e8281ab3106003, 2, 10, 18, 4, 2, 2, 2]

private theorem ref17_9_26 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 1, 8, 2, 4, 8, 8, 2, 4, 4, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_26) (by decide)

private def wits17_9_27 : List ℕ :=
  [26, 4, 4, 0xeb721ac808204954f1988629, 2, 2, 4, 2, 2, 4, 2, 14, 0x6e321ac11527205ea8016987, 2,
   18, 2, 0xa30044461d0a7c169719a0cf]

private theorem ref17_9_27 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 5, 11, 1, 8, 4, 4, 2, 2, 4, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_27) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `9`, slice `0` (`[0, 28)`). -/
theorem ref17_S20_t9 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T9)
    (hpm : List.ofFn d.pm ∈ canonMs17T9S0) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, (canonMs17T9S0_length ▸ (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_9_0 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_9_1 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_9_2 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_9_3 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_9_4 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_9_5 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_9_6 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_9_7 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_9_8 d hem (Option.some.inj h).symm
  | 9, _, h => exact ref17_9_9 d hem (Option.some.inj h).symm
  | 10, _, h => exact ref17_9_10 d hem (Option.some.inj h).symm
  | 11, _, h => exact ref17_9_11 d hem (Option.some.inj h).symm
  | 12, _, h => exact ref17_9_12 d hem (Option.some.inj h).symm
  | 13, _, h => exact ref17_9_13 d hem (Option.some.inj h).symm
  | 14, _, h => exact ref17_9_14 d hem (Option.some.inj h).symm
  | 15, _, h => exact ref17_9_15 d hem (Option.some.inj h).symm
  | 16, _, h => exact ref17_9_16 d hem (Option.some.inj h).symm
  | 17, _, h => exact ref17_9_17 d hem (Option.some.inj h).symm
  | 18, _, h => exact ref17_9_18 d hem (Option.some.inj h).symm
  | 19, _, h => exact ref17_9_19 d hem (Option.some.inj h).symm
  | 20, _, h => exact ref17_9_20 d hem (Option.some.inj h).symm
  | 21, _, h => exact ref17_9_21 d hem (Option.some.inj h).symm
  | 22, _, h => exact ref17_9_22 d hem (Option.some.inj h).symm
  | 23, _, h => exact ref17_9_23 d hem (Option.some.inj h).symm
  | 24, _, h => exact ref17_9_24 d hem (Option.some.inj h).symm
  | 25, _, h => exact ref17_9_25 d hem (Option.some.inj h).symm
  | 26, _, h => exact ref17_9_26 d hem (Option.some.inj h).symm
  | 27, _, h => exact ref17_9_27 d hem (Option.some.inj h).symm
  | _ + 28, hk, _ => omega

end

end PaperLib.PointConfiguration
