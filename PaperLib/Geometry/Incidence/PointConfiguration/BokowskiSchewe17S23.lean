module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweDecomp
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M4

import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweSound

/-!
# Bokowski–Schewe `(17_4)` Stage-3 Refutation Shard `S23`

Leaf-witnessed Stage-3 backtrack refutations (`checkM17` / `checkM17Mask`) for `(17_4)`.
-/

namespace PaperLib.PointConfiguration

public section

private def wits17_9_176 : List ℕ :=
  [8, 2, 2, 0x1ea02c83718e14b6054098987, 6, 0x123510a81058602dae3be0527, 2, 26, 14, 14, 14,
   0x123510a240586581ee3b60693, 2, 14, 6, 8, 2, 46, 2, 2, 26, 2, 0x143491811200b315ed3c1c919, 26,
   40, 6, 2, 2, 2, 2, 2, 8, 4, 52, 16, 16, 64, 2, 2, 2, 0x14f2180772c254b4704098629, 6, 16,
   0x102385634900c315ed541c117, 2, 2, 6, 2, 14, 10, 0x12a20cce7b56061422820e02f, 2, 26,
   0x16a600e8334691102f815d02f]

private theorem ref17_9_176 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 4, 2, 8, 4, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_176) (by decide)

private def wits17_9_177 : List ℕ :=
  [32, 4, 2, 2, 0x1cb10d440c12d01ca8619e499, 2, 4, 4, 2, 22, 2, 2, 6, 2, 4, 22, 14,
   0xa008c825a8c8839276b1e083, 0x18053d65240224b5c33a0c11f, 8, 4, 2]

private theorem ref17_9_177 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 4, 4, 8, 1, 2, 2, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_177) (by decide)

private def wits17_9_178 : List ℕ :=
  [2, 16, 24, 0x1cb10d20540ed098a8611e117, 10, 8, 8, 34, 4, 4, 8, 8, 2, 2, 14, 2, 58, 2, 2, 46,
   12, 2, 0xac8082e418ed4900f1ad4987, 2, 4, 2, 2, 0xec6a605185e82194e02c4257, 16, 2, 4, 2, 2]

private theorem ref17_9_178 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 4, 4, 8, 1, 8, 2, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_178) (by decide)

private def wits17_9_179 : List ℕ :=
  [0x12f42dcd3b150110653040957, 6, 0x28388cd73cab6006a8112811, 4, 14, 4, 4, 8, 22, 4, 6,
   0x20e488287b54c38cc55809117, 2, 4, 2]

private theorem ref17_9_179 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 4, 4, 8, 2, 2, 1, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_179) (by decide)

private def wits17_9_180 : List ℕ :=
  [46, 14, 2, 18, 4, 14, 0x2200cac810ee5a0c96a9f0ef, 2, 2, 18, 34, 2, 12, 8, 4, 4, 10, 10, 2, 22,
   0x14920c10734cb614e2785013d, 22, 8, 2, 18, 2, 2, 58, 6, 14, 8, 2, 0xa01848733142839096ade957,
   26, 12, 8, 12, 8, 4, 4, 14, 0x1a640e005a9240b8e5609f527, 4, 4, 8, 6, 4, 8, 18, 4, 8,
   0x12a20cce6bd8558028808e807, 6, 2, 4, 26, 2, 12, 4, 2, 14, 6, 2, 10, 2, 8, 2]

private theorem ref17_9_180 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 4, 4, 8, 2, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_180) (by decide)

private def wits17_9_181 : List ℕ :=
  [14, 16, 8, 2, 6, 2, 2, 2, 2, 2, 26, 8, 18, 4, 12, 4, 2, 12, 6, 2, 0xca4bd0d231c53ac2080870ef,
   0x1ee205b028d271196c401510d, 4, 44, 6, 6, 6, 24, 24, 0x1301a82b434e2638057989209, 4, 4, 8, 2,
   18, 10, 4, 4, 2, 2, 2, 26, 26, 2, 12, 18, 4, 22, 0x1503082901dab1948e43d922b, 22, 2, 2, 4, 4,
   2, 2, 4, 2, 2, 22, 2, 2, 4, 6, 6, 6, 2, 6, 4, 18]

private theorem ref17_9_181 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 4, 8, 8, 1, 2, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_181) (by decide)

private def wits17_9_182 : List ℕ :=
  [0x650044c4a0ca83c8b71da195, 14, 2, 0x1ab30d40824af0898e3910229, 0xe1408a41a8cc02dcf4b6012f,
   14, 4, 2, 8, 0x1a5399c21b148091e98016023, 2, 2, 2, 16, 6, 6, 4, 6, 4, 4]

private theorem ref17_9_182 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 4, 8, 8, 1, 4, 2, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_182) (by decide)

private def wits17_9_183 : List ℕ :=
  [6, 6, 4, 2, 2, 2, 4, 8, 8, 16, 4, 22, 6, 2, 6, 2, 2, 0x10238410735662b14978c86af,
   0xd058c49020256a9843bdd1b3, 2, 60, 6, 52, 4, 6, 2, 6, 8, 50, 4, 4, 8, 8, 62, 6,
   0x101389906b8c5580837a5406d, 32, 12, 0x16c689c7340202290f1952259, 14, 4, 2, 12]

private theorem ref17_9_183 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 4, 8, 8, 2, 2, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_183) (by decide)

private def wits17_9_184 : List ℕ :=
  [6, 2, 4, 2, 2, 0x77ac2d1308a43a051a4c0db, 2, 14, 8, 22, 2, 60, 2, 2, 2, 8, 26, 10, 8, 4, 6,
   26, 0x143490c111d602b1b043dc257, 6, 0xa40184a71d0f604696ae122f, 0x14448ca112160331af3c1c22f,
   4, 32, 26, 6, 26, 2, 4, 2, 6, 2, 12, 2, 56, 2, 2, 8, 4, 2, 2, 6, 16, 4, 6]

private theorem ref17_9_184 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 4, 8, 8, 2, 4, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_9_184) (by decide)

private def wits17_9_185 : List ℕ :=
  [0x1062de920c4169dca2a0c015, 4, 16, 12, 6, 0x4e52ce500cd0791a80a5822f,
   0x5311101ac2c789c74b55107, 0x436402b33809691483bca209, 4, 8, 10, 10,
   0x12e29c6230190435ea2056499]

private theorem ref17_9_185 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 8, 1, 8, 2, 2, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_185) (by decide)

private def wits17_9_186 : List ℕ :=
  [10, 2, 2, 2, 0x666a08e289815c0ea4bc020b, 14, 26, 46, 32, 8, 2, 8, 44, 4, 32,
   0xe20a00e8356c3148978d402f, 0x1241a80e7b56661507804406d, 0x123228ce7b58558101808e187,
   0xca71d23082027ad0d2b084f5, 0x20222c60425cd615e63a831c1, 34, 10, 0x2e5306b3c0467a5a5011008d,
   0x85018485bcee0b0696aa1209, 0x87b0278192472da51a8412f, 8, 4, 8, 0xf4ac8c1c101729a7114c023,
   0x1e8291aa030c74844e80d6117, 50, 48, 8, 16, 4, 18, 2, 2, 8, 32, 44, 4, 4, 4,
   0xe1120ce6c185580837a92031, 0x10209c10735666146a7a48089]

private theorem ref17_9_186 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 8, 1, 8, 2, 4, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 3) (F2 := 2) (F3 := 1)
    (wits := wits17_9_186) (by decide)

private def wits17_9_187 : List ℕ :=
  [32, 2, 32, 32, 0x1687b4e9829cc08886194112f, 0x2e5306b81cc27a5a50110693, 8, 46, 8]

private theorem ref17_9_187 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 8, 1, 8, 4, 4, 2, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_9_187) (by decide)

private def wits17_9_188 : List ℕ :=
  [0x18778d05724300114d32c405b, 10, 2, 10, 14, 4, 12, 10, 28, 0x438300b43921695443bcc629, 36, 8,
   0xe94014332c8f2882d7321209, 4, 14, 4, 26, 50, 4]

private theorem ref17_9_188 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 8, 2, 8, 1, 2, 4, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_9_188) (by decide)

private def wits17_9_189 : List ℕ :=
  [32, 46, 32, 0x123228ce835802ac4179d02a3, 18, 2, 2, 0x27409641a8c5601af4ba0991, 2, 2, 32, 2,
   0x1a821521541c601c4b60de049, 2, 4, 2, 0x20a48d802984e385ed2217285, 4,
   0xc58248c68d4e0a1e012ce0db, 0xa17b84d340833a56c428102f, 10]

private theorem ref17_9_189 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 8, 2, 8, 1, 4, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_189) (by decide)

private def wits17_9_190 : List ℕ :=
  [0x16770c28535e920190314406d, 2, 4, 46, 8, 26, 46, 6, 6, 2, 2, 6, 12, 8, 6, 2,
   0x1607a025699c7490505306285, 26, 2, 12, 4, 8, 8, 0xc23ac0a48dec6c10523833d5, 4, 26]

private theorem ref17_9_190 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 8, 2, 8, 2, 4, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_190) (by decide)

private def wits17_9_191 : List ℕ :=
  [0xe81040e835666148a78d2923, 44, 26, 56, 4, 4, 2, 0x185790604c1a64096e3a82871,
   0x1e538880629c98050d58cd527, 32, 0x1a4489e60b8f0028a858d922b, 2, 2, 8, 2, 2, 6, 42, 56, 2, 2,
   52, 2, 6, 14]

private theorem ref17_9_191 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 8, 2, 8, 4, 4, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_191) (by decide)

private def wits17_9_192 : List ℕ :=
  [0xa30050912d847c14671da553, 12, 2, 2, 2, 18, 18, 18, 10, 8, 36, 18, 8, 6, 6, 2, 18, 2, 8, 2,
   0xa008d424ac88838c76b1e907, 26, 0x1a3615e67060a01c4b41131b3, 6, 6, 18, 2, 4, 6, 2, 8, 6, 4,
   0x1241a8cd73d602b10181c4299, 48, 8, 2, 6, 2, 2, 2, 4, 18, 6]

private theorem ref17_9_192 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 8, 4, 8, 1, 2, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_192) (by decide)

private def wits17_9_193 : List ℕ :=
  [32, 12, 6, 16, 2, 2, 2, 4, 2, 32, 4, 4, 6, 4, 4]

private theorem ref17_9_193 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 8, 4, 8, 1, 4, 2, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_193) (by decide)

private def wits17_9_194 : List ℕ :=
  [4, 4, 0x1235100f6b8ac5990780824f5, 46, 10, 8, 4, 6, 2, 4, 8, 4, 8, 6, 8, 8, 6, 8, 8, 56, 4, 2,
   2, 4, 12]

private theorem ref17_9_194 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 8, 4, 8, 2, 2, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_194) (by decide)

private def wits17_9_195 : List ℕ :=
  [12, 6, 2, 0xa3004e442c497c0ca731a1c1, 4, 2, 4, 26, 10, 14, 6, 0x12a1918e6c00b298417a0e24d, 4,
   12, 12, 44, 2, 2, 2, 8, 2, 2, 0x48384a91916061a0d53dc6d9, 8, 10, 10, 6, 26, 24, 24, 6, 2, 2,
   2, 2, 2, 4]

private theorem ref17_9_195 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 1, 8, 4, 8, 2, 4, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_195) (by decide)

private def wits17_9_196 : List ℕ :=
  [0xa681c0b7090d225e11b140cf, 28, 6, 0xc410068495ee3b02b6c14229, 0x14d5888e419903bc03484a02d, 8,
   0x2200caa3ba045a0c96b1f12f, 6, 0x16543da16400248dc72194195]

private theorem ref17_9_196 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 4, 4, 1, 8, 1, 2, 2, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_9_196) (by decide)

private def wits17_9_197 : List ℕ :=
  [0x6672d4740082795904b43209, 0x1cb189203c02f328a8611a933, 0x1cb10d055349001cc9605e195,
   0x1cb10d804bc30220c551da313, 6]

private theorem ref17_9_197 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 4, 4, 1, 8, 1, 8, 2, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_9_197) (by decide)

private def wits17_9_198 : List ℕ :=
  [6, 0x1aa188c02bcf042584585c99b, 8, 0x77b02d4194472e051a44195, 6, 4]

private theorem ref17_9_198 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 4, 4, 1, 8, 2, 2, 1, 8, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_9_198) (by decide)

private def wits17_9_199 : List ℕ :=
  [16, 6, 8, 8, 8, 6, 0x12a20caf734cb03102804e933, 10, 0x10d5904a63a064bc0138ca12f, 8, 6,
   0x1ea581261b82723605409806b, 2, 0x1ab1910271caf024ca6060003, 2]

private theorem ref17_9_199 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 4, 4, 1, 8, 2, 8, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_9_199) (by decide)

private def wits17_9_200 : List ℕ :=
  [22, 0x189721e328550309a702c8195, 16, 2, 0x1663b9a264020491e81954209, 2]

private theorem ref17_9_200 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 4, 4, 8, 8, 1, 1, 2, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_9_200) (by decide)

private def wits17_9_201 : List ℕ :=
  [12, 14, 22, 32, 2, 2, 10, 22, 10, 10, 6, 6, 22, 2, 6, 2, 4, 2, 2, 4, 22, 4, 22, 2, 4, 4, 22,
   32, 6, 14]

private theorem ref17_9_201 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 4, 4, 8, 8, 1, 2, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_9_201) (by decide)

private def wits17_9_202 : List ℕ :=
  [2, 28, 0xe159002695cf828c84b07285, 16, 26, 36, 0xc57286d6100f409303ac2117,
   0xac71de23003050da822d20db, 6, 26, 18, 26, 0x14149002715ed81ccc5a0779f, 18, 8, 32, 8, 2, 12,
   0x1808286b6904133d2e41ca10f, 28, 28, 6, 4]

private theorem ref17_9_202 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 4, 8, 1, 8, 1, 2, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_9_202) (by decide)

private def wits17_9_203 : List ℕ :=
  [0x12f29d41640c0435c3209612f, 0x4a8148d1a02b4b98033ce1a9, 0x223a0ca19185581cf4b603d5, 32]

private theorem ref17_9_203 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 4, 8, 1, 8, 1, 4, 2, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_9_203) (by decide)

private def wits17_9_204 : List ℕ :=
  [4, 0xec53603285e8311c902c4229, 32, 8, 8, 26, 6, 8, 8, 8, 26, 0x625b88c780a8804ea4b4c1e5, 12,
   8, 0xc54402d6080f490ee52c603f]

private theorem ref17_9_204 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 4, 8, 1, 8, 2, 2, 1, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_9_204) (by decide)

private def wits17_9_205 : List ℕ :=
  [26, 26, 6, 0x223a16450ca6601ae4be0093, 0x1e6120a05b1cd4860351c91f1,
   0x20b498876a9057b00270c3083, 4, 8, 2, 0x4141ca919186581ee536025f]

private theorem ref17_9_205 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 4, 8, 1, 8, 2, 4, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_9_205) (by decide)

private def wits17_9_206 : List ℕ :=
  [26, 8, 2, 2, 2, 4, 18, 0xe04254660cab0bc4d74090cf, 4, 2, 2, 2]

private theorem ref17_9_206 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 4, 8, 4, 8, 1, 1, 2, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_9_206) (by decide)

private def wits17_9_207 : List ℕ :=
  [2, 2, 0x815b87028980434ea4bcc05d, 2, 2, 4, 26, 46, 2, 2, 4, 8, 2, 16, 2, 2, 2, 18, 8, 2, 26,
   0x14b435e518609119c70308811, 18, 10, 6, 8, 0x14b6a1e508d30119c70308811, 2, 2, 12, 8, 2, 2, 18,
   4, 8, 26, 18, 2, 2, 26, 10, 46, 16, 4, 0x8172c701140c434ea4bcc05d, 6, 8, 8, 2, 6, 6]

private theorem ref17_9_207 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T9 →
      List.ofFn d.pm = [3, 12, 7, 4, 8, 4, 8, 1, 2, 1, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_9_207) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `9`, slice `3` (`[176, 208)`). -/
theorem ref17_S23_t9 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T9)
    (hpm : List.ofFn d.pm ∈ canonMs17T9S3) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, (canonMs17T9S3_length ▸ (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_9_176 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_9_177 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_9_178 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_9_179 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_9_180 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_9_181 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_9_182 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_9_183 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_9_184 d hem (Option.some.inj h).symm
  | 9, _, h => exact ref17_9_185 d hem (Option.some.inj h).symm
  | 10, _, h => exact ref17_9_186 d hem (Option.some.inj h).symm
  | 11, _, h => exact ref17_9_187 d hem (Option.some.inj h).symm
  | 12, _, h => exact ref17_9_188 d hem (Option.some.inj h).symm
  | 13, _, h => exact ref17_9_189 d hem (Option.some.inj h).symm
  | 14, _, h => exact ref17_9_190 d hem (Option.some.inj h).symm
  | 15, _, h => exact ref17_9_191 d hem (Option.some.inj h).symm
  | 16, _, h => exact ref17_9_192 d hem (Option.some.inj h).symm
  | 17, _, h => exact ref17_9_193 d hem (Option.some.inj h).symm
  | 18, _, h => exact ref17_9_194 d hem (Option.some.inj h).symm
  | 19, _, h => exact ref17_9_195 d hem (Option.some.inj h).symm
  | 20, _, h => exact ref17_9_196 d hem (Option.some.inj h).symm
  | 21, _, h => exact ref17_9_197 d hem (Option.some.inj h).symm
  | 22, _, h => exact ref17_9_198 d hem (Option.some.inj h).symm
  | 23, _, h => exact ref17_9_199 d hem (Option.some.inj h).symm
  | 24, _, h => exact ref17_9_200 d hem (Option.some.inj h).symm
  | 25, _, h => exact ref17_9_201 d hem (Option.some.inj h).symm
  | 26, _, h => exact ref17_9_202 d hem (Option.some.inj h).symm
  | 27, _, h => exact ref17_9_203 d hem (Option.some.inj h).symm
  | 28, _, h => exact ref17_9_204 d hem (Option.some.inj h).symm
  | 29, _, h => exact ref17_9_205 d hem (Option.some.inj h).symm
  | 30, _, h => exact ref17_9_206 d hem (Option.some.inj h).symm
  | 31, _, h => exact ref17_9_207 d hem (Option.some.inj h).symm
  | _ + 32, hk, _ => omega

private def wits17_10_0 : List ℕ :=
  []

private theorem ref17_10_0 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 7, 1, 8, 1, 4, 8, 2, 2, 8, 4, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_10_0) (by decide)

private def wits17_10_1 : List ℕ :=
  []

private theorem ref17_10_1 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 7, 1, 8, 1, 4, 8, 2, 4, 8, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_10_1) (by decide)

private def wits17_10_2 : List ℕ :=
  []

private theorem ref17_10_2 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 7, 1, 8, 2, 4, 8, 1, 2, 8, 4, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_10_2) (by decide)

private def wits17_10_3 : List ℕ :=
  []

private theorem ref17_10_3 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 7, 1, 8, 2, 4, 8, 1, 4, 8, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_10_3) (by decide)

private def wits17_10_4 : List ℕ :=
  []

private theorem ref17_10_4 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 7, 1, 8, 4, 4, 8, 1, 2, 8, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_10_4) (by decide)

private def wits17_10_5 : List ℕ :=
  []

private theorem ref17_10_5 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 7, 1, 8, 4, 4, 8, 1, 4, 8, 2, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_10_5) (by decide)

private def wits17_10_6 : List ℕ :=
  []

private theorem ref17_10_6 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 7, 4, 8, 1, 4, 8, 1, 2, 8, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_10_6) (by decide)

private def wits17_10_7 : List ℕ :=
  []

private theorem ref17_10_7 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 7, 4, 8, 1, 4, 8, 1, 4, 8, 2, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_10_7) (by decide)

private def wits17_10_8 : List ℕ :=
  []

private theorem ref17_10_8 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 7, 4, 8, 4, 4, 8, 1, 1, 8, 2, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_10_8) (by decide)

private def wits17_10_9 : List ℕ :=
  []

private theorem ref17_10_9 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 7, 4, 8, 4, 4, 8, 1, 2, 8, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_10_9) (by decide)

private def wits17_10_10 : List ℕ :=
  []

private theorem ref17_10_10 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 1, 1, 2, 4, 8, 2, 4, 4, 2, 8, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_10) (by decide)

private def wits17_10_11 : List ℕ :=
  []

private theorem ref17_10_11 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 1, 1, 2, 4, 8, 2, 4, 8, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_11) (by decide)

private def wits17_10_12 : List ℕ :=
  []

private theorem ref17_10_12 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 1, 1, 4, 4, 8, 2, 2, 4, 2, 8, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_12) (by decide)

private def wits17_10_13 : List ℕ :=
  []

private theorem ref17_10_13 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 1, 1, 4, 4, 8, 2, 2, 8, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_13) (by decide)

private def wits17_10_14 : List ℕ :=
  []

private theorem ref17_10_14 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 1, 2, 1, 4, 8, 2, 4, 4, 2, 8, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_14) (by decide)

private def wits17_10_15 : List ℕ :=
  []

private theorem ref17_10_15 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 1, 2, 1, 4, 8, 2, 4, 8, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_15) (by decide)

private def wits17_10_16 : List ℕ :=
  []

private theorem ref17_10_16 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 1, 2, 4, 4, 8, 1, 2, 4, 2, 8, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_16) (by decide)

private def wits17_10_17 : List ℕ :=
  []

private theorem ref17_10_17 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 1, 2, 4, 4, 8, 1, 2, 8, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_17) (by decide)

private def wits17_10_18 : List ℕ :=
  []

private theorem ref17_10_18 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 1, 4, 1, 4, 8, 2, 2, 4, 2, 8, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_18) (by decide)

private def wits17_10_19 : List ℕ :=
  []

private theorem ref17_10_19 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 1, 4, 1, 4, 8, 2, 2, 8, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_19) (by decide)

private def wits17_10_20 : List ℕ :=
  []

private theorem ref17_10_20 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 1, 4, 2, 4, 8, 1, 2, 4, 2, 8, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_20) (by decide)

private def wits17_10_21 : List ℕ :=
  []

private theorem ref17_10_21 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 1, 4, 2, 4, 8, 1, 2, 8, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_21) (by decide)

private def wits17_10_22 : List ℕ :=
  []

private theorem ref17_10_22 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 1, 4, 4, 4, 8, 1, 2, 2, 2, 8, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_22) (by decide)

private def wits17_10_23 : List ℕ :=
  []

private theorem ref17_10_23 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 1, 4, 4, 4, 8, 1, 2, 8, 2, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_23) (by decide)

private def wits17_10_24 : List ℕ :=
  []

private theorem ref17_10_24 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 1, 4, 4, 8, 8, 1, 2, 2, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_24) (by decide)

private def wits17_10_25 : List ℕ :=
  []

private theorem ref17_10_25 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 1, 4, 4, 8, 8, 1, 2, 4, 2, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_25) (by decide)

private def wits17_10_26 : List ℕ :=
  []

private theorem ref17_10_26 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 1, 4, 4, 8, 8, 1, 2, 8, 2, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_26) (by decide)

private def wits17_10_27 : List ℕ :=
  []

private theorem ref17_10_27 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 2, 4, 1, 4, 8, 1, 2, 4, 2, 8, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_27) (by decide)

private def wits17_10_28 : List ℕ :=
  []

private theorem ref17_10_28 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 2, 4, 1, 4, 8, 1, 2, 8, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_28) (by decide)

private def wits17_10_29 : List ℕ :=
  []

private theorem ref17_10_29 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 2, 4, 4, 4, 8, 1, 1, 2, 2, 8, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_29) (by decide)

private def wits17_10_30 : List ℕ :=
  []

private theorem ref17_10_30 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 2, 4, 4, 4, 8, 1, 2, 8, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_30) (by decide)

private def wits17_10_31 : List ℕ :=
  []

private theorem ref17_10_31 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 2, 4, 4, 8, 8, 1, 1, 2, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_31) (by decide)

private def wits17_10_32 : List ℕ :=
  []

private theorem ref17_10_32 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 2, 4, 4, 8, 8, 1, 2, 4, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_32) (by decide)

private def wits17_10_33 : List ℕ :=
  []

private theorem ref17_10_33 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 4, 4, 1, 4, 8, 1, 2, 2, 2, 8, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_33) (by decide)

private def wits17_10_34 : List ℕ :=
  []

private theorem ref17_10_34 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 4, 4, 1, 4, 8, 1, 2, 8, 2, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_34) (by decide)

private def wits17_10_35 : List ℕ :=
  []

private theorem ref17_10_35 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 4, 4, 2, 4, 8, 1, 1, 2, 2, 8, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_35) (by decide)

private def wits17_10_36 : List ℕ :=
  []

private theorem ref17_10_36 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 4, 4, 2, 4, 8, 1, 2, 8, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_36) (by decide)

private def wits17_10_37 : List ℕ :=
  []

private theorem ref17_10_37 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 4, 4, 4, 8, 8, 1, 1, 2, 2, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_37) (by decide)

private def wits17_10_38 : List ℕ :=
  []

private theorem ref17_10_38 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 4, 4, 4, 8, 8, 1, 2, 2, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_38) (by decide)

private def wits17_10_39 : List ℕ :=
  []

private theorem ref17_10_39 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 4, 8, 1, 4, 8, 1, 2, 2, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_39) (by decide)

private def wits17_10_40 : List ℕ :=
  []

private theorem ref17_10_40 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 4, 8, 1, 4, 8, 1, 2, 4, 2, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_40) (by decide)

private def wits17_10_41 : List ℕ :=
  []

private theorem ref17_10_41 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 4, 8, 2, 4, 8, 1, 1, 2, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_41) (by decide)

private def wits17_10_42 : List ℕ :=
  []

private theorem ref17_10_42 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 4, 8, 2, 4, 8, 1, 2, 4, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_42) (by decide)

private def wits17_10_43 : List ℕ :=
  []

private theorem ref17_10_43 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 4, 8, 4, 4, 8, 1, 1, 2, 2, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_43) (by decide)

private def wits17_10_44 : List ℕ :=
  []

private theorem ref17_10_44 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T10 →
      List.ofFn d.pm = [3, 13, 4, 8, 4, 4, 8, 1, 2, 2, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 2) (F3 := 3)
    (wits := wits17_10_44) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `10`, slice `0` (`[0, 45)`). -/
theorem ref17_S23_t10 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T10)
    (hpm : List.ofFn d.pm ∈ canonMs17T10S0) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, (canonMs17T10S0_length ▸ (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_10_0 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_10_1 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_10_2 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_10_3 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_10_4 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_10_5 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_10_6 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_10_7 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_10_8 d hem (Option.some.inj h).symm
  | 9, _, h => exact ref17_10_9 d hem (Option.some.inj h).symm
  | 10, _, h => exact ref17_10_10 d hem (Option.some.inj h).symm
  | 11, _, h => exact ref17_10_11 d hem (Option.some.inj h).symm
  | 12, _, h => exact ref17_10_12 d hem (Option.some.inj h).symm
  | 13, _, h => exact ref17_10_13 d hem (Option.some.inj h).symm
  | 14, _, h => exact ref17_10_14 d hem (Option.some.inj h).symm
  | 15, _, h => exact ref17_10_15 d hem (Option.some.inj h).symm
  | 16, _, h => exact ref17_10_16 d hem (Option.some.inj h).symm
  | 17, _, h => exact ref17_10_17 d hem (Option.some.inj h).symm
  | 18, _, h => exact ref17_10_18 d hem (Option.some.inj h).symm
  | 19, _, h => exact ref17_10_19 d hem (Option.some.inj h).symm
  | 20, _, h => exact ref17_10_20 d hem (Option.some.inj h).symm
  | 21, _, h => exact ref17_10_21 d hem (Option.some.inj h).symm
  | 22, _, h => exact ref17_10_22 d hem (Option.some.inj h).symm
  | 23, _, h => exact ref17_10_23 d hem (Option.some.inj h).symm
  | 24, _, h => exact ref17_10_24 d hem (Option.some.inj h).symm
  | 25, _, h => exact ref17_10_25 d hem (Option.some.inj h).symm
  | 26, _, h => exact ref17_10_26 d hem (Option.some.inj h).symm
  | 27, _, h => exact ref17_10_27 d hem (Option.some.inj h).symm
  | 28, _, h => exact ref17_10_28 d hem (Option.some.inj h).symm
  | 29, _, h => exact ref17_10_29 d hem (Option.some.inj h).symm
  | 30, _, h => exact ref17_10_30 d hem (Option.some.inj h).symm
  | 31, _, h => exact ref17_10_31 d hem (Option.some.inj h).symm
  | 32, _, h => exact ref17_10_32 d hem (Option.some.inj h).symm
  | 33, _, h => exact ref17_10_33 d hem (Option.some.inj h).symm
  | 34, _, h => exact ref17_10_34 d hem (Option.some.inj h).symm
  | 35, _, h => exact ref17_10_35 d hem (Option.some.inj h).symm
  | 36, _, h => exact ref17_10_36 d hem (Option.some.inj h).symm
  | 37, _, h => exact ref17_10_37 d hem (Option.some.inj h).symm
  | 38, _, h => exact ref17_10_38 d hem (Option.some.inj h).symm
  | 39, _, h => exact ref17_10_39 d hem (Option.some.inj h).symm
  | 40, _, h => exact ref17_10_40 d hem (Option.some.inj h).symm
  | 41, _, h => exact ref17_10_41 d hem (Option.some.inj h).symm
  | 42, _, h => exact ref17_10_42 d hem (Option.some.inj h).symm
  | 43, _, h => exact ref17_10_43 d hem (Option.some.inj h).symm
  | 44, _, h => exact ref17_10_44 d hem (Option.some.inj h).symm
  | _ + 45, hk, _ => omega

private def wits17_11_0 : List ℕ :=
  [2, 2, 0xb0411617086a7818d3992235, 0x2082904a1bd800adc76992235, 2, 2,
   0x2054104352c2e63c0d3992235, 0xa88116e081ec189476992235, 0x110291ec009435b8276992235, 8,
   0x105811e0639615086d3992235, 2, 2, 0x1058100f62dc1128676992235, 8,
   0x1102918f0284372c2d3992235, 2, 0x208291421b1e0585cd3992235, 0xb04102b70c4a03d876992235,
   0xa8811cb0bc0c10d4d3992235, 0x205410625056e7b0076992235, 2]

private theorem ref17_11_0 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T11 →
      List.ofFn d.pm = [15, 1, 1, 1, 2, 2, 2, 4, 4, 4, 8, 8, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 0) (F3 := 3)
    (wits := wits17_11_0) (by decide)

private def wits17_11_1 : List ℕ :=
  [2, 4, 2, 2, 2, 4, 2, 6, 2, 2, 4, 8, 2, 2, 2, 4, 6, 2, 2, 2, 4, 2, 2, 2, 2, 2, 8, 6, 2, 2, 2,
   2, 6, 2, 4, 4, 6, 10, 2, 2, 2, 4, 4, 4, 2, 2, 4, 4, 4, 2, 2, 2, 10, 2, 4, 4, 2, 2, 4, 6, 2, 2,
   12, 2, 6, 2, 6, 6, 6, 2, 6, 2, 2, 4, 4, 6, 4, 12, 2, 2, 2, 2, 6, 4, 2, 2, 6, 6, 6, 2]

private theorem ref17_11_1 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T11 →
      List.ofFn d.pm = [15, 1, 1, 1, 2, 2, 2, 4, 4, 8, 4, 8, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_11_1) (by decide)

private def w17_11_2_p0 : List ℕ :=
  [8, 2, 16, 2, 2, 2, 4, 2, 2, 4, 2, 4, 2, 8, 18, 2, 2, 2, 4, 2, 4, 2, 2, 4, 2, 10, 2, 10, 6, 2,
   2, 4, 4, 4, 2, 2, 2, 4, 2, 4, 4, 2, 2, 2, 4, 2, 2, 2, 4, 2, 2, 8, 8, 2, 2, 8, 2, 2, 2, 2, 2,
   2, 4, 2, 8, 2, 2, 2, 2, 2, 2, 16, 2, 2, 4, 2, 2, 2, 2, 4, 2, 2, 2, 2, 8, 8, 2, 2, 8, 2, 8, 2,
   2, 2, 2, 2, 2, 18, 2, 2, 4, 2, 2, 6, 2, 4, 2, 2, 12, 12, 2, 4, 4, 2, 4, 2, 4, 2, 2, 4]

private theorem chk17_11_2_p0 :
    checkM17Mask cat17 em17T11 [15, 1, 1, 1, 2, 2, 4, 2, 4, 8, 4, 8, 8]
      1 3 2 0 524287 w17_11_2_p0 = true := by decide

private def w17_11_2_p1 : List ℕ :=
  [8, 8, 2, 4, 2, 4, 4, 2, 2, 2, 6, 2, 4, 2, 2, 4, 2, 4, 2, 2, 4, 4, 2, 2, 8, 8, 2, 4, 2, 2, 4,
   2, 2, 2, 6, 2, 14, 10, 4, 2, 2, 2, 2, 2, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 2, 2, 10, 2, 4, 10,
   10, 2, 2, 2, 2, 14, 10, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 4, 2, 10, 2, 4, 12, 12, 2, 2,
   4, 2, 2, 14, 2, 2, 2, 4, 2, 12, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 14, 4, 12, 2, 2, 2, 2, 4, 2]

private theorem chk17_11_2_p1 :
    checkM17Mask cat17 em17T11 [15, 1, 1, 1, 2, 2, 4, 2, 4, 8, 4, 8, 8]
      1 3 2 0 3670016 w17_11_2_p1 = true := by decide

private def w17_11_2_p2 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 4, 4, 2, 18, 2, 10, 2, 2, 2, 10, 10, 2, 2, 8, 2, 2, 4, 2, 2, 2, 4, 2, 2,
   2, 2, 2, 16, 4, 2, 12, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 8, 2, 4, 12, 12, 2, 4, 4, 2, 2, 4, 2, 2,
   2, 2, 2, 2, 4, 2, 2, 4, 2, 2, 10, 18, 2, 2, 2, 4, 2, 2, 2, 6, 2, 4, 4, 4, 2, 2, 2, 12, 2, 12,
   2, 2, 2, 4, 2, 2, 2, 6, 2, 2, 2, 4, 4, 2, 10, 4, 10, 2, 2, 2, 2, 4, 2, 2, 2, 2, 4, 2, 16, 12]

private theorem chk17_11_2_p2 :
    checkM17Mask cat17 em17T11 [15, 1, 1, 1, 2, 2, 4, 2, 4, 8, 4, 8, 8]
      1 3 2 0 264241152 w17_11_2_p2 = true := by decide

private theorem ref17_11_2 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T11 →
      List.ofFn d.pm = [15, 1, 1, 1, 2, 2, 4, 2, 4, 8, 4, 8, 8] → ¬ DecompGood (by omega) d := by
  refine not_decompGood_of_checkM17Split cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (parts := [
      (524287, w17_11_2_p0),
      (3670016, w17_11_2_p1),
      (264241152, w17_11_2_p2)
    ]) (by decide) (by decide) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | hp
  · exact chk17_11_2_p0
  rcases hp with rfl | hp
  · exact chk17_11_2_p1
  subst hp; exact chk17_11_2_p2

private def wits17_11_3 : List ℕ :=
  [2, 2, 4, 10, 2, 6, 0x1a73246c7002253d658208235, 4, 2, 2, 4, 6, 2, 12, 2,
   0x1a73246c7040252df02a08235, 8, 2, 2, 2, 2, 8, 8, 2, 2, 2, 2, 2, 2, 2, 4, 2, 4, 2, 2, 2, 2, 8,
   2, 2, 2, 2, 8, 2, 6, 0x1a73246e6002253d654408235, 4, 2, 2, 4, 2, 2, 2, 10, 4, 4, 2, 2, 8, 2,
   2, 2, 4, 2, 2, 2, 2, 10, 2, 2, 2, 2, 10, 2, 4, 2, 2, 2, 2, 2, 2, 8, 2, 2, 2, 4, 12, 4, 4, 2,
   2, 2, 4, 2, 2, 10, 2, 2, 2, 4, 4, 12, 0x1a73246e6002253d682c08235, 4, 8, 2, 6, 2, 2, 2, 2,
   0x1a73246c7040252df04148235, 2, 2, 2, 6, 2, 12, 2, 0x1a73246e6040252de88148235, 6, 2, 10, 2,
   2, 2]

private theorem ref17_11_3 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T11 →
      List.ofFn d.pm = [15, 1, 1, 1, 2, 2, 4, 2, 8, 8, 4, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_11_3) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `11`, slice `0` (`[0, 4)`). -/
theorem ref17_S23_t11 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T11)
    (hpm : List.ofFn d.pm ∈ canonMs17T11S0) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, (canonMs17T11S0_length ▸ (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_11_0 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_11_1 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_11_2 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_11_3 d hem (Option.some.inj h).symm
  | _ + 4, hk, _ => omega

end

end PaperLib.PointConfiguration
