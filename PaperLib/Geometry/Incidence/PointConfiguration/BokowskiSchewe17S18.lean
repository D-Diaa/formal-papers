module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweDecomp
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M3
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M4

import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweSound

/-!
# Bokowski–Schewe `(17_4)` Stage-3 Refutation Shard `S18`

Leaf-witnessed Stage-3 backtrack refutations (`checkM17` / `checkM17Mask`) for `(17_4)`.
-/

namespace PaperLib.PointConfiguration

public section

private def wits17_6_188 : List ℕ :=
  [2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2,
   2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_188 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 8, 2, 4, 2, 8, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_6_188) (by decide)

private def wits17_6_189 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 4, 2, 4, 4, 2, 2, 2, 2, 6, 2, 4, 2, 4, 2, 2, 2, 2, 4, 2, 2, 4, 2, 6, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 10, 16, 2, 4, 4, 6, 2, 2]

private theorem ref17_6_189 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 8, 2, 8, 1, 2, 4, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_189) (by decide)

private def wits17_6_190 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 4, 2, 2, 2, 4, 2, 8, 4, 2, 26, 2, 4, 6, 2, 2,
   2, 2, 2, 2, 10, 4, 2, 2, 2, 4, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_190 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 8, 2, 8, 2, 4, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_190) (by decide)

private def wits17_6_191 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_191 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 8, 4, 4, 1, 2, 2, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_191) (by decide)

private def wits17_6_192 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_192 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 8, 4, 4, 2, 2, 1, 8, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_192) (by decide)

private def wits17_6_193 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 6, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2]

private theorem ref17_6_193 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 8, 4, 4, 2, 8, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_193) (by decide)

private def wits17_6_194 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 4, 4, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 4, 2, 2, 2,
   2, 2, 2, 2, 2, 4, 4, 2]

private theorem ref17_6_194 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 8, 4, 8, 1, 2, 2, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_194) (by decide)

private def wits17_6_195 : List ℕ :=
  [6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 4, 2, 6, 4, 2, 2, 4, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_195 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 8, 4, 8, 2, 2, 1, 4, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_195) (by decide)

private def wits17_6_196 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem ref17_6_196 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T6 →
      List.ofFn d.pm = [3, 5, 10, 13, 8, 4, 8, 2, 4, 1, 2, 0, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_6_196) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `6`, slice `5` (`[188, 197)`). -/
theorem ref17_S18_t6 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T6)
    (hpm : List.ofFn d.pm ∈ canonMs17T6.drop 188) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, ((show (canonMs17T6.drop 188).length = 9 from rfl) ▸
      (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_6_188 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_6_189 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_6_190 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_6_191 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_6_192 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_6_193 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_6_194 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_6_195 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_6_196 d hem (Option.some.inj h).symm
  | _ + 9, hk, _ => omega

private def wits17_7_0 : List ℕ :=
  [0x14b48cc02be0d3848c13907af, 0x14b1a5f069805230e170907af, 0xd0429af5b0e54b8402047905,
   0x1825390b799a908cb001c875f, 0xd0521872b5eb1012e0907905, 0x182728cd4a16f2c023380875f,
   0x2873da24a96c38c86800b3b7, 0x10173cc4289a95a867041963f, 0x1057b96a619a9188870403431,
   0x1300944469cc37200b53d8837, 0x1017b96a609a931067040b3b7, 0xa873da64a96c390438003431,
   0x1691aa0e694c023028788e6ad, 0x12b50cc503a0d4058413ce6ad, 0x209284c71904d5810e7a98837,
   0x287b9a2490c538d4b801963f, 0x130284e61888d02dc87a98837, 0x16950ca6041cd0a08c13ce6ad,
   0x12b1a9d0698a061101788e6ad, 0x10573ccd4ad4c21c628003431, 0x1017b84d4988519d6a801963f,
   0x287b94b63449218e3040b3b7, 0x20909482698e34396053d8837, 0x2873c862b44952ce3041963f,
   0x10173c4d4ad4c19cc4800b3b7, 0xa87b94b634c910ce40403431, 0x4c729a64ad0f81461380875f,
   0x206520ec2bdab009c90907905, 0x206429ed59d85724022047905, 0x16a48c062c1ed09d8413907af,
   0x16a1a60f680c56102770907af, 0x4c539687b4c91860501c875f]

private theorem ref17_7_0 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 3, 3, 4, 8, 4, 8, 1, 4, 8, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_7_0) (by decide)

private def wits17_7_1 : List ℕ :=
  [0x2063b1ed5a544714024047839, 0x12a1acc02b5ee09d841410943, 0x12a1ac062b5ee38584141091d,
   0x1235a9b0798a061028708e33d, 2, 0x206431cd52d2479402384776f, 0x4c535c63ad0f8146448023a3,
   0xec1c1486a42f72c052184539]

private theorem ref17_7_1 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 3, 5, 4, 8, 1, 8, 2, 4, 8, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_7_1) (by decide)

private def wits17_7_2 : List ℕ :=
  [0x16352405341ed4048c138e2eb, 0x1c22ac6f5198d02204484f687, 0x1e819426724101114c59da78f,
   0x12352ce80b60e2808c13cc841]

private theorem ref17_7_2 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 3, 5, 4, 8, 1, 8, 4, 4, 8, 2, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_7_2) (by decide)

private def wits17_7_3 : List ℕ :=
  [0x20661ded42925710025847497, 0x1635260d794c061028708e97f, 0x1634aa0f698a061027709077b,
   0x1c658450228ed0206c495e8eb, 0x20661ded42544714025847593, 0x8b6bd8e328b008d0712417d7,
   0x1634aa0d71d0161006788a947, 0xe9341ac595c853c0110c8949, 0x14f394230216d341c22312891]

private theorem ref17_7_3 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 3, 5, 4, 8, 2, 8, 1, 4, 8, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_7_3) (by decide)

private def wits17_7_4 : List ℕ :=
  [0x12352ca60360f3848c139042b, 0x20609ca91b848029ed611777b, 0x1235a8e80b60e2808c13cc915,
   0xb531a12b90379a07490584f, 0x2015216373d870192d2889481, 0x1e81944d224100994c59dc619]

private theorem ref17_7_4 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 3, 5, 4, 8, 2, 8, 4, 4, 8, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_7_4) (by decide)

private def wits17_7_5 : List ℕ :=
  [0x207609434bd6d019c1220b473, 0x4d4c14c5a02e218e303cb3af, 0x12a1adcd820e1230c0788a857, 46,
   0x14062c89199e70c0ad70910b5, 0x12a58ca0335d009d8413d0593, 42, 0x1691aa0d780a6230e17090827,
   0xe04a0a258e0a23d8e69832ff, 42, 0xe04244c28dea2416e6983675, 0xa62da14b905809e620cf639,
   0x12b1a9af8140661101708e831, 0xa46a9e902cce1c107604467d]

private theorem ref17_7_5 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 3, 5, 4, 8, 4, 8, 1, 4, 8, 2, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_7_5) (by decide)

private def wits17_7_6 : List ℕ :=
  [0xb629a82b84481de30a4d775, 0x16a48e0e6940661027789063d, 0x10371580519e221c2d5a617cb,
   0x14b48dcd7940623028808e70f, 0x16a1a405341ed0a184138e4b3, 0x6572ce0431e66848a48a17d9, 46,
   0x12b50dae81805610277890839, 0x1691a8e80c1cd0198413ca6b1, 0x1491ad070b9af01984140a4d3,
   0xe64c1c542d8d0054f18883c7, 0x14062d0220de72c12d718327f, 0x14b48dcd7a027610a0808c4a7,
   0xc5a9e7234a1722021a4d641, 0x305216969de3638c011492e5, 0xe04244c28dea2416e6983683,
   0x12b1a8e80ba0d3018413ca56b, 0x6e230aa7ae016992011d17d5, 2, 0x1003a582299cb0c14f68c969d, 50,
   0x12a58daf8180561028708e58b, 0x122731a641e0a2bc8358024a9]

private theorem ref17_7_6 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 3, 5, 4, 8, 4, 8, 2, 4, 8, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_7_6) (by decide)

private def wits17_7_7 : List ℕ :=
  [42, 42]

private theorem ref17_7_7 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 3, 12, 4, 8, 1, 2, 4, 4, 8, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_7_7) (by decide)

private def wits17_7_8 : List ℕ :=
  [0x1491ad070bdcd0148c140c631, 0x1c13320a180e85bc45225b4e7]

private theorem ref17_7_8 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 3, 12, 4, 8, 1, 4, 2, 4, 8, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_7_8) (by decide)

private def wits17_7_9 : List ℕ :=
  [0x12e20c277ad80134d02a91559, 0x1502844d5906e7b120320f2b1, 0x1301ad4d390a07844c7191631, 40,
   0x13020468288cf02dae61d5329]

private theorem ref17_7_9 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 3, 12, 4, 8, 1, 4, 4, 8, 8, 1, 2, 2] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_7_9) (by decide)

private def wits17_7_10 : List ℕ :=
  [0x1491aded800c5610e170905ef, 0x472c14c024c3691015b9f985, 0x12b50ce143a0d2808c13cc5ad, 42,
   0xe32c14c01922234285b9f7e7, 42, 0x16a0320d29867111014bdd81f, 42, 42,
   0x1491aded818a0230e170907d5, 40, 0x12a1aded814c06102770907d5, 40, 0x14b0320d28cc7208284bdd81f,
   40, 40, 0x672c14c024c2691015b9f7e7, 0x16950ce1441cd0158413cc5ad, 0xe22c14c01923234285b9f985,
   0x12a1aded818052302770905ef]

private theorem ref17_7_10 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 3, 12, 4, 8, 4, 8, 1, 4, 8, 1, 2, 2] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 3) (F3 := 1)
    (wits := wits17_7_10) (by decide)

private def wits17_7_11 : List ℕ :=
  [0x1635260f700c523028688e2e3, 0x1434aded718a023028808e82b, 0x1e9110e0819a30ad45621c3a3,
   0x1434add0680a661101788e817, 0x1a32a02e580ec4bc4a3408477, 0x1c41a6086818b31c450a9f477, 2,
   0x12352c283b9af28184140c785, 6]

private theorem ref17_7_11 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 5, 1, 8, 2, 8, 2, 4, 8, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_7_11) (by decide)

private def wits17_7_12 : List ℕ :=
  [0x16c028647220d308e1495f48f, 0x2b799803b8a3489aa8208497, 34, 0x1434adee680a6230e1809038d,
   0x2e43c853244d52ce30419359, 0x68719eb11c096b0a12414767, 0xa62da133ce2811c94147767,
   0x68699e411d20730aa5c025bf]

private theorem ref17_7_12 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 5, 1, 8, 4, 8, 2, 2, 8, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_7_12) (by decide)

private def wits17_7_13 : List ℕ :=
  [0x1691aa0f680a6610e170902ed, 0x167714201bd223410d231436b, 0xae4a0e66906178970501858b,
   0x2672da51a8827a58744007ff, 0x1691aa0d71c28610a0788c92b, 0x163524c5041ee09c8c13502a5,
   0x1c331c305010c4b44b2bc8627, 4]

private theorem ref17_7_13 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 5, 1, 8, 4, 8, 2, 4, 8, 2, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_7_13) (by decide)

private def wits17_7_14 : List ℕ :=
  [0x2f439a91314b38ca4800d391, 0x14b48d013b9af28184140c6a1, 0xc5a9c61bce4809a9404b48d,
   0x2b799203b544609c5820648d, 0x4c5b5c830c818154f480e33f, 14, 0x2a81580438c3489ab79c88e3,
   0x1eb09862629c4380ad82128e3, 0x2a81580438c3489ab79c85a7, 0x2e43d4c5b449214e3040d3b3,
   0x16a48cc02bdb00a08c138e4cb, 0x1cb30409441ac2886a391f627, 6, 0x666a1eb11c0a730a124127a9, 2,
   0x10e2bd4c599a910c870403535, 54, 0x1634aa0d714c023028788e573, 0x1434aded700c5230e18090671,
   0x1003a42e608ca234a37c1792b, 0x16e2bc62099ac3a48a04112a5, 0xb629e33c044725a62a038f1,
   0x68699e411c0a730a95c0243d, 0xb629c34c04479da62a03449, 0x667a1ab11d20730a12414493]

private theorem ref17_7_14 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 5, 2, 8, 4, 8, 1, 2, 8, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_7_14) (by decide)

private def wits17_7_15 : List ℕ :=
  [0x1235a8a60360f09d8413908e9, 0x12b50dcf680a661101808e3f7, 0x16c028704152d11c8e305f56b,
   0x1235a8a60360f09d841390909, 0x10e2bd6a6192d10c87040393b, 0x85301817a46b3a848741b8e9,
   0x2e43d8b53522214e3040d3bb, 0x10e0bd8b5344921467040d37b, 0x12b50dcf69d0161005808c9c3, 4,
   0x2e43d4b63522214e3040d3b9, 0x14b48dee6a0e123006808a93b, 0x1634a8c5041ed09c8c13909a7,
   0xaf4396a63526104e404073f7, 6, 0x12b50daf72027610a0808c3b9, 0x1a2490ae4014c0bc675c0c56b]

private theorem ref17_7_15 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 5, 2, 8, 4, 8, 2, 4, 8, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_7_15) (by decide)

private def wits17_7_16 : List ℕ :=
  [2, 0x85300695858f40947839b4cb, 0x10f2b8c96ad4c21c628003671, 0x12f31c506216e005aa19487a9,
   0xb629c22352578e07404d493, 0xb629e734064725a20a0b43d, 6]

private theorem ref17_7_16 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 5, 4, 8, 4, 8, 1, 2, 8, 2, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_7_16) (by decide)

private def wits17_7_17 : List ℕ :=
  [0x12352dcd81d01610c0788a769, 42, 0x1235a8e80b9b03018413ca769, 46, 0x1e709865740880292d589983b,
   0x1e73060440cae4b40a12d983b, 14, 42, 42, 0xea6b968831e910485198198f,
   0xea7358f4ad102144130c198f, 42, 46, 0x1435a4062b9f04048c134e2c5, 0xc37216d628e0790251412913,
   0x6669dca62160814440bd23c1]

private theorem ref17_7_17 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 6, 1, 8, 2, 8, 2, 4, 8, 1, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_7_17) (by decide)

private def wits17_7_18 : List ℕ :=
  [0x1e960c052402812d47335d677, 42, 0x1837a4ed710051202b51a154f, 42, 0x1634aa0d780c52302770902f7,
   42, 0x6569dcb32009830440bd4385]

private theorem ref17_7_18 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 6, 1, 8, 4, 8, 2, 2, 8, 1, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_7_18) (by decide)

private def wits17_7_19 : List ℕ :=
  [0x1235a8c50360f0a184138e413, 0x1235a8a6035f00a184138e9a1, 66, 0x1e73060e40cad4900a1317165, 14,
   0x1491adcf800a661028688e2c7, 0x2c8356e1a84f3a0864941647, 0x12a1adcd81c28610a0788c563,
   0x1634a8a6041ae0a18413ce54f]

private theorem ref17_7_19 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 6, 1, 8, 4, 8, 2, 4, 8, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_7_19) (by decide)

private def wits17_7_20 : List ℕ :=
  [42, 0x1e8028b00ac8d13067499c79b, 42, 0x1e8501646960119c4c325c79b, 0xc37216d628e0790251412911,
   0x2672da82a4e07b1441c043f5, 0x6669dca62160814440bd23bf]

private theorem ref17_7_20 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 6, 2, 8, 1, 8, 2, 4, 8, 1, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_7_20) (by decide)

private def wits17_7_21 : List ℕ :=
  [0x16a48c283c1cd3018413ca7c1, 66, 66, 34, 0x14958ca033e0d09d841390983, 34]

private theorem ref17_7_21 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 6, 2, 8, 4, 8, 1, 2, 8, 1, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_7_21) (by decide)

private def wits17_7_22 : List ℕ :=
  [42, 0xc52dc913cc36a20429c388b, 0xca7056c68d05810e013d26e3, 0x265b9403b505491ec80c44f1]

private theorem ref17_7_22 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 6, 2, 8, 4, 8, 2, 4, 8, 1, 1, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_7_22) (by decide)

private def wits17_7_23 : List ℕ :=
  [14, 0xcb69c61228ae43e020312881, 0xe9791418386c0096d2a0c809, 0xe923dcc1aa015b402414c809, 34, 14]

private theorem ref17_7_23 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 6, 4, 8, 4, 8, 1, 2, 8, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_7_23) (by decide)

private def wits17_7_24 : List ℕ :=
  [0x12b1a8a60360f40584138e8b1, 0x12b50db0794c061101708e8b1, 42, 0x12b50db071d01230a0788c881]

private theorem ref17_7_24 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 6, 4, 8, 4, 8, 2, 2, 8, 1, 1, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 1) (F3 := 2)
    (wits := wits17_7_24) (by decide)

private def wits17_7_25 : List ℕ :=
  [0x1e93060510c886b80b3b150b1, 0x656a0ca089c43a5ec82c08ff]

private theorem ref17_7_25 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 9, 1, 8, 2, 4, 2, 4, 8, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_7_25) (by decide)

private def wits17_7_26 : List ℕ :=
  [0x1627148a825006986f09d949d]

private theorem ref17_7_26 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 9, 1, 8, 2, 4, 2, 8, 8, 2, 4, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_7_26) (by decide)

private def wits17_7_27 : List ℕ :=
  [50, 34, 0x16c028647220d118e1495f41b, 0x1a519d2e104d05a00a231e4fb, 42]

private theorem ref17_7_27 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 9, 1, 8, 4, 4, 2, 2, 8, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_7_27) (by decide)

private def wits17_7_28 : List ℕ :=
  []

private theorem ref17_7_28 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 9, 1, 8, 4, 4, 2, 8, 8, 2, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_7_28) (by decide)

private def wits17_7_29 : List ℕ :=
  [0x1c9090af3816c336031291427, 42]

private theorem ref17_7_29 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 9, 1, 8, 4, 8, 2, 2, 8, 2, 4, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_7_29) (by decide)

private def wits17_7_30 : List ℕ :=
  [0x163524c5041af0a184138e2fd, 0x82729a519961825883bc05bb, 44, 0x83a5851386b811ea6983667, 34]

private theorem ref17_7_30 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 9, 1, 8, 4, 8, 2, 4, 8, 2, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_7_30) (by decide)

private def wits17_7_31 : List ℕ :=
  [0x6a4adee69d01610c0808a491, 0x14b48cc503dcd4048c140e9c5, 0x6a5a5af81406610e17090453, 6,
   0x1028116c019e13b465525d4e1, 50, 0x12b50c283b5cf01584140c7a1, 0x6b4a9f0698a061101708e8b9, 54,
   18]

private theorem ref17_7_31 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 9, 2, 8, 4, 4, 1, 2, 8, 2, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_7_31) (by decide)

private def wits17_7_32 : List ℕ :=
  [0x16950dcf6980523101808e859, 6, 0x6a4acc503e0d40584138e427, 0xad1402479d2830d6a70197a1,
   0x16a48dcd784e861005808c845]

private theorem ref17_7_32 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 9, 2, 8, 4, 4, 2, 8, 8, 1, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_7_32) (by decide)

private def wits17_7_33 : List ℕ :=
  [0xa272d4481c08635e30a4d665, 40, 0x12a58c05335f009d8413903b1, 0x1a91418a5850e3106703cb3ab]

private theorem ref17_7_33 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 9, 2, 8, 4, 8, 1, 2, 8, 2, 4, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_7_33) (by decide)

private def wits17_7_34 : List ℕ :=
  [52, 0x1c32adea0c08c1340931d1427, 4, 0x163524c5041af09c8c1390869, 0x1cc0acea8248d1146f020c4e1,
   0x4d4c101714c438d4b7819705, 0x1055396f3b1a2192060242543]

private theorem ref17_7_34 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 9, 2, 8, 4, 8, 2, 4, 8, 1, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_7_34) (by decide)

private def wits17_7_35 : List ℕ :=
  [34, 0x82729a32b0268250b3bc07a7, 40, 0x12d1100a7b968304e361607eb, 18,
   0x82729a32982c8250b3bc07db, 18, 0x161815a6181097304a3bc8427, 0x8e12ca36c1273050a601e64f]

private theorem ref17_7_35 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 9, 4, 8, 4, 8, 1, 2, 8, 2, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_7_35) (by decide)

private def wits17_7_36 : List ℕ :=
  [0x1a5141093848f530c303974fb, 0x16a48cc503db009d8413903ab, 0x140641a44bca372c4131d0479,
   0x10b2b84d63d47818644802555]

private theorem ref17_7_36 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 9, 8, 8, 4, 4, 1, 2, 8, 2, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 0) (F3 := 3)
    (wits := wits17_7_36) (by decide)

private def wits17_7_37 : List ℕ :=
  [0x6e231467ae0101da24951951, 0x6f31d250ac0a821c46b055ff, 0x1e33980b515217120863455ff,
   0x147735ec4a20b2144130c1545, 0x1c36120b0994f688072a51951]

private theorem ref17_7_37 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 10, 1, 8, 2, 4, 2, 4, 8, 1, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_7_37) (by decide)

private def wits17_7_38 : List ℕ :=
  [0x1a5808e84902f6286603970df]

private theorem ref17_7_38 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 10, 1, 8, 2, 4, 2, 8, 8, 1, 4, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_7_38) (by decide)

private def wits17_7_39 : List ℕ :=
  [0x6a4adaf81406610e170904bd, 42]

private theorem ref17_7_39 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 10, 1, 8, 4, 4, 2, 2, 8, 1, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_7_39) (by decide)

private def wits17_7_40 : List ℕ :=
  []

private theorem ref17_7_40 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 10, 1, 8, 4, 4, 2, 8, 8, 1, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_7_40) (by decide)

private def wits17_7_41 : List ℕ :=
  [0x1805aa0d21cc2439230bcb26d, 40, 0x12352daf8140623028708e7e3]

private theorem ref17_7_41 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 10, 1, 8, 4, 8, 2, 2, 8, 1, 4, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_7_41) (by decide)

private def wits17_7_42 : List ℕ :=
  [0x163524c5041af0a08c138e61b, 42]

private theorem ref17_7_42 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 10, 1, 8, 4, 8, 2, 4, 8, 1, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_7_42) (by decide)

private def wits17_7_43 : List ℕ :=
  [0x12352d070b5ee3008c140a5a1, 0x695a9ed71d01230c0808a5a1]

private theorem ref17_7_43 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 10, 2, 8, 1, 4, 2, 4, 8, 1, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_7_43) (by decide)

private def wits17_7_44 : List ℕ :=
  []

private theorem ref17_7_44 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 10, 2, 8, 1, 4, 2, 8, 8, 1, 4, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 0) (F2 := 3) (F3 := 1)
    (wits := wits17_7_44) (by decide)

private def wits17_7_45 : List ℕ :=
  [42, 0x6a5a5cf6940623101808e551, 0x6a5a5af7140623101808e94b, 34, 34]

private theorem ref17_7_45 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 10, 2, 8, 4, 4, 1, 2, 8, 1, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_7_45) (by decide)

private def wits17_7_46 : List ℕ :=
  []

private theorem ref17_7_46 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 10, 2, 8, 4, 4, 2, 8, 8, 1, 1, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_7_46) (by decide)

private def wits17_7_47 : List ℕ :=
  [0x6b338a1820e06114f6a455a1, 42, 0x14958c0533e0d09c8c13902f5, 0xb628824b903815e769833ef]

private theorem ref17_7_47 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 10, 2, 8, 4, 8, 1, 2, 8, 1, 4, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_7_47) (by decide)

private def wits17_7_48 : List ℕ :=
  [42, 0x12b50df069805230e170909cb, 0x1434aca603dcd0a184140e38f]

private theorem ref17_7_48 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 10, 2, 8, 4, 8, 2, 4, 8, 1, 1, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_7_48) (by decide)

private def wits17_7_49 : List ℕ :=
  [0x1823c0860242e1a90d2adf72f, 0x14958ca033e0d09c8c1390307, 0x1691a9af7050761005808c567,
   0x12b50c27435cf2808c140c567, 0x4c81d2e090066a143595f72f]

private theorem ref17_7_49 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 10, 4, 8, 4, 8, 1, 2, 8, 1, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_7_49) (by decide)

private def wits17_7_50 : List ℕ :=
  [40, 0x18e10c078116d3050a495e501, 0x1cc1888d580f0520262a5e501, 0x1a51a1c4585e64b00712a04f3,
   0xad40c267b9643818950a04f3]

private theorem ref17_7_50 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 10, 4, 8, 4, 8, 2, 2, 8, 1, 1, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 1) (F3 := 0)
    (wits := wits17_7_50) (by decide)

private def wits17_7_51 : List ℕ :=
  [0x12a58ce143a0d2808c13cc617, 0x1491adcd81d01610a0788c617]

private theorem ref17_7_51 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 10, 8, 8, 4, 4, 1, 2, 8, 1, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 3) (F3 := 1)
    (wits := wits17_7_51) (by decide)

private def wits17_7_52 : List ℕ :=
  [0x12b50df0698056102770904bb, 0x47794ce0ac0a20d0d4b21307, 0x1691a8c503db03858413904bb]

private theorem ref17_7_52 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 10, 8, 8, 4, 4, 2, 2, 8, 1, 1, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 3) (F3 := 1)
    (wits := wits17_7_52) (by decide)

private def wits17_7_53 : List ℕ :=
  [0xae1a1a222cef09989502047d, 46, 16, 0x6a4aded81805230e1709046d, 0x1b028928391e162866039755f]

private theorem ref17_7_53 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 1, 8, 2, 4, 2, 4, 8, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_7_53) (by decide)

private def wits17_7_54 : List ℕ :=
  []

private theorem ref17_7_54 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 1, 8, 2, 4, 2, 8, 8, 1, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_7_54) (by decide)

private def wits17_7_55 : List ℕ :=
  [42, 6, 0x1634a9ed7050723005808c475, 0x1477357043d8929023308177f, 2, 42]

private theorem ref17_7_55 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 1, 8, 2, 8, 2, 4, 8, 1, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_7_55) (by decide)

private def wits17_7_56 : List ℕ :=
  []

private theorem ref17_7_56 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 1, 8, 4, 4, 2, 2, 8, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_7_56) (by decide)

private def wits17_7_57 : List ℕ :=
  [40]

private theorem ref17_7_57 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 1, 8, 4, 4, 2, 8, 8, 1, 2, 2] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_7_57) (by decide)

private def wits17_7_58 : List ℕ :=
  [0xad40c267b88b3814c48a057d, 34]

private theorem ref17_7_58 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 1, 8, 4, 8, 2, 2, 8, 1, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_7_58) (by decide)

private def wits17_7_59 : List ℕ :=
  [0x1435a4a0339f00a08c134e2d9, 52, 0x1634a8a033e0d09d841390733]

private theorem ref17_7_59 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 1, 8, 4, 8, 2, 4, 8, 1, 2, 2] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_7_59) (by decide)

private def wits17_7_60 : List ℕ :=
  [42, 0x1003a446511e16b06b838b543, 46, 0x1434ace80ba0d3008c13ca3ef]

private theorem ref17_7_60 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 2, 8, 1, 4, 2, 4, 8, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_7_60) (by decide)

private def wits17_7_61 : List ℕ :=
  [40, 0xe453d0e1a6016ac0561844eb]

private theorem ref17_7_61 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 2, 8, 1, 4, 2, 8, 8, 1, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_7_61) (by decide)

private def wits17_7_62 : List ℕ :=
  [42, 14, 42, 0xaf38d008382b60889519a743, 0x201391a24018b725e5328744d, 66,
   0x163525af700a661101808e865]

private theorem ref17_7_62 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 2, 8, 1, 8, 2, 4, 8, 1, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_7_62) (by decide)

private def wits17_7_63 : List ℕ :=
  [42, 34, 0xca805203b5eb28c4e4119489, 0x14b48c27439af0148c140c4cd]

private theorem ref17_7_63 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 2, 8, 4, 4, 1, 2, 8, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_7_63) (by decide)

private def wits17_7_64 : List ℕ :=
  [40]

private theorem ref17_7_64 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 2, 8, 4, 4, 2, 8, 8, 1, 1, 2] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_7_64) (by decide)

private def wits17_7_65 : List ℕ :=
  [0xca820401a5cc395af091734f, 42]

private theorem ref17_7_65 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 2, 8, 4, 8, 1, 2, 8, 1, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_7_65) (by decide)

private def wits17_7_66 : List ℕ :=
  [0x14958df0694c061028708e661, 44, 0x14958df0698a06102770909cd]

private theorem ref17_7_66 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 2, 8, 4, 8, 2, 4, 8, 1, 1, 2] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_7_66) (by decide)

private def wits17_7_67 : List ℕ :=
  [0x1eb0994e20ce56b1001412711, 0x12352d013b9af3008c140a9bd, 0x6b525cf69d01610c0808a397, 8, 42]

private theorem ref17_7_67 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 4, 8, 1, 2, 2, 4, 8, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_7_67) (by decide)

private def wits17_7_68 : List ℕ :=
  [40]

private theorem ref17_7_68 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 4, 8, 1, 2, 2, 8, 8, 1, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_7_68) (by decide)

private def wits17_7_69 : List ℕ :=
  [0x6a5a5d06a027610c0788a9e3, 0x6b4a9ed71c28230c0808a4cf, 34, 0x6952daf8180523101708e2fb, 34]

private theorem ref17_7_69 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 4, 8, 1, 4, 2, 2, 8, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_7_69) (by decide)

private def wits17_7_70 : List ℕ :=
  [40]

private theorem ref17_7_70 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 4, 8, 1, 4, 2, 8, 8, 1, 2, 2] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_7_70) (by decide)

private def wits17_7_71 : List ℕ :=
  [0x16a1a4062c1ed3848c1390447, 50, 0x1e80260c1056e29d44199a3c9, 0x502b5e12316a30d077013541]

private theorem ref17_7_71 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 4, 8, 1, 8, 2, 2, 8, 1, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_7_71) (by decide)

private def wits17_7_72 : List ℕ :=
  [66, 14, 34, 34]

private theorem ref17_7_72 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 4, 8, 1, 8, 2, 4, 8, 1, 2, 2] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_7_72) (by decide)

private def wits17_7_73 : List ℕ :=
  [0x2a8156f69c09138c32219397, 34, 0x941dab240c11a9c27b0b5c7, 0x6a4adae818a023101788e771,
   0x20922d88300616a9e5708f48b, 34]

private theorem ref17_7_73 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 4, 8, 2, 4, 1, 2, 8, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_7_73) (by decide)

private def wits17_7_74 : List ℕ :=
  [0x14958df0680c5610e1709071f, 0x695a8062b5f00a184138e2df]

private theorem ref17_7_74 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 4, 8, 2, 4, 2, 8, 8, 1, 1, 2] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_7_74) (by decide)

private def wits17_7_75 : List ℕ :=
  [0x104640230152f599a7129d35d, 0x14279161300f040d8d724a443, 0x163525ee684e823006808a55f,
   0x163525ee6a02723006808a4a5, 52, 18, 0x1434adae820e123006788a655, 52, 52]

private theorem ref17_7_75 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 4, 8, 2, 8, 1, 2, 8, 1, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_7_75) (by decide)

private def wits17_7_76 : List ℕ :=
  [0x10382de90a9ae2004c29cd443, 48, 0x1435a405339f00a08c134e2d7, 42, 48,
   0x4e4b1a730c047a20a584a78b, 42, 0x8a4360149dc37acc26140463]

private theorem ref17_7_76 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 4, 8, 2, 8, 2, 4, 8, 1, 1, 2] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_7_76) (by decide)

private def wits17_7_77 : List ℕ :=
  [0x1a329d6e2010a4c02613d868d, 34, 40, 0x18d188cf5110e580a13a60311, 0x1491aded800c561101708e443]

private theorem ref17_7_77 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 4, 8, 4, 8, 1, 2, 8, 1, 2, 2] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 0) (F3 := 2)
    (wits := wits17_7_77) (by decide)

private def wits17_7_78 : List ℕ :=
  [0x667aa040a0e02b1cb6a45501, 34, 34]

private theorem ref17_7_78 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 4, 8, 4, 8, 2, 2, 8, 1, 1, 2] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 0) (F3 := 2)
    (wits := wits17_7_78) (by decide)

private def wits17_7_79 : List ℕ :=
  [0x1634aa0d700c561028788e7e9, 0x1b011507485e4530c303974eb, 34]

private theorem ref17_7_79 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 8, 8, 1, 2, 2, 4, 8, 1, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_7_79) (by decide)

private def wits17_7_80 : List ℕ :=
  [0x1635260e6a0e161006788a57d]

private theorem ref17_7_80 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 8, 8, 1, 4, 2, 2, 8, 1, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_7_80) (by decide)

private def wits17_7_81 : List ℕ :=
  [0x1434ace80b9ed3008c140a803, 34]

private theorem ref17_7_81 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 8, 8, 1, 4, 2, 4, 8, 1, 2, 2] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_7_81) (by decide)

private def wits17_7_82 : List ℕ :=
  [0x1634a9cd798a0610e18090741, 0x48731437ae072012d284d769, 0x1434adae820e1610a0788c531]

private theorem ref17_7_82 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 8, 8, 2, 4, 1, 2, 8, 1, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_7_82) (by decide)

private def wits17_7_83 : List ℕ :=
  [46, 0x12352ce80b5ee3008c140a8ff]

private theorem ref17_7_83 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 8, 8, 2, 4, 2, 4, 8, 1, 1, 2] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_7_83) (by decide)

private def wits17_7_84 : List ℕ :=
  [42, 0xc35b8a1820e0611ea6a45491, 0x1491aded800c561101708e2cb, 34, 0x14333dcb121206348129e1443]

private theorem ref17_7_84 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 8, 8, 4, 4, 1, 2, 8, 1, 2, 2] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_7_84) (by decide)

private def wits17_7_85 : List ℕ :=
  [0x14c580b069847191014bdd4bb, 34, 34]

private theorem ref17_7_85 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 5, 12, 8, 8, 4, 4, 2, 2, 8, 1, 1, 2] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 0) (F2 := 3) (F3 := 2)
    (wits := wits17_7_85) (by decide)

private def wits17_7_86 : List ℕ :=
  [0xc15b8f000d056348953c49c3, 0x6a4ad070b5d03008c13ca4e3, 0x6a4ace80b5d03018413ca69b,
   0x6a4ace80b5d03008c13ca579, 0x10b03ccc1a5a2095c7811469b, 0x6a5a4e14360e0188c13ca69b,
   0x6a5a4e14360e0198413ca579, 0x10b780c36244d284ee811469b, 0x6a5a5013b60e0198413ca4e3,
   0xc172ce080ca86b12453c49c3]

private theorem ref17_7_86 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 12, 12, 1, 2, 4, 4, 1, 2, 8, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_7_86) (by decide)

private def wits17_7_87 : List ℕ :=
  [0x824b90f02825634c35c0e55d, 0x10f0260a089cc22ce628da73d, 0x1435a5013b60e0198413ca721, 4,
   0x10382ca0335c7131e12293517, 0x1035c0a6034ee1302f2293517, 0x1434ad070b5d00188c13ca721, 2,
   0x10f482015098e22cc728da73d, 0x82725007a8a1634665c0e55d]

private theorem ref17_7_87 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 12, 12, 1, 2, 4, 8, 1, 2, 4, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_7_87) (by decide)

private def wits17_7_88 : List ℕ :=
  [0xc71b8302ad006348953c4785, 0x1cc10c2b801e7229062a5a739, 0x1cc188077860b4188a495a739,
   0xc770d60404b02258d7a84785, 0x6a4acc02c1af3848c13905a9, 34, 0x6b524e80b5ee2808c140c9c1,
   0x10382c4f490066b981514f401, 0x1cf404a62244d52c670419343, 0x6a5a60f698a0230e170905a9, 34]

private theorem ref17_7_88 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 12, 12, 1, 4, 2, 4, 1, 2, 8, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_7_88) (by decide)

private def wits17_7_89 : List ℕ :=
  [0x1ee0918a588ad3a4c304116ef, 0x1ee0918b508ad49cc304114a9, 0x6b525ee684e861006808a47b,
   0x4733d4b00dc82b43061137ff, 0xe2798687280b0c0ad23137ff, 0x1cf2044d2b16a30ce980116ef,
   0x1cf2044d2b14b30d2780114a9, 0x1634a8283bdae01984140a47b]

private theorem ref17_7_89 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 12, 12, 1, 4, 2, 8, 1, 2, 4, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_7_89) (by decide)

private def wits17_7_90 : List ℕ :=
  [0x258288873062699205bce6b7, 0xa154182191c8481a67ace6b7, 0x1ee404a62244d53067041734d,
   0x1ee0a12d1314b19cc58009395, 0x1cf4058b5244d314670409395]

private theorem ref17_7_90 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 12, 12, 1, 4, 2, 8, 1, 2, 8, 1, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_7_90) (by decide)

private def wits17_7_91 : List ℕ :=
  [0xc15bd05182074b1a472845e5, 0x14182480331c219d6d2a1f5e5, 0xf0025ea0b1c222d0530da5e7,
   0x2053a4800b96613d4d1a1896b, 0xa15c182181e7229a672509b7, 6, 2, 0x254c0ce41c0b6918353c49b9]

private theorem ref17_7_91 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 12, 12, 1, 4, 4, 8, 1, 2, 2, 1, 2, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_7_91) (by decide)

private def wits17_7_92 : List ℕ :=
  [0x164788a14986e01d8d82148f1, 0x6b525070bdcd30184140a6ef, 0x6b524c02b9ed4048c140e3b3,
   0x164788254a06e01d8d8194449, 0x1ee091a51314b30d07801347b, 0x6b525013bdcd30184140a4a9, 34]

private theorem ref17_7_92 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 12, 12, 1, 4, 4, 8, 1, 2, 8, 1, 2, 2] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_7_92) (by decide)

private def wits17_7_93 : List ℕ :=
  [0x18b500648052d1190e395f55d, 4, 0xe054181589e4195a67250517, 0x1203a1c1219621a9ac7c0b721,
   0x246c0457186f5312859c173d]

private theorem ref17_7_93 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 12, 12, 1, 4, 8, 8, 1, 2, 2, 1, 2, 4] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_7_93) (by decide)

private def wits17_7_94 : List ℕ :=
  [0x1ee0a1a91314b19c86800b38d, 0x1435a4062c1ed385841390359, 0x265bc103a0a36348a4b84577,
   0x1687808248cee0958d81947ab, 6, 4, 0x163525013bdcd01584140c5e5, 0x16c5004678d0e0912d39617ab,
   0x1cf205a22b14b30d2780115e5, 0x163525013bdcd01584140c781, 4, 40, 40,
   0x446a42682c0a2b8ef430751f]

private theorem ref17_7_94 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 12, 12, 1, 4, 8, 8, 1, 2, 4, 1, 2, 2] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 3) (F3 := 2)
    (wits := wits17_7_94) (by decide)

private def wits17_7_95 : List ℕ :=
  [34, 0xc772c60096084bd4d2304349, 4, 0x1cf205a22a50730d8a8017891, 34,
   0x1ee09107495a2530660417891, 0xa182ce33200f229cc6a446d7]

private theorem ref17_7_95 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 12, 12, 4, 4, 8, 8, 1, 1, 2, 1, 2, 2] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_7_95) (by decide)

private def wits17_7_96 : List ℕ :=
  [0x12a58c05341af09c8c1390483, 34, 34, 0xa15c00f418e36388a4b44891, 0x14958c27441cd0158413cc731,
   4, 0x1eb60126711aa40870094e9af, 0x16d391c34298f10209284c815, 0xa182ce33200f2298e6a44891,
   0x12a58c27441cd2808c13cc731, 0x16f60126711aa12203094e9af, 0x2582ce33200f511cc6a44891,
   0x1ab391c34298f00930284c815, 4, 0x255c00f418e3731444b44891, 34, 0x14958c05341af385841390483,
   34]

private theorem ref17_7_96 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T7 →
      List.ofFn d.pm = [3, 12, 12, 4, 8, 4, 8, 1, 1, 2, 1, 2, 2] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 0) (F1 := 1) (F2 := 2) (F3 := 3)
    (wits := wits17_7_96) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `7`, slice `0` (`[0, 97)`). -/
theorem ref17_S18_t7 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T7)
    (hpm : List.ofFn d.pm ∈ canonMs17T7) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, ((show canonMs17T7.length = 97 from rfl) ▸
      (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_7_0 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_7_1 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_7_2 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_7_3 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_7_4 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_7_5 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_7_6 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_7_7 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_7_8 d hem (Option.some.inj h).symm
  | 9, _, h => exact ref17_7_9 d hem (Option.some.inj h).symm
  | 10, _, h => exact ref17_7_10 d hem (Option.some.inj h).symm
  | 11, _, h => exact ref17_7_11 d hem (Option.some.inj h).symm
  | 12, _, h => exact ref17_7_12 d hem (Option.some.inj h).symm
  | 13, _, h => exact ref17_7_13 d hem (Option.some.inj h).symm
  | 14, _, h => exact ref17_7_14 d hem (Option.some.inj h).symm
  | 15, _, h => exact ref17_7_15 d hem (Option.some.inj h).symm
  | 16, _, h => exact ref17_7_16 d hem (Option.some.inj h).symm
  | 17, _, h => exact ref17_7_17 d hem (Option.some.inj h).symm
  | 18, _, h => exact ref17_7_18 d hem (Option.some.inj h).symm
  | 19, _, h => exact ref17_7_19 d hem (Option.some.inj h).symm
  | 20, _, h => exact ref17_7_20 d hem (Option.some.inj h).symm
  | 21, _, h => exact ref17_7_21 d hem (Option.some.inj h).symm
  | 22, _, h => exact ref17_7_22 d hem (Option.some.inj h).symm
  | 23, _, h => exact ref17_7_23 d hem (Option.some.inj h).symm
  | 24, _, h => exact ref17_7_24 d hem (Option.some.inj h).symm
  | 25, _, h => exact ref17_7_25 d hem (Option.some.inj h).symm
  | 26, _, h => exact ref17_7_26 d hem (Option.some.inj h).symm
  | 27, _, h => exact ref17_7_27 d hem (Option.some.inj h).symm
  | 28, _, h => exact ref17_7_28 d hem (Option.some.inj h).symm
  | 29, _, h => exact ref17_7_29 d hem (Option.some.inj h).symm
  | 30, _, h => exact ref17_7_30 d hem (Option.some.inj h).symm
  | 31, _, h => exact ref17_7_31 d hem (Option.some.inj h).symm
  | 32, _, h => exact ref17_7_32 d hem (Option.some.inj h).symm
  | 33, _, h => exact ref17_7_33 d hem (Option.some.inj h).symm
  | 34, _, h => exact ref17_7_34 d hem (Option.some.inj h).symm
  | 35, _, h => exact ref17_7_35 d hem (Option.some.inj h).symm
  | 36, _, h => exact ref17_7_36 d hem (Option.some.inj h).symm
  | 37, _, h => exact ref17_7_37 d hem (Option.some.inj h).symm
  | 38, _, h => exact ref17_7_38 d hem (Option.some.inj h).symm
  | 39, _, h => exact ref17_7_39 d hem (Option.some.inj h).symm
  | 40, _, h => exact ref17_7_40 d hem (Option.some.inj h).symm
  | 41, _, h => exact ref17_7_41 d hem (Option.some.inj h).symm
  | 42, _, h => exact ref17_7_42 d hem (Option.some.inj h).symm
  | 43, _, h => exact ref17_7_43 d hem (Option.some.inj h).symm
  | 44, _, h => exact ref17_7_44 d hem (Option.some.inj h).symm
  | 45, _, h => exact ref17_7_45 d hem (Option.some.inj h).symm
  | 46, _, h => exact ref17_7_46 d hem (Option.some.inj h).symm
  | 47, _, h => exact ref17_7_47 d hem (Option.some.inj h).symm
  | 48, _, h => exact ref17_7_48 d hem (Option.some.inj h).symm
  | 49, _, h => exact ref17_7_49 d hem (Option.some.inj h).symm
  | 50, _, h => exact ref17_7_50 d hem (Option.some.inj h).symm
  | 51, _, h => exact ref17_7_51 d hem (Option.some.inj h).symm
  | 52, _, h => exact ref17_7_52 d hem (Option.some.inj h).symm
  | 53, _, h => exact ref17_7_53 d hem (Option.some.inj h).symm
  | 54, _, h => exact ref17_7_54 d hem (Option.some.inj h).symm
  | 55, _, h => exact ref17_7_55 d hem (Option.some.inj h).symm
  | 56, _, h => exact ref17_7_56 d hem (Option.some.inj h).symm
  | 57, _, h => exact ref17_7_57 d hem (Option.some.inj h).symm
  | 58, _, h => exact ref17_7_58 d hem (Option.some.inj h).symm
  | 59, _, h => exact ref17_7_59 d hem (Option.some.inj h).symm
  | 60, _, h => exact ref17_7_60 d hem (Option.some.inj h).symm
  | 61, _, h => exact ref17_7_61 d hem (Option.some.inj h).symm
  | 62, _, h => exact ref17_7_62 d hem (Option.some.inj h).symm
  | 63, _, h => exact ref17_7_63 d hem (Option.some.inj h).symm
  | 64, _, h => exact ref17_7_64 d hem (Option.some.inj h).symm
  | 65, _, h => exact ref17_7_65 d hem (Option.some.inj h).symm
  | 66, _, h => exact ref17_7_66 d hem (Option.some.inj h).symm
  | 67, _, h => exact ref17_7_67 d hem (Option.some.inj h).symm
  | 68, _, h => exact ref17_7_68 d hem (Option.some.inj h).symm
  | 69, _, h => exact ref17_7_69 d hem (Option.some.inj h).symm
  | 70, _, h => exact ref17_7_70 d hem (Option.some.inj h).symm
  | 71, _, h => exact ref17_7_71 d hem (Option.some.inj h).symm
  | 72, _, h => exact ref17_7_72 d hem (Option.some.inj h).symm
  | 73, _, h => exact ref17_7_73 d hem (Option.some.inj h).symm
  | 74, _, h => exact ref17_7_74 d hem (Option.some.inj h).symm
  | 75, _, h => exact ref17_7_75 d hem (Option.some.inj h).symm
  | 76, _, h => exact ref17_7_76 d hem (Option.some.inj h).symm
  | 77, _, h => exact ref17_7_77 d hem (Option.some.inj h).symm
  | 78, _, h => exact ref17_7_78 d hem (Option.some.inj h).symm
  | 79, _, h => exact ref17_7_79 d hem (Option.some.inj h).symm
  | 80, _, h => exact ref17_7_80 d hem (Option.some.inj h).symm
  | 81, _, h => exact ref17_7_81 d hem (Option.some.inj h).symm
  | 82, _, h => exact ref17_7_82 d hem (Option.some.inj h).symm
  | 83, _, h => exact ref17_7_83 d hem (Option.some.inj h).symm
  | 84, _, h => exact ref17_7_84 d hem (Option.some.inj h).symm
  | 85, _, h => exact ref17_7_85 d hem (Option.some.inj h).symm
  | 86, _, h => exact ref17_7_86 d hem (Option.some.inj h).symm
  | 87, _, h => exact ref17_7_87 d hem (Option.some.inj h).symm
  | 88, _, h => exact ref17_7_88 d hem (Option.some.inj h).symm
  | 89, _, h => exact ref17_7_89 d hem (Option.some.inj h).symm
  | 90, _, h => exact ref17_7_90 d hem (Option.some.inj h).symm
  | 91, _, h => exact ref17_7_91 d hem (Option.some.inj h).symm
  | 92, _, h => exact ref17_7_92 d hem (Option.some.inj h).symm
  | 93, _, h => exact ref17_7_93 d hem (Option.some.inj h).symm
  | 94, _, h => exact ref17_7_94 d hem (Option.some.inj h).symm
  | 95, _, h => exact ref17_7_95 d hem (Option.some.inj h).symm
  | 96, _, h => exact ref17_7_96 d hem (Option.some.inj h).symm
  | _ + 97, hk, _ => omega

private def wits17_8_0 : List ℕ :=
  [0x107088ab341c32018d4bd40a3, 26, 28, 28, 26, 28, 28, 0xe8104ac03a041996f53520a3, 28,
   0x107104a060c9072cca7a5a0a3, 26, 26, 26, 26, 26, 26, 28, 26, 0x107088a060c9072cca7a5a0a3,
   0xe8104a65906e830096a9e0a3, 0xe8088ac03a041996f53520a3, 26, 26, 0x107104ab341c32018d4bd40a3,
   28, 26, 0xe8088a65906e830096a9e0a3, 26, 26, 26, 28, 28, 26, 28, 28, 28,
   0x107088ab30c90701896a9e0a3, 26, 28, 28, 26, 28, 26, 26, 26, 28, 26,
   0x107088a0641c322ccf53520a3, 0xe8104a65ba041b00d4bd40a3, 0xe8088ac0106e8196a7a5a0a3,
   0xe8104ac0106e8196a7a5a0a3, 28, 28, 26, 26, 0x107104ab30c90701896a9e0a3, 28,
   0xe8088a65ba041b00d4bd40a3, 26, 26, 26, 26, 28, 0x107104a0641c322ccf53520a3, 26, 26, 26, 26,
   28, 28, 28, 28]

private theorem ref17_8_0 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 3, 3, 4, 8, 4, 8, 4, 8, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_8_0) (by decide)

private def wits17_8_1 : List ℕ :=
  [0x16e10da651528010277c180c3, 28, 28, 36, 36, 36, 6, 28, 6, 2, 28, 8, 8, 8, 8, 36, 10, 28, 28,
   0x107088a05c1c32198f535226b, 28, 2, 0x2a638a41350983d6600ce161, 6,
   0x1235100e794cb6204d81c2123, 28, 2, 6, 26, 0x12a20ca20998b03607439e23f,
   0xe80898628c8e82c096a9e0ab, 28]

private theorem ref17_8_1 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 3, 5, 4, 8, 4, 8, 2, 8, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 1) (F3 := 0)
    (wits := wits17_8_1) (by decide)

private def wits17_8_2 : List ℕ :=
  [6, 4, 0xa971c68685e61418b2280103, 2, 2, 8, 28, 6, 36, 8, 6, 4, 0x1253b86d43c223320b2280103, 8,
   8, 2, 2, 36, 28, 12, 0xa93b8686bc261418b2280103, 4, 6, 36, 28, 2, 2, 8, 8, 12, 4,
   0x12571c6d405e23320b2280103, 6, 28, 6, 8, 36, 2, 2, 8]

private theorem ref17_8_2 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 3, 12, 4, 8, 4, 8, 1, 2, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_8_2) (by decide)

private def wits17_8_3 : List ℕ :=
  [26, 28, 0xcb79db0121c10292c290615b, 0xcc6a9ee2260810cab38026ed, 8, 36, 12, 8, 2, 2, 2, 26, 4,
   36, 16, 8, 36, 42, 26, 0x149190c1395805c1c2435e383, 0x1663bda8740495002c214615b, 26,
   0x186535e9838851890b01c26ed, 28, 36, 36, 4, 16, 4, 8, 2, 2, 2, 36, 28, 12, 8, 44, 28,
   0x12a20cc5604ee82c026a1e383]

private theorem ref17_8_3 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 3, 12, 4, 8, 4, 8, 1, 4, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 2) (F1 := 3) (F2 := 0) (F3 := 1)
    (wits := wits17_8_3) (by decide)

private def wits17_8_4 : List ℕ :=
  [8, 8, 0x8c73d4d2a0eb3044980071fb, 0x8e63d4112cc83b4a304131fb, 16, 4,
   0x14920ca65882f6818871e0059, 10, 4, 6, 0x14448ca063da2099703b90059, 8, 28, 10, 8, 8, 6, 8, 6,
   4, 4]

private theorem ref17_8_4 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 5, 5, 4, 8, 2, 8, 4, 8, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 1) (F2 := 2) (F3 := 0)
    (wits := wits17_8_4) (by decide)

private def wits17_8_5 : List ℕ :=
  [2, 2]

private theorem ref17_8_5 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 5, 6, 4, 8, 1, 8, 2, 8, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_8_5) (by decide)

private def wits17_8_6 : List ℕ :=
  [4, 48, 2, 0x1cc18926690a1800e853d6113, 2, 2, 2, 8, 2, 2, 8, 0x1241a8a05b5e2099903b90057, 2, 2,
   0x20c40d6f080c76a444715582f, 8]

private theorem ref17_8_6 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 5, 6, 4, 8, 1, 8, 4, 8, 2, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 0) (F2 := 2) (F3 := 1)
    (wits := wits17_8_6) (by decide)

private def wits17_8_7 : List ℕ :=
  [8, 8, 2, 34, 28, 18, 28, 2, 2, 2, 2, 2, 36, 2, 18, 8, 28, 28]

private theorem ref17_8_7 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 5, 6, 4, 8, 2, 8, 1, 8, 4, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_8_7) (by decide)

private def wits17_8_8 : List ℕ :=
  [8, 0xea6b9105b1e1190a911810d7, 0x695b9e501d8a13606205109d, 0x8b6bd8e2882a320e380131a1, 28, 4,
   10, 2, 28, 2, 2, 2, 26, 8, 8, 6, 2, 8, 2, 2, 28, 0xcf485056ac7001c82539882f]

private theorem ref17_8_8 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T8 →
      List.ofFn d.pm = [3, 3, 5, 6, 4, 8, 2, 8, 4, 8, 1, 8, 0] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 3) (F1 := 2) (F2 := 0) (F3 := 1)
    (wits := wits17_8_8) (by decide)

/-- Stage-3 refutation for `(17_4)` `E`-type `8`, slice `0` (`[0, 9)`). -/
theorem ref17_S18_t8 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T8)
    (hpm : List.ofFn d.pm ∈ canonMs17T8S0) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, (canonMs17T8S0_length ▸ (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_8_0 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_8_1 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_8_2 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_8_3 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_8_4 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_8_5 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_8_6 d hem (Option.some.inj h).symm
  | 7, _, h => exact ref17_8_7 d hem (Option.some.inj h).symm
  | 8, _, h => exact ref17_8_8 d hem (Option.some.inj h).symm
  | _ + 9, hk, _ => omega

end

end PaperLib.PointConfiguration
