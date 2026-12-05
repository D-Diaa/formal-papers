module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweDecomp
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M4

import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweSound

/-!
# Bokowski–Schewe `(17_4)` Stage-3 Refutation Shard `S25`

Leaf-witnessed Stage-3 backtrack refutations (`checkM17` / `checkM17Mask`) for `(17_4)`.
-/

namespace PaperLib.PointConfiguration

public section

private def w17_11_5_p0 : List ℕ :=
  [2, 4, 2, 2, 2, 2, 14, 2, 0x20a5848878ca011dc96b0c005, 2, 2, 10, 2, 2, 2, 2, 2, 14, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 14, 2, 2, 2, 0x20a5848878c0511dc9634c005, 2, 2, 2, 16, 2,
   2, 2, 2, 8, 2, 2, 2, 2, 12, 2, 2, 2, 2, 2, 12, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 14, 2, 0x150584051bc88389c9634c005, 2, 2, 2, 2, 8, 2, 2,
   14, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem chk17_11_5_p0 :
    checkM17Mask cat17 em17T11 [15, 1, 1, 2, 1, 2, 2, 4, 4, 8, 4, 8, 8]
      1 2 3 0 8388607 w17_11_5_p0 = true := by decide

private def w17_11_5_p1 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 10, 2, 2, 2, 0x150584a01bc88389c96b0c005, 2, 2, 16, 2,
   2, 2, 2, 14, 4, 2, 2, 2]

private theorem chk17_11_5_p1 :
    checkM17Mask cat17 em17T11 [15, 1, 1, 2, 1, 2, 2, 4, 4, 8, 4, 8, 8]
      1 2 3 0 260046848 w17_11_5_p1 = true := by decide

private theorem ref17_11_5 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T11 →
      List.ofFn d.pm = [15, 1, 1, 2, 1, 2, 2, 4, 4, 8, 4, 8, 8] → ¬ DecompGood (by omega) d := by
  refine not_decompGood_of_checkM17Split cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (parts := [
      (8388607, w17_11_5_p0),
      (260046848, w17_11_5_p1)
    ]) (by decide) (by decide) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | hp
  · exact chk17_11_5_p0
  subst hp; exact chk17_11_5_p1

private def w17_11_6_p0 : List ℕ :=
  [4, 6, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 16, 6, 2, 2, 2, 2, 2, 2, 4, 2, 2, 4,
   2, 2, 6, 2, 0x6522568035ee3a82c30a098b, 6, 18, 4, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 4,
   2, 4, 2, 4, 2, 2, 2, 2, 2, 2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 2, 2, 8, 4, 2, 8, 2, 8, 2, 8, 2, 8, 4,
   2, 4, 0x12428c466054773da042e098b, 4, 2, 16, 2, 2, 8, 4, 2, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 4, 2, 2, 2, 4, 4, 2, 2, 2, 4]

private theorem chk17_11_6_p0 :
    checkM17Mask cat17 em17T11 [15, 1, 1, 2, 1, 2, 4, 2, 4, 8, 4, 8, 8]
      1 3 2 0 1048575 w17_11_6_p0 = true := by decide

private def w17_11_6_p1 : List ℕ :=
  [6, 2, 2, 4, 2, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 4, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 14, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   4, 2, 2, 4, 2, 6, 2, 2, 2, 2, 6, 2, 6, 2, 0x6522568035ee3a82c11a098b, 2, 4, 2, 2, 2, 4, 6, 18,
   14, 2, 4, 2, 10, 4, 2, 10, 2, 10, 2, 10, 2, 10, 4, 2, 2, 2, 2, 4, 0x12428cc26054773da05a2098b,
   4, 2, 2, 10]

private theorem chk17_11_6_p1 :
    checkM17Mask cat17 em17T11 [15, 1, 1, 2, 1, 2, 4, 2, 4, 8, 4, 8, 8]
      1 3 2 0 267386880 w17_11_6_p1 = true := by decide

private theorem ref17_11_6 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T11 →
      List.ofFn d.pm = [15, 1, 1, 2, 1, 2, 4, 2, 4, 8, 4, 8, 8] → ¬ DecompGood (by omega) d := by
  refine not_decompGood_of_checkM17Split cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (parts := [
      (1048575, w17_11_6_p0),
      (267386880, w17_11_6_p1)
    ]) (by decide) (by decide) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | hp
  · exact chk17_11_6_p0
  subst hp; exact chk17_11_6_p1

private def wits17_11_7 : List ℕ :=
  [2, 2, 2, 2, 6, 4, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 4, 2, 6, 2, 2,
   4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2]

private theorem ref17_11_7 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T11 →
      List.ofFn d.pm = [15, 1, 1, 2, 1, 2, 4, 2, 8, 8, 4, 4, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_11_7) (by decide)

private def wits17_11_8 : List ℕ :=
  [10, 2, 0x190310251012f19daa72d0011, 6, 12, 6, 2, 4, 8, 0x190310251012f19daa5b90011, 2, 12, 6,
   2, 6, 6, 2, 2]

private theorem ref17_11_8 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T11 →
      List.ofFn d.pm = [15, 1, 1, 2, 1, 4, 4, 2, 2, 8, 4, 8, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 3) (F2 := 2) (F3 := 0)
    (wits := wits17_11_8) (by decide)

private def wits17_11_9 : List ℕ :=
  [4, 0x61301424916883dc7615a00f, 4, 0x233008b428497c1c7615a00f, 4, 0x233008b428497c1c72b1a00f,
   6, 4, 4, 6, 0x61301424916883dc72b1a00f, 4]

private theorem ref17_11_9 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T11 →
      List.ofFn d.pm = [15, 1, 1, 2, 1, 4, 8, 2, 4, 4, 2, 8, 8] → ¬ DecompGood (by omega) d :=
  not_decompGood_of_checkM17 cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (wits := wits17_11_9) (by decide)

private def w17_11_10_p0 : List ℕ :=
  [4, 2, 2, 14, 2, 2, 2, 4, 4, 14, 2, 2, 8, 2, 8, 2, 8, 4, 2, 16, 2, 8, 16, 2, 2, 2, 2, 6, 6, 2,
   4, 2, 2, 14, 2, 2, 4, 2, 2, 4, 14, 8, 2, 2, 8, 2, 8, 4, 2, 16, 2, 8, 2, 16, 2, 2, 6, 2, 6, 2,
   4, 2, 8, 2, 2, 4, 6, 4, 4, 2, 2, 2, 2, 6, 6, 8, 4, 8, 4, 2, 2, 4, 2, 16, 2, 4, 14, 8, 2, 2, 4,
   4, 2, 2, 4, 2, 6, 2, 2, 2, 2, 4, 2, 6, 2, 4, 4, 4, 2, 8, 2, 2, 4, 4, 4, 2, 2, 6, 2, 2, 6, 6,
   8, 4, 8, 4]

private theorem chk17_11_10_p0 :
    checkM17Mask cat17 em17T11 [15, 1, 1, 2, 1, 4, 8, 2, 4, 8, 2, 4, 8]
      1 2 3 0 131071 w17_11_10_p0 = true := by decide

private def w17_11_10_p1 : List ℕ :=
  [2, 2, 2, 4, 16, 2, 4, 14, 2, 8, 2, 4, 4, 4, 2, 6, 2, 2, 2, 2, 2, 2, 2, 4, 2, 6, 4, 4, 16, 8,
   2, 2, 4, 14, 6, 2, 2, 2, 2, 2, 4, 4, 2, 2, 2, 2, 4, 6, 2, 4, 2, 2, 6, 4, 4, 2, 8, 2, 2, 6, 4,
   8, 4, 8, 6, 6, 2, 4, 4, 2, 2, 2, 6, 4, 2, 2, 2, 16, 8, 4, 2, 14, 2, 6, 2, 2, 4, 4, 2, 2, 2, 4,
   6, 2, 2, 4, 2, 2, 2, 6, 4, 4, 2, 2, 8, 2, 6, 4, 8, 4, 8, 6, 6, 2, 4, 4, 2, 2, 2, 6, 4, 2]

private theorem chk17_11_10_p1 :
    checkM17Mask cat17 em17T11 [15, 1, 1, 2, 1, 4, 8, 2, 4, 8, 2, 4, 8]
      1 2 3 0 268304384 w17_11_10_p1 = true := by decide

private theorem ref17_11_10 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T11 →
      List.ofFn d.pm = [15, 1, 1, 2, 1, 4, 8, 2, 4, 8, 2, 4, 8] → ¬ DecompGood (by omega) d := by
  refine not_decompGood_of_checkM17Split cat17_safe
    (F0 := 1) (F1 := 2) (F2 := 3) (F3 := 0)
    (parts := [
      (131071, w17_11_10_p0),
      (268304384, w17_11_10_p1)
    ]) (by decide) (by decide) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | hp
  · exact chk17_11_10_p0
  subst hp; exact chk17_11_10_p1

private def w17_11_11_p0 : List ℕ :=
  [8, 16, 4, 8, 8, 8, 8, 8, 6, 4, 4, 4, 4, 4, 12, 2, 2, 8, 2, 4, 4, 4, 4, 8, 4, 4, 6, 6, 2, 2, 4,
   6, 4, 2, 2, 2, 4, 2, 4, 2, 4, 4, 4, 4, 4, 4, 10, 2, 2, 10, 6, 4, 6, 2, 6, 6, 2, 2, 6, 4, 4, 2,
   6, 4, 6, 2, 2, 4, 2, 4, 8, 6, 6, 6, 6, 6, 6, 2, 10, 10, 12, 12, 10, 2, 2, 4, 6, 10, 6, 4, 6,
   6, 4, 6, 6, 8, 2, 4, 4, 2, 6, 6, 2, 2, 6, 10, 2, 4, 4, 6, 2, 6, 6, 4, 2, 2, 6, 4, 2, 2, 2, 4,
   4, 4, 2, 4, 6, 4, 4, 6, 2]

private theorem chk17_11_11_p0 :
    checkM17Mask cat17 em17T11 [15, 1, 2, 4, 1, 2, 8, 1, 4, 8, 2, 4, 8]
      0 2 3 1 65535 w17_11_11_p0 = true := by decide

private def w17_11_11_p1 : List ℕ :=
  [6, 2, 2, 2, 2, 4, 2, 2, 6, 2, 2, 10, 6, 6, 4, 6, 2, 6, 2, 2, 2, 2, 2, 6, 2, 2, 6, 6, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 4, 8, 2, 4, 2, 2, 4, 2, 2, 2, 4, 4, 2, 6, 4, 4, 4, 6, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 6, 2, 2, 2, 2, 2, 6, 2, 2, 2, 2, 4, 2, 2, 2, 2, 4,
   2, 2, 2, 6, 6, 2, 4, 4, 2, 2, 4, 4, 2, 4, 2, 2, 2, 6]

private theorem chk17_11_11_p1 :
    checkM17Mask cat17 em17T11 [15, 1, 2, 4, 1, 2, 8, 1, 4, 8, 2, 4, 8]
      0 2 3 1 458752 w17_11_11_p1 = true := by decide

private def w17_11_11_p2 : List ℕ :=
  [2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 2, 2, 4, 2, 4, 2, 2, 2, 2,
   6, 4, 4, 4, 2, 4, 4, 2, 4, 2, 2, 2, 2, 6, 2, 2, 6, 2, 2, 2, 2, 10, 8, 8, 10, 8, 6, 4, 4, 4, 4,
   4, 2, 4, 4, 4, 2, 10, 2, 6, 12, 2, 4, 4, 2, 4, 2, 4, 6, 4, 4, 4, 6, 4, 2, 10, 2, 2, 2, 4, 4,
   2, 4, 4, 4, 2, 4, 4, 4, 4, 4, 2, 2, 2]

private theorem chk17_11_11_p2 :
    checkM17Mask cat17 em17T11 [15, 1, 2, 4, 1, 2, 8, 1, 4, 8, 2, 4, 8]
      0 2 3 1 1572864 w17_11_11_p2 = true := by decide

private def w17_11_11_p3 : List ℕ :=
  [2, 6, 2, 2, 8, 4, 2, 2, 2, 2, 4, 2, 4, 2, 2, 2, 2, 4, 2, 2, 4, 4, 2, 4, 4, 4, 4, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 10, 2, 2, 2, 2, 6, 2, 2, 4, 4, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 4, 2, 6, 2, 4, 4, 2, 4, 2, 2, 2, 2, 2, 2, 12, 10, 2, 2,
   2, 2, 2, 2, 2, 2, 10, 4, 2, 4, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2]

private theorem chk17_11_11_p3 :
    checkM17Mask cat17 em17T11 [15, 1, 2, 4, 1, 2, 8, 1, 4, 8, 2, 4, 8]
      0 2 3 1 6291456 w17_11_11_p3 = true := by decide

private def w17_11_11_p4 : List ℕ :=
  [10, 2, 2, 4, 2, 4, 4, 2, 6, 2, 8, 2, 2, 2, 2, 2, 6, 6, 2, 2, 2, 2, 8, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 4, 6, 2, 4, 2, 4, 2, 2, 6, 2, 2, 2, 2, 4, 2, 2, 2, 4, 2, 2, 4, 2, 6, 2, 6,
   2, 2, 4, 4, 2, 8, 2, 2, 8, 2, 2, 8, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2, 4,
   2, 2, 2, 6, 4, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 14, 2, 10, 12, 2, 2, 2, 2, 4, 2, 2, 2, 2,
   4, 2, 4, 2, 2, 2]

private theorem chk17_11_11_p4 :
    checkM17Mask cat17 em17T11 [15, 1, 2, 4, 1, 2, 8, 1, 4, 8, 2, 4, 8]
      0 2 3 1 260046848 w17_11_11_p4 = true := by decide

private theorem ref17_11_11 :
    ∀ d : Decomp 13 4, List.ofFn d.em = em17T11 →
      List.ofFn d.pm = [15, 1, 2, 4, 1, 2, 8, 1, 4, 8, 2, 4, 8] → ¬ DecompGood (by omega) d := by
  refine not_decompGood_of_checkM17Split cat17_safe
    (F0 := 0) (F1 := 2) (F2 := 3) (F3 := 1)
    (parts := [
      (65535, w17_11_11_p0),
      (458752, w17_11_11_p1),
      (1572864, w17_11_11_p2),
      (6291456, w17_11_11_p3),
      (260046848, w17_11_11_p4)
    ]) (by decide) (by decide) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | hp
  · exact chk17_11_11_p0
  rcases hp with rfl | hp
  · exact chk17_11_11_p1
  rcases hp with rfl | hp
  · exact chk17_11_11_p2
  rcases hp with rfl | hp
  · exact chk17_11_11_p3
  subst hp; exact chk17_11_11_p4

/-- Stage-3 refutation for `(17_4)` `E`-type `11`, slice `2` (`[5, 12)`). -/
theorem ref17_S25_t11 (d : Decomp 13 4)
    (hem : List.ofFn d.em = em17T11)
    (hpm : List.ofFn d.pm ∈ canonMs17T11S2) :
    ¬ DecompGood (by omega) d := by
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hpm
  match k, (canonMs17T11S2_length ▸ (List.getElem?_eq_some_iff.mp hk_eq).1), hk_eq with
  | 0, _, h => exact ref17_11_5 d hem (Option.some.inj h).symm
  | 1, _, h => exact ref17_11_6 d hem (Option.some.inj h).symm
  | 2, _, h => exact ref17_11_7 d hem (Option.some.inj h).symm
  | 3, _, h => exact ref17_11_8 d hem (Option.some.inj h).symm
  | 4, _, h => exact ref17_11_9 d hem (Option.some.inj h).symm
  | 5, _, h => exact ref17_11_10 d hem (Option.some.inj h).symm
  | 6, _, h => exact ref17_11_11 d hem (Option.some.inj h).symm
  | _ + 7, hk, _ => omega

end

end PaperLib.PointConfiguration
