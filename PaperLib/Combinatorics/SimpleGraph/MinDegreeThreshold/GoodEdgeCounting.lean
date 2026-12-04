module

public import PaperLib.Combinatorics.MinDegreeThreshold.Conjectures

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.SimpleGraph.MinDegreeThreshold.LinearRemovalCounting

/-!
# Host Homomorphisms and Good-Edge Supersaturation for `3`-Chromatic Linear Removal

This module establishes the structural and counting ingredients used in the Case 3 (`1 / 4`)
upper bound of the Gishboliner–Jin–Sudakov linear removal threshold theorem for `3`-chromatic
triangle-free graphs with a critical edge:
1. **Critical-edge host homomorphisms**:
   - `exists_hom_cycleGraph_five_of_isCriticalEdge_and_triangleFree`: every finite `3`-chromatic
     triangle-free graph `H` with a critical edge `s(u₀, v₀)` admits a homomorphism
     `part5 : H →g cycleGraph 5` with singleton fibers `{u₀}` on `0` and `{v₀}` on `1`.
   - `nonempty_hom_cycleGraph_seven_of_isCriticalEdge_and_oddGirthSeven`: if in addition
     `(cycleGraph 5).Free H`, then `H` admits a homomorphism `H →g cycleGraph 7`.
2. **Good-edge supersaturation (`exists_copyCountContainingEdge_ge_of_good_edge`)**: any edge
   `s(p, q)` satisfying `∑ a, |N(a) ∩ N(p)| · |N(a) ∩ N(q)| ≥ c n ^ 3` lies in
   `Ω_{c, H}(n ^ (|V(H)| - 2))` copies of `H`.
3. **Popular-edge double counting (`copyCount_ge_of_forall_copy_has_popular_edge`)**: if every
   copy of `H` in `G` contains an edge lying in `≥ c_edge n ^ (|V(H)| - 2)` copies of `H`, then
   `k ≥ ε n ^ 2` edge-disjoint copies of `H` force `Ω(ε n ^ |V(H)|)` total copies of `H`.

## Main declarations

* `PaperLib.SimpleGraph.exists_hom_cycleGraph_five_of_isCriticalEdge_and_triangleFree`
* `PaperLib.SimpleGraph.nonempty_hom_cycleGraph_seven_of_isCriticalEdge_and_oddGirthSeven`
* `PaperLib.SimpleGraph.IsGoodEdge`
* `PaperLib.SimpleGraph.isGoodEdge_symm`
* `PaperLib.SimpleGraph.exists_copyCountContainingEdge_ge_of_good_edge`
* `PaperLib.SimpleGraph.copyCount_ge_of_forall_copy_has_popular_edge`

## References

* L. Gishboliner, Z. Jin, and B. Sudakov, *The minimum degree removal lemma thresholds*, J. Combin.
  Theory Ser. B **166** (2024), 203–221.
-/

public section

open scoped Finset
open SimpleGraph

namespace PaperLib
namespace SimpleGraph

section ChooseHelper

private lemma choose_ge_of_ge (m k : ℕ) {n : ℕ} {α : ℝ} (hα : 0 < α)
    (hm : α * (n : ℝ) ≤ (m : ℝ)) (hn : 2 * (k : ℝ) / α ≤ (n : ℝ)) :
    (α / 2) ^ k / (Nat.factorial k : ℝ) * (n : ℝ) ^ k ≤ (m.choose k : ℝ) := by
  cases k with
  | zero => simp
  | succ k' =>
    have hk : 1 ≤ k' + 1 := Nat.succ_pos k'
    have hchoose := max_sub_pow_le_factorial_mul_choose m (k' + 1) hk
    have hsub : α * (n : ℝ) / 2 ≤ max ((m : ℝ) - ((k' + 1 : ℕ) : ℝ)) 0 := by
      have h2k : 2 * ((k' + 1 : ℕ) : ℝ) ≤ (n : ℝ) * α := (div_le_iff₀ hα).mp hn
      exact le_trans (by linarith) (le_max_left _ _)
    have hpow : (α * (n : ℝ) / 2) ^ (k' + 1) ≤
        (Nat.factorial (k' + 1) : ℝ) * (m.choose (k' + 1) : ℝ) :=
      (pow_le_pow_left₀ (by positivity) hsub (k' + 1)).trans hchoose
    have hfac : (0 : ℝ) < (Nat.factorial (k' + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hlhs : (α / 2) ^ (k' + 1) / (Nat.factorial (k' + 1) : ℝ) * (n : ℝ) ^ (k' + 1) =
        (α * (n : ℝ) / 2) ^ (k' + 1) / (Nat.factorial (k' + 1) : ℝ) := by
      rw [div_pow, div_pow, mul_pow]
      ring
    rw [hlhs, div_le_iff₀ hfac]
    linarith

end ChooseHelper

section HostStructure

private lemma not_closed_walk_three_host {W : Type*} {H : SimpleGraph W}
    (hK3 : (⊤ : SimpleGraph (Fin 3)).Free H) {a b c : W}
    (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a) : False := by
  have h1 : a ≠ b := H.ne_of_adj hab
  have h2 : b ≠ c := H.ne_of_adj hbc
  have h3 : c ≠ a := H.ne_of_adj hca
  let f : Fin 3 → W := ![a, b, c]
  have hinj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | dsimp only [f, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hij
    · exact absurd hij h1
    · exact absurd hij h3.symm
    · exact absurd hij h1.symm
    · exact absurd hij h2
    · exact absurd hij h3
    · exact absurd hij h2.symm
  refine hK3 ⟨⟨⟨f, fun {i j} hij ↦ ?_⟩, hinj⟩⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact hab
  · exact hca.symm
  · exact hab.symm
  · exact absurd rfl hij
  · exact hbc
  · exact hca
  · exact hbc.symm
  · exact absurd rfl hij

private lemma not_closed_walk_five_host {W : Type*} {H : SimpleGraph W}
    (hK3 : (⊤ : SimpleGraph (Fin 3)).Free H) (hC5 : (cycleGraph 5).Free H)
    {a b c d e : W} (hab : H.Adj a b) (hbc : H.Adj b c) (hcd : H.Adj c d)
    (hde : H.Adj d e) (hea : H.Adj e a) : False := by
  have hne_ab := H.ne_of_adj hab
  have hne_bc := H.ne_of_adj hbc
  have hne_cd := H.ne_of_adj hcd
  have hne_de := H.ne_of_adj hde
  have hne_ea := H.ne_of_adj hea
  by_cases hac : a = c
  · subst hac; exact not_closed_walk_three_host hK3 hcd hde hea
  by_cases had : a = d
  · subst had; exact not_closed_walk_three_host hK3 hab hbc hcd
  by_cases hbd : b = d
  · subst hbd; exact not_closed_walk_three_host hK3 hde hea hab
  by_cases hbe : b = e
  · subst hbe; exact not_closed_walk_three_host hK3 hbc hcd hde
  by_cases hce : c = e
  · subst hce; exact not_closed_walk_three_host hK3 hea hab hbc
  let f : Fin 5 → W := ![a, b, c, d, e]
  have hinj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | dsimp only [f, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hij
    all_goals first
      | exact absurd hij hne_ab | exact absurd hij hne_ab.symm
      | exact absurd hij hne_bc | exact absurd hij hne_bc.symm
      | exact absurd hij hne_cd | exact absurd hij hne_cd.symm
      | exact absurd hij hne_de | exact absurd hij hne_de.symm
      | exact absurd hij hne_ea | exact absurd hij hne_ea.symm
      | exact absurd hij hac | exact absurd hij (Ne.symm hac)
      | exact absurd hij had | exact absurd hij (Ne.symm had)
      | exact absurd hij hbd | exact absurd hij (Ne.symm hbd)
      | exact absurd hij hbe | exact absurd hij (Ne.symm hbe)
      | exact absurd hij hce | exact absurd hij (Ne.symm hce)
  refine hC5 ⟨⟨⟨f, fun {i j} hij ↦ ?_⟩, hinj⟩⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | dsimp only [f,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  all_goals first
    | exact hab | exact hab.symm | exact hbc | exact hbc.symm
    | exact hcd | exact hcd.symm | exact hde | exact hde.symm
    | exact hea | exact hea.symm

/-- Normalized `2`-coloring of `H - s(u₀, v₀)` with `col2 u₀ = col2 v₀ = 0`. -/
private lemma exists_normalized_two_coloring {W : Type*}
    {H : SimpleGraph W} (hchi : H.chromaticNumber = 3)
    {u₀ v₀ : W} (he₀ : H.IsCriticalEdge s(u₀, v₀)) :
    ∃ col2 : W → Fin 2, col2 u₀ = 0 ∧ col2 v₀ = 0 ∧
      ∀ {x y : W}, H.Adj x y → s(x, y) ≠ s(u₀, v₀) → col2 x ≠ col2 y := by
  classical
  have hcol2 : (H.deleteEdges {s(u₀, v₀)}).Colorable 2 := by
    have hlt := he₀.chromaticNumber_deleteEdges_eq_sub_one hchi
    exact chromaticNumber_le_iff_colorable.mp (hlt.trans_le (by norm_num))
  obtain ⟨col0⟩ := hcol2
  have hsame : col0 u₀ = col0 v₀ := by
    by_contra hne
    have h2 : H.Colorable 2 := ⟨Coloring.mk col0 fun {x y} hxy ↦ by
      by_cases hse : s(x, y) = s(u₀, v₀)
      · rcases Sym2.eq_iff.mp hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne
        · exact Ne.symm hne
      · exact col0.valid (deleteEdges_adj.mpr ⟨hxy, Set.mem_singleton_iff.not.mpr hse⟩)⟩
    have hle := h2.chromaticNumber_le
    rw [hchi] at hle
    norm_num at hle
  let col2 : W → Fin 2 := fun w ↦ if col0 u₀ = 0 then col0 w else 1 - col0 w
  refine ⟨col2, ?_, ?_, ?_⟩
  · dsimp only [col2]
    split_ifs with h
    · exact h
    · revert h; generalize col0 u₀ = x; fin_cases x <;> decide
  · have h0 : col2 u₀ = 0 := by
      dsimp only [col2]; split_ifs with h
      · exact h
      · revert h; generalize col0 u₀ = x; fin_cases x <;> decide
    rw [show col2 v₀ = col2 u₀ by simp [col2, hsame], h0]
  · intro x y hxy hse
    have hne := col0.valid (deleteEdges_adj.mpr ⟨hxy, Set.mem_singleton_iff.not.mpr hse⟩)
    dsimp only [col2]
    split_ifs
    · exact hne
    · revert hne; generalize col0 x = cx; generalize col0 y = cy
      fin_cases cx <;> fin_cases cy <;> decide

/-- Every `3`-chromatic triangle-free graph `H` with a critical edge `s(u₀, v₀)` admits a
homomorphism `part5 : H →g cycleGraph 5` with singleton fibers `{u₀}` on `0` and `{v₀}` on
`1`. -/
theorem exists_hom_cycleGraph_five_of_isCriticalEdge_and_triangleFree {W : Type*}
    {H : SimpleGraph W} (hchi : H.chromaticNumber = 3)
    {u₀ v₀ : W} (he₀ : H.IsCriticalEdge s(u₀, v₀))
    (hK3 : (⊤ : SimpleGraph (Fin 3)).Free H) :
    ∃ part5 : H →g cycleGraph 5,
      part5 u₀ = 0 ∧ (∀ w : W, part5 w = 0 → w = u₀) ∧
      part5 v₀ = 1 ∧ (∀ w : W, part5 w = 1 → w = v₀) := by
  classical
  have huv₀ : H.Adj u₀ v₀ := he₀.1
  have hne : u₀ ≠ v₀ := H.ne_of_adj huv₀
  obtain ⟨col2, hcu, hcv, hvalid⟩ := exists_normalized_two_coloring hchi he₀
  let f : W → Fin 5 := fun w ↦
    if w = u₀ then 0
    else if w = v₀ then 1
    else if col2 w = 1 ∧ H.Adj v₀ w then 2
    else if col2 w = 0 then 3
    else 4
  have hmap : ∀ {x y : W}, H.Adj x y → (cycleGraph 5).Adj (f x) (f y) := by
    intro x y hxy
    by_cases hse : s(x, y) = s(u₀, v₀)
    · have hfu : f u₀ = 0 := by simp [f]
      have hfv : f v₀ = 1 := by simp [f, hne.symm]
      rcases Sym2.eq_iff.mp hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hfu, hfv]; decide
      · rw [hfv, hfu]; decide
    · have hcdiff : col2 x ≠ col2 y := hvalid hxy hse
      have haux : ∀ {a b : W}, H.Adj a b → col2 a = 0 → col2 b = 1 →
          (cycleGraph 5).Adj (f a) (f b) := by
        intro a b hab hca hcb
        have hbu : b ≠ u₀ := fun h ↦ by rw [h, hcu] at hcb; exact absurd hcb (by decide)
        have hbv : b ≠ v₀ := fun h ↦ by rw [h, hcv] at hcb; exact absurd hcb (by decide)
        by_cases hau : a = u₀
        · have hub : H.Adj u₀ b := hau ▸ hab
          have hnb : ¬ H.Adj v₀ b := fun hvb ↦
            not_closed_walk_three_host hK3 huv₀ hvb hub.symm
          have hfa : f a = 0 := by simp [f, hau]
          have hfb : f b = 4 := by
            simp [f, hbu, hbv, hnb, show col2 b ≠ 0 by rw [hcb]; decide]
          rw [hfa, hfb]; decide
        · by_cases hav : a = v₀
          · have hvb : H.Adj v₀ b := hav ▸ hab
            have hfa : f a = 1 := by simp [f, hav, hne.symm]
            have hfb : f b = 2 := by simp [f, hbu, hbv, hcb, hvb]
            rw [hfa, hfb]; decide
          · have hfa : f a = 3 := by simp [f, hau, hav, hca]
            by_cases hvb : H.Adj v₀ b
            · have hfb : f b = 2 := by simp [f, hbu, hbv, hcb, hvb]
              rw [hfa, hfb]; decide
            · have hfb : f b = 4 := by
                simp [f, hbu, hbv, hvb, show col2 b ≠ 0 by rw [hcb]; decide]
              rw [hfa, hfb]; decide
      by_cases hcx : col2 x = 0
      · have hcy : col2 y = 1 := by
          revert hcdiff; rw [hcx]; generalize col2 y = cy; fin_cases cy <;> decide
        exact haux hxy hcx hcy
      · have hcx1 : col2 x = 1 := by
          revert hcx; generalize col2 x = cx; fin_cases cx <;> decide
        have hcy0 : col2 y = 0 := by
          revert hcdiff; rw [hcx1]; generalize col2 y = cy; fin_cases cy <;> decide
        exact (haux hxy.symm hcy0 hcx1).symm
  refine ⟨⟨f, hmap⟩, by simp [f], fun w hw ↦ ?_, by simp [f, hne.symm], fun w hw ↦ ?_⟩
  · change f w = 0 at hw
    dsimp only [f] at hw
    by_contra hwu
    simp only [hwu, ite_false] at hw
    split_ifs at hw <;> exact absurd hw (by decide)
  · change f w = 1 at hw
    dsimp only [f] at hw
    by_contra hwv
    by_cases hwu : w = u₀
    · simp only [hwu, ite_true] at hw; exact absurd hw (by decide)
    · simp only [hwu, hwv, ite_false] at hw
      split_ifs at hw <;> exact absurd hw (by decide)

/-- Every `3`-chromatic `{K_3, C_5}`-free graph `H` with a critical edge admits a graph
homomorphism `H →g cycleGraph 7`. -/
theorem nonempty_hom_cycleGraph_seven_of_isCriticalEdge_and_oddGirthSeven
    {W : Type*} {H : SimpleGraph W} (hchi : H.chromaticNumber = 3)
    {u₀ v₀ : W} (he₀ : H.IsCriticalEdge s(u₀, v₀))
    (hK3 : (⊤ : SimpleGraph (Fin 3)).Free H) (hC5 : (cycleGraph 5).Free H) :
    Nonempty (H →g cycleGraph 7) := by
  classical
  have huv₀ : H.Adj u₀ v₀ := he₀.1
  have hne : u₀ ≠ v₀ := H.ne_of_adj huv₀
  obtain ⟨col2, hcu, hcv, hvalid⟩ := exists_normalized_two_coloring hchi he₀
  let H' : SimpleGraph W := H.deleteEdges {s(u₀, v₀)}
  have hH'_col : ∀ {x y : W}, H'.Adj x y → col2 x ≠ col2 y := fun hxy ↦ by
    rw [deleteEdges_adj, Set.mem_singleton_iff] at hxy
    exact hvalid hxy.1 hxy.2
  have hH'_le : ∀ {x y : W}, H'.Adj x y → H.Adj x y := fun hxy ↦ (deleteEdges_adj.mp hxy).1
  let R0 : W → Prop := fun w ↦ w = u₀
  let R1 : W → Prop := fun w ↦ H'.Adj u₀ w
  let R2 : W → Prop := fun w ↦ ¬ R0 w ∧ ∃ x, R1 x ∧ H'.Adj x w
  let R3 : W → Prop := fun w ↦ ¬ R1 w ∧ ∃ x, R2 x ∧ H'.Adj x w
  let R4 : W → Prop := fun w ↦ ¬ R0 w ∧ ¬ R2 w ∧ ∃ x, R3 x ∧ H'.Adj x w
  have hc0 : ∀ w, R0 w → col2 w = 0 := fun w hw ↦ hw ▸ hcu
  have hc1 : ∀ w, R1 w → col2 w = 1 := fun w hw ↦ by
    have h := hH'_col hw; rw [hcu] at h
    revert h; generalize col2 w = cw; fin_cases cw <;> decide
  have hc2 : ∀ w, R2 w → col2 w = 0 := fun w hw ↦ by
    obtain ⟨_, x, hx1, hxw⟩ := hw
    have h := hH'_col hxw; rw [hc1 x hx1] at h
    revert h; generalize col2 w = cw; fin_cases cw <;> decide
  have hc3 : ∀ w, R3 w → col2 w = 1 := fun w hw ↦ by
    obtain ⟨_, x, hx2, hxw⟩ := hw
    have h := hH'_col hxw; rw [hc2 x hx2] at h
    revert h; generalize col2 w = cw; fin_cases cw <;> decide
  have hc4 : ∀ w, R4 w → col2 w = 0 := fun w hw ↦ by
    obtain ⟨_, _, x, hx3, hxw⟩ := hw
    have h := hH'_col hxw; rw [hc3 x hx3] at h
    revert h; generalize col2 w = cw; fin_cases cw <;> decide
  let f : W → Fin 7 := fun w ↦
    if R0 w then 0
    else if R1 w then 1
    else if R2 w then 2
    else if R3 w then 3
    else if R4 w then 4
    else if col2 w = 1 then 5
    else 6
  have hfv₀ : f v₀ = 6 := by
    have hn0 : ¬ R0 v₀ := hne.symm
    have hn1 : ¬ R1 v₀ := fun h ↦ (deleteEdges_adj.mp h).2 (Set.mem_singleton_iff.mpr rfl)
    have hn2 : ¬ R2 v₀ := fun hw ↦ by
      obtain ⟨_, x, hx1, hxv⟩ := hw
      exact not_closed_walk_three_host hK3 (hH'_le hx1) (hH'_le hxv) huv₀.symm
    have hn3 : ¬ R3 v₀ := fun h ↦ by
      have := hc3 v₀ h; rw [hcv] at this; exact absurd this (by decide)
    have hn4 : ¬ R4 v₀ := fun hw ↦ by
      obtain ⟨_, _, c, ⟨_, b, ⟨_, a, ha1, hab⟩, hbc⟩, hcv'⟩ := hw
      exact not_closed_walk_five_host hK3 hC5 (hH'_le ha1) (hH'_le hab) (hH'_le hbc)
        (hH'_le hcv') huv₀.symm
    simp [f, hn0, hn1, hn2, hn3, hn4, hcv]
  have hfu₀ : f u₀ = 0 := by simp [f, R0]
  refine ⟨⟨f, fun {x y} hxy ↦ ?_⟩⟩
  by_cases hse : s(x, y) = s(u₀, v₀)
  · rcases Sym2.eq_iff.mp hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hfu₀, hfv₀]; decide
    · rw [hfv₀, hfu₀]; decide
  · have hxy' : H'.Adj x y := deleteEdges_adj.mpr ⟨hxy, Set.mem_singleton_iff.not.mpr hse⟩
    have haux : ∀ {a b : W}, H'.Adj a b → col2 a = 0 → col2 b = 1 →
        (cycleGraph 7).Adj (f a) (f b) := by
      intro a b hab hca hcb
      have hbn0 : ¬ R0 b := fun h ↦ by
        have := hc0 b h; rw [hcb] at this; exact absurd this (by decide)
      have hbn2 : ¬ R2 b := fun h ↦ by
        have := hc2 b h; rw [hcb] at this; exact absurd this (by decide)
      have hbn4 : ¬ R4 b := fun h ↦ by
        have := hc4 b h; rw [hcb] at this; exact absurd this (by decide)
      have han1 : ¬ R1 a := fun h ↦ by
        have := hc1 a h; rw [hca] at this; exact absurd this (by decide)
      have han3 : ¬ R3 a := fun h ↦ by
        have := hc3 a h; rw [hca] at this; exact absurd this (by decide)
      by_cases ha0 : R0 a
      · have hb1 : R1 b := by
          have ha0' : a = u₀ := ha0
          exact (ha0' ▸ hab : H'.Adj u₀ b)
        have hfa : f a = 0 := by simp [f, ha0]
        have hfb : f b = 1 := by simp [f, hbn0, hb1]
        rw [hfa, hfb]; decide
      · by_cases ha2 : R2 a
        · have hfa : f a = 2 := by simp [f, ha0, han1, ha2]
          by_cases hb1 : R1 b
          · have hfb : f b = 1 := by simp [f, hbn0, hb1]
            rw [hfa, hfb]; decide
          · have hb3 : R3 b := ⟨hb1, a, ha2, hab⟩
            have hfb : f b = 3 := by simp [f, hbn0, hb1, hbn2, hb3]
            rw [hfa, hfb]; decide
        · have hbn1 : ¬ R1 b := fun hb1 ↦ ha2 ⟨ha0, b, hb1, hab.symm⟩
          by_cases ha4 : R4 a
          · have hfa : f a = 4 := by simp [f, ha0, han1, ha2, han3, ha4]
            by_cases hb3 : R3 b
            · have hfb : f b = 3 := by simp [f, hbn0, hbn1, hbn2, hb3]
              rw [hfa, hfb]; decide
            · have hfb : f b = 5 := by simp [f, hbn0, hbn1, hbn2, hb3, hbn4, hcb]
              rw [hfa, hfb]; decide
          · have hbn3 : ¬ R3 b := fun hb3 ↦ ha4 ⟨ha0, ha2, b, hb3, hab.symm⟩
            have hfa : f a = 6 := by simp [f, ha0, han1, ha2, han3, ha4, hca]
            have hfb : f b = 5 := by simp [f, hbn0, hbn1, hbn2, hbn3, hbn4, hcb]
            rw [hfa, hfb]; decide
    have hcdiff := hH'_col hxy'
    by_cases hcx : col2 x = 0
    · have hcy : col2 y = 1 := by
        revert hcdiff; rw [hcx]; generalize col2 y = cy; fin_cases cy <;> decide
      exact haux hxy' hcx hcy
    · have hcx1 : col2 x = 1 := by
        revert hcx; generalize col2 x = cx; fin_cases cx <;> decide
      have hcy0 : col2 y = 0 := by
        revert hcdiff; rw [hcx1]; generalize col2 y = cy; fin_cases cy <;> decide
      exact (haux hxy'.symm hcy0 hcx1).symm

end HostStructure

section GoodEdgeCounting

/-- An edge `s(p, q)` of `G` on `Fin n` is `c`-good if
`∑ a, |N(a) ∩ N(p)| · |N(a) ∩ N(q)| ≥ c n ^ 3`. -/
@[expose] def IsGoodEdge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : ℝ) (p q : Fin n) : Prop :=
  G.Adj p q ∧
    c * (n : ℝ) ^ 3 ≤
      ∑ a : Fin n,
        (#(G.neighborFinset a ∩ G.neighborFinset p) : ℝ) *
        (#(G.neighborFinset a ∩ G.neighborFinset q) : ℝ)

theorem isGoodEdge_symm {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {c : ℝ} {p q : Fin n} (h : IsGoodEdge G c p q) : IsGoodEdge G c q p := by
  refine ⟨h.1.symm, h.2.trans_eq (Finset.sum_congr rfl fun a _ ↦ mul_comm _ _)⟩

/-- Every `c`-good edge `s(p, q)` in a sufficiently large graph `G` lies in
`Ω_{c, H}(n ^ (|W| - 2))` copies of `H`. -/
theorem exists_copyCountContainingEdge_ge_of_good_edge {W : Type*} [Fintype W]
    (H : SimpleGraph W) {u₀ v₀ : W} (huv₀ : H.Adj u₀ v₀)
    (part5 : H →g cycleGraph 5)
    (hu₀ : part5 u₀ = 0 ∧ ∀ w : W, part5 w = 0 → w = u₀)
    (hv₀ : part5 v₀ = 1 ∧ ∀ w : W, part5 w = 1 → w = v₀)
    {c : ℝ} (hc : 0 < c) :
    ∃ c_edge : ℝ, 0 < c_edge ∧ ∃ N_edge : ℕ,
      ∀ (n : ℕ), N_edge ≤ n →
        ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p q : Fin n),
          IsGoodEdge G c p q →
          c_edge * (n : ℝ) ^ (Fintype.card W - 2) ≤
            (copyCountContainingEdge H G s(p, q) : ℝ) := by
  classical
  set h : ℕ := Fintype.card W
  set b₁ : ℕ := #(Finset.univ.filter fun w : W ↦ part5 w = 2)
  set a' : ℕ := #(Finset.univ.filter fun w : W ↦ part5 w = 3)
  set b₂ : ℕ := #(Finset.univ.filter fun w : W ↦ part5 w = 4)
  have h0_eq : (Finset.univ.filter fun w : W ↦ part5 w = 0) = {u₀} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hu₀.2 w, fun hw ↦ hw ▸ hu₀.1⟩
  have h1_eq : (Finset.univ.filter fun w : W ↦ part5 w = 1) = {v₀} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hv₀.2 w, fun hw ↦ hw ▸ hv₀.1⟩
  have hsum_parts : b₁ + a' + b₂ = h - 2 := by
    have hpart : ∑ i : Fin 5, #(Finset.univ.filter fun w : W ↦ part5 w = i) = h := by
      dsimp only [h]
      rw [← Finset.card_univ]
      exact (Finset.card_eq_sum_card_fiberwise (f := part5) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)).symm
    rw [Fin.sum_univ_five, h0_eq, h1_eq, Finset.card_singleton, Finset.card_singleton] at hpart
    change 1 + 1 + b₁ + a' + b₂ = h at hpart
    omega
  let c_pair : ℝ :=
    ((c / 8) ^ b₂ / (Nat.factorial b₂ : ℝ)) * ((c / 16) ^ b₁ / (Nat.factorial b₁ : ℝ))
  have hc_pair_pos : 0 < c_pair := by positivity
  let c_raw : ℝ :=
    if a' = 0 then c_pair
    else ((c / 4) * c_pair) ^ a' / ((Nat.factorial a' : ℝ) * (2 : ℝ) ^ a')
  have hc_raw_pos : 0 < c_raw := by dsimp only [c_raw]; split_ifs <;> positivity
  let c_edge : ℝ := c_raw / ((2 ^ h) ^ 5 : ℝ)
  have hc_edge_pos : 0 < c_edge := by positivity
  let N_edge : ℕ :=
    max (Nat.ceil (8 / c) + 1)
      (max (Nat.ceil (8 * ((b₂ : ℝ) + (b₁ : ℝ) + 1) / c) + 1)
        (max (Nat.ceil (16 * (b₁ : ℝ) / c) + 1)
          (Nat.ceil (2 * (a' : ℝ) / ((c / 4) * c_pair)) + 1)))
  refine ⟨c_edge, hc_edge_pos, N_edge, fun n hn G _ p q hgood ↦ ?_⟩
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_8c : 8 / c ≤ (n : ℝ) := by
    have h1 : Nat.ceil (8 / c) ≤ N_edge := le_trans (Nat.le_succ _) (le_max_left _ _)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (h1.trans hn))
  have hn_b : 8 * ((b₂ : ℝ) + (b₁ : ℝ) + 1) / c ≤ (n : ℝ) := by
    have h1 : Nat.ceil (8 * ((b₂ : ℝ) + (b₁ : ℝ) + 1) / c) ≤ N_edge :=
      le_trans (Nat.le_succ _) ((le_max_left _ _).trans (le_max_right _ _))
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (h1.trans hn))
  have hn_b1 : 16 * (b₁ : ℝ) / c ≤ (n : ℝ) := by
    have h1 : Nat.ceil (16 * (b₁ : ℝ) / c) ≤ N_edge :=
      le_trans (Nat.le_succ _)
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (h1.trans hn))
  have hn_a' : 2 * (a' : ℝ) / ((c / 4) * c_pair) ≤ (n : ℝ) := by
    have h1 : Nat.ceil (2 * (a' : ℝ) / ((c / 4) * c_pair)) ≤ N_edge :=
      le_trans (Nat.le_succ _)
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (h1.trans hn))
  -- Identify vertices `a` with large codegrees to both `p` and `q`
  let Agood : Finset (Fin n) := Finset.univ.filter fun a : Fin n ↦
    (c / 2) * (n : ℝ) ^ 2 ≤
      (#(G.neighborFinset a ∩ G.neighborFinset p) : ℝ) *
      (#(G.neighborFinset a ∩ G.neighborFinset q) : ℝ)
  have hAgood_card : (c / 2) * (n : ℝ) ≤ (#Agood : ℝ) := by
    have hsplit :
        ∑ a : Fin n,
          (#(G.neighborFinset a ∩ G.neighborFinset p) : ℝ) *
          (#(G.neighborFinset a ∩ G.neighborFinset q) : ℝ) ≤
          (#Agood : ℝ) * (n : ℝ) ^ 2 + (n : ℝ) * ((c / 2) * (n : ℝ) ^ 2) := by
      have h1 :
          ∑ a : Fin n,
            (#(G.neighborFinset a ∩ G.neighborFinset p) : ℝ) *
            (#(G.neighborFinset a ∩ G.neighborFinset q) : ℝ) =
            ∑ a ∈ Agood,
              (#(G.neighborFinset a ∩ G.neighborFinset p) : ℝ) *
              (#(G.neighborFinset a ∩ G.neighborFinset q) : ℝ) +
            ∑ a ∈ Finset.univ \ Agood,
              (#(G.neighborFinset a ∩ G.neighborFinset p) : ℝ) *
              (#(G.neighborFinset a ∩ G.neighborFinset q) : ℝ) := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff)]
        congr 1; ext a; simp
      rw [h1]
      have hpart1 :
          ∑ a ∈ Agood,
            (#(G.neighborFinset a ∩ G.neighborFinset p) : ℝ) *
            (#(G.neighborFinset a ∩ G.neighborFinset q) : ℝ) ≤
            (#Agood : ℝ) * (n : ℝ) ^ 2 := by
        calc
          ∑ a ∈ Agood,
            (#(G.neighborFinset a ∩ G.neighborFinset p) : ℝ) *
            (#(G.neighborFinset a ∩ G.neighborFinset q) : ℝ)
            ≤ ∑ _a ∈ Agood, (n : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun a _ ↦ ?_
              have hp : (#(G.neighborFinset a ∩ G.neighborFinset p) : ℝ) ≤ (n : ℝ) := by
                exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
              have hq : (#(G.neighborFinset a ∩ G.neighborFinset q) : ℝ) ≤ (n : ℝ) := by
                exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
              nlinarith
          _ = (#Agood : ℝ) * (n : ℝ) ^ 2 := by simp [Finset.sum_const]
      have hpart2 :
          ∑ a ∈ Finset.univ \ Agood,
            (#(G.neighborFinset a ∩ G.neighborFinset p) : ℝ) *
            (#(G.neighborFinset a ∩ G.neighborFinset q) : ℝ) ≤
            (n : ℝ) * ((c / 2) * (n : ℝ) ^ 2) := by
        calc
          ∑ a ∈ Finset.univ \ Agood,
            (#(G.neighborFinset a ∩ G.neighborFinset p) : ℝ) *
            (#(G.neighborFinset a ∩ G.neighborFinset q) : ℝ)
            ≤ ∑ _a ∈ Finset.univ \ Agood, ((c / 2) * (n : ℝ) ^ 2) := by
              refine Finset.sum_le_sum fun a ha ↦ ?_
              have hnot : a ∉ Agood := (Finset.mem_sdiff.mp ha).2
              simp only [Agood, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
              exact hnot.le
          _ = (#(Finset.univ \ Agood) : ℝ) * ((c / 2) * (n : ℝ) ^ 2) := by
              simp [Finset.sum_const]
          _ ≤ (n : ℝ) * ((c / 2) * (n : ℝ) ^ 2) := by
              have hle : (#(Finset.univ \ Agood) : ℝ) ≤ (n : ℝ) := by
                exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
              gcongr
      linarith
    have hcomb := hgood.2.trans hsplit
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos hnR_pos 2
    nlinarith
  let base : Finset (Fin n) := Finset.univ \ {p, q}
  let Agood' : Finset (Fin n) := Agood \ {p, q}
  have h2_le_cn4 : (2 : ℝ) ≤ (c / 4) * (n : ℝ) := by
    have : (8 : ℝ) ≤ (n : ℝ) * c := (div_le_iff₀ hc).mp hn_8c
    linarith
  have hAgood'_card : (c / 4) * (n : ℝ) ≤ (#Agood' : ℝ) := by
    have hnat : #Agood ≤ #Agood' + 2 := by
      have hsub : Agood ⊆ Agood' ∪ ({p, q} : Finset (Fin n)) := fun a ha ↦ by
        by_cases hmem : a ∈ ({p, q} : Finset (Fin n))
        · exact Finset.mem_union_right _ hmem
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, hmem⟩)
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left Finset.card_le_two _))
    have hR : (#Agood : ℝ) ≤ (#Agood' : ℝ) + 2 := by exact_mod_cast hnat
    linarith
  have hAgood_deg : ∀ a ∈ Agood',
      (c / 4) * (n : ℝ) ≤ (#(G.neighborFinset a ∩ G.neighborFinset p ∩ base) : ℝ) ∧
      (c / 4) * (n : ℝ) ≤ (#(G.neighborFinset a ∩ G.neighborFinset q ∩ base) : ℝ) := by
    intro a ha
    have haA : a ∈ Agood := (Finset.mem_sdiff.mp ha).1
    have hprod := (Finset.mem_filter.mp haA).2
    have hple : (#(G.neighborFinset a ∩ G.neighborFinset p) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hqle : (#(G.neighborFinset a ∩ G.neighborFinset q) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hp_ge : (c / 2) * (n : ℝ) ≤ (#(G.neighborFinset a ∩ G.neighborFinset p) : ℝ) := by
      nlinarith
    have hq_ge : (c / 2) * (n : ℝ) ≤ (#(G.neighborFinset a ∩ G.neighborFinset q) : ℝ) := by
      nlinarith
    have hsub_card : ∀ S : Finset (Fin n),
        (#S : ℝ) ≤ (#(S ∩ base) : ℝ) + 2 := fun S ↦ by
      have hnat : #S ≤ #(S ∩ base) + 2 := by
        have hsub : S ⊆ (S ∩ base) ∪ ({p, q} : Finset (Fin n)) := fun w hw ↦ by
          by_cases hmem : w ∈ ({p, q} : Finset (Fin n))
          · exact Finset.mem_union_right _ hmem
          · exact Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨hw, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hmem⟩⟩)
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left Finset.card_le_two _))
      exact_mod_cast hnat
    exact ⟨by linarith [hsub_card (G.neighborFinset a ∩ G.neighborFinset p)],
      by linarith [hsub_card (G.neighborFinset a ∩ G.neighborFinset q)]⟩
  -- Disjoint pairs `(S₂, S₁)` with `S₂ ⊆ N(p) ∩ base`, `S₁ ⊆ N(q) ∩ base`
  let Pdisj : Finset (Finset (Fin n) × Finset (Fin n)) :=
    (((G.neighborFinset p ∩ base).powersetCard b₂) ×ˢ
      ((G.neighborFinset q ∩ base).powersetCard b₁)).filter fun P ↦ Disjoint P.1 P.2
  have hPdisj_card : (#Pdisj : ℝ) ≤ (n : ℝ) ^ (b₂ + b₁) := by
    have h1 : #Pdisj ≤ (#(G.neighborFinset p ∩ base)).choose b₂ *
        (#(G.neighborFinset q ∩ base)).choose b₁ := by
      calc
        #Pdisj ≤ #(((G.neighborFinset p ∩ base).powersetCard b₂) ×ˢ
            ((G.neighborFinset q ∩ base).powersetCard b₁)) :=
          Finset.card_le_card (Finset.filter_subset _ _)
        _ = _ := by rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
    have h2 : (#(G.neighborFinset p ∩ base)).choose b₂ ≤ n ^ b₂ := by
      have ha := Nat.choose_le_choose b₂
        ((Finset.card_le_univ (G.neighborFinset p ∩ base)).trans_eq (Fintype.card_fin n))
      have hb : n.choose b₂ ≤ n ^ b₂ :=
        (by rw [Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos b₂) :
          n.choose b₂ ≤ n.descFactorial b₂).trans (Nat.descFactorial_le_pow n b₂)
      exact ha.trans hb
    have h3 : (#(G.neighborFinset q ∩ base)).choose b₁ ≤ n ^ b₁ := by
      have ha := Nat.choose_le_choose b₁
        ((Finset.card_le_univ (G.neighborFinset q ∩ base)).trans_eq (Fintype.card_fin n))
      have hb : n.choose b₁ ≤ n ^ b₁ :=
        (by rw [Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos b₁) :
          n.choose b₁ ≤ n.descFactorial b₁).trans (Nat.descFactorial_le_pow n b₁)
      exact ha.trans hb
    have hmul : #Pdisj ≤ n ^ (b₂ + b₁) := by
      rw [pow_add]; exact h1.trans (Nat.mul_le_mul h2 h3)
    exact_mod_cast hmul
  -- For every `a ∈ Agood'`, at least `c_pair * n ^ (b₂ + b₁)` pairs in `Pdisj` lie in `N(a)`
  have hper_a : ∀ a ∈ Agood',
      c_pair * (n : ℝ) ^ (b₂ + b₁) ≤
        (#(Pdisj.filter fun P ↦
          P.1 ⊆ G.neighborFinset a ∧ P.2 ⊆ G.neighborFinset a) : ℝ) := by
    intro a ha
    obtain ⟨hap, haq⟩ := hAgood_deg a ha
    let Up := G.neighborFinset a ∩ G.neighborFinset p ∩ base
    let Uq := G.neighborFinset a ∩ G.neighborFinset q ∩ base
    let sig := (Up.powersetCard b₂).sigma fun S₂ ↦ (Uq \ S₂).powersetCard b₁
    have hsig_le : #sig ≤
        #(Pdisj.filter fun P ↦ P.1 ⊆ G.neighborFinset a ∧ P.2 ⊆ G.neighborFinset a) := by
      refine Finset.card_le_card_of_injOn (fun x ↦ (x.1, x.2)) (fun x hx ↦ ?_)
        (fun x _ y _ h ↦ ?_)
      · obtain ⟨hS2, hS1⟩ := Finset.mem_sigma.mp hx
        obtain ⟨hS2sub, hS2card⟩ := Finset.mem_powersetCard.mp hS2
        obtain ⟨hS1sub, hS1card⟩ := Finset.mem_powersetCard.mp hS1
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨fun w hw ↦ by
              have := hS2sub hw
              exact Finset.mem_inter.mpr
                ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp this).1).2,
                  (Finset.mem_inter.mp this).2⟩, hS2card⟩,
           Finset.mem_powersetCard.mpr ⟨fun w hw ↦ by
              have := (Finset.mem_sdiff.mp (hS1sub hw)).1
              exact Finset.mem_inter.mpr
                ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp this).1).2,
                  (Finset.mem_inter.mp this).2⟩, hS1card⟩⟩,
          Finset.disjoint_left.mpr fun w hw2 hw1 ↦ (Finset.mem_sdiff.mp (hS1sub hw1)).2 hw2⟩,
          fun w hw ↦ (Finset.mem_inter.mp (Finset.mem_inter.mp (hS2sub hw)).1).1,
          fun w hw ↦ (Finset.mem_inter.mp
            (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hS1sub hw)).1).1).1⟩
      · cases x; cases y; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
    have hchoose2 : ((c / 8) ^ b₂ / (Nat.factorial b₂ : ℝ)) * (n : ℝ) ^ b₂ ≤
        ((#Up).choose b₂ : ℝ) := by
      have h1 := choose_ge_of_ge (#Up) b₂ (show (0 : ℝ) < c / 4 by positivity) hap
        (by
          have h2 : 8 * ((b₂ : ℝ) + (b₁ : ℝ) + 1) ≤ (n : ℝ) * c :=
            (div_le_iff₀ hc).mp hn_b
          rw [div_le_iff₀ (show (0 : ℝ) < c / 4 by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) b₁])
      simpa [show (c / 4) / 2 = c / 8 by ring] using h1
    have hchoose1 : ∀ S₂ ∈ Up.powersetCard b₂,
        ((c / 16) ^ b₁ / (Nat.factorial b₁ : ℝ)) * (n : ℝ) ^ b₁ ≤
          ((#(Uq \ S₂)).choose b₁ : ℝ) := by
      intro S₂ hS₂
      have hS2card : #S₂ = b₂ := (Finset.mem_powersetCard.mp hS₂).2
      have hdiff : (c / 8) * (n : ℝ) ≤ (#(Uq \ S₂) : ℝ) := by
        have hnat : #Uq ≤ #(Uq \ S₂) + #S₂ := by
          have hsub : Uq ⊆ (Uq \ S₂) ∪ S₂ := fun w hw ↦ by
            by_cases hmem : w ∈ S₂
            · exact Finset.mem_union_right _ hmem
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hmem⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hR : (#Uq : ℝ) ≤ (#(Uq \ S₂) : ℝ) + (b₂ : ℝ) := by
          rw [hS2card] at hnat; exact_mod_cast hnat
        have hb2 : (b₂ : ℝ) ≤ (c / 8) * (n : ℝ) := by
          have h2 : 8 * ((b₂ : ℝ) + (b₁ : ℝ) + 1) ≤ (n : ℝ) * c :=
            (div_le_iff₀ hc).mp hn_b
          linarith [Nat.cast_nonneg (α := ℝ) b₁]
        linarith
      have h1 := choose_ge_of_ge (#(Uq \ S₂)) b₁ (show (0 : ℝ) < c / 8 by positivity) hdiff
        (by
          have h2 : 16 * (b₁ : ℝ) ≤ (n : ℝ) * c := (div_le_iff₀ hc).mp hn_b1
          rw [div_le_iff₀ (show (0 : ℝ) < c / 8 by positivity)]
          linarith)
      simpa [show (c / 8) / 2 = c / 16 by ring] using h1
    have hsig_ge : c_pair * (n : ℝ) ^ (b₂ + b₁) ≤ (#sig : ℝ) := by
      rw [Finset.card_sigma, Nat.cast_sum]
      calc
        c_pair * (n : ℝ) ^ (b₂ + b₁)
          = (((c / 8) ^ b₂ / (Nat.factorial b₂ : ℝ)) * (n : ℝ) ^ b₂) *
              (((c / 16) ^ b₁ / (Nat.factorial b₁ : ℝ)) * (n : ℝ) ^ b₁) := by
            dsimp only [c_pair]; rw [pow_add]; ring
        _ ≤ ((#Up).choose b₂ : ℝ) *
              (((c / 16) ^ b₁ / (Nat.factorial b₁ : ℝ)) * (n : ℝ) ^ b₁) :=
            mul_le_mul_of_nonneg_right hchoose2 (by positivity)
        _ = ∑ _S₂ ∈ Up.powersetCard b₂,
              (((c / 16) ^ b₁ / (Nat.factorial b₁ : ℝ)) * (n : ℝ) ^ b₁) := by
            rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
        _ ≤ ∑ S₂ ∈ Up.powersetCard b₂, ((#(Uq \ S₂)).choose b₁ : ℝ) :=
            Finset.sum_le_sum hchoose1
        _ = ∑ S₂ ∈ Up.powersetCard b₂, (#((Uq \ S₂).powersetCard b₁) : ℝ) :=
            Finset.sum_congr rfl fun S₂ _ ↦ by rw [Finset.card_powersetCard]
    exact hsig_ge.trans (by exact_mod_cast hsig_le)
  -- Convert valid 5-blowup tuples `((S₂, S₁), SA)` into copies containing `s(p, q)`
  let validT : Finset ((Finset (Fin n) × Finset (Fin n)) × Finset (Fin n)) :=
    (Pdisj ×ˢ Agood'.powersetCard a').filter fun Q ↦
      ∀ a ∈ Q.2, Q.1.1 ⊆ G.neighborFinset a ∧ Q.1.2 ⊆ G.neighborFinset a
  let toTuple5 : (Finset (Fin n) × Finset (Fin n)) × Finset (Fin n) →
      (Fin 5 → Finset (Fin n)) := fun ⟨⟨S₂, S₁⟩, SA⟩ i ↦
    match i with | 0 => {p} | 1 => {q} | 2 => S₁ | 3 => SA | 4 => S₂
  let T5 : Finset (Fin 5 → Finset (Fin n)) := validT.image toTuple5
  have hT5_card : #validT = #T5 := by
    symm
    refine Finset.card_image_of_injOn fun x _ y _ hxy ↦ ?_
    rcases x with ⟨⟨x2, x1⟩, xA⟩; rcases y with ⟨⟨y2, y1⟩, yA⟩
    have h1 : x1 = y1 := congrFun hxy 2
    have hA : xA = yA := congrFun hxy 3
    have h2 : x2 = y2 := congrFun hxy 4
    subst h1; subst hA; subst h2; rfl
  have hT5_bound : #T5 ≤ copyCountContainingEdge H G s(p, q) * (2 ^ h) ^ 5 := by
    refine card_blowup_le_copyCountContainingEdge_mul_pow H G part5 huv₀ p q T5 ?_ ?_ ?_ ?_
    · intro A hA i
      obtain ⟨⟨⟨S₂, S₁⟩, SA⟩, hmem, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hmem
      obtain ⟨hP, hSA⟩ := Finset.mem_product.mp hprod
      obtain ⟨hPprod, _⟩ := Finset.mem_filter.mp hP
      obtain ⟨hS2, hS1⟩ := Finset.mem_product.mp hPprod
      fin_cases i
      · simp [toTuple5, h0_eq]
      · simp [toTuple5, h1_eq]
      · exact (Finset.mem_powersetCard.mp hS1).2
      · exact (Finset.mem_powersetCard.mp hSA).2
      · exact (Finset.mem_powersetCard.mp hS2).2
    · intro A hA i j hij
      obtain ⟨⟨⟨S₂, S₁⟩, SA⟩, hmem, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨hprod, hAadj⟩ := Finset.mem_filter.mp hmem
      obtain ⟨hP, hSA⟩ := Finset.mem_product.mp hprod
      obtain ⟨hPprod, hdisj21⟩ := Finset.mem_filter.mp hP
      obtain ⟨hS2, hS1⟩ := Finset.mem_product.mp hPprod
      have hS2sub := (Finset.mem_powersetCard.mp hS2).1
      have hS1sub := (Finset.mem_powersetCard.mp hS1).1
      have hSAsub := (Finset.mem_powersetCard.mp hSA).1
      have hS2base : ∀ w ∈ S₂, w ∉ ({p, q} : Finset (Fin n)) := fun w hw ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hS2sub hw)).2).2
      have hS1base : ∀ w ∈ S₁, w ∉ ({p, q} : Finset (Fin n)) := fun w hw ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hS1sub hw)).2).2
      have hSAbase : ∀ w ∈ SA, w ∉ ({p, q} : Finset (Fin n)) := fun w hw ↦
        (Finset.mem_sdiff.mp (hSAsub hw)).2
      rw [Finset.disjoint_left]
      intro w hwi hwj
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · rw [Finset.mem_singleton] at hwi hwj
        exact G.ne_of_adj hgood.1 (hwi.symm.trans hwj)
      · rw [Finset.mem_singleton] at hwi; rw [hwi] at hwj; exact hS1base p hwj (by simp)
      · rw [Finset.mem_singleton] at hwi; rw [hwi] at hwj; exact hSAbase p hwj (by simp)
      · rw [Finset.mem_singleton] at hwi; rw [hwi] at hwj; exact hS2base p hwj (by simp)
      · rw [Finset.mem_singleton] at hwi hwj
        exact G.ne_of_adj hgood.1 (hwj.symm.trans hwi)
      · exact hij rfl
      · rw [Finset.mem_singleton] at hwi; rw [hwi] at hwj; exact hS1base q hwj (by simp)
      · rw [Finset.mem_singleton] at hwi; rw [hwi] at hwj; exact hSAbase q hwj (by simp)
      · rw [Finset.mem_singleton] at hwi; rw [hwi] at hwj; exact hS2base q hwj (by simp)
      · rw [Finset.mem_singleton] at hwj; rw [hwj] at hwi; exact hS1base p hwi (by simp)
      · rw [Finset.mem_singleton] at hwj; rw [hwj] at hwi; exact hS1base q hwi (by simp)
      · exact hij rfl
      · exact G.loopless.irrefl w ((G.mem_neighborFinset w w).mp ((hAadj w hwj).2 hwi))
      · exact Finset.disjoint_left.mp hdisj21 hwj hwi
      · rw [Finset.mem_singleton] at hwj; rw [hwj] at hwi; exact hSAbase p hwi (by simp)
      · rw [Finset.mem_singleton] at hwj; rw [hwj] at hwi; exact hSAbase q hwi (by simp)
      · exact G.loopless.irrefl w ((G.mem_neighborFinset w w).mp ((hAadj w hwi).2 hwj))
      · exact hij rfl
      · exact G.loopless.irrefl w ((G.mem_neighborFinset w w).mp ((hAadj w hwi).1 hwj))
      · rw [Finset.mem_singleton] at hwj; rw [hwj] at hwi; exact hS2base p hwi (by simp)
      · rw [Finset.mem_singleton] at hwj; rw [hwj] at hwi; exact hS2base q hwi (by simp)
      · exact Finset.disjoint_left.mp hdisj21 hwi hwj
      · exact G.loopless.irrefl w ((G.mem_neighborFinset w w).mp ((hAadj w hwj).1 hwi))
      · exact hij rfl
    · intro A hA u v huv x hx y hy
      obtain ⟨⟨⟨S₂, S₁⟩, SA⟩, hmem, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨hprod, hAadj⟩ := Finset.mem_filter.mp hmem
      obtain ⟨hP, _⟩ := Finset.mem_product.mp hprod
      obtain ⟨hPprod, _⟩ := Finset.mem_filter.mp hP
      obtain ⟨hS2, hS1⟩ := Finset.mem_product.mp hPprod
      have hS2sub := (Finset.mem_powersetCard.mp hS2).1
      have hS1sub := (Finset.mem_powersetCard.mp hS1).1
      have hc5 := part5.map_adj huv
      generalize hiu : part5 u = iu at hx hc5
      generalize hiv : part5 v = iv at hy hc5
      fin_cases iu <;> fin_cases iv <;> first | exact absurd hc5 (by decide) |
        dsimp only [toTuple5] at hx hy
      · rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]; exact hgood.1
      · rw [Finset.mem_singleton.mp hx]
        exact (G.mem_neighborFinset p y).mp (Finset.mem_inter.mp (hS2sub hy)).1
      · rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]; exact hgood.1.symm
      · rw [Finset.mem_singleton.mp hx]
        exact (G.mem_neighborFinset q y).mp (Finset.mem_inter.mp (hS1sub hy)).1
      · rw [Finset.mem_singleton.mp hy]
        exact ((G.mem_neighborFinset q x).mp (Finset.mem_inter.mp (hS1sub hx)).1).symm
      · exact ((G.mem_neighborFinset y x).mp ((hAadj y hy).2 hx)).symm
      · exact (G.mem_neighborFinset x y).mp ((hAadj x hx).2 hy)
      · exact (G.mem_neighborFinset x y).mp ((hAadj x hx).1 hy)
      · rw [Finset.mem_singleton.mp hy]
        exact ((G.mem_neighborFinset p x).mp (Finset.mem_inter.mp (hS2sub hx)).1).symm
      · exact ((G.mem_neighborFinset y x).mp ((hAadj y hy).1 hx)).symm
    · intro A hA
      obtain ⟨⟨⟨S₂, S₁⟩, SA⟩, _, rfl⟩ := Finset.mem_image.mp hA
      simp [toTuple5, hu₀.1, hv₀.1]
  -- Lower bound `#validT ≥ c_raw * n ^ (h - 2)`
  have hvalidT_ge : c_raw * (n : ℝ) ^ (h - 2) ≤ (#validT : ℝ) := by
    by_cases ha'0 : a' = 0
    · have hsum_eq : b₂ + b₁ = h - 2 := by omega
      have hcraw_eq : c_raw = c_pair := by simp [c_raw, ha'0]
      rw [hcraw_eq, ← hsum_eq]
      have hAgood'_ne : Agood'.Nonempty := by
        apply Finset.card_pos.mp
        have : (0 : ℝ) < (#Agood' : ℝ) := lt_of_lt_of_le (by positivity) hAgood'_card
        exact_mod_cast this
      obtain ⟨a₀, ha₀⟩ := hAgood'_ne
      have hsub :
          #(Pdisj.filter fun P ↦
              P.1 ⊆ G.neighborFinset a₀ ∧ P.2 ⊆ G.neighborFinset a₀) ≤
          #validT := by
        refine Finset.card_le_card_of_injOn (fun P ↦ (P, ∅)) (fun P hP ↦ ?_)
          (fun _ _ _ _ h ↦ congrArg Prod.fst h)
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨(Finset.mem_filter.mp hP).1,
            Finset.mem_powersetCard.mpr ⟨Finset.empty_subset _, by simp [ha'0]⟩⟩,
          fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)⟩
      exact (hper_a a₀ ha₀).trans (by exact_mod_cast hsub)
    · have ha'_pos : 1 ≤ a' := by omega
      have hcraw_eq : c_raw =
          ((c / 4) * c_pair) ^ a' / ((Nat.factorial a' : ℝ) * (2 : ℝ) ^ a') := by
        simp [c_raw, ha'0]
      rw [hcraw_eq]
      let degP : Finset (Fin n) × Finset (Fin n) → ℕ := fun P ↦
        #(Agood'.filter fun a ↦ P.1 ⊆ G.neighborFinset a ∧ P.2 ⊆ G.neighborFinset a)
      have hsumP :
          (c / 4) * c_pair * (n : ℝ) ^ (b₂ + b₁ + 1) ≤ ∑ P ∈ Pdisj, (degP P : ℝ) := by
        have h1 : (c / 4) * c_pair * (n : ℝ) ^ (b₂ + b₁ + 1) ≤
            ∑ a ∈ Agood',
              (#(Pdisj.filter fun P ↦
                P.1 ⊆ G.neighborFinset a ∧ P.2 ⊆ G.neighborFinset a) : ℝ) := by
          calc
            (c / 4) * c_pair * (n : ℝ) ^ (b₂ + b₁ + 1)
              = ((c / 4) * (n : ℝ)) * (c_pair * (n : ℝ) ^ (b₂ + b₁)) := by
                rw [pow_succ]; ring
            _ ≤ (#Agood' : ℝ) * (c_pair * (n : ℝ) ^ (b₂ + b₁)) :=
                mul_le_mul_of_nonneg_right hAgood'_card (by positivity)
            _ = ∑ _a ∈ Agood', (c_pair * (n : ℝ) ^ (b₂ + b₁)) := by
                simp [Finset.sum_const]
            _ ≤ _ := Finset.sum_le_sum hper_a
        have hdc : ∑ a ∈ Agood',
              #(Pdisj.filter fun P ↦ P.1 ⊆ G.neighborFinset a ∧ P.2 ⊆ G.neighborFinset a) =
            ∑ P ∈ Pdisj, degP P := by
          calc
            _ = ∑ a ∈ Agood', ∑ P ∈ Pdisj,
                  if P.1 ⊆ G.neighborFinset a ∧ P.2 ⊆ G.neighborFinset a then 1 else 0 :=
                Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_boole, Nat.cast_id]
            _ = ∑ P ∈ Pdisj, ∑ a ∈ Agood',
                  if P.1 ⊆ G.neighborFinset a ∧ P.2 ⊆ G.neighborFinset a then 1 else 0 :=
                Finset.sum_comm
            _ = ∑ P ∈ Pdisj, degP P :=
                Finset.sum_congr rfl fun P _ ↦ by rw [Finset.sum_boole, Nat.cast_id]
        have hdcR : (∑ a ∈ Agood',
              (#(Pdisj.filter fun P ↦
                P.1 ⊆ G.neighborFinset a ∧ P.2 ⊆ G.neighborFinset a) : ℝ)) =
            ∑ P ∈ Pdisj, (degP P : ℝ) := by exact_mod_cast hdc
        linarith
      have hJ := sum_choose_ge_of_sum_ge Pdisj degP ha'_pos (pow_pos hnR_pos (b₂ + b₁))
        hPdisj_card
        (by
          have h2 : 2 * (a' : ℝ) ≤ (n : ℝ) * ((c / 4) * c_pair) :=
            (div_le_iff₀ (by positivity)).mp hn_a'
          have hpow : (n : ℝ) ^ (b₂ + b₁ + 1) = (n : ℝ) * (n : ℝ) ^ (b₂ + b₁) := by
            rw [pow_succ, mul_comm]
          rw [hpow]
          nlinarith [pow_pos hnR_pos (b₂ + b₁)])
        hsumP
      have hrew : ((c / 4) * c_pair * (n : ℝ) ^ (b₂ + b₁ + 1)) ^ a' /
          ((Nat.factorial a' : ℝ) * (2 : ℝ) ^ a' * ((n : ℝ) ^ (b₂ + b₁)) ^ (a' - 1)) =
          ((c / 4) * c_pair) ^ a' / ((Nat.factorial a' : ℝ) * (2 : ℝ) ^ a') *
            (n : ℝ) ^ (h - 2) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        have hpow :
            (n : ℝ) ^ ((b₂ + b₁ + 1) * a') =
            (n : ℝ) ^ (h - 2) * (n : ℝ) ^ ((b₂ + b₁) * (a' - 1)) := by
          rw [← pow_add]; congr 1
          rw [← hsum_parts]
          obtain ⟨a'', ha''⟩ := Nat.exists_eq_succ_of_ne_zero (show a' ≠ 0 by omega)
          rw [ha'', Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
        rw [hpow]
        have hne : (n : ℝ) ^ ((b₂ + b₁) * (a' - 1)) ≠ 0 := (pow_pos hnR_pos _).ne'
        field_simp [hne]
      have hmatch : ∑ P ∈ Pdisj, (degP P).choose a' = #validT := by
        calc
          ∑ P ∈ Pdisj, (degP P).choose a'
            = ∑ P ∈ Pdisj, #((Agood'.filter fun a ↦
                P.1 ⊆ G.neighborFinset a ∧ P.2 ⊆ G.neighborFinset a).powersetCard a') :=
              Finset.sum_congr rfl fun P _ ↦ (Finset.card_powersetCard a' _).symm
          _ = #(Pdisj.sigma fun P ↦ (Agood'.filter fun a ↦
                P.1 ⊆ G.neighborFinset a ∧ P.2 ⊆ G.neighborFinset a).powersetCard a') :=
              (Finset.card_sigma _ _).symm
          _ = #validT := by
              refine Finset.card_bij (fun x _ ↦ (x.1, x.2)) (fun x hx ↦ ?_)
                (fun x _ y _ h ↦ ?_) (fun Q hQ ↦ ?_)
              · obtain ⟨hP, hSA⟩ := Finset.mem_sigma.mp hx
                obtain ⟨hSAsub, hSAcard⟩ := Finset.mem_powersetCard.mp hSA
                refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hP,
                  Finset.mem_powersetCard.mpr
                    ⟨fun a ha ↦ (Finset.mem_filter.mp (hSAsub ha)).1, hSAcard⟩⟩,
                  fun a ha ↦ (Finset.mem_filter.mp (hSAsub ha)).2⟩
              · cases x; cases y; simp only [Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩; rfl
              · obtain ⟨hprod, hAadj⟩ := Finset.mem_filter.mp hQ
                obtain ⟨hP, hSA⟩ := Finset.mem_product.mp hprod
                obtain ⟨hSAsub, hSAcard⟩ := Finset.mem_powersetCard.mp hSA
                exact ⟨⟨Q.1, Q.2⟩, Finset.mem_sigma.mpr ⟨hP, Finset.mem_powersetCard.mpr
                  ⟨fun a ha ↦ Finset.mem_filter.mpr ⟨hSAsub ha, hAadj a ha⟩, hSAcard⟩⟩,
                  rfl⟩
      rw [hrew] at hJ
      exact hJ.trans_eq (by exact_mod_cast hmatch)
  have hT5_R :
      (#validT : ℝ) ≤ (copyCountContainingEdge H G s(p, q) : ℝ) * ((2 ^ h) ^ 5 : ℝ) := by
    rw [hT5_card]
    exact_mod_cast hT5_bound
  have hpos : (0 : ℝ) < ((2 ^ h) ^ 5 : ℝ) := by positivity
  dsimp only [c_edge]
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  exact hvalidT_ge.trans hT5_R

/-- Double-counting edge-disjoint copies when every copy of `H` in `G` contains an edge lying in
at least `c_edge * n ^ (|W| - 2)` copies of `H`. -/
theorem copyCount_ge_of_forall_copy_has_popular_edge {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hH_nonempty : H.edgeSet.Nonempty)
    {n : ℕ} (G : SimpleGraph (Fin n))
    {ε c_edge : ℝ} (hc : 0 < c_edge)
    {k : ℕ} (hk : ε * (n : ℝ) ^ 2 ≤ (k : ℝ))
    (f : Fin k → H.Copy G)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (copyEdgeSet (f i)) (copyEdgeSet (f j)))
    (hpop : ∀ φ : H.Copy G, ∃ e ∈ copyEdgeSet φ,
      c_edge * (n : ℝ) ^ (Fintype.card W - 2) ≤ (copyCountContainingEdge H G e : ℝ)) :
    (c_edge / (H.edgeFinset.card : ℝ)) * ε * (n : ℝ) ^ (Fintype.card W) ≤
      (G.copyCount H : ℝ) := by
  classical
  have h2_le_h : 2 ≤ Fintype.card W := by
    obtain ⟨e, he⟩ := hH_nonempty
    induction e using Sym2.ind with | _ u v
    have huv : u ≠ v := H.ne_of_adj he
    have : 2 = #({u, v} : Finset W) := (Finset.card_pair huv).symm
    rw [this]
    exact Finset.card_le_univ _
  have hH_edges_pos : (0 : ℝ) < (H.edgeFinset.card : ℝ) := by
    obtain ⟨e, he⟩ := hH_nonempty
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨e, H.mem_edgeFinset.mpr he⟩)
  choose eOf heOf_mem heOf_ge using fun i : Fin k ↦ hpop (f i)
  have heOf_edge : ∀ i : Fin k, eOf i ∈ G.edgeFinset := fun i ↦
    G.mem_edgeFinset.mpr (copyEdgeSet_subset_edgeSet (f i) (heOf_mem i))
  have heOf_inj : Function.Injective eOf := fun i j hij ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj i j hne) (heOf_mem i) (hij ▸ heOf_mem j)
  have hsum_le : ∑ i : Fin k, copyCountContainingEdge H G (eOf i) ≤
      ∑ e ∈ G.edgeFinset, copyCountContainingEdge H G e := by
    rw [← Finset.sum_image (f := fun e ↦ copyCountContainingEdge H G e)
      (fun i _ j _ h ↦ heOf_inj h)]
    exact Finset.sum_le_sum_of_subset
      (Finset.image_subset_iff.mpr fun i _ ↦ heOf_edge i)
  have hsum_eq := sum_copyCountContainingEdge_eq H G
  have hstep : (k : ℝ) * (c_edge * (n : ℝ) ^ (Fintype.card W - 2)) ≤
      (H.edgeFinset.card : ℝ) * (G.copyCount H : ℝ) := by
    calc
      (k : ℝ) * (c_edge * (n : ℝ) ^ (Fintype.card W - 2))
        = ∑ _i : Fin k, (c_edge * (n : ℝ) ^ (Fintype.card W - 2)) := by simp [Finset.sum_const]
      _ ≤ ∑ i : Fin k, (copyCountContainingEdge H G (eOf i) : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ heOf_ge i
      _ ≤ ∑ e ∈ G.edgeFinset, (copyCountContainingEdge H G e : ℝ) := by
          exact_mod_cast hsum_le
      _ = (H.edgeFinset.card : ℝ) * (G.copyCount H : ℝ) := by exact_mod_cast hsum_eq
  have hpow : (n : ℝ) ^ 2 * (n : ℝ) ^ (Fintype.card W - 2) = (n : ℝ) ^ (Fintype.card W) := by
    rw [← pow_add]; congr 1; omega
  have hmul : c_edge * ε * (n : ℝ) ^ (Fintype.card W) ≤
      (H.edgeFinset.card : ℝ) * (G.copyCount H : ℝ) := by
    calc
      c_edge * ε * (n : ℝ) ^ (Fintype.card W)
        = (ε * (n : ℝ) ^ 2) * (c_edge * (n : ℝ) ^ (Fintype.card W - 2)) := by
          rw [← hpow]; ring
      _ ≤ (k : ℝ) * (c_edge * (n : ℝ) ^ (Fintype.card W - 2)) :=
          mul_le_mul_of_nonneg_right hk (by positivity)
      _ ≤ (H.edgeFinset.card : ℝ) * (G.copyCount H : ℝ) := hstep
  rw [show (c_edge / (H.edgeFinset.card : ℝ)) * ε * (n : ℝ) ^ (Fintype.card W) =
      (c_edge * ε * (n : ℝ) ^ (Fintype.card W)) / (H.edgeFinset.card : ℝ) by ring,
    div_le_iff₀ hH_edges_pos]
  linarith

end GoodEdgeCounting
end SimpleGraph
end PaperLib
