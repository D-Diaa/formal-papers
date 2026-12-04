/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.FlowPolytope.StronglyPlanar
public import PaperLib.Combinatorics.Young.SkewExcited
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar Hasse Dual Root-Walking Foundations for Skew Young Diagrams

Constructs, under standard Lean axioms, the upward planar embedding
`PaperLib.YoungDiagram.skewPos`, the cover-edge classification
`PaperLib.YoungDiagram.skewCell_covBy_iff`, the canonical interior face representatives
`PaperLib.YoungDiagram.skewFaceCells`, the root-walking maps `PaperLib.YoungDiagram.skewSrcRoot`
and `PaperLib.YoungDiagram.skewDstRoot`, and the strictly order-increasing dual graph endpoints
`PaperLib.YoungDiagram.skewEdgeSrc` and `PaperLib.YoungDiagram.skewEdgeDst` for every skew Young
diagram poset `PaperLib.YoungDiagram.SkewCell inner outer`.

## Main declarations

- **Skew cell cover classification and planar coordinates**:
  `PaperLib.YoungDiagram.skewPos`, `PaperLib.YoungDiagram.skewPos_strictMono_y`,
  `PaperLib.YoungDiagram.skewPos_injective`, `PaperLib.YoungDiagram.skewCell_covBy_iff`.
- **Minimal cells, face representatives, and root-walking maps**:
  `PaperLib.YoungDiagram.SkewFaceKey`, `PaperLib.YoungDiagram.skewFaceKey`,
  `PaperLib.YoungDiagram.skewMinCells`, `PaperLib.YoungDiagram.skewFirstMin`,
  `PaperLib.YoungDiagram.skewFaceCells`, `PaperLib.YoungDiagram.skewNextMin`,
  `PaperLib.YoungDiagram.skewPrevMin`, `PaperLib.YoungDiagram.skewSrcRoot`,
  `PaperLib.YoungDiagram.skewDstRoot`, `PaperLib.YoungDiagram.skewSrcRoot_eq_dstRoot_of_corner`.
- **Dual graph face indices and edge orientation**:
  `PaperLib.YoungDiagram.skewFaceKeyIso`, `PaperLib.YoungDiagram.skewFaceCellOfIdx`,
  `PaperLib.YoungDiagram.skewIdxOfFaceCell`, `PaperLib.YoungDiagram.skewEdgeSrc`,
  `PaperLib.YoungDiagram.skewEdgeDst`, `PaperLib.YoungDiagram.skewEdgeSrc_lt_dst`.

## References

- K. Mészáros, A. H. Morales, and J. Striker, *On Flow Polytopes, Order Polytopes, and Certain
  Faces of the Alternating Sign Matrix Polytope*, Discrete & Computational Geometry **62** (2019),
  128--163, doi:10.1007/s00454-019-00073-2.
- R. P. Stanley, *Two poset polytopes*, Discrete & Computational Geometry **1** (1986), 9--23,
  doi:10.1007/BF02187680.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999,
  doi:10.1017/CBO9780511609589.
- W. Fulton, *Young Tableaux*, Cambridge University Press, 1996,
  doi:10.1017/CBO9780511626241.
-/

public section

open Finset

namespace PaperLib.YoungDiagram

/-! ### 1. Cover Relations and Upward Planar Coordinates on `SkewCell` -/

section SkewPlanarGeom

/-- Upward planar embedding of `WithTop (WithBot (SkewCell inner outer))` into `ℝ × ℝ`, rotating
the grid cell `(i, j)` to `(j - i, i + j)` and placing `⊥` at `(0, -1)` and `⊤` at
`(0, M + N + 2)` where `M = outer.colLen 0` and `N = outer.rowLen 0`. -/
@[expose] def skewPos (inner outer : YoungDiagram) :
    WithTop (WithBot (SkewCell inner outer)) → ℝ × ℝ
  | none => (0, (outer.colLen 0 : ℝ) + (outer.rowLen 0 : ℝ) + 2)
  | some none => (0, -1)
  | some (some c) => ((c.1.2 : ℝ) - (c.1.1 : ℝ), (c.1.1 : ℝ) + (c.1.2 : ℝ))

/-- Evaluation of `PaperLib.YoungDiagram.skewPos` at `⊤`. -/
@[simp, grind =]
theorem skewPos_top (inner outer : YoungDiagram) :
    skewPos inner outer ⊤ = (0, (outer.colLen 0 : ℝ) + (outer.rowLen 0 : ℝ) + 2) := rfl

/-- Evaluation of `PaperLib.YoungDiagram.skewPos` at `⊥`. -/
@[simp, grind =]
theorem skewPos_bot (inner outer : YoungDiagram) :
    skewPos inner outer (⊥ : WithTop (WithBot (SkewCell inner outer))) = (0, -1) := rfl

/-- Evaluation of `PaperLib.YoungDiagram.skewPos` at an embedded skew cell `c`. -/
@[simp, grind =]
theorem skewPos_toBounded (inner outer : YoungDiagram) (c : SkewCell inner outer) :
    skewPos inner outer (Order.toBounded c) =
      ((c.1.2 : ℝ) - (c.1.1 : ℝ), (c.1.1 : ℝ) + (c.1.2 : ℝ)) := rfl

/-- Coordinate bounds for any cell in `SkewCell inner outer`. -/
theorem skewCell_bounds {inner outer : YoungDiagram} (c : SkewCell inner outer) :
    c.1.1 < outer.colLen 0 ∧ c.1.2 < outer.rowLen 0 := by
  have hc : c.1 ∈ outer := (Finset.mem_sdiff.mp c.2).1
  have h1 : (c.1.1, 0) ∈ outer := outer.up_left_mem le_rfl (Nat.zero_le _) hc
  have h2 : (0, c.1.2) ∈ outer := outer.up_left_mem (Nat.zero_le _) le_rfl hc
  exact ⟨outer.mem_iff_lt_colLen.mp h1, outer.mem_iff_lt_rowLen.mp h2⟩

/-- `PaperLib.YoungDiagram.skewPos` is strictly monotone in the vertical coordinate along the poset
order on `WithTop (WithBot (SkewCell inner outer))`. -/
theorem skewPos_strictMono_y (inner outer : YoungDiagram) :
    ∀ ⦃u v : WithTop (WithBot (SkewCell inner outer))⦄,
      u < v → (skewPos inner outer u).2 < (skewPos inner outer v).2 := by
  intro u v huv
  rcases u with _ | (_ | a) <;> rcases v with _ | (_ | b)
  · exact absurd huv (lt_irrefl _)
  · exact absurd huv (WithTop.not_top_lt _)
  · exact absurd huv (WithTop.not_top_lt _)
  · change (-1 : ℝ) < (outer.colLen 0 : ℝ) + (outer.rowLen 0 : ℝ) + 2
    linarith [Nat.cast_nonneg (α := ℝ) (outer.colLen 0), Nat.cast_nonneg (α := ℝ) (outer.rowLen 0)]
  · exact absurd huv (lt_irrefl _)
  · change -1 < (b.1.1 : ℝ) + (b.1.2 : ℝ)
    linarith [Nat.cast_nonneg (α := ℝ) b.1.1, Nat.cast_nonneg (α := ℝ) b.1.2]
  · have hb := skewCell_bounds a
    change (a.1.1 : ℝ) + (a.1.2 : ℝ) < (outer.colLen 0 : ℝ) + (outer.rowLen 0 : ℝ) + 2
    have h1 : (a.1.1 : ℝ) < (outer.colLen 0 : ℝ) := by exact_mod_cast hb.1
    have h2 : (a.1.2 : ℝ) < (outer.rowLen 0 : ℝ) := by exact_mod_cast hb.2
    linarith
  · exact absurd huv (not_lt_of_ge (bot_le :
      (⊥ : WithTop (WithBot (SkewCell inner outer))) ≤ _))
  · have hab : a < b := (Order.toBounded_lt_iff a b).mp huv
    change (a.1.1 : ℝ) + (a.1.2 : ℝ) < (b.1.1 : ℝ) + (b.1.2 : ℝ)
    rcases Prod.lt_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' : (a.1.1 : ℝ) < (b.1.1 : ℝ) := by exact_mod_cast h1
      have h2' : (a.1.2 : ℝ) ≤ (b.1.2 : ℝ) := by exact_mod_cast h2
      linarith
    · have h1' : (a.1.1 : ℝ) ≤ (b.1.1 : ℝ) := by exact_mod_cast h1
      have h2' : (a.1.2 : ℝ) < (b.1.2 : ℝ) := by exact_mod_cast h2
      linarith

/-- `PaperLib.YoungDiagram.skewPos` is injective on `WithTop (WithBot (SkewCell inner outer))`. -/
theorem skewPos_injective (inner outer : YoungDiagram) :
    Function.Injective (skewPos inner outer) := by
  intro u v huv
  rcases u with _ | (_ | a) <;> rcases v with _ | (_ | b)
  · rfl
  · simp [skewPos] at huv
    linarith [Nat.cast_nonneg (α := ℝ) (outer.colLen 0), Nat.cast_nonneg (α := ℝ) (outer.rowLen 0)]
  · simp [skewPos] at huv
    have hb := skewCell_bounds b
    have h1 : (b.1.1 : ℝ) < (outer.colLen 0 : ℝ) := by exact_mod_cast hb.1
    have h2 : (b.1.2 : ℝ) < (outer.rowLen 0 : ℝ) := by exact_mod_cast hb.2
    linarith
  · simp [skewPos] at huv
    linarith [Nat.cast_nonneg (α := ℝ) (outer.colLen 0), Nat.cast_nonneg (α := ℝ) (outer.rowLen 0)]
  · rfl
  · simp [skewPos] at huv
    linarith [Nat.cast_nonneg (α := ℝ) b.1.1, Nat.cast_nonneg (α := ℝ) b.1.2]
  · simp [skewPos] at huv
    have ha := skewCell_bounds a
    have h1 : (a.1.1 : ℝ) < (outer.colLen 0 : ℝ) := by exact_mod_cast ha.1
    have h2 : (a.1.2 : ℝ) < (outer.rowLen 0 : ℝ) := by exact_mod_cast ha.2
    linarith
  · simp [skewPos] at huv
    linarith [Nat.cast_nonneg (α := ℝ) a.1.1, Nat.cast_nonneg (α := ℝ) a.1.2]
  · simp [skewPos] at huv
    have hi : (a.1.1 : ℝ) = (b.1.1 : ℝ) := by linarith
    have hj : (a.1.2 : ℝ) = (b.1.2 : ℝ) := by linarith
    have ha1 : a.1.1 = b.1.1 := Nat.cast_injective hi
    have ha2 : a.1.2 = b.1.2 := Nat.cast_injective hj
    exact congrArg Order.toBounded (Subtype.ext (Prod.ext ha1 ha2))

private lemma skewCell_step_between {inner outer : YoungDiagram}
    {a b : SkewCell inner outer} (hab : a < b) :
    (a.1.1 < b.1.1 ∧ ∃ c : SkewCell inner outer,
      c.1 = (a.1.1 + 1, a.1.2) ∧ a ⋖ c ∧ c ≤ b) ∨
    (a.1.2 < b.1.2 ∧ ∃ c : SkewCell inner outer,
      c.1 = (a.1.1, a.1.2 + 1) ∧ a ⋖ c ∧ c ≤ b) := by
  have ha := Finset.mem_sdiff.mp a.2
  have hb := Finset.mem_sdiff.mp b.2
  rcases Prod.lt_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    have hc_out : (a.1.1 + 1, a.1.2) ∈ outer :=
      outer.up_left_mem h1 h2 hb.1
    have hc_not : (a.1.1 + 1, a.1.2) ∉ inner := fun hi ↦
      ha.2 (inner.up_left_mem (Nat.le_succ _) le_rfl hi)
    let c : SkewCell inner outer := ⟨(a.1.1 + 1, a.1.2), Finset.mem_sdiff.mpr ⟨hc_out, hc_not⟩⟩
    refine ⟨h1, c, rfl, ⟨Prod.lt_iff.mpr (Or.inl ⟨Nat.lt_succ_self _, le_rfl⟩),
      fun z haz hzc ↦ ?_⟩, ⟨h1, h2⟩⟩
    have hz1 : a.1.1 ≤ z.1.1 := haz.le.1
    have hz2 : z.1.1 ≤ a.1.1 + 1 := hzc.le.1
    have hj : z.1.2 = a.1.2 := le_antisymm hzc.le.2 haz.le.2
    rcases Nat.le_succ_iff.mp hz2 with hza | hzc1
    · exact haz.ne' (Subtype.ext (Prod.ext (le_antisymm hza hz1) hj))
    · exact hzc.ne (Subtype.ext (Prod.ext hzc1 hj))
  · right
    have hc_out : (a.1.1, a.1.2 + 1) ∈ outer :=
      outer.up_left_mem h1 h2 hb.1
    have hc_not : (a.1.1, a.1.2 + 1) ∉ inner := fun hi ↦
      ha.2 (inner.up_left_mem le_rfl (Nat.le_succ _) hi)
    let c : SkewCell inner outer := ⟨(a.1.1, a.1.2 + 1), Finset.mem_sdiff.mpr ⟨hc_out, hc_not⟩⟩
    refine ⟨h2, c, rfl, ⟨Prod.lt_iff.mpr (Or.inr ⟨le_rfl, Nat.lt_succ_self _⟩),
      fun z haz hzc ↦ ?_⟩, ⟨h1, h2⟩⟩
    have hi : z.1.1 = a.1.1 := le_antisymm hzc.le.1 haz.le.1
    have hj1 : a.1.2 ≤ z.1.2 := haz.le.2
    have hj2 : z.1.2 ≤ a.1.2 + 1 := hzc.le.2
    rcases Nat.le_succ_iff.mp hj2 with hja | hjc
    · exact haz.ne' (Subtype.ext (Prod.ext hi (le_antisymm hja hj1)))
    · exact hzc.ne (Subtype.ext (Prod.ext hi hjc))

/-- Classification of cover edges in `WithTop (WithBot (SkewCell inner outer))`: interior covers
are right/down grid steps `(i, j) ⋖ (i, j + 1)` and `(i, j) ⋖ (i + 1, j)`; covers from `⊥` are
minimal skew cells (where neither `(i - 1, j)` nor `(i, j - 1)` is a skew cell); covers into `⊤`
are maximal skew cells (corners of `outer` outside `inner`). -/
theorem skewCell_covBy_iff {inner outer : YoungDiagram}
    (u v : WithTop (WithBot (SkewCell inner outer))) :
    u ⋖ v ↔
      (u = ⊥ ∧ v = ⊤ ∧ IsEmpty (SkewCell inner outer)) ∨
      (u = ⊥ ∧ ∃ b : SkewCell inner outer, v = Order.toBounded b ∧ IsMin b) ∨
      (∃ a : SkewCell inner outer, u = Order.toBounded a ∧ v = ⊤ ∧ IsMax a) ∨
      (∃ a b : SkewCell inner outer, u = Order.toBounded a ∧ v = Order.toBounded b ∧
        ((b.1.1 = a.1.1 + 1 ∧ b.1.2 = a.1.2) ∨ (b.1.1 = a.1.1 ∧ b.1.2 = a.1.2 + 1))) := by
  constructor
  · intro huv
    rcases u with _ | (_ | a) <;> rcases v with _ | (_ | b)
    · exact absurd huv.lt (lt_irrefl _)
    · exact absurd huv.lt (WithTop.not_top_lt _)
    · exact absurd huv.lt (WithTop.not_top_lt _)
    · exact Or.inl ⟨rfl, rfl, ⟨fun c ↦ huv.2 (Order.bot_lt_toBounded c) (Order.toBounded_lt_top c)⟩⟩
    · exact absurd huv.lt (lt_irrefl _)
    · refine Or.inr (Or.inl ⟨rfl, b, rfl, ?_⟩)
      intro c hcb
      by_contra hnot
      have hlt : c < b := hcb.lt_of_not_ge hnot
      exact huv.2 (Order.bot_lt_toBounded c) ((Order.toBounded_lt_iff c b).mpr hlt)
    · refine Or.inr (Or.inr (Or.inl ⟨a, rfl, rfl, ?_⟩))
      intro c hac
      by_contra hnot
      have hlt : a < c := hac.lt_of_not_ge hnot
      exact huv.2 ((Order.toBounded_lt_iff a c).mpr hlt) (Order.toBounded_lt_top c)
    · exact absurd huv.lt (not_lt_of_ge (bot_le :
        (⊥ : WithTop (WithBot (SkewCell inner outer))) ≤ _))
    · right; right; right
      have hab : a < b := (Order.toBounded_lt_iff a b).mp huv.lt
      refine ⟨a, b, rfl, rfl, ?_⟩
      rcases skewCell_step_between hab with ⟨_, c, hc_eq, hcov, hcb⟩ | ⟨_, c, hc_eq, hcov, hcb⟩
      · rcases eq_or_lt_of_le hcb with rfl | hlt
        · left; exact Prod.ext_iff.mp hc_eq
        · exact absurd ((Order.toBounded_lt_iff a c).mpr hcov.lt)
            (fun h1 ↦ huv.2 h1 ((Order.toBounded_lt_iff c b).mpr hlt))
      · rcases eq_or_lt_of_le hcb with rfl | hlt
        · right; exact Prod.ext_iff.mp hc_eq
        · exact absurd ((Order.toBounded_lt_iff a c).mpr hcov.lt)
            (fun h1 ↦ huv.2 h1 ((Order.toBounded_lt_iff c b).mpr hlt))
  · rintro (⟨rfl, rfl, hempty⟩ | ⟨rfl, b, rfl, hb⟩ | ⟨a, rfl, rfl, ha⟩ | ⟨a, b, rfl, rfl, hstep⟩)
    · refine ⟨WithTop.coe_lt_top (⊥ : WithBot (SkewCell inner outer)), fun z hz1 hz2 ↦ ?_⟩
      rcases z with _ | (_ | c)
      · exact lt_irrefl _ hz2
      · exact lt_irrefl _ hz1
      · exact hempty.elim c
    · refine ⟨Order.bot_lt_toBounded b, fun z hz1 hz2 ↦ ?_⟩
      rcases z with _ | (_ | c)
      · exact WithTop.not_top_lt _ hz2
      · exact lt_irrefl _ hz1
      · have hcb : c < b := (Order.toBounded_lt_iff c b).mp hz2
        exact hcb.not_ge (hb hcb.le)
    · refine ⟨Order.toBounded_lt_top a, fun z hz1 hz2 ↦ ?_⟩
      rcases z with _ | (_ | c)
      · exact lt_irrefl _ hz2
      · exact not_lt_of_ge (bot_le :
          (⊥ : WithTop (WithBot (SkewCell inner outer))) ≤ _) hz1
      · have hac : a < c := (Order.toBounded_lt_iff a c).mp hz1
        exact hac.not_ge (ha hac.le)
    · rcases hstep with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · refine ⟨(Order.toBounded_lt_iff a b).mpr
            (Prod.lt_iff.mpr (Or.inl ⟨by omega, hj.symm.le⟩)), fun z hz1 hz2 ↦ ?_⟩
        rcases z with _ | (_ | c)
        · exact WithTop.not_top_lt _ hz2
        · exact not_lt_of_ge (bot_le :
            (⊥ : WithTop (WithBot (SkewCell inner outer))) ≤ _) hz1
        · have hac : a < c := (Order.toBounded_lt_iff a c).mp hz1
          have hcb : c < b := (Order.toBounded_lt_iff c b).mp hz2
          have := hac.le.1; have := hcb.le.1; have := hac.le.2; have := hcb.le.2
          have hne : c ≠ a ∧ c ≠ b := ⟨hac.ne', hcb.ne⟩
          have heq : c = a ∨ c = b := by
            rcases Nat.le_succ_iff.mp (hi ▸ hcb.le.1) with hca | hcb'
            · left; exact Subtype.ext (Prod.ext (le_antisymm hca hac.le.1)
                (le_antisymm (hj ▸ hcb.le.2) hac.le.2))
            · right; exact Subtype.ext (Prod.ext (hcb'.trans hi.symm)
                (le_antisymm hcb.le.2 (hj.symm ▸ hac.le.2)))
          exact heq.elim hne.1 hne.2
      · refine ⟨(Order.toBounded_lt_iff a b).mpr
            (Prod.lt_iff.mpr (Or.inr ⟨hi.symm.le, by omega⟩)), fun z hz1 hz2 ↦ ?_⟩
        rcases z with _ | (_ | c)
        · exact WithTop.not_top_lt _ hz2
        · exact not_lt_of_ge (bot_le :
            (⊥ : WithTop (WithBot (SkewCell inner outer))) ≤ _) hz1
        · have hac : a < c := (Order.toBounded_lt_iff a c).mp hz1
          have hcb : c < b := (Order.toBounded_lt_iff c b).mp hz2
          have := hac.le.1; have := hcb.le.1; have := hac.le.2; have := hcb.le.2
          have hne : c ≠ a ∧ c ≠ b := ⟨hac.ne', hcb.ne⟩
          have heq : c = a ∨ c = b := by
            rcases Nat.le_succ_iff.mp (hj ▸ hcb.le.2) with hca | hcb'
            · left; exact Subtype.ext (Prod.ext (le_antisymm (hi ▸ hcb.le.1) hac.le.1)
                (le_antisymm hca hac.le.2))
            · right; exact Subtype.ext (Prod.ext (le_antisymm hcb.le.1 (hi.symm ▸ hac.le.1))
                (hcb'.trans hj.symm))
          exact heq.elim hne.1 hne.2

end SkewPlanarGeom

/-! ### 2. Face Cells, Minimal Cells, and Root-Walking Maps -/

section SkewFaceRoots

/-- Linearly ordered key for sorting skew cells by `(col, -row)`, i.e. increasing column `j` and
decreasing row `i` (bottom-to-top within each column). -/
abbrev SkewFaceKey : Type := ℕ ×ₗ OrderDual ℕ

/-- The face-order key `(c.2, toDual c.1)` of a grid cell `c : ℕ × ℕ`. -/
@[expose] def skewFaceKey (c : ℕ × ℕ) : SkewFaceKey := toLex (c.2, OrderDual.toDual c.1)

/-- Strict inequality on `PaperLib.YoungDiagram.skewFaceKey` expands to
`c₁.2 < c₂.2 ∨ (c₁.2 = c₂.2 ∧ c₂.1 < c₁.1)`. -/
theorem skewFaceKey_lt_iff (c₁ c₂ : ℕ × ℕ) :
    skewFaceKey c₁ < skewFaceKey c₂ ↔ c₁.2 < c₂.2 ∨ (c₁.2 = c₂.2 ∧ c₂.1 < c₁.1) := by
  simp only [skewFaceKey, Prod.Lex.lt_iff]
  rfl

/-- `PaperLib.YoungDiagram.skewFaceKey` is injective. -/
theorem skewFaceKey_injective : Function.Injective skewFaceKey := by
  intro c₁ c₂ h
  have h' : (c₁.2, OrderDual.toDual c₁.1) = (c₂.2, OrderDual.toDual c₂.1) :=
    Equiv.injective toLex h
  exact Prod.ext (OrderDual.toDual.injective (congrArg Prod.snd h')) (congrArg Prod.fst h')

private lemma mem_sdiff_iff_skew {inner outer : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ outer.cells \ inner.cells ↔ c ∈ outer ∧ c ∉ inner := by
  simp

private lemma convex_skew {inner outer : YoungDiagram} {a b c : ℕ × ℕ}
    (ha : a ∈ outer.cells \ inner.cells) (hc : c ∈ outer.cells \ inner.cells)
    (hab : a ≤ b) (hbc : b ≤ c) : b ∈ outer.cells \ inner.cells := by
  rw [mem_sdiff_iff_skew] at ha hc ⊢
  exact ⟨outer.up_left_mem hbc.1 hbc.2 hc.1, fun hb ↦ ha.2 (inner.up_left_mem hab.1 hab.2 hb)⟩

private lemma isMin_skewCell_iff {inner outer : YoungDiagram} (c : SkewCell inner outer) :
    IsMin c ↔
      (c.1.1 = 0 ∨ (c.1.1 - 1, c.1.2) ∉ outer.cells \ inner.cells) ∧
      (c.1.2 = 0 ∨ (c.1.1, c.1.2 - 1) ∉ outer.cells \ inner.cells) := by
  constructor
  · intro hmin
    refine ⟨?_, ?_⟩
    · by_cases hi : c.1.1 = 0
      · exact Or.inl hi
      · right; intro hmem
        let d : SkewCell inner outer := ⟨(c.1.1 - 1, c.1.2), hmem⟩
        have hle : d ≤ c := ⟨Nat.sub_le _ _, le_rfl⟩
        have hge : c ≤ d := hmin hle
        have : c.1.1 ≤ c.1.1 - 1 := hge.1
        omega
    · by_cases hj : c.1.2 = 0
      · exact Or.inl hj
      · right; intro hmem
        let d : SkewCell inner outer := ⟨(c.1.1, c.1.2 - 1), hmem⟩
        have hle : d ≤ c := ⟨le_rfl, Nat.sub_le _ _⟩
        have hge : c ≤ d := hmin hle
        have : c.1.2 ≤ c.1.2 - 1 := hge.2
        omega
  · rintro ⟨hup, hleft⟩ d hdc
    by_contra hnot
    have hlt : d < c := hdc.lt_of_not_ge hnot
    rcases Prod.lt_iff.mp hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hi : c.1.1 ≠ 0 := by omega
      have hmid : (c.1.1 - 1, c.1.2) ∈ outer.cells \ inner.cells :=
        convex_skew d.2 c.2 ⟨by omega, h2⟩ ⟨Nat.sub_le _ _, le_rfl⟩
      exact hup.elim hi (· hmid)
    · have hj : c.1.2 ≠ 0 := by omega
      have hmid : (c.1.1, c.1.2 - 1) ∈ outer.cells \ inner.cells :=
        convex_skew d.2 c.2 ⟨h1, by omega⟩ ⟨le_rfl, Nat.sub_le _ _⟩
      exact hleft.elim hj (· hmid)

private lemma isMax_skewCell_iff' {inner outer : YoungDiagram} (c : SkewCell inner outer) :
    IsMax c ↔
      (c.1.1 + 1, c.1.2) ∉ outer.cells \ inner.cells ∧
      (c.1.1, c.1.2 + 1) ∉ outer.cells \ inner.cells := by
  constructor
  · intro hmax
    refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
    · have hge : ⟨(c.1.1 + 1, c.1.2), hmem⟩ ≤ c := hmax ⟨Nat.le_succ _, le_rfl⟩
      have : c.1.1 + 1 ≤ c.1.1 := hge.1
      omega
    · have hge : ⟨(c.1.1, c.1.2 + 1), hmem⟩ ≤ c := hmax ⟨le_rfl, Nat.le_succ _⟩
      have : c.1.2 + 1 ≤ c.1.2 := hge.2
      omega
  · rintro ⟨hdown, hright⟩ d hcd
    by_contra hnot
    have hlt : c < d := hcd.lt_of_not_ge hnot
    rcases skewCell_step_between hlt with ⟨_, e, he, _, _⟩ | ⟨_, e, he, _, _⟩
    · exact hdown (he ▸ e.2)
    · exact hright (he ▸ e.2)

/-- The finset of minimal skew cells of `outer / inner`. -/
def skewMinCells (inner outer : YoungDiagram) : Finset (ℕ × ℕ) :=
  (outer.cells \ inner.cells).filter fun c ↦
    (c.1 = 0 ∨ (c.1 - 1, c.2) ∉ outer.cells \ inner.cells) ∧
    (c.2 = 0 ∨ (c.1, c.2 - 1) ∉ outer.cells \ inner.cells)

/-- Membership characterization for `PaperLib.YoungDiagram.skewMinCells`. -/
@[grind =]
theorem mem_skewMinCells_iff {inner outer : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ skewMinCells inner outer ↔
      c ∈ outer.cells \ inner.cells ∧
        (c.1 = 0 ∨ (c.1 - 1, c.2) ∉ outer.cells \ inner.cells) ∧
        (c.2 = 0 ∨ (c.1, c.2 - 1) ∉ outer.cells \ inner.cells) := by
  simp [skewMinCells]

/-- Equivalence between membership in `skewMinCells` and `IsMin` in `SkewCell`. -/
theorem mem_skewMinCells_iff_isMin {inner outer : YoungDiagram} (c : SkewCell inner outer) :
    c.1 ∈ skewMinCells inner outer ↔ IsMin c := by
  rw [mem_skewMinCells_iff, isMin_skewCell_iff]
  exact and_iff_right c.2

/-- Distinct minimal cells in a skew shape are strictly anti-diagonal in row and column. -/
theorem skewMinCells_anti {inner outer : YoungDiagram} {a b : ℕ × ℕ}
    (ha : a ∈ skewMinCells inner outer) (hb : b ∈ skewMinCells inner outer) (hab : a ≠ b) :
    (a.2 < b.2 ∧ b.1 < a.1) ∨ (b.2 < a.2 ∧ a.1 < b.1) := by
  have ha' := mem_skewMinCells_iff.mp ha
  have hb' := mem_skewMinCells_iff.mp hb
  let a' : SkewCell inner outer := ⟨a, ha'.1⟩
  let b' : SkewCell inner outer := ⟨b, hb'.1⟩
  have ha_min : IsMin a' := (isMin_skewCell_iff a').mpr ha'.2
  have hb_min : IsMin b' := (isMin_skewCell_iff b').mpr hb'.2
  have hnot_ab : ¬ (a.1 ≤ b.1 ∧ a.2 ≤ b.2) := fun hle ↦
    hab (congrArg Subtype.val (le_antisymm (a := a') (b := b') hle (hb_min hle)))
  have hnot_ba : ¬ (b.1 ≤ a.1 ∧ b.2 ≤ a.2) := fun hle ↦
    hab (congrArg Subtype.val (le_antisymm (a := b') (b := a') hle (ha_min hle))).symm
  omega

/-- Every nonempty skew shape `outer / inner` has at least one minimal cell. -/
theorem skewMinCells_nonempty {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) :
    (skewMinCells inner outer).Nonempty := by
  obtain ⟨c, hc⟩ := hne
  obtain ⟨m, hm, hmin⟩ := (outer.cells \ inner.cells).exists_minimal ⟨c, hc⟩
  refine ⟨m, mem_skewMinCells_iff.mpr ⟨hm, ?_⟩⟩
  exact (isMin_skewCell_iff ⟨m, hm⟩).mp fun d hdm ↦ hmin d.2 hdm

/-- The leftmost minimal cell of a nonempty skew shape `outer / inner` (minimum column `j`,
equivalently maximum row `i`). -/
noncomputable def skewFirstMin {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) : ℕ × ℕ :=
  ((skewMinCells inner outer).exists_min_image Prod.snd (skewMinCells_nonempty hne)).choose

/-- Membership of `PaperLib.YoungDiagram.skewFirstMin` in `skewMinCells`. -/
theorem skewFirstMin_mem {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) :
    skewFirstMin hne ∈ skewMinCells inner outer :=
  ((skewMinCells inner outer).exists_min_image Prod.snd (skewMinCells_nonempty hne)).choose_spec.1

/-- Column minimality of `PaperLib.YoungDiagram.skewFirstMin` among `skewMinCells`. -/
theorem skewFirstMin_le_col {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) {c : ℕ × ℕ}
    (hc : c ∈ skewMinCells inner outer) : (skewFirstMin hne).2 ≤ c.2 :=
  ((skewMinCells inner outer).exists_min_image Prod.snd (skewMinCells_nonempty hne)).choose_spec.2
    c hc

/-- Strict column and row ordering between `skewFirstMin` and any other minimal cell. -/
theorem skewFirstMin_lt_col_of_ne {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) {c : ℕ × ℕ}
    (hc : c ∈ skewMinCells inner outer) (hne_c : c ≠ skewFirstMin hne) :
    (skewFirstMin hne).2 < c.2 ∧ c.1 < (skewFirstMin hne).1 := by
  have hle := skewFirstMin_le_col hne hc
  rcases skewMinCells_anti (skewFirstMin_mem hne) hc hne_c.symm with h | h
  · exact h
  · omega

/-- The canonical finset of interior-face representative cells `W(inner, outer)`:
all minimal cells except the leftmost minimal cell, together with all cells
`(i, j) ∈ outer / inner` whose left neighbor `(i, j - 1)` and down-left neighbor
`(i + 1, j - 1)` also lie in `outer / inner`. -/
noncomputable def skewFaceCells (inner outer : YoungDiagram) : Finset (ℕ × ℕ) :=
  if hne : (outer.cells \ inner.cells).Nonempty then
    (outer.cells \ inner.cells).filter fun c ↦
      (c ∈ skewMinCells inner outer ∧ c ≠ skewFirstMin hne) ∨
      (0 < c.2 ∧ (c.1, c.2 - 1) ∈ outer.cells \ inner.cells ∧
        (c.1 + 1, c.2 - 1) ∈ outer.cells \ inner.cells)
  else ∅

/-- Membership characterization for `PaperLib.YoungDiagram.skewFaceCells` on nonempty skew
shapes. -/
theorem mem_skewFaceCells_iff {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) {c : ℕ × ℕ} :
    c ∈ skewFaceCells inner outer ↔
      c ∈ outer.cells \ inner.cells ∧
        ((c ∈ skewMinCells inner outer ∧ c ≠ skewFirstMin hne) ∨
          (0 < c.2 ∧ (c.1, c.2 - 1) ∈ outer.cells \ inner.cells ∧
            (c.1 + 1, c.2 - 1) ∈ outer.cells \ inner.cells)) := by
  unfold skewFaceCells
  rw [dite_eq_left hne, Finset.mem_filter]

/-- Next minimal cell strictly to the right (greater column) of a minimal cell `c`, or `none` if
`c` is the rightmost minimal cell. -/
noncomputable def skewNextMin {inner outer : YoungDiagram} (c : ℕ × ℕ) : Option (ℕ × ℕ) :=
  let R := (skewMinCells inner outer).filter (fun d ↦ c.2 < d.2)
  if hR : R.Nonempty then
    some (R.exists_min_image Prod.snd hR).choose
  else none

/-- Membership characterization when `PaperLib.YoungDiagram.skewNextMin` returns `some d`. -/
theorem skewNextMin_eq_some_iff {inner outer : YoungDiagram} {c d : ℕ × ℕ} :
    skewNextMin (inner := inner) (outer := outer) c = some d ↔
      d ∈ skewMinCells inner outer ∧ c.2 < d.2 ∧
        ∀ m ∈ skewMinCells inner outer, c.2 < m.2 → d.2 ≤ m.2 := by
  let R := (skewMinCells inner outer).filter (fun x ↦ c.2 < x.2)
  have hdef : skewNextMin (inner := inner) (outer := outer) c =
      if hR : R.Nonempty then some (R.exists_min_image Prod.snd hR).choose else none := rfl
  rw [hdef]
  constructor
  · intro h
    by_cases hR : R.Nonempty
    · rw [dite_eq_left hR, Option.some.injEq] at h
      have hspec := (R.exists_min_image Prod.snd hR).choose_spec
      rw [h] at hspec
      have hm := Finset.mem_filter.mp hspec.1
      exact ⟨hm.1, hm.2, fun m hm_min hcm ↦ hspec.2 m (Finset.mem_filter.mpr ⟨hm_min, hcm⟩)⟩
    · rw [dite_eq_right hR] at h; cases h
  · rintro ⟨hd, hcd, hleast⟩
    have hR : R.Nonempty := ⟨d, Finset.mem_filter.mpr ⟨hd, hcd⟩⟩
    rw [dite_eq_left hR, Option.some.injEq]
    have hspec := (R.exists_min_image Prod.snd hR).choose_spec
    set w := (R.exists_min_image Prod.snd hR).choose
    have hw := Finset.mem_filter.mp hspec.1
    have hwd : w.2 ≤ d.2 := hspec.2 d (Finset.mem_filter.mpr ⟨hd, hcd⟩)
    have hdw : d.2 ≤ w.2 := hleast w hw.1 hw.2
    by_contra hne
    rcases skewMinCells_anti hw.1 hd hne with h | h <;> omega

/-- Characterization when `PaperLib.YoungDiagram.skewNextMin` returns `none`. -/
theorem skewNextMin_eq_none_iff {inner outer : YoungDiagram} {c : ℕ × ℕ} :
    skewNextMin (inner := inner) (outer := outer) c = none ↔
      ∀ m ∈ skewMinCells inner outer, m.2 ≤ c.2 := by
  let R := (skewMinCells inner outer).filter (fun x ↦ c.2 < x.2)
  have hdef : skewNextMin (inner := inner) (outer := outer) c =
      if hR : R.Nonempty then some (R.exists_min_image Prod.snd hR).choose else none := rfl
  rw [hdef]
  by_cases hR : R.Nonempty
  · rw [dite_eq_left hR]
    simp only [reduceCtorEq, false_iff, not_forall, not_le]
    rcases hR with ⟨m, hm⟩
    exact ⟨m, (Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2⟩
  · rw [dite_eq_right hR]
    simp only [true_iff]
    intro m hm
    by_contra hlt
    exact hR ⟨m, Finset.mem_filter.mpr ⟨hm, Nat.lt_of_not_ge hlt⟩⟩

/-- Previous minimal cell strictly to the left (smaller column) of a minimal cell `c ≠ firstMin`. -/
noncomputable def skewPrevMin {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) {c : ℕ × ℕ}
    (hc : c ∈ skewMinCells inner outer) (hc_ne : c ≠ skewFirstMin hne) : ℕ × ℕ :=
  let L := (skewMinCells inner outer).filter (fun d ↦ d.2 < c.2)
  have hL : L.Nonempty := ⟨skewFirstMin hne, Finset.mem_filter.mpr
    ⟨skewFirstMin_mem hne, (skewFirstMin_lt_col_of_ne hne hc hc_ne).1⟩⟩
  (L.exists_max_image Prod.snd hL).choose

/-- Specification of `PaperLib.YoungDiagram.skewPrevMin`: minimal cell immediately to the left
of `c`. -/
theorem skewPrevMin_spec {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) {c : ℕ × ℕ}
    (hc : c ∈ skewMinCells inner outer) (hc_ne : c ≠ skewFirstMin hne) :
    let p := skewPrevMin hne hc hc_ne
    p ∈ skewMinCells inner outer ∧ p.2 < c.2 ∧ c.1 < p.1 ∧
      skewNextMin (inner := inner) (outer := outer) p = some c := by
  let L := (skewMinCells inner outer).filter (fun d ↦ d.2 < c.2)
  have hL : L.Nonempty := ⟨skewFirstMin hne, Finset.mem_filter.mpr
    ⟨skewFirstMin_mem hne, (skewFirstMin_lt_col_of_ne hne hc hc_ne).1⟩⟩
  have hspec := (L.exists_max_image Prod.snd hL).choose_spec
  set p := skewPrevMin hne hc hc_ne
  have hp_eq : p = (L.exists_max_image Prod.snd hL).choose := rfl
  rw [← hp_eq] at hspec
  have hp := Finset.mem_filter.mp hspec.1
  have hpi : c.1 < p.1 := by
    have hpc_ne : p ≠ c := fun h ↦ by
      have := congrArg Prod.snd h
      omega
    rcases skewMinCells_anti hp.1 hc hpc_ne with h | h
    · exact h.2
    · omega
  refine ⟨hp.1, hp.2, hpi, skewNextMin_eq_some_iff.mpr ⟨hc, hp.2, fun m hm hpm ↦ ?_⟩⟩
  by_contra hlt
  have hmc : m.2 < c.2 := Nat.lt_of_not_ge hlt
  have hmp : m.2 ≤ p.2 := hspec.2 m (Finset.mem_filter.mpr ⟨hm, hmc⟩)
  omega

/-- Source-face root of a cell `c = (i, j)`: walks left (if `(i, j - 1) ∈ S`) or up
(if `(i - 1, j) ∈ S`), stopping at `W` (returning `some w`) or at `skewFirstMin` (returning `none`,
representing source face `0`). -/
noncomputable def skewSrcRoot {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) : ℕ × ℕ → Option (ℕ × ℕ)
  | (i, j) =>
    if (i, j) ∈ skewFaceCells inner outer then some (i, j)
    else if (i, j) = skewFirstMin hne then none
    else if 0 < j ∧ (i, j - 1) ∈ outer.cells \ inner.cells then
      skewSrcRoot hne (i, j - 1)
    else if 0 < i ∧ (i - 1, j) ∈ outer.cells \ inner.cells then
      skewSrcRoot hne (i - 1, j)
    else none
termination_by c => c.1 + c.2
decreasing_by
  · omega
  · omega

/-- Target-face root of a cell `c = (i, j)`: stops at minimal cells (returning `skewNextMin c`) or
at cells whose up and up-right neighbors are in `S` (returning `some (i - 1, j + 1)`), otherwise
walks up (if `(i - 1, j) ∈ S`) or left (if `(i, j - 1) ∈ S`). Returns `none` for sink face `last`.
-/
noncomputable def skewDstRoot (inner outer : YoungDiagram) : ℕ × ℕ → Option (ℕ × ℕ)
  | (i, j) =>
    if (i, j) ∈ skewMinCells inner outer then
      skewNextMin (inner := inner) (outer := outer) (i, j)
    else if 0 < i ∧ (i - 1, j) ∈ outer.cells \ inner.cells ∧
        (i - 1, j + 1) ∈ outer.cells \ inner.cells then
      some (i - 1, j + 1)
    else if 0 < i ∧ (i - 1, j) ∈ outer.cells \ inner.cells then
      skewDstRoot inner outer (i - 1, j)
    else if 0 < j ∧ (i, j - 1) ∈ outer.cells \ inner.cells then
      skewDstRoot inner outer (i, j - 1)
    else none
termination_by c => c.1 + c.2
decreasing_by
  · omega
  · omega

/-- Equational unfolding lemma for `PaperLib.YoungDiagram.skewSrcRoot`. -/
theorem skewSrcRoot_def {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) (i j : ℕ) :
    skewSrcRoot hne (i, j) =
      if (i, j) ∈ skewFaceCells inner outer then some (i, j)
      else if (i, j) = skewFirstMin hne then none
      else if 0 < j ∧ (i, j - 1) ∈ outer.cells \ inner.cells then
        skewSrcRoot hne (i, j - 1)
      else if 0 < i ∧ (i - 1, j) ∈ outer.cells \ inner.cells then
        skewSrcRoot hne (i - 1, j)
      else none := by
  rw [skewSrcRoot]

/-- Equational unfolding lemma for `PaperLib.YoungDiagram.skewDstRoot`. -/
theorem skewDstRoot_def (inner outer : YoungDiagram) (i j : ℕ) :
    skewDstRoot inner outer (i, j) =
      if (i, j) ∈ skewMinCells inner outer then
        skewNextMin (inner := inner) (outer := outer) (i, j)
      else if 0 < i ∧ (i - 1, j) ∈ outer.cells \ inner.cells ∧
          (i - 1, j + 1) ∈ outer.cells \ inner.cells then
        some (i - 1, j + 1)
      else if 0 < i ∧ (i - 1, j) ∈ outer.cells \ inner.cells then
        skewDstRoot inner outer (i - 1, j)
      else if 0 < j ∧ (i, j - 1) ∈ outer.cells \ inner.cells then
        skewDstRoot inner outer (i, j - 1)
      else none := by
  rw [skewDstRoot]

/-- Any cell returned by `PaperLib.YoungDiagram.skewSrcRoot` lies in `skewFaceCells inner outer`
and is coordinatewise bounded above by the starting cell. -/
theorem skewSrcRoot_mem_faceCells {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) {c w : ℕ × ℕ}
    (h : skewSrcRoot hne c = some w) :
    w ∈ skewFaceCells inner outer ∧ w.1 ≤ c.1 ∧ w.2 ≤ c.2 := by
  induction n : c.1 + c.2 using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    rcases c with ⟨i, j⟩
    rw [skewSrcRoot] at h
    by_cases hW : (i, j) ∈ skewFaceCells inner outer
    · rw [ite_eq_left hW] at h
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨hW, le_rfl, le_rfl⟩
    · rw [ite_eq_right hW] at h
      by_cases hmin : (i, j) = skewFirstMin hne
      · rw [ite_eq_left hmin] at h; exact absurd h (by simp)
      · rw [ite_eq_right hmin] at h
        by_cases hleft : 0 < j ∧ (i, j - 1) ∈ outer.cells \ inner.cells
        · rw [ite_eq_left hleft] at h
          obtain ⟨hw, h1, h2⟩ := ih (i + (j - 1)) (by dsimp at n; omega) h rfl
          exact ⟨hw, h1, h2.trans (Nat.sub_le _ _)⟩
        · rw [ite_eq_right hleft] at h
          by_cases hup : 0 < i ∧ (i - 1, j) ∈ outer.cells \ inner.cells
          · rw [ite_eq_left hup] at h
            obtain ⟨hw, h1, h2⟩ := ih ((i - 1) + j) (by dsimp at n; omega) h rfl
            exact ⟨hw, h1.trans (Nat.sub_le _ _), h2⟩
          · rw [ite_eq_right hup] at h; exact absurd h (by simp)

/-- Any cell returned by `PaperLib.YoungDiagram.skewDstRoot` lies in `skewFaceCells inner outer`
and lies strictly above and to the right of the starting cell (`w.1 < c.1` and `c.2 < w.2`). -/
theorem skewDstRoot_spec {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) {c w : ℕ × ℕ}
    (hc : c ∈ outer.cells \ inner.cells)
    (h : skewDstRoot inner outer c = some w) :
    w ∈ skewFaceCells inner outer ∧ w.1 < c.1 ∧ c.2 < w.2 := by
  induction n : c.1 + c.2 using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    rcases c with ⟨i, j⟩
    rw [skewDstRoot] at h
    by_cases hmin : (i, j) ∈ skewMinCells inner outer
    · rw [ite_eq_left hmin] at h
      obtain ⟨hw_min, hlt_col, _⟩ := skewNextMin_eq_some_iff.mp h
      have hw_ne : w ≠ skewFirstMin hne := by
        intro heq
        have hle := skewFirstMin_le_col hne hmin
        rw [← heq] at hle
        omega
      have hw_lt_row : w.1 < i := by
        rcases skewMinCells_anti hmin hw_min (fun heq ↦ by subst heq; omega) with h' | h'
        · exact h'.2
        · omega
      exact ⟨(mem_skewFaceCells_iff hne).mpr ⟨(mem_skewMinCells_iff.mp hw_min).1,
        Or.inl ⟨hw_min, hw_ne⟩⟩, hw_lt_row, hlt_col⟩
    · rw [ite_eq_right hmin] at h
      by_cases hsq : 0 < i ∧ (i - 1, j) ∈ outer.cells \ inner.cells ∧
          (i - 1, j + 1) ∈ outer.cells \ inner.cells
      · rw [ite_eq_left hsq] at h
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨(mem_skewFaceCells_iff hne).mpr ⟨hsq.2.2, Or.inr ⟨Nat.zero_lt_succ _, ?_, ?_⟩⟩,
          by omega, Nat.lt_succ_self _⟩
        · simpa using hsq.2.1
        · simpa [Nat.sub_add_cancel hsq.1] using hc
      · rw [ite_eq_right hsq] at h
        by_cases hup : 0 < i ∧ (i - 1, j) ∈ outer.cells \ inner.cells
        · rw [ite_eq_left hup] at h
          obtain ⟨hw, h1, h2⟩ := ih ((i - 1) + j) (by dsimp at n; omega) hup.2 h rfl
          exact ⟨hw, by omega, h2⟩
        · rw [ite_eq_right hup] at h
          by_cases hleft : 0 < j ∧ (i, j - 1) ∈ outer.cells \ inner.cells
          · rw [ite_eq_left hleft] at h
            obtain ⟨hw, h1, h2⟩ := ih (i + (j - 1)) (by dsimp at n; omega) hleft.2 h rfl
            have hne_col : w.2 ≠ j := by
              intro heq
              have hw_mem : w ∈ outer.cells \ inner.cells := ((mem_skewFaceCells_iff hne).mp hw).1
              have hi_pos : 0 < i := by omega
              have hmid : (i - 1, j) ∈ outer.cells \ inner.cells :=
                convex_skew hw_mem hc ⟨by omega, heq.le⟩ ⟨Nat.sub_le _ _, le_rfl⟩
              exact hup ⟨hi_pos, hmid⟩
            exact ⟨hw, h1, by omega⟩
          · rw [ite_eq_right hleft] at h; exact absurd h (by simp)

/-- Every cell in `outer / inner` has column at least `(skewFirstMin hne).2`. -/
theorem skewFirstMin_le_col_all {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) {c : ℕ × ℕ}
    (hc : c ∈ outer.cells \ inner.cells) : (skewFirstMin hne).2 ≤ c.2 := by
  obtain ⟨m, hm, hmin_m⟩ :=
    ((outer.cells \ inner.cells).filter (· ≤ c)).exists_minimal
      ⟨c, Finset.mem_filter.mpr ⟨hc, le_rfl⟩⟩
  have hm' := Finset.mem_filter.mp hm
  have hm_min : m ∈ skewMinCells inner outer :=
    (mem_skewMinCells_iff_isMin ⟨m, hm'.1⟩).mpr fun d hdm ↦
      hmin_m (Finset.mem_filter.mpr ⟨d.2, le_trans hdm hm'.2⟩) hdm
  exact (skewFirstMin_le_col hne hm_min).trans hm'.2.2

/-- At an internal grid square corner with `(i, j + 1)`, `(i + 1, j)`, and `(i + 1, j + 1)` in
`outer / inner`, `skewSrcRoot` from `(i, j + 1)` coincides with `skewDstRoot` from `(i + 1, j)`. -/
theorem skewSrcRoot_eq_dstRoot_of_corner {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) {i j : ℕ}
    (hup : (i, j + 1) ∈ outer.cells \ inner.cells)
    (hleft : (i + 1, j) ∈ outer.cells \ inner.cells)
    (hbr : (i + 1, j + 1) ∈ outer.cells \ inner.cells) :
    ∃ w : ℕ × ℕ, w ∈ skewFaceCells inner outer ∧ w.1 ≤ i ∧ w.2 = j + 1 ∧
      skewSrcRoot hne (i, j + 1) = some w ∧
      skewDstRoot inner outer (i + 1, j) = some w := by
  by_cases hnw : (i, j) ∈ outer.cells \ inner.cells
  · have hw : (i, j + 1) ∈ skewFaceCells inner outer :=
      (mem_skewFaceCells_iff hne).mpr ⟨hup, Or.inr ⟨Nat.zero_lt_succ _, by simpa using hnw,
        by simpa using hleft⟩⟩
    have hsrc : skewSrcRoot hne (i, j + 1) = some (i, j + 1) := by
      rw [skewSrcRoot, ite_eq_left hw]
    have hleft_not_min : (i + 1, j) ∉ skewMinCells inner outer := by
      rw [mem_skewMinCells_iff]
      intro ⟨_, h1, _⟩
      exact h1.elim (Nat.succ_ne_zero i) (· (by simpa using hnw))
    have hdst : skewDstRoot inner outer (i + 1, j) = some (i, j + 1) := by
      rw [skewDstRoot, ite_eq_right hleft_not_min,
        ite_eq_left ⟨Nat.zero_lt_succ i, by simpa using hnw, by simpa using hup⟩]
      simp
    exact ⟨(i, j + 1), hw, le_rfl, rfl, hsrc, hdst⟩
  · have hnw_in : (i, j) ∈ inner := by
      have hnw_out : (i, j) ∈ outer :=
        outer.up_left_mem (Nat.le_succ _) (Nat.le_succ _) (Finset.mem_sdiff.mp hbr).1
      rw [mem_sdiff_iff_skew] at hnw
      by_contra hnot
      exact hnw ⟨hnw_out, hnot⟩
    have hcol_out : ∀ k ≤ i, (k, j) ∉ outer.cells \ inner.cells := fun k hk hmem ↦
      (mem_sdiff_iff_skew.mp hmem).2 (inner.up_left_mem hk le_rfl hnw_in)
    have hrow_out : ∀ l ≤ j, (i, l) ∉ outer.cells \ inner.cells := fun l hl hmem ↦
      (mem_sdiff_iff_skew.mp hmem).2 (inner.up_left_mem le_rfl hl hnw_in)
    have hne_first_col : ∀ k : ℕ, (k, j + 1) ≠ skewFirstMin hne := fun k heq ↦ by
      have hle := skewFirstMin_le_col_all hne hleft
      rw [← heq] at hle
      omega
    have hsrc_up : ∀ k ≤ i, (k, j + 1) ∈ outer.cells \ inner.cells →
        ∃ i₀ ≤ k, (i₀, j + 1) ∈ skewMinCells inner outer ∧
          (i₀, j + 1) ≠ skewFirstMin hne ∧
          skewSrcRoot hne (k, j + 1) = some (i₀, j + 1) := by
      intro k
      induction k with
      | zero =>
        intro hk hmem
        have hmin : (0, j + 1) ∈ skewMinCells inner outer :=
          mem_skewMinCells_iff.mpr ⟨hmem, Or.inl rfl, Or.inr (by simpa using hcol_out 0 hk)⟩
        have hW : (0, j + 1) ∈ skewFaceCells inner outer :=
          (mem_skewFaceCells_iff hne).mpr ⟨hmem, Or.inl ⟨hmin, hne_first_col 0⟩⟩
        exact ⟨0, le_rfl, hmin, hne_first_col 0, by rw [skewSrcRoot, ite_eq_left hW]⟩
      | succ k ih =>
        intro hk hmem
        by_cases hprev : (k, j + 1) ∈ outer.cells \ inner.cells
        · obtain ⟨i₀, hi₀_le, hi₀_min, hi₀_ne, hi₀_src⟩ := ih (Nat.le_of_succ_le hk) hprev
          have hnot_min : (k + 1, j + 1) ∉ skewMinCells inner outer := by
            rw [mem_skewMinCells_iff]
            exact fun ⟨_, h1, _⟩ ↦ h1.elim (Nat.succ_ne_zero k) (· (by simpa using hprev))
          have hnot_W : (k + 1, j + 1) ∉ skewFaceCells inner outer := by
            rw [mem_skewFaceCells_iff hne]
            rintro ⟨_, ⟨hm, _⟩ | ⟨_, hl, _⟩⟩
            · exact hnot_min hm
            · exact hcol_out (k + 1) hk (by simpa using hl)
          have hsrc_eq : skewSrcRoot hne (k + 1, j + 1) = skewSrcRoot hne (k, j + 1) := by
            rw [skewSrcRoot, ite_eq_right hnot_W, ite_eq_right (hne_first_col (k + 1)),
              ite_eq_right (fun h ↦ hcol_out (k + 1) hk (by simpa using h.2)),
              ite_eq_left ⟨Nat.zero_lt_succ k, by simpa using hprev⟩]
            simp
          exact ⟨i₀, Nat.le_succ_of_le hi₀_le, hi₀_min, hi₀_ne, hsrc_eq.trans hi₀_src⟩
        · have hmin : (k + 1, j + 1) ∈ skewMinCells inner outer :=
            mem_skewMinCells_iff.mpr ⟨hmem, Or.inr (by simpa using hprev),
              Or.inr (by simpa using hcol_out (k + 1) hk)⟩
          have hW : (k + 1, j + 1) ∈ skewFaceCells inner outer :=
            (mem_skewFaceCells_iff hne).mpr ⟨hmem, Or.inl ⟨hmin, hne_first_col (k + 1)⟩⟩
          exact ⟨k + 1, le_rfl, hmin, hne_first_col (k + 1), by rw [skewSrcRoot, ite_eq_left hW]⟩
    have hdst_left : ∀ l ≤ j, (i + 1, l) ∈ outer.cells \ inner.cells →
        ∃ j₀ ≤ l, (i + 1, j₀) ∈ skewMinCells inner outer ∧
          skewDstRoot inner outer (i + 1, l) =
            skewNextMin (inner := inner) (outer := outer) (i + 1, j₀) := by
      intro l
      induction l with
      | zero =>
        intro hl hmem
        have hmin : (i + 1, 0) ∈ skewMinCells inner outer :=
          mem_skewMinCells_iff.mpr ⟨hmem, Or.inr (by simpa using hrow_out 0 hl), Or.inl rfl⟩
        exact ⟨0, le_rfl, hmin, by rw [skewDstRoot, ite_eq_left hmin]⟩
      | succ l ih =>
        intro hl hmem
        by_cases hprev : (i + 1, l) ∈ outer.cells \ inner.cells
        · obtain ⟨j₀, hj₀_le, hj₀_min, hj₀_dst⟩ := ih (Nat.le_of_succ_le hl) hprev
          have hnot_min : (i + 1, l + 1) ∉ skewMinCells inner outer := by
            rw [mem_skewMinCells_iff]
            exact fun ⟨_, _, h2⟩ ↦ h2.elim (Nat.succ_ne_zero l) (· (by simpa using hprev))
          have hdst_eq : skewDstRoot inner outer (i + 1, l + 1) =
              skewDstRoot inner outer (i + 1, l) := by
            rw [skewDstRoot, ite_eq_right hnot_min,
              ite_eq_right (fun h ↦ hrow_out (l + 1) hl (by simpa using h.2.1)),
              ite_eq_right (fun h ↦ hrow_out (l + 1) hl (by simpa using h.2)),
              ite_eq_left ⟨Nat.zero_lt_succ l, by simpa using hprev⟩]
            simp
          exact ⟨j₀, Nat.le_succ_of_le hj₀_le, hj₀_min, hdst_eq.trans hj₀_dst⟩
        · have hmin : (i + 1, l + 1) ∈ skewMinCells inner outer :=
            mem_skewMinCells_iff.mpr ⟨hmem, Or.inr (by simpa using hrow_out (l + 1) hl),
              Or.inr (by simpa using hprev)⟩
          exact ⟨l + 1, le_rfl, hmin, by rw [skewDstRoot, ite_eq_left hmin]⟩
    obtain ⟨i₀, hi₀_le, hi₀_min, hi₀_ne, hi₀_src⟩ := hsrc_up i le_rfl hup
    obtain ⟨j₀, hj₀_le, hj₀_min, hj₀_dst⟩ := hdst_left j le_rfl hleft
    have hnext : skewNextMin (inner := inner) (outer := outer) (i + 1, j₀) = some (i₀, j + 1) := by
      refine skewNextMin_eq_some_iff.mpr ⟨hi₀_min, by omega, fun m hm hjm ↦ ?_⟩
      by_contra hlt
      have hm_col : m.2 ≤ j := by omega
      have hm_row : m.1 ≤ i := by
        rcases skewMinCells_anti hj₀_min hm (fun h ↦ by subst h; omega) with h | h <;> omega
      exact (mem_sdiff_iff_skew.mp (mem_skewMinCells_iff.mp hm).1).2
        (inner.up_left_mem hm_row hm_col hnw_in)
    have hW : (i₀, j + 1) ∈ skewFaceCells inner outer :=
      (mem_skewFaceCells_iff hne).mpr ⟨(mem_skewMinCells_iff.mp hi₀_min).1,
        Or.inl ⟨hi₀_min, hi₀_ne⟩⟩
    exact ⟨(i₀, j + 1), hW, hi₀_le, rfl, hi₀_src, hj₀_dst.trans hnext⟩

end SkewFaceRoots

/-! ### 3. Truncated Planar Hasse Dual Construction for Skew Young Diagrams -/

section SkewDualConstruction

private lemma skewCell_not_mem_faceCells_and_left_iff {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) {c : ℕ × ℕ}
    (hc : c ∈ outer.cells \ inner.cells) :
    (c ∉ skewFaceCells inner outer ∧ c ≠ skewFirstMin hne) ↔
      (0 < c.2 ∧ (c.1, c.2 - 1) ∈ outer.cells \ inner.cells ∧
        (c.1 + 1, c.2 - 1) ∉ outer.cells \ inner.cells) ∨
      ((c.2 = 0 ∨ (c.1, c.2 - 1) ∉ outer.cells \ inner.cells) ∧
        0 < c.1 ∧ (c.1 - 1, c.2) ∈ outer.cells \ inner.cells) := by
  constructor
  · rintro ⟨hnotW, hnotF⟩
    rw [mem_skewFaceCells_iff hne] at hnotW
    by_cases hleft : 0 < c.2 ∧ (c.1, c.2 - 1) ∈ outer.cells \ inner.cells
    · left
      refine ⟨hleft.1, hleft.2, fun hdl ↦ hnotW ⟨hc, Or.inr ⟨hleft.1, hleft.2, hdl⟩⟩⟩
    · right
      have hleft' : c.2 = 0 ∨ (c.1, c.2 - 1) ∉ outer.cells \ inner.cells := by
        by_cases hj : c.2 = 0
        · exact Or.inl hj
        · exact Or.inr fun hm ↦ hleft ⟨Nat.pos_of_ne_zero hj, hm⟩
      have hup : 0 < c.1 ∧ (c.1 - 1, c.2) ∈ outer.cells \ inner.cells := by
        by_contra hnotup
        have hup' : c.1 = 0 ∨ (c.1 - 1, c.2) ∉ outer.cells \ inner.cells := by
          by_cases hi : c.1 = 0
          · exact Or.inl hi
          · exact Or.inr fun hm ↦ hnotup ⟨Nat.pos_of_ne_zero hi, hm⟩
        exact hnotW ⟨hc, Or.inl ⟨mem_skewMinCells_iff.mpr ⟨hc, hup', hleft'⟩, hnotF⟩⟩
      exact ⟨hleft', hup.1, hup.2⟩
  · rintro (⟨hj, hl, hndl⟩ | ⟨hnl, hi, hu⟩)
    · have hnotmin : c ∉ skewMinCells inner outer := fun hm ↦
        (mem_skewMinCells_iff.mp hm).2.2.elim (by omega) (· hl)
      refine ⟨?_, fun heq ↦ hnotmin (heq ▸ skewFirstMin_mem hne)⟩
      rw [mem_skewFaceCells_iff hne]
      rintro ⟨_, ⟨hm, _⟩ | ⟨_, _, hdl⟩⟩
      · exact hnotmin hm
      · exact hndl hdl
    · have hnotmin : c ∉ skewMinCells inner outer := fun hm ↦
        (mem_skewMinCells_iff.mp hm).2.1.elim (by omega) (· hu)
      refine ⟨?_, fun heq ↦ hnotmin (heq ▸ skewFirstMin_mem hne)⟩
      rw [mem_skewFaceCells_iff hne]
      rintro ⟨_, ⟨hm, _⟩ | ⟨hj, hl, _⟩⟩
      · exact hnotmin hm
      · exact hnl.elim (by omega) (· hl)

/-- Downward propagation step for `PaperLib.YoungDiagram.skewSrcRoot` when no cell exists on the
left. -/
theorem skewSrcRoot_step_down {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) {i j : ℕ}
    (hcur : (i, j) ∈ outer.cells \ inner.cells)
    (hdown : (i + 1, j) ∈ outer.cells \ inner.cells)
    (hnoleft : j = 0 ∨ (i + 1, j - 1) ∉ outer.cells \ inner.cells) :
    skewSrcRoot hne (i + 1, j) = skewSrcRoot hne (i, j) := by
  have hnot : (i + 1, j) ∉ skewFaceCells inner outer ∧ (i + 1, j) ≠ skewFirstMin hne :=
    (skewCell_not_mem_faceCells_and_left_iff hne hdown).mpr
      (Or.inr ⟨hnoleft, Nat.zero_lt_succ i, by simpa using hcur⟩)
  rw [skewSrcRoot, ite_eq_right hnot.1, ite_eq_right hnot.2,
    ite_eq_right (fun h ↦ hnoleft.elim (by omega) (· h.2)),
    ite_eq_left ⟨Nat.zero_lt_succ i, by simpa using hcur⟩]
  simp

/-- Rightward propagation step for `PaperLib.YoungDiagram.skewSrcRoot` when no cell exists below. -/
theorem skewSrcRoot_step_right {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) {i j : ℕ}
    (hcur : (i, j) ∈ outer.cells \ inner.cells)
    (hright : (i, j + 1) ∈ outer.cells \ inner.cells)
    (hnodown : (i + 1, j) ∉ outer.cells \ inner.cells) :
    skewSrcRoot hne (i, j + 1) = skewSrcRoot hne (i, j) := by
  have hnot : (i, j + 1) ∉ skewFaceCells inner outer ∧ (i, j + 1) ≠ skewFirstMin hne :=
    (skewCell_not_mem_faceCells_and_left_iff hne hright).mpr
      (Or.inl ⟨Nat.zero_lt_succ j, by simpa using hcur, by simpa using hnodown⟩)
  rw [skewSrcRoot, ite_eq_right hnot.1, ite_eq_right hnot.2,
    ite_eq_left ⟨Nat.zero_lt_succ j, by simpa using hcur⟩]
  simp

/-- Rightward propagation step for `PaperLib.YoungDiagram.skewDstRoot` when no cell exists above. -/
theorem skewDstRoot_step_right {inner outer : YoungDiagram} {i j : ℕ}
    (hcur : (i, j) ∈ outer.cells \ inner.cells)
    (hright : (i, j + 1) ∈ outer.cells \ inner.cells)
    (hnoup : i = 0 ∨ (i - 1, j + 1) ∉ outer.cells \ inner.cells) :
    skewDstRoot inner outer (i, j + 1) = skewDstRoot inner outer (i, j) := by
  have hnotmin : (i, j + 1) ∉ skewMinCells inner outer := fun hm ↦
    (mem_skewMinCells_iff.mp hm).2.2.elim (Nat.succ_ne_zero j) (· (by simpa using hcur))
  have _ := hright
  rw [skewDstRoot, ite_eq_right hnotmin,
    ite_eq_right (fun h ↦ hnoup.elim (by omega) (· h.2.1)),
    ite_eq_right (fun h ↦ hnoup.elim (by omega) (· h.2)),
    ite_eq_left ⟨Nat.zero_lt_succ j, by simpa using hcur⟩]
  simp

/-- Downward propagation step for `PaperLib.YoungDiagram.skewDstRoot` when no cell exists on the
right. -/
theorem skewDstRoot_step_down {inner outer : YoungDiagram} {i j : ℕ}
    (hcur : (i, j) ∈ outer.cells \ inner.cells)
    (hdown : (i + 1, j) ∈ outer.cells \ inner.cells)
    (hnoright : (i, j + 1) ∉ outer.cells \ inner.cells) :
    skewDstRoot inner outer (i + 1, j) = skewDstRoot inner outer (i, j) := by
  have hnotmin : (i + 1, j) ∉ skewMinCells inner outer := fun hm ↦
    (mem_skewMinCells_iff.mp hm).2.1.elim (Nat.succ_ne_zero i) (· (by simpa using hcur))
  have _ := hdown
  rw [skewDstRoot, ite_eq_right hnotmin,
    ite_eq_right (fun h ↦ hnoright (by simpa using h.2.2)),
    ite_eq_left ⟨Nat.zero_lt_succ i, by simpa using hcur⟩]
  simp

/-- Fixed-point property of `PaperLib.YoungDiagram.skewSrcRoot` on `skewFaceCells`. -/
theorem skewSrcRoot_eq_self_of_mem_faceCells {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) {w : ℕ × ℕ}
    (hw : w ∈ skewFaceCells inner outer) : skewSrcRoot hne w = some w := by
  rw [skewSrcRoot, ite_eq_left hw]

/-- `PaperLib.YoungDiagram.skewSrcRoot` evaluates to `none` at `skewFirstMin hne`. -/
theorem skewSrcRoot_firstMin {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) :
    skewSrcRoot hne (skewFirstMin hne) = none := by
  have hnotW : skewFirstMin hne ∉ skewFaceCells inner outer := by
    rw [mem_skewFaceCells_iff hne]
    rintro ⟨_, ⟨_, hne'⟩ | ⟨hj, hl, _⟩⟩
    · exact hne' rfl
    · exact (mem_skewMinCells_iff.mp (skewFirstMin_mem hne)).2.2.elim (by omega) (· hl)
  rw [skewSrcRoot, ite_eq_right hnotW, ite_eq_left rfl]

/-- Face-sorted order isomorphism from `Fin (skewFaceCells inner outer).card` to
`(skewFaceCells inner outer).image skewFaceKey`. -/
noncomputable def skewFaceKeyIso (inner outer : YoungDiagram) :
    Fin (skewFaceCells inner outer).card ≃o
      ((skewFaceCells inner outer).image skewFaceKey : Finset SkewFaceKey) :=
  ((skewFaceCells inner outer).image skewFaceKey).orderIsoOfFin
    (Finset.card_image_of_injective _ skewFaceKey_injective)

/-- Cell corresponding to interior face index `k : Fin (skewFaceCells inner outer).card`. -/
noncomputable def skewFaceCellOfIdx (inner outer : YoungDiagram)
    (k : Fin (skewFaceCells inner outer).card) : ℕ × ℕ :=
  (Finset.mem_image.mp (skewFaceKeyIso inner outer k).2).choose

/-- Specification of `PaperLib.YoungDiagram.skewFaceCellOfIdx`. -/
theorem skewFaceCellOfIdx_spec (inner outer : YoungDiagram)
    (k : Fin (skewFaceCells inner outer).card) :
    skewFaceCellOfIdx inner outer k ∈ skewFaceCells inner outer ∧
      skewFaceKey (skewFaceCellOfIdx inner outer k) = (skewFaceKeyIso inner outer k).1 :=
  (Finset.mem_image.mp (skewFaceKeyIso inner outer k).2).choose_spec

/-- Face index `Fin (skewFaceCells inner outer).card` of a face cell `w ∈ skewFaceCells`. -/
noncomputable def skewIdxOfFaceCell (inner outer : YoungDiagram)
    {w : ℕ × ℕ} (hw : w ∈ skewFaceCells inner outer) :
    Fin (skewFaceCells inner outer).card :=
  (skewFaceKeyIso inner outer).symm ⟨skewFaceKey w, Finset.mem_image_of_mem _ hw⟩

/-- Left-inverse identity for `skewFaceCellOfIdx` and `skewIdxOfFaceCell`. -/
theorem skewFaceCellOfIdx_idxOf (inner outer : YoungDiagram)
    {w : ℕ × ℕ} (hw : w ∈ skewFaceCells inner outer) :
    skewFaceCellOfIdx inner outer (skewIdxOfFaceCell inner outer hw) = w := by
  apply skewFaceKey_injective
  have hspec := skewFaceCellOfIdx_spec inner outer (skewIdxOfFaceCell inner outer hw)
  rw [hspec.2]
  exact congrArg Subtype.val ((skewFaceKeyIso inner outer).apply_symm_apply _)

/-- Right-inverse identity for `skewIdxOfFaceCell` and `skewFaceCellOfIdx`. -/
theorem skewIdxOfFaceCell_cellOf (inner outer : YoungDiagram)
    (k : Fin (skewFaceCells inner outer).card) :
    skewIdxOfFaceCell inner outer (skewFaceCellOfIdx_spec inner outer k).1 = k := by
  apply (skewFaceKeyIso inner outer).injective
  apply Subtype.ext
  have h1 := congrArg Subtype.val ((skewFaceKeyIso inner outer).apply_symm_apply
    ⟨skewFaceKey (skewFaceCellOfIdx inner outer k),
      Finset.mem_image_of_mem _ (skewFaceCellOfIdx_spec inner outer k).1⟩)
  exact h1.trans (skewFaceCellOfIdx_spec inner outer k).2

/-- Order-preservation characterization for `PaperLib.YoungDiagram.skewIdxOfFaceCell`. -/
theorem skewIdxOfFaceCell_lt_iff (inner outer : YoungDiagram)
    {w₁ w₂ : ℕ × ℕ} (h₁ : w₁ ∈ skewFaceCells inner outer) (h₂ : w₂ ∈ skewFaceCells inner outer) :
    skewIdxOfFaceCell inner outer h₁ < skewIdxOfFaceCell inner outer h₂ ↔
      skewFaceKey w₁ < skewFaceKey w₂ := by
  unfold skewIdxOfFaceCell
  exact (skewFaceKeyIso inner outer).symm.lt_iff_lt

/-- Map an optional source-face cell to its vertex index in `Fin (W.card + 2)`. -/
noncomputable def skewOptToSrcIdx {inner outer : YoungDiagram} :
    Option (ℕ × ℕ) → Fin ((skewFaceCells inner outer).card + 2)
  | none => 0
  | some w =>
      if hw : w ∈ skewFaceCells inner outer then (skewIdxOfFaceCell inner outer hw).succ.castSucc
      else 0

/-- Evaluation of `PaperLib.YoungDiagram.skewOptToSrcIdx` at `none`. -/
@[simp, grind =]
theorem skewOptToSrcIdx_none (inner outer : YoungDiagram) :
    skewOptToSrcIdx (inner := inner) (outer := outer) none = 0 := by rfl

/-- Evaluation of `PaperLib.YoungDiagram.skewOptToSrcIdx` at `some w` when `w ∈ skewFaceCells`. -/
@[simp]
theorem skewOptToSrcIdx_some_of_mem {inner outer : YoungDiagram} {w : ℕ × ℕ}
    (hw : w ∈ skewFaceCells inner outer) :
    skewOptToSrcIdx (inner := inner) (outer := outer) (some w) =
      (skewIdxOfFaceCell inner outer hw).succ.castSucc := by
  simp [skewOptToSrcIdx, hw]

/-- Evaluation of `PaperLib.YoungDiagram.skewOptToSrcIdx` at `some w` when `w ∉ skewFaceCells`. -/
@[simp]
theorem skewOptToSrcIdx_some_of_not_mem {inner outer : YoungDiagram} {w : ℕ × ℕ}
    (hw : w ∉ skewFaceCells inner outer) :
    skewOptToSrcIdx (inner := inner) (outer := outer) (some w) = 0 := by
  simp [skewOptToSrcIdx, hw]

/-- Map an optional target-face cell to its vertex index in `Fin (W.card + 2)`. -/
noncomputable def skewOptToDstIdx {inner outer : YoungDiagram} :
    Option (ℕ × ℕ) → Fin ((skewFaceCells inner outer).card + 2)
  | none => Fin.last ((skewFaceCells inner outer).card + 1)
  | some w =>
      if hw : w ∈ skewFaceCells inner outer then (skewIdxOfFaceCell inner outer hw).succ.castSucc
      else Fin.last ((skewFaceCells inner outer).card + 1)

/-- Evaluation of `PaperLib.YoungDiagram.skewOptToDstIdx` at `none`. -/
@[simp, grind =]
theorem skewOptToDstIdx_none (inner outer : YoungDiagram) :
    skewOptToDstIdx (inner := inner) (outer := outer) none =
      Fin.last ((skewFaceCells inner outer).card + 1) := by rfl

/-- Evaluation of `PaperLib.YoungDiagram.skewOptToDstIdx` at `some w` when `w ∈ skewFaceCells`. -/
@[simp]
theorem skewOptToDstIdx_some_of_mem {inner outer : YoungDiagram} {w : ℕ × ℕ}
    (hw : w ∈ skewFaceCells inner outer) :
    skewOptToDstIdx (inner := inner) (outer := outer) (some w) =
      (skewIdxOfFaceCell inner outer hw).succ.castSucc := by
  simp [skewOptToDstIdx, hw]

/-- Evaluation of `PaperLib.YoungDiagram.skewOptToDstIdx` at `some w` when `w ∉ skewFaceCells`. -/
@[simp]
theorem skewOptToDstIdx_some_of_not_mem {inner outer : YoungDiagram} {w : ℕ × ℕ}
    (hw : w ∉ skewFaceCells inner outer) :
    skewOptToDstIdx (inner := inner) (outer := outer) (some w) =
      Fin.last ((skewFaceCells inner outer).card + 1) := by
  simp [skewOptToDstIdx, hw]

/-- Source face vertex in `Fin ((skewFaceCells inner outer).card + 2)` of an edge
`e : Order.HasseEdge (SkewCell inner outer)` when `outer / inner` is nonempty. -/
noncomputable def skewEdgeSrc {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty)
    (e : Order.HasseEdge (SkewCell inner outer)) :
    Fin ((skewFaceCells inner outer).card + 2) :=
  match e.1 with
  | (some none, some (some b)) => skewOptToSrcIdx (some b.1)
  | (some (some a), some (some b)) =>
      if _ : b.1.2 = a.1.2 + 1 ∧ (a.1.1 + 1, a.1.2) ∈ outer.cells \ inner.cells then
        skewOptToSrcIdx (some b.1)
      else
        skewOptToSrcIdx (skewSrcRoot hne a.1)
  | (some (some a), none) => skewOptToSrcIdx (skewSrcRoot hne a.1)
  | _ => 0

/-- Target face vertex in `Fin ((skewFaceCells inner outer).card + 2)` of an edge
`e : Order.HasseEdge (SkewCell inner outer)` when `outer / inner` is nonempty. -/
noncomputable def skewEdgeDst {inner outer : YoungDiagram}
    (_hne : (outer.cells \ inner.cells).Nonempty)
    (e : Order.HasseEdge (SkewCell inner outer)) :
    Fin ((skewFaceCells inner outer).card + 2) :=
  match e.1 with
  | (some none, some (some b)) =>
      skewOptToDstIdx (skewNextMin (inner := inner) (outer := outer) b.1)
  | (some (some a), some (some b)) =>
      if _ : b.1.1 = a.1.1 + 1 ∧ (a.1.1, a.1.2 + 1) ∈ outer.cells \ inner.cells then
        skewOptToDstIdx (some (a.1.1, a.1.2 + 1))
      else
        skewOptToDstIdx (skewDstRoot inner outer a.1)
  | (some (some a), none) => skewOptToDstIdx (skewDstRoot inner outer a.1)
  | _ => Fin.last ((skewFaceCells inner outer).card + 1)

/-- Evaluation of `PaperLib.YoungDiagram.skewEdgeSrc` on a bottom cover edge `⊥ ⋖ b`. -/
theorem skewEdgeSrc_bot {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty)
    (b : SkewCell inner outer)
    (hcov : (⊥ : WithTop (WithBot (SkewCell inner outer))) ⋖ Order.toBounded b) :
    skewEdgeSrc hne ⟨(⊥, Order.toBounded b), hcov⟩ = skewOptToSrcIdx (some b.1) := by rfl

/-- Evaluation of `PaperLib.YoungDiagram.skewEdgeSrc` on a top cover edge `a ⋖ ⊤`. -/
theorem skewEdgeSrc_top {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty)
    (a : SkewCell inner outer)
    (hcov : Order.toBounded a ⋖ (⊤ : WithTop (WithBot (SkewCell inner outer)))) :
    skewEdgeSrc hne ⟨(Order.toBounded a, ⊤), hcov⟩ = skewOptToSrcIdx (skewSrcRoot hne a.1) := by
  rfl

/-- Evaluation of `PaperLib.YoungDiagram.skewEdgeSrc` on an interior cover edge `a ⋖ b`. -/
theorem skewEdgeSrc_cell {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty)
    (a b : SkewCell inner outer)
    (hcov : Order.toBounded a ⋖ Order.toBounded b) :
    skewEdgeSrc hne ⟨(Order.toBounded a, Order.toBounded b), hcov⟩ =
      if _ : b.1.2 = a.1.2 + 1 ∧ (a.1.1 + 1, a.1.2) ∈ outer.cells \ inner.cells then
        skewOptToSrcIdx (some b.1)
      else skewOptToSrcIdx (skewSrcRoot hne a.1) := by rfl

/-- Evaluation of `PaperLib.YoungDiagram.skewEdgeDst` on a bottom cover edge `⊥ ⋖ b`. -/
theorem skewEdgeDst_bot {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty)
    (b : SkewCell inner outer)
    (hcov : (⊥ : WithTop (WithBot (SkewCell inner outer))) ⋖ Order.toBounded b) :
    skewEdgeDst hne ⟨(⊥, Order.toBounded b), hcov⟩ =
      skewOptToDstIdx (skewNextMin (inner := inner) (outer := outer) b.1) := by rfl

/-- Evaluation of `PaperLib.YoungDiagram.skewEdgeDst` on a top cover edge `a ⋖ ⊤`. -/
theorem skewEdgeDst_top {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty)
    (a : SkewCell inner outer)
    (hcov : Order.toBounded a ⋖ (⊤ : WithTop (WithBot (SkewCell inner outer)))) :
    skewEdgeDst hne ⟨(Order.toBounded a, ⊤), hcov⟩ =
      skewOptToDstIdx (skewDstRoot inner outer a.1) := by rfl

/-- Evaluation of `PaperLib.YoungDiagram.skewEdgeDst` on an interior cover edge `a ⋖ b`. -/
theorem skewEdgeDst_cell {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty)
    (a b : SkewCell inner outer)
    (hcov : Order.toBounded a ⋖ Order.toBounded b) :
    skewEdgeDst hne ⟨(Order.toBounded a, Order.toBounded b), hcov⟩ =
      if _ : b.1.1 = a.1.1 + 1 ∧ (a.1.1, a.1.2 + 1) ∈ outer.cells \ inner.cells then
        skewOptToDstIdx (some (a.1.1, a.1.2 + 1))
      else skewOptToDstIdx (skewDstRoot inner outer a.1) := by rfl

private lemma skewOptToSrcIdx_lt_dstIdx {inner outer : YoungDiagram}
    (o₁ o₂ : Option (ℕ × ℕ))
    (hrel : ∀ w₁ w₂, o₁ = some w₁ → o₂ = some w₂ →
      w₁ ∈ skewFaceCells inner outer → w₂ ∈ skewFaceCells inner outer →
      skewFaceKey w₁ < skewFaceKey w₂)
    (hmem₁ : ∀ w₁, o₁ = some w₁ → w₁ ∈ skewFaceCells inner outer)
    (hmem₂ : ∀ w₂, o₂ = some w₂ → w₂ ∈ skewFaceCells inner outer) :
    skewOptToSrcIdx (inner := inner) (outer := outer) o₁ <
      skewOptToDstIdx (inner := inner) (outer := outer) o₂ := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => exact Fin.last_pos
    | some w₂ =>
      simp only [skewOptToSrcIdx, skewOptToDstIdx, dite_eq_left (hmem₂ w₂ rfl)]
      exact Fin.castSucc_pos (Fin.succ_pos _)
  | some w₁ =>
    cases o₂ with
    | none =>
      simp only [skewOptToSrcIdx, skewOptToDstIdx, dite_eq_left (hmem₁ w₁ rfl)]
      exact Fin.castSucc_lt_last _
    | some w₂ =>
      have hw₁ := hmem₁ w₁ rfl
      have hw₂ := hmem₂ w₂ rfl
      simp only [skewOptToSrcIdx, skewOptToDstIdx, dite_eq_left hw₁, dite_eq_left hw₂]
      exact Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr
        ((skewIdxOfFaceCell_lt_iff inner outer hw₁ hw₂).mpr (hrel w₁ w₂ rfl rfl hw₁ hw₂)))

/-- In `PaperLib.YoungDiagram.skewEdgeSrc` and `PaperLib.YoungDiagram.skewEdgeDst`, every Hasse
edge is directed from a strictly smaller face index to a strictly larger face index. -/
theorem skewEdgeSrc_lt_dst {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty)
    (e : Order.HasseEdge (SkewCell inner outer)) :
    skewEdgeSrc hne e < skewEdgeDst hne e := by
  have hnot_empty : ¬ IsEmpty (SkewCell inner outer) :=
    fun he ↦ let ⟨c, hc⟩ := hne; he.elim ⟨c, hc⟩
  rcases e with ⟨⟨u, v⟩, huv⟩
  rcases (skewCell_covBy_iff u v).mp huv with
    ⟨rfl, rfl, hem⟩ | ⟨rfl, b, rfl, hb⟩ | ⟨a, rfl, rfl, ha⟩ | ⟨a, b, rfl, rfl, hstep⟩
  · exact absurd hem hnot_empty
  · have hb_min : b.1 ∈ skewMinCells inner outer := (mem_skewMinCells_iff_isMin b).mpr hb
    change skewEdgeSrc hne ⟨(some none, some (some b)), huv⟩ <
      skewEdgeDst hne ⟨(some none, some (some b)), huv⟩
    simp only [skewEdgeSrc, skewEdgeDst]
    by_cases hbw : b.1 ∈ skewFaceCells inner outer
    · refine skewOptToSrcIdx_lt_dstIdx _ _ (fun w₁ w₂ hw₁ hw₂ _ _ ↦ ?_)
        (fun w₁ hw₁ ↦ by simp only [Option.some.injEq] at hw₁; exact hw₁ ▸ hbw)
        (fun w₂ hw₂ ↦ ?_)
      · simp only [Option.some.injEq] at hw₁
        obtain ⟨_, hlt_col, _⟩ := skewNextMin_eq_some_iff.mp hw₂
        exact (skewFaceKey_lt_iff w₁ w₂).mpr (Or.inl (hw₁ ▸ hlt_col))
      · obtain ⟨hw_min, _, _⟩ := skewNextMin_eq_some_iff.mp hw₂
        have hw_ne : w₂ ≠ skewFirstMin hne := fun heq ↦ by
          have := skewFirstMin_le_col hne hb_min; rw [← heq] at this; omega
        exact (mem_skewFaceCells_iff hne).mpr ⟨(mem_skewMinCells_iff.mp hw_min).1,
          Or.inl ⟨hw_min, hw_ne⟩⟩
    · simp only [skewOptToSrcIdx, dite_eq_right hbw]
      cases hnm : skewNextMin (inner := inner) (outer := outer) b.1 with
      | none => exact Fin.last_pos
      | some w =>
        obtain ⟨hw_min, hlt_col, _⟩ := skewNextMin_eq_some_iff.mp hnm
        have hw_ne : w ≠ skewFirstMin hne := fun heq ↦ by
          have := skewFirstMin_le_col hne hb_min; rw [← heq] at this; omega
        have hwW : w ∈ skewFaceCells inner outer :=
          (mem_skewFaceCells_iff hne).mpr ⟨(mem_skewMinCells_iff.mp hw_min).1,
            Or.inl ⟨hw_min, hw_ne⟩⟩
        simp only [skewOptToDstIdx, dite_eq_left hwW]
        exact Fin.castSucc_pos (Fin.succ_pos _)
  · change skewEdgeSrc hne ⟨(some (some a), none), huv⟩ <
      skewEdgeDst hne ⟨(some (some a), none), huv⟩
    simp only [skewEdgeSrc, skewEdgeDst]
    refine skewOptToSrcIdx_lt_dstIdx _ _ (fun w₁ w₂ hw₁ hw₂ _ _ ↦ ?_)
      (fun _ h ↦ (skewSrcRoot_mem_faceCells hne h).1)
      (fun _ h ↦ (skewDstRoot_spec hne a.2 h).1)
    have h1 := skewSrcRoot_mem_faceCells hne hw₁
    have h2 := skewDstRoot_spec hne a.2 hw₂
    exact (skewFaceKey_lt_iff w₁ w₂).mpr (Or.inl (by omega))
  · change skewEdgeSrc hne ⟨(some (some a), some (some b)), huv⟩ <
      skewEdgeDst hne ⟨(some (some a), some (some b)), huv⟩
    simp only [skewEdgeSrc, skewEdgeDst]
    rcases hstep with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hnotR : ¬ (b.1.2 = a.1.2 + 1 ∧ (a.1.1 + 1, a.1.2) ∈ outer.cells \ inner.cells) :=
        fun h ↦ by omega
      rw [dite_eq_right hnotR]
      by_cases hright : (a.1.1, a.1.2 + 1) ∈ outer.cells \ inner.cells
      · have hD : b.1.1 = a.1.1 + 1 ∧ (a.1.1, a.1.2 + 1) ∈ outer.cells \ inner.cells :=
          ⟨hi, hright⟩
        rw [dite_eq_left hD]
        have hwW : (a.1.1, a.1.2 + 1) ∈ skewFaceCells inner outer :=
          (mem_skewFaceCells_iff hne).mpr ⟨hright, Or.inr ⟨Nat.zero_lt_succ _,
            by simp [a.2], by simp [← hi, ← hj, b.2]⟩⟩
        refine skewOptToSrcIdx_lt_dstIdx _ _ (fun w₁ w₂ hw₁ hw₂ _ _ ↦ ?_)
          (fun _ h ↦ (skewSrcRoot_mem_faceCells hne h).1)
          (fun _ h ↦ by simp only [Option.some.injEq] at h; exact h ▸ hwW)
        simp only [Option.some.injEq] at hw₂
        have h1 := skewSrcRoot_mem_faceCells hne hw₁
        exact (skewFaceKey_lt_iff w₁ w₂).mpr (Or.inl (by rw [← hw₂]; omega))
      · have hnotD : ¬ (b.1.1 = a.1.1 + 1 ∧ (a.1.1, a.1.2 + 1) ∈ outer.cells \ inner.cells) :=
          fun h ↦ hright h.2
        rw [dite_eq_right hnotD]
        refine skewOptToSrcIdx_lt_dstIdx _ _ (fun w₁ w₂ hw₁ hw₂ _ _ ↦ ?_)
          (fun _ h ↦ (skewSrcRoot_mem_faceCells hne h).1)
          (fun _ h ↦ (skewDstRoot_spec hne a.2 h).1)
        have h1 := skewSrcRoot_mem_faceCells hne hw₁
        have h2 := skewDstRoot_spec hne a.2 hw₂
        exact (skewFaceKey_lt_iff w₁ w₂).mpr (Or.inl (by omega))
    · have hnotD : ¬ (b.1.1 = a.1.1 + 1 ∧ (a.1.1, a.1.2 + 1) ∈ outer.cells \ inner.cells) :=
        fun h ↦ by omega
      rw [dite_eq_right hnotD]
      by_cases hdown : (a.1.1 + 1, a.1.2) ∈ outer.cells \ inner.cells
      · have hR : b.1.2 = a.1.2 + 1 ∧ (a.1.1 + 1, a.1.2) ∈ outer.cells \ inner.cells :=
          ⟨hj, hdown⟩
        rw [dite_eq_left hR]
        have hbW : b.1 ∈ skewFaceCells inner outer :=
          (mem_skewFaceCells_iff hne).mpr ⟨b.2, Or.inr ⟨by omega,
            by simp [hi, hj, a.2], by simpa [hi, hj] using hdown⟩⟩
        refine skewOptToSrcIdx_lt_dstIdx _ _ (fun w₁ w₂ hw₁ hw₂ _ _ ↦ ?_)
          (fun _ h ↦ by simp only [Option.some.injEq] at h; exact h ▸ hbW)
          (fun _ h ↦ (skewDstRoot_spec hne a.2 h).1)
        simp only [Option.some.injEq] at hw₁
        have h2 := skewDstRoot_spec hne a.2 hw₂
        rw [skewFaceKey_lt_iff]
        by_cases hcol : w₁.2 < w₂.2
        · exact Or.inl hcol
        · right
          have heq_col : w₁.2 = w₂.2 := by rw [← hw₁] at hcol ⊢; omega
          exact ⟨heq_col, by rw [← hw₁]; omega⟩
      · have hnotR : ¬ (b.1.2 = a.1.2 + 1 ∧ (a.1.1 + 1, a.1.2) ∈ outer.cells \ inner.cells) :=
          fun h ↦ hdown h.2
        rw [dite_eq_right hnotR]
        refine skewOptToSrcIdx_lt_dstIdx _ _ (fun w₁ w₂ hw₁ hw₂ _ _ ↦ ?_)
          (fun _ h ↦ (skewSrcRoot_mem_faceCells hne h).1)
          (fun _ h ↦ (skewDstRoot_spec hne a.2 h).1)
        have h1 := skewSrcRoot_mem_faceCells hne hw₁
        have h2 := skewDstRoot_spec hne a.2 hw₂
        exact (skewFaceKey_lt_iff w₁ w₂).mpr (Or.inl (by omega))

end SkewDualConstruction

end PaperLib.YoungDiagram
