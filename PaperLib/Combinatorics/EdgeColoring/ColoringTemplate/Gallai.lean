module

public import PaperLib.Combinatorics.EdgeColoring.ColoringTemplate.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Rainbow Triangles, Gallai Templates, Uniform Collapse, and Color Graphs

This module develops rainbow triangles (`SimpleGraph.EdgeLabeling.IsRainbowTriangle`), Gallai
colorings (`SimpleGraph.EdgeLabeling.IsGallaiColoring`), Gallai coloring templates
(`SimpleGraph.EdgeLabeling.IsGallaiTemplate`), local palette-union bounds and global two-color
uniform collapse on complete graphs, and the canonical equivalence between complete-graph coloring
templates and indexed families of color graphs (`SimpleGraph.TopColoringTemplate.ofGraphs`,
`SimpleGraph.TopColoringTemplate.colorGraph`, `SimpleGraph.TopColoringTemplate.equivColorGraphs`),
accompanied by concrete `[Nontrivial]` positive and negative witnesses under standard Lean axioms.

## Main declarations

- **Rainbow triangles & Gallai colorings/templates**:
  `SimpleGraph.EdgeLabeling.IsRainbowTriangle`,
  `SimpleGraph.EdgeLabeling.isRainbowTriangle_iff_ncard_eq_three`,
  `SimpleGraph.EdgeLabeling.IsGallaiColoring`,
  `SimpleGraph.EdgeLabeling.isGallaiColoring_iff_two_eq`,
  `SimpleGraph.EdgeLabeling.isGallaiColoring_iff_ncard_le_two`,
  `SimpleGraph.EdgeLabeling.isGallaiColoring_iff_not_exists_injective_pullback_top_fin_three`,
  `SimpleGraph.EdgeLabeling.HasRainbowTriangleAt`,
  `SimpleGraph.EdgeLabeling.IsGallaiTemplate`,
  `SimpleGraph.EdgeLabeling.isGallaiTemplate_iff_forall_conformsTo`,
  `SimpleGraph.ColoringTemplate.isGallaiTemplate_singleton_iff`,
  `SimpleGraph.TopEdgeLabeling.isGallaiColoring_iff_two_eq`.
- **Palette-union bounds & uniform collapse**:
  `SimpleGraph.EdgeLabeling.IsGallaiTemplate.triangle_union_card_le_two_or_two_singletons'`,
  `SimpleGraph.EdgeLabeling.IsGallaiTemplate.triangle_union_card_le_two_or_two_singletons`,
  `SimpleGraph.EdgeLabeling.IsGallaiTemplate.triangle_prod_le`,
  `SimpleGraph.TopColoringTemplate.eq_pair_of_two_le`,
  `SimpleGraph.TopColoringTemplate.natCard_conformsTo_eq_two_pow`.
- **Color-graph correspondence**:
  `SimpleGraph.TopColoringTemplate.ofGraphs`,
  `SimpleGraph.TopColoringTemplate.colorGraph`,
  `SimpleGraph.TopColoringTemplate.equivColorGraphs`,
  `SimpleGraph.TopColoringTemplate.isNonemptyTemplate_ofGraphs_iff`,
  `SimpleGraph.TopColoringTemplate.isNonemptyTemplate_ofGraphs_iff_iSup_eq_top`,
  `SimpleGraph.TopColoringTemplate.hasRainbowTriangleAt_ofGraphs_iff`,
  `SimpleGraph.TopColoringTemplate.isGallaiTemplate_ofGraphs_iff`,
  `SimpleGraph.TopColoringTemplate.sum_natCard_edgeSet_eq_sum_card_ofGraphs`.
- **Concrete `[Nontrivial]` witnesses**:
  `SimpleGraph.topFinThreeTwoColor`, `SimpleGraph.isGallaiColoring_topFinThreeTwoColor`,
  `SimpleGraph.topFinThreeRainbow`, `SimpleGraph.not_isGallaiColoring_topFinThreeRainbow`,
  `SimpleGraph.topFinThreeTwoTemplate`, `SimpleGraph.isGallaiTemplate_topFinThreeTwoTemplate`,
  `SimpleGraph.natCard_conformsTo_topFinThreeTwoTemplate`, `SimpleGraph.topFinThreeAllTemplate`,
  `SimpleGraph.not_isGallaiTemplate_topFinThreeAllTemplate`, `SimpleGraph.topFinThreeFanTemplate`,
  `SimpleGraph.isGallaiTemplate_topFinThreeFanTemplate`,
  `SimpleGraph.natCard_conformsTo_topFinThreeFanTemplate`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Rainbow Triangles, Gallai Colorings, and Gallai Templates -/

section RainbowAndGallai

variable {V V' K K' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

private lemma not_three_pairwise_ne_of_natCard_le_two [Finite K] (hk : Nat.card K ≤ 2)
    {c₁ c₂ c₃ : K} (h₁₂ : c₁ ≠ c₂) (h₂₃ : c₂ ≠ c₃) (h₃₁ : c₃ ≠ c₁) : False := by
  let f : Fin 3 → K := ![c₁, c₂, c₃]
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (h₁₂ hij)
    · exact False.elim (h₃₁.symm hij)
    · exact False.elim (h₁₂.symm hij)
    · rfl
    · exact False.elim (h₂₃ hij)
    · exact False.elim (h₃₁ hij)
    · exact False.elim (h₂₃.symm hij)
    · rfl
  have hle : 3 ≤ Nat.card K := by simpa using Nat.card_le_card_of_injective f hinj
  omega

private lemma not_cliqueFree_three_of_triangle (hG : G.CliqueFree 3) {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) : False := by
  classical
  refine hG ({u, v, w} : Finset V) ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact huv
    · exact hwu.symm
    · exact huv.symm
    · exact absurd rfl hxy
    · exact hvw
    · exact hwu
    · exact hvw.symm
    · exact absurd rfl hxy
  · rw [Finset.card_insert_of_notMem (by simp [huv.ne, hwu.ne']),
      Finset.card_insert_of_notMem (by simp [hvw.ne]), Finset.card_singleton]

namespace EdgeLabeling

/-- An ordered triple `(u, v, w)` forms a rainbow triangle under edge labeling `C` if `u, v, w`
are pairwise adjacent in `G` and the three edge colors `C(u, v)`, `C(v, w)`, `C(w, u)` are
pairwise distinct. -/
def IsRainbowTriangle (C : G.EdgeLabeling K) (u v w : V) : Prop :=
  ∃ (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u),
    C.get u v huv ≠ C.get v w hvw ∧
    C.get v w hvw ≠ C.get w u hwu ∧
    C.get w u hwu ≠ C.get u v huv

/-- Definitional expansion of `EdgeLabeling.IsRainbowTriangle`. -/
lemma isRainbowTriangle_def (C : G.EdgeLabeling K) (u v w : V) :
    C.IsRainbowTriangle u v w =
      (∃ (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u),
        C.get u v huv ≠ C.get v w hvw ∧
        C.get v w hvw ≠ C.get w u hwu ∧
        C.get w u hwu ≠ C.get u v huv) :=
  rfl

/-- Characterization of `EdgeLabeling.IsRainbowTriangle`. -/
@[simp, grind =]
lemma isRainbowTriangle_iff {C : G.EdgeLabeling K} {u v w : V} :
    C.IsRainbowTriangle u v w ↔
      ∃ (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u),
        C.get u v huv ≠ C.get v w hvw ∧
        C.get v w hvw ≠ C.get w u hwu ∧
        C.get w u hwu ≠ C.get u v huv :=
  Iff.rfl

lemma IsRainbowTriangle.symm_left {C : G.EdgeLabeling K} {u v w : V}
    (h : C.IsRainbowTriangle u v w) : C.IsRainbowTriangle v u w := by
  rcases h with ⟨huv, hvw, hwu, h₁, h₂, h₃⟩
  refine ⟨huv.symm, hwu.symm, hvw.symm, ?_, ?_, ?_⟩
  · rw [EdgeLabeling.get_comm u v, EdgeLabeling.get_comm w u]; exact h₃.symm
  · rw [EdgeLabeling.get_comm w u, EdgeLabeling.get_comm v w]; exact h₂.symm
  · rw [EdgeLabeling.get_comm v w, EdgeLabeling.get_comm u v]; exact h₁.symm

lemma IsRainbowTriangle.rotate {C : G.EdgeLabeling K} {u v w : V}
    (h : C.IsRainbowTriangle u v w) : C.IsRainbowTriangle v w u := by
  rcases h with ⟨huv, hvw, hwu, h₁, h₂, h₃⟩
  exact ⟨hvw, hwu, huv, h₂, h₃, h₁⟩

lemma IsRainbowTriangle.symm_right {C : G.EdgeLabeling K} {u v w : V}
    (h : C.IsRainbowTriangle u v w) : C.IsRainbowTriangle u w v :=
  h.rotate.symm_left.rotate.rotate

/-- A triple `(u, v, w)` forms a rainbow triangle iff `u, v, w` are pairwise adjacent and the set
of their three edge colors has cardinality `3`. -/
theorem isRainbowTriangle_iff_ncard_eq_three {C : G.EdgeLabeling K} {u v w : V} :
    C.IsRainbowTriangle u v w ↔
      ∃ (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u),
        ({C.get u v huv, C.get v w hvw, C.get w u hwu} : Set K).ncard = 3 := by
  classical
  constructor
  · rintro ⟨huv, hvw, hwu, h₁, h₂, h₃⟩
    refine ⟨huv, hvw, hwu, ?_⟩
    rw [← Finset.coe_singleton, ← Finset.coe_insert, ← Finset.coe_insert, Set.ncard_coe_finset,
      Finset.card_insert_of_notMem (by simp [h₁, h₃.symm]),
      Finset.card_insert_of_notMem (by simp [h₂]), Finset.card_singleton]
  · rintro ⟨huv, hvw, hwu, hcard⟩
    refine ⟨huv, hvw, hwu, ?_, ?_, ?_⟩ <;> intro heq <;>
      have hle : ({C.get u v huv, C.get v w hvw, C.get w u hwu} : Set K).ncard ≤ 2 := by
        rw [← Finset.coe_singleton, ← Finset.coe_insert, ← Finset.coe_insert, Set.ncard_coe_finset]
        grind [Finset.card_insert_le]
    all_goals omega

/-- An edge labeling `C : G.EdgeLabeling K` is a **Gallai coloring** (rainbow-triangle-free edge
coloring) if no triangle of `G` receives three pairwise distinct colors. -/
def IsGallaiColoring (C : G.EdgeLabeling K) : Prop :=
  ∀ u v w : V, ¬ C.IsRainbowTriangle u v w

/-- Definitional expansion of `EdgeLabeling.IsGallaiColoring`. -/
lemma isGallaiColoring_def (C : G.EdgeLabeling K) :
    C.IsGallaiColoring = (∀ u v w : V, ¬ C.IsRainbowTriangle u v w) :=
  rfl

/-- Characterization of `EdgeLabeling.IsGallaiColoring`. -/
@[simp, grind =]
lemma isGallaiColoring_iff {C : G.EdgeLabeling K} :
    C.IsGallaiColoring ↔ ∀ u v w : V, ¬ C.IsRainbowTriangle u v w :=
  Iff.rfl

/-- An edge labeling is a Gallai coloring iff in every triangle at least two edges have the same
color. -/
theorem isGallaiColoring_iff_two_eq {C : G.EdgeLabeling K} :
    C.IsGallaiColoring ↔
      ∀ ⦃u v w : V⦄ (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u),
        C.get u v huv = C.get v w hvw ∨
        C.get v w hvw = C.get w u hwu ∨
        C.get w u hwu = C.get u v huv := by
  constructor
  · intro hC u v w huv hvw hwu
    by_contra h
    push Not at h
    exact hC u v w ⟨huv, hvw, hwu, h⟩
  · intro h u v w ⟨huv, hvw, hwu, h₁, h₂, h₃⟩
    rcases h huv hvw hwu with heq | heq | heq
    · exact h₁ heq
    · exact h₂ heq
    · exact h₃ heq

/-- An edge labeling is a Gallai coloring iff every triangle uses at most two distinct colors. -/
theorem isGallaiColoring_iff_ncard_le_two {C : G.EdgeLabeling K} :
    C.IsGallaiColoring ↔
      ∀ ⦃u v w : V⦄ (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u),
        ({C.get u v huv, C.get v w hvw, C.get w u hwu} : Set K).ncard ≤ 2 := by
  classical
  constructor
  · intro hC u v w huv hvw hwu
    have htri : ¬ C.IsRainbowTriangle u v w := hC u v w
    have hle : ({C.get u v huv, C.get v w hvw, C.get w u hwu} : Set K).ncard ≤ 3 := by
      rw [← Finset.coe_singleton, ← Finset.coe_insert, ← Finset.coe_insert, Set.ncard_coe_finset]
      calc
        ({C.get u v huv, C.get v w hvw, C.get w u hwu} : Finset K).card
            ≤ ({C.get v w hvw, C.get w u hwu} : Finset K).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({C.get w u hwu} : Finset K).card + 1 + 1 := by
          gcongr
          exact Finset.card_insert_le _ _
        _ = 3 := by simp
    have hne : ({C.get u v huv, C.get v w hvw, C.get w u hwu} : Set K).ncard ≠ 3 :=
      fun heq ↦ htri (isRainbowTriangle_iff_ncard_eq_three.mpr ⟨huv, hvw, hwu, heq⟩)
    omega
  · intro h u v w htri
    obtain ⟨huv, hvw, hwu, hcard⟩ := isRainbowTriangle_iff_ncard_eq_three.mp htri
    have hle := h huv hvw hwu
    omega

/-- Pulling back a Gallai coloring along any graph homomorphism yields a Gallai coloring. -/
theorem IsGallaiColoring.pullback {C : G.EdgeLabeling K} (hC : C.IsGallaiColoring)
    (f : G' →g G) : (C.pullback f).IsGallaiColoring := by
  rw [isGallaiColoring_iff_two_eq] at hC ⊢
  intro u v w huv hvw hwu
  exact hC (f.map_adj huv) (f.map_adj hvw) (f.map_adj hwu)

/-- Restricting a Gallai coloring to a subgraph `H ≤ G` yields a Gallai coloring. -/
theorem IsGallaiColoring.mono {H : SimpleGraph V} (hle : H ≤ G) {C : G.EdgeLabeling K}
    (hC : C.IsGallaiColoring) : (C.pullback (.ofLE hle)).IsGallaiColoring :=
  hC.pullback (.ofLE hle)

/-- Post-composing a Gallai coloring with any map `g : K → K'` preserves rainbow-triangle
freeness. -/
theorem IsGallaiColoring.compRight {C : G.EdgeLabeling K} (hC : C.IsGallaiColoring)
    (g : K → K') : (C.compRight g).IsGallaiColoring := by
  rw [isGallaiColoring_iff_two_eq] at hC ⊢
  intro u v w huv hvw hwu
  rcases hC huv hvw hwu with h | h | h
  · exact Or.inl (congrArg g h)
  · exact Or.inr (Or.inl (congrArg g h))
  · exact Or.inr (Or.inr (congrArg g h))

/-- Every coloring into a palette of size at most `2` (`Nat.card K ≤ 2`) is a Gallai
coloring. -/
theorem IsGallaiColoring.of_natCard_le_two [Finite K] (hk : Nat.card K ≤ 2)
    (C : G.EdgeLabeling K) : C.IsGallaiColoring :=
  fun _ _ _ ⟨_, _, _, h₁, h₂, h₃⟩ ↦ not_three_pairwise_ne_of_natCard_le_two hk h₁ h₂ h₃

/-- Every coloring into a `Fintype` palette of cardinality at most `2` is a Gallai coloring. -/
theorem IsGallaiColoring.of_card_le_two [Fintype K] (hk : Fintype.card K ≤ 2)
    (C : G.EdgeLabeling K) : C.IsGallaiColoring :=
  IsGallaiColoring.of_natCard_le_two (by simpa [Nat.card_eq_fintype_card] using hk) C

/-- Every coloring into a subsingleton palette is vacuously a Gallai coloring. -/
theorem IsGallaiColoring.of_subsingleton_color [Subsingleton K] (C : G.EdgeLabeling K) :
    C.IsGallaiColoring := by
  rw [isGallaiColoring_iff_two_eq]
  intro _ _ _ _ _ _
  exact Or.inl (Subsingleton.elim _ _)

/-- Every edge coloring of a triangle-free graph is vacuously a Gallai coloring. -/
theorem IsGallaiColoring.of_cliqueFree_three (hG : G.CliqueFree 3) (C : G.EdgeLabeling K) :
    C.IsGallaiColoring :=
  fun _ _ _ ⟨huv, hvw, hwu, _⟩ ↦ not_cliqueFree_three_of_triangle hG huv hvw hwu

/-- Every edge labeling of the edgeless graph `⊥` is vacuously a Gallai coloring. -/
theorem isGallaiColoring_bot (C : (⊥ : SimpleGraph V).EdgeLabeling K) :
    C.IsGallaiColoring :=
  fun _ _ _ ⟨huv, _⟩ ↦ False.elim huv

/-- An edge labeling `C` is a Gallai coloring if and only if no homomorphism from `K₃`
(`⊤ : SimpleGraph (Fin 3)`) induces an injective edge labeling. -/
theorem isGallaiColoring_iff_not_exists_injective_pullback_top_fin_three
    {C : G.EdgeLabeling K} :
    C.IsGallaiColoring ↔
      ∀ f : (⊤ : SimpleGraph (Fin 3)) →g G, ¬ Function.Injective (C.pullback f) := by
  constructor
  · intro hC f hinj
    have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
    have h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
    have h20 : (⊤ : SimpleGraph (Fin 3)).Adj 2 0 := by decide
    have hc : (C.pullback f).IsGallaiColoring := hC.pullback f
    rw [isGallaiColoring_iff_two_eq] at hc
    rcases hc h01 h12 h20 with heq | heq | heq
    · exact (by decide : s((0 : Fin 3), 1) ≠ s(1, 2)) (congrArg Subtype.val (hinj heq))
    · exact (by decide : s((1 : Fin 3), 2) ≠ s(2, 0)) (congrArg Subtype.val (hinj heq))
    · exact (by decide : s((2 : Fin 3), 0) ≠ s(0, 1)) (congrArg Subtype.val (hinj heq))
  · intro h u v w ⟨huv, hvw, hwu, h₁, h₂, h₃⟩
    let f : (⊤ : SimpleGraph (Fin 3)) →g G :=
      { toFun := ![u, v, w]
        map_rel' := by
          intro a b hab
          fin_cases a <;> fin_cases b
          · exact absurd rfl hab
          · exact huv
          · exact hwu.symm
          · exact huv.symm
          · exact absurd rfl hab
          · exact hvw
          · exact hwu
          · exact hvw.symm
          · exact absurd rfl hab }
    apply h f
    let e₀₁ : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(0, 1), by decide⟩
    let e₁₂ : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(1, 2), by decide⟩
    let e₂₀ : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(2, 0), by decide⟩
    have h3 : ∀ e : (⊤ : SimpleGraph (Fin 3)).edgeSet, e = e₀₁ ∨ e = e₁₂ ∨ e = e₂₀ := by
      rintro ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | hf a b => fin_cases a <;> fin_cases b <;> simp [e₀₁, e₁₂, e₂₀, Sym2.eq_swap] at he ⊢
    have hv₀₁ : (C.pullback f) e₀₁ = C.get u v huv := by
      change C ⟨Sym2.map f s(0, 1), _⟩ = C ⟨s(u, v), huv⟩
      exact congrArg C (Subtype.ext rfl)
    have hv₁₂ : (C.pullback f) e₁₂ = C.get v w hvw := by
      change C ⟨Sym2.map f s(1, 2), _⟩ = C ⟨s(v, w), hvw⟩
      exact congrArg C (Subtype.ext rfl)
    have hv₂₀ : (C.pullback f) e₂₀ = C.get w u hwu := by
      change C ⟨Sym2.map f s(2, 0), _⟩ = C ⟨s(w, u), hwu⟩
      exact congrArg C (Subtype.ext rfl)
    intro e₁ e₂ heq
    rcases h3 e₁ with rfl | rfl | rfl <;> rcases h3 e₂ with rfl | rfl | rfl
    · rfl
    · exact absurd (hv₀₁.symm.trans (heq.trans hv₁₂)) h₁
    · exact absurd (hv₀₁.symm.trans (heq.trans hv₂₀)) h₃.symm
    · exact absurd (hv₁₂.symm.trans (heq.trans hv₀₁)) h₁.symm
    · rfl
    · exact absurd (hv₁₂.symm.trans (heq.trans hv₂₀)) h₂
    · exact absurd (hv₂₀.symm.trans (heq.trans hv₀₁)) h₃
    · exact absurd (hv₂₀.symm.trans (heq.trans hv₁₂)) h₂.symm
    · rfl

/-- A template `T : G.ColoringTemplate K` admits a rainbow triangle at `(u, v, w)` if `u, v, w`
form a triangle in `G` and there exist pairwise distinct allowed colors on its three edges. -/
def HasRainbowTriangleAt (T : G.ColoringTemplate K) (u v w : V) : Prop :=
  ∃ (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u),
    ∃ c₁ ∈ T.get u v huv, ∃ c₂ ∈ T.get v w hvw, ∃ c₃ ∈ T.get w u hwu,
      c₁ ≠ c₂ ∧ c₂ ≠ c₃ ∧ c₃ ≠ c₁

/-- Definitional expansion of `EdgeLabeling.HasRainbowTriangleAt`. -/
lemma hasRainbowTriangleAt_def (T : G.ColoringTemplate K) (u v w : V) :
    T.HasRainbowTriangleAt u v w =
      (∃ (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u),
        ∃ c₁ ∈ T.get u v huv, ∃ c₂ ∈ T.get v w hvw, ∃ c₃ ∈ T.get w u hwu,
          c₁ ≠ c₂ ∧ c₂ ≠ c₃ ∧ c₃ ≠ c₁) :=
  rfl

/-- Characterization of `EdgeLabeling.HasRainbowTriangleAt`. -/
@[simp, grind =]
lemma hasRainbowTriangleAt_iff {T : G.ColoringTemplate K} {u v w : V} :
    T.HasRainbowTriangleAt u v w ↔
      ∃ (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u),
        ∃ c₁ ∈ T.get u v huv, ∃ c₂ ∈ T.get v w hvw, ∃ c₃ ∈ T.get w u hwu,
          c₁ ≠ c₂ ∧ c₂ ≠ c₃ ∧ c₃ ≠ c₁ :=
  Iff.rfl

/-- If `T` is nonempty on every edge, then `T` has a rainbow triangle at `(u, v, w)` iff some
conforming edge labeling has a rainbow triangle at `(u, v, w)`. -/
theorem hasRainbowTriangleAt_iff_exists_conformsTo {T : G.ColoringTemplate K}
    (hT : T.IsNonemptyTemplate) {u v w : V} :
    T.HasRainbowTriangleAt u v w ↔
      ∃ C : G.EdgeLabeling K, C.ConformsTo T ∧ C.IsRainbowTriangle u v w := by
  classical
  constructor
  · rintro ⟨huv, hvw, hwu, c₁, hc₁, c₂, hc₂, c₃, hc₃, h₁₂, h₂₃, h₃₁⟩
    obtain ⟨C₀, hC₀⟩ := isNonemptyTemplate_iff_exists_conformsTo.mp hT
    let e₁₂ : G.edgeSet := ⟨s(u, v), huv⟩
    let e₂₃ : G.edgeSet := ⟨s(v, w), hvw⟩
    let e₃₁ : G.edgeSet := ⟨s(w, u), hwu⟩
    let C : G.EdgeLabeling K := fun e ↦
      if e = e₁₂ then c₁ else if e = e₂₃ then c₂ else if e = e₃₁ then c₃ else C₀ e
    have he₁₂₂₃ : e₁₂ ≠ e₂₃ := fun h ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨huv', _⟩ | ⟨huw, _⟩
      · exact huv.ne huv'
      · exact hwu.ne' huw
    have he₁₂₃₁ : e₁₂ ≠ e₃₁ := fun h ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨huw, _⟩ | ⟨_, hvu⟩
      · exact hwu.ne' huw
      · exact hvw.ne hvu
    have he₂₃₃₁ : e₂₃ ≠ e₃₁ := fun h ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨hvw', _⟩ | ⟨hvu, _⟩
      · exact hvw.ne hvw'
      · exact huv.ne hvu.symm
    have hC₁ : C e₁₂ = c₁ := by simp [C]
    have hC₂ : C e₂₃ = c₂ := by simp [C, he₁₂₂₃.symm]
    have hC₃ : C e₃₁ = c₃ := by simp [C, he₁₂₃₁.symm, he₂₃₃₁.symm]
    refine ⟨C, conformsTo_iff.mpr fun e ↦ ?_, huv, hvw, hwu, ?_⟩
    · by_cases h₁ : e = e₁₂
      · exact h₁ ▸ hC₁ ▸ hc₁
      · by_cases h₂ : e = e₂₃
        · exact h₂ ▸ hC₂ ▸ hc₂
        · by_cases h₃ : e = e₃₁
          · exact h₃ ▸ hC₃ ▸ hc₃
          · simp [C, h₁, h₂, h₃, conformsTo_iff.mp hC₀ e]
    · rw [EdgeLabeling.get_eq, EdgeLabeling.get_eq, EdgeLabeling.get_eq]
      change C e₁₂ ≠ C e₂₃ ∧ C e₂₃ ≠ C e₃₁ ∧ C e₃₁ ≠ C e₁₂
      rw [hC₁, hC₂, hC₃]
      exact ⟨h₁₂, h₂₃, h₃₁⟩
  · rintro ⟨C, hCT, huv, hvw, hwu, h₁₂, h₂₃, h₃₁⟩
    exact ⟨huv, hvw, hwu, C.get u v huv, hCT.get huv, C.get v w hvw, hCT.get hvw,
      C.get w u hwu, hCT.get hwu, h₁₂, h₂₃, h₃₁⟩

/-- A coloring template `T : G.ColoringTemplate K` is a **Gallai template** if it contains no
rainbow triangle. -/
def IsGallaiTemplate (T : G.ColoringTemplate K) : Prop :=
  ∀ u v w : V, ¬ T.HasRainbowTriangleAt u v w

/-- Definitional expansion of `EdgeLabeling.IsGallaiTemplate`. -/
lemma isGallaiTemplate_def (T : G.ColoringTemplate K) :
    T.IsGallaiTemplate = (∀ u v w : V, ¬ T.HasRainbowTriangleAt u v w) :=
  rfl

/-- Characterization of `EdgeLabeling.IsGallaiTemplate`. -/
@[simp, grind =]
lemma isGallaiTemplate_iff {T : G.ColoringTemplate K} :
    T.IsGallaiTemplate ↔ ∀ u v w : V, ¬ T.HasRainbowTriangleAt u v w :=
  Iff.rfl

/-- Any edge labeling conforming to a Gallai template is a Gallai coloring. -/
theorem IsGallaiTemplate.conformsTo_isGallaiColoring {T : G.ColoringTemplate K}
    (hT : T.IsGallaiTemplate) {C : G.EdgeLabeling K} (hCT : C.ConformsTo T) :
    C.IsGallaiColoring := by
  intro u v w ⟨huv, hvw, hwu, h₁₂, h₂₃, h₃₁⟩
  exact hT u v w ⟨huv, hvw, hwu, C.get u v huv, hCT.get huv, C.get v w hvw, hCT.get hvw,
    C.get w u hwu, hCT.get hwu, h₁₂, h₂₃, h₃₁⟩

/-- A nonempty coloring template `T` is a Gallai template iff every conforming edge labeling is
a Gallai coloring. -/
theorem isGallaiTemplate_iff_forall_conformsTo {T : G.ColoringTemplate K}
    (hT : T.IsNonemptyTemplate) :
    T.IsGallaiTemplate ↔ ∀ C : G.EdgeLabeling K, C.ConformsTo T → C.IsGallaiColoring := by
  constructor
  · exact fun hG _ hCT ↦ hG.conformsTo_isGallaiColoring hCT
  · intro h u v w htri
    obtain ⟨C, hCT, hCtri⟩ := (hasRainbowTriangleAt_iff_exists_conformsTo hT).mp htri
    exact h C hCT u v w hCtri

lemma IsGallaiTemplate.of_isSubtemplate {T₁ T₂ : G.ColoringTemplate K}
    (h₁₂ : T₁.IsSubtemplate T₂) (hT₂ : T₂.IsGallaiTemplate) : T₁.IsGallaiTemplate := by
  intro u v w ⟨huv, hvw, hwu, c₁, hc₁, c₂, hc₂, c₃, hc₃, hne⟩
  exact hT₂ u v w ⟨huv, hvw, hwu, c₁, isSubtemplate_iff.mp h₁₂ ⟨s(u, v), huv⟩ hc₁,
    c₂, isSubtemplate_iff.mp h₁₂ ⟨s(v, w), hvw⟩ hc₂,
    c₃, isSubtemplate_iff.mp h₁₂ ⟨s(w, u), hwu⟩ hc₃, hne⟩

lemma IsGallaiTemplate.pullback {T : G.ColoringTemplate K} (hT : T.IsGallaiTemplate)
    (f : G' →g G) : (T.pullback f).IsGallaiTemplate := by
  intro u v w ⟨huv, hvw, hwu, c₁, hc₁, c₂, hc₂, c₃, hc₃, hne⟩
  exact hT (f u) (f v) (f w) ⟨f.map_adj huv, f.map_adj hvw, f.map_adj hwu,
    c₁, hc₁, c₂, hc₂, c₃, hc₃, hne⟩

lemma IsGallaiTemplate.mapColor [DecidableEq K'] {T : G.ColoringTemplate K}
    (hT : T.IsGallaiTemplate) (g : K → K') : (T.compRight (Finset.image g)).IsGallaiTemplate := by
  intro u v w ⟨huv, hvw, hwu, c₁', hc₁', c₂', hc₂', c₃', hc₃', h₁₂, h₂₃, h₃₁⟩
  simp only [compRight_get, Finset.mem_image] at hc₁' hc₂' hc₃'
  rcases hc₁' with ⟨c₁, hc₁, rfl⟩
  rcases hc₂' with ⟨c₂, hc₂, rfl⟩
  rcases hc₃' with ⟨c₃, hc₃, rfl⟩
  exact hT u v w ⟨huv, hvw, hwu, c₁, hc₁, c₂, hc₂, c₃, hc₃,
    fun h ↦ h₁₂ (congrArg g h), fun h ↦ h₂₃ (congrArg g h), fun h ↦ h₃₁ (congrArg g h)⟩

/-- Every template into a palette of size at most `2` is a Gallai template. -/
theorem IsGallaiTemplate.of_natCard_le_two [Finite K] (hk : Nat.card K ≤ 2)
    (T : G.ColoringTemplate K) : T.IsGallaiTemplate :=
  fun _ _ _ ⟨_, _, _, _, _, _, _, _, _, h₁₂, h₂₃, h₃₁⟩ ↦
    not_three_pairwise_ne_of_natCard_le_two hk h₁₂ h₂₃ h₃₁

/-- Every template on a triangle-free graph is vacuously a Gallai template. -/
theorem IsGallaiTemplate.of_cliqueFree_three (hG : G.CliqueFree 3) (T : G.ColoringTemplate K) :
    T.IsGallaiTemplate :=
  fun _ _ _ ⟨huv, hvw, hwu, _⟩ ↦ not_cliqueFree_three_of_triangle hG huv hvw hwu

/-- Any template whose allowed colors all lie in a two-element set `{c₁, c₂}` is a Gallai
template. -/
theorem IsGallaiTemplate.of_exists_two_colors {T : G.ColoringTemplate K}
    (h₂ : ∃ c₁ c₂ : K, ∀ e : G.edgeSet, ∀ c ∈ T e, c = c₁ ∨ c = c₂) : T.IsGallaiTemplate := by
  obtain ⟨c₁, c₂, hmem⟩ := h₂
  intro u v w ⟨huv, hvw, hwu, a₁, ha₁, a₂, ha₂, a₃, ha₃, h₁₂, h₂₃, h₃₁⟩
  rcases hmem ⟨s(u, v), huv⟩ a₁ ha₁ with rfl | rfl <;>
    rcases hmem ⟨s(v, w), hvw⟩ a₂ ha₂ with h2 | h2 <;>
    rcases hmem ⟨s(w, u), hwu⟩ a₃ ha₃ with h3 | h3 <;>
    simp_all

/-- On a finite-edge graph, any template whose global union of allowed colors has cardinality at
most `2` is a Gallai template. -/
theorem IsGallaiTemplate.of_ncard_iUnion_le_two [Finite G.edgeSet] {T : G.ColoringTemplate K}
    (hle : (⋃ e : G.edgeSet, (T e : Set K)).ncard ≤ 2) : T.IsGallaiTemplate := by
  intro u v w ⟨huv, hvw, hwu, c₁, hc₁, c₂, hc₂, c₃, hc₃, h₁₂, h₂₃, h₃₁⟩
  have hsub : ({c₁, c₂, c₃} : Set K) ⊆ ⋃ e : G.edgeSet, (T e : Set K) := by
    intro c hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl
    · exact Set.mem_iUnion.mpr ⟨⟨s(u, v), huv⟩, hc₁⟩
    · exact Set.mem_iUnion.mpr ⟨⟨s(v, w), hvw⟩, hc₂⟩
    · exact Set.mem_iUnion.mpr ⟨⟨s(w, u), hwu⟩, hc₃⟩
  have hfin : (⋃ e : G.edgeSet, (T e : Set K)).Finite :=
    Set.finite_iUnion fun e ↦ (T e).finite_toSet
  have hcard : ({c₁, c₂, c₃} : Set K).ncard ≤ 2 := (Set.ncard_le_ncard hsub hfin).trans hle
  classical
  rw [← Finset.coe_singleton, ← Finset.coe_insert, ← Finset.coe_insert, Set.ncard_coe_finset,
    Finset.card_insert_of_notMem (by simp [h₁₂, h₃₁.symm]),
    Finset.card_insert_of_notMem (by simp [h₂₃]), Finset.card_singleton] at hcard
  omega

end EdgeLabeling

/-- A singleton template `singleton C` is a Gallai template iff `C` is a Gallai coloring. -/
theorem ColoringTemplate.isGallaiTemplate_singleton_iff {C : G.EdgeLabeling K} :
    (ColoringTemplate.singleton C).IsGallaiTemplate ↔ C.IsGallaiColoring := by
  rw [EdgeLabeling.isGallaiTemplate_iff_forall_conformsTo
    (ColoringTemplate.isNonemptyTemplate_singleton C)]
  simp_rw [ColoringTemplate.conformsTo_singleton_iff]
  exact ⟨fun h ↦ h C rfl, fun h C' h' ↦ h' ▸ h⟩

end RainbowAndGallai

/-- On a complete graph, `C : TopEdgeLabeling V K` is a Gallai coloring iff every triangle of
distinct vertices receives at most two colors. -/
theorem TopEdgeLabeling.isGallaiColoring_iff_two_eq {V K : Type*} {C : TopEdgeLabeling V K} :
    C.IsGallaiColoring ↔
      ∀ ⦃u v w : V⦄ (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u),
        C.get u v huv = C.get v w hvw ∨
        C.get v w hvw = C.get w u hwu ∨
        C.get w u hwu = C.get u v huv :=
  EdgeLabeling.isGallaiColoring_iff_two_eq

/-! ### 2. Palette-Union Bounds and Uniform Two-Color Collapse on Gallai Templates -/

section PaletteUnionBounds

variable {V K : Type*} {G : SimpleGraph V}

private lemma finset_union_card_le_two_of_no_rainbow_triple [DecidableEq K]
    {A B C : Finset K} (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) (hC : 1 ≤ C.card)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, a = b ∨ b = c ∨ c = a) :
    (A ∪ B ∪ C).card ≤ 2 := by
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp hC
  have hAc : (A.erase c₀).Nonempty :=
    Finset.card_pos.mp (by have := Finset.pred_card_le_card_erase (s := A) (a := c₀); omega)
  obtain ⟨a₀, ha₀⟩ := hAc
  have ha₀A : a₀ ∈ A := Finset.mem_of_mem_erase ha₀
  have ha₀ne : a₀ ≠ c₀ := Finset.ne_of_mem_erase ha₀
  have hBsub : B ⊆ {c₀, a₀} := fun b hb ↦ by
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rcases hno a₀ ha₀A b hb c₀ hc₀ with rfl | rfl | rfl
    · exact hnot.2 rfl
    · exact hnot.1 rfl
    · exact ha₀ne rfl
  have hBeq : B = {c₀, a₀} :=
    Finset.eq_of_subset_of_card_le hBsub (Finset.card_le_two.trans hB)
  have ha₀B : a₀ ∈ B := hBeq ▸ by simp
  have hc₀B : c₀ ∈ B := hBeq ▸ by simp
  have hAsub : A ⊆ {c₀, a₀} := fun a ha ↦ by
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rcases hno a ha a₀ ha₀B c₀ hc₀ with rfl | rfl | rfl
    · exact hnot.2 rfl
    · exact ha₀ne rfl
    · exact hnot.1 rfl
  have hCsub : C ⊆ {c₀, a₀} := fun c hc ↦ by
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rcases hno a₀ ha₀A c₀ hc₀B c hc with h1 | h1 | h1
    · exact ha₀ne h1
    · exact hnot.1 h1.symm
    · exact hnot.2 h1
  exact (Finset.card_le_card (Finset.union_subset (Finset.union_subset hAsub hBsub) hCsub)).trans
    Finset.card_le_two

private lemma no_rainbow_rotate {A B C : Finset K}
    (hno : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, a = b ∨ b = c ∨ c = a) :
    ∀ b ∈ B, ∀ c ∈ C, ∀ a ∈ A, b = c ∨ c = a ∨ a = b := fun b hb c hc a ha ↦ by
  rcases hno a ha b hb c hc with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

namespace EdgeLabeling

/-- On any triangle `{u, v, w}` of a Gallai template `T` whose three triangle edges have nonempty
palettes, either at least two of the three palettes are singletons (`card = 1`) or the union of
all three palettes has cardinality at most `2`. -/
theorem IsGallaiTemplate.triangle_union_card_le_two_or_two_singletons' [DecidableEq K]
    {T : G.ColoringTemplate K} (hT : T.IsGallaiTemplate) {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (hne₁ : (T.get u v huv).Nonempty) (hne₂ : (T.get v w hvw).Nonempty)
    (hne₃ : (T.get w u hwu).Nonempty) :
    ((T.get u v huv).card = 1 ∧ (T.get v w hvw).card = 1) ∨
    ((T.get v w hvw).card = 1 ∧ (T.get w u hwu).card = 1) ∨
    ((T.get w u hwu).card = 1 ∧ (T.get u v huv).card = 1) ∨
    (T.get u v huv ∪ T.get v w hvw ∪ T.get w u hwu).card ≤ 2 := by
  have h1 : 1 ≤ (T.get u v huv).card := Finset.card_pos.mpr hne₁
  have h2 : 1 ≤ (T.get v w hvw).card := Finset.card_pos.mpr hne₂
  have h3 : 1 ≤ (T.get w u hwu).card := Finset.card_pos.mpr hne₃
  have hno123 : ∀ a ∈ T.get u v huv, ∀ b ∈ T.get v w hvw, ∀ c ∈ T.get w u hwu,
      a = b ∨ b = c ∨ c = a := fun a ha b hb c hc ↦ by
    by_contra h; push Not at h; exact hT u v w ⟨huv, hvw, hwu, a, ha, b, hb, c, hc, h⟩
  by_cases h12 : 2 ≤ (T.get u v huv).card ∧ 2 ≤ (T.get v w hvw).card
  · exact Or.inr <| Or.inr <| Or.inr <|
      finset_union_card_le_two_of_no_rainbow_triple h12.1 h12.2 h3 hno123
  · by_cases h23 : 2 ≤ (T.get v w hvw).card ∧ 2 ≤ (T.get w u hwu).card
    · have hcard := finset_union_card_le_two_of_no_rainbow_triple h23.1 h23.2 h1
        (no_rainbow_rotate hno123)
      have heq : T.get u v huv ∪ T.get v w hvw ∪ T.get w u hwu =
          T.get v w hvw ∪ T.get w u hwu ∪ T.get u v huv := by
        ext x; simp only [Finset.mem_union]; tauto
      exact Or.inr <| Or.inr <| Or.inr (heq ▸ hcard)
    · by_cases h31 : 2 ≤ (T.get w u hwu).card ∧ 2 ≤ (T.get u v huv).card
      · have hcard := finset_union_card_le_two_of_no_rainbow_triple h31.1 h31.2 h2
          (no_rainbow_rotate (no_rainbow_rotate hno123))
        have heq : T.get u v huv ∪ T.get v w hvw ∪ T.get w u hwu =
            T.get w u hwu ∪ T.get u v huv ∪ T.get v w hvw := by
          ext x; simp only [Finset.mem_union]; tauto
        exact Or.inr <| Or.inr <| Or.inr (heq ▸ hcard)
      · omega

/-- On any triangle of a nonempty Gallai template `T`, either at least two of its three edges
have singleton color lists (`card = 1`) or the union of all three color lists has cardinality at
most `2`. -/
theorem IsGallaiTemplate.triangle_union_card_le_two_or_two_singletons [DecidableEq K]
    {T : G.ColoringTemplate K} (hT : T.IsGallaiTemplate) (hTne : T.IsNonemptyTemplate)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) :
    ((T.get u v huv).card = 1 ∧ (T.get v w hvw).card = 1) ∨
    ((T.get v w hvw).card = 1 ∧ (T.get w u hwu).card = 1) ∨
    ((T.get w u hwu).card = 1 ∧ (T.get u v huv).card = 1) ∨
    (T.get u v huv ∪ T.get v w hvw ∪ T.get w u hwu).card ≤ 2 :=
  hT.triangle_union_card_le_two_or_two_singletons' huv hvw hwu
    (isNonemptyTemplate_iff_get.mp hTne huv) (isNonemptyTemplate_iff_get.mp hTne hvw)
    (isNonemptyTemplate_iff_get.mp hTne hwu)

/-- Product bound on a triangle of a nonempty `m`-bounded Gallai template: the product of the
three edge-palette sizes is at most `max 8 m`. -/
theorem IsGallaiTemplate.triangle_prod_le {T : G.ColoringTemplate K} {m : ℕ}
    (hT : T.IsGallaiTemplate) (hTne : T.IsNonemptyTemplate) (hm : T.IsBoundedTemplate m)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) :
    (T.get u v huv).card * (T.get v w hvw).card * (T.get w u hwu).card ≤ max 8 m := by
  classical
  have hm₁ : (T.get u v huv).card ≤ m := isBoundedTemplate_iff_get.mp hm huv
  have hm₂ : (T.get v w hvw).card ≤ m := isBoundedTemplate_iff_get.mp hm hvw
  have hm₃ : (T.get w u hwu).card ≤ m := isBoundedTemplate_iff_get.mp hm hwu
  rcases hT.triangle_union_card_le_two_or_two_singletons hTne huv hvw hwu with
    ⟨h1, h2⟩ | ⟨h2, h3⟩ | ⟨h3, h1⟩ | hu
  · rw [h1, h2, one_mul, one_mul]; exact hm₃.trans (le_max_right 8 m)
  · rw [h2, h3, mul_one, mul_one]; exact hm₁.trans (le_max_right 8 m)
  · rw [h1, h3, one_mul, mul_one]; exact hm₂.trans (le_max_right 8 m)
  · have hc₁ : (T.get u v huv).card ≤ 2 :=
      (Finset.card_le_card (Finset.subset_union_left.trans Finset.subset_union_left)).trans hu
    have hc₂ : (T.get v w hvw).card ≤ 2 :=
      (Finset.card_le_card (Finset.subset_union_right.trans Finset.subset_union_left)).trans hu
    have hc₃ : (T.get w u hwu).card ≤ 2 :=
      (Finset.card_le_card Finset.subset_union_right).trans hu
    exact (Nat.mul_le_mul (Nat.mul_le_mul hc₁ hc₂) hc₃).trans (le_max_left 8 m)

end EdgeLabeling

namespace TopColoringTemplate

/-- **Two-color uniform collapse**: on a complete graph with at least `3` vertices, any Gallai
template assigning at least `2` allowed colors to every edge is globally constant with a single
`2`-element palette `{c₁, c₂}`. -/
theorem eq_pair_of_two_le [DecidableEq K] {T : TopColoringTemplate V K}
    (hT : T.IsGallaiTemplate) (hV : ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ c ≠ a)
    (h2 : ∀ e : (⊤ : SimpleGraph V).edgeSet, 2 ≤ (T e).card) :
    ∃ c₁ c₂ : K, c₁ ≠ c₂ ∧ ∀ e : (⊤ : SimpleGraph V).edgeSet, T e = {c₁, c₂} := by
  classical
  obtain ⟨u, v, w, huv, hvw, hwu⟩ := hV
  have hTne : T.IsNonemptyTemplate := EdgeLabeling.isNonemptyTemplate_iff.mpr fun e ↦
    Finset.card_pos.mp (by have := h2 e; omega)
  have htri : ∀ ⦃x y z : V⦄ (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x),
      T.get x y hxy = T.get y z hyz ∧ T.get y z hyz = T.get z x hzx := by
    intro x y z hxy hyz hzx
    have hx : 2 ≤ (T.get x y hxy).card := h2 ⟨s(x, y), hxy⟩
    have hy : 2 ≤ (T.get y z hyz).card := h2 ⟨s(y, z), hyz⟩
    have hz : 2 ≤ (T.get z x hzx).card := h2 ⟨s(z, x), hzx⟩
    rcases hT.triangle_union_card_le_two_or_two_singletons hTne hxy hyz hzx with
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | hu <;> try omega
    have heq₁ : T.get x y hxy = T.get x y hxy ∪ T.get y z hyz ∪ T.get z x hzx :=
      Finset.eq_of_subset_of_card_le
        (Finset.subset_union_left.trans Finset.subset_union_left) (hu.trans hx)
    have heq₂ : T.get y z hyz = T.get x y hxy ∪ T.get y z hyz ∪ T.get z x hzx :=
      Finset.eq_of_subset_of_card_le
        (Finset.subset_union_right.trans Finset.subset_union_left) (hu.trans hy)
    have heq₃ : T.get z x hzx = T.get x y hxy ∪ T.get y z hyz ∪ T.get z x hzx :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_right (hu.trans hz)
    exact ⟨heq₁.trans heq₂.symm, heq₂.trans heq₃.symm⟩
  have hcard_uv : (T.get u v huv).card = 2 := by
    have h2uv : 2 ≤ (T.get u v huv).card := h2 ⟨s(u, v), huv⟩
    have h2vw : 2 ≤ (T.get v w hvw).card := h2 ⟨s(v, w), hvw⟩
    have h2wu : 2 ≤ (T.get w u hwu).card := h2 ⟨s(w, u), hwu⟩
    rcases hT.triangle_union_card_le_two_or_two_singletons hTne huv hvw hwu with
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | hu <;> try omega
    have hle : (T.get u v huv).card ≤ 2 :=
      (Finset.card_le_card (Finset.subset_union_left.trans Finset.subset_union_left)).trans hu
    omega
  obtain ⟨c₁, c₂, hne, heq_pair⟩ := Finset.card_eq_two.mp hcard_uv
  have hu_const : ∀ ⦃z : V⦄ (huz : u ≠ z), T.get u z huz = T.get u v huv := fun z huz ↦ by
    by_cases hzv : z = v
    · subst hzv; rfl
    · have hpair := htri huv (Ne.symm hzv) huz.symm
      exact (EdgeLabeling.get_comm z u huz).trans (hpair.1.trans hpair.2).symm
  have hconst : ∀ ⦃x y : V⦄ (hxy : x ≠ y), T.get x y hxy = T.get u v huv := fun x y hxy ↦ by
    by_cases hxu : x = u
    · subst hxu; exact hu_const hxy
    · by_cases hyu : y = u
      · subst hyu; rw [EdgeLabeling.get_comm]; exact hu_const hxy.symm
      · exact (htri (Ne.symm hxu) hxy hyu).1.symm.trans (hu_const (Ne.symm hxu))
  refine ⟨c₁, c₂, hne, fun ⟨e, he⟩ ↦ ?_⟩
  induction e using Sym2.inductionOn with
  | hf x y => exact (hconst he).trans heq_pair

/-- Exact realization count under two-color uniform collapse: on a finite complete graph with at
least `3` vertices, any Gallai template with `2 ≤ (T e).card` on every edge admits exactly
`2 ^ (|V| choose 2)` conforming edge colorings. -/
theorem natCard_conformsTo_eq_two_pow [Fintype V]
    {T : TopColoringTemplate V K} (hT : T.IsGallaiTemplate) (hV : 3 ≤ Fintype.card V)
    (h2 : ∀ e : (⊤ : SimpleGraph V).edgeSet, 2 ≤ (T e).card) :
    Nat.card {C : TopEdgeLabeling V K // C.ConformsTo T} = 2 ^ (Fintype.card V).choose 2 := by
  classical
  have h3 : ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ c ≠ a := by
    obtain ⟨f⟩ := Fintype.truncEquivFinOfCardEq (show Fintype.card V = Fintype.card V from rfl)
    refine ⟨f.symm ⟨0, by omega⟩, f.symm ⟨1, by omega⟩, f.symm ⟨2, by omega⟩, ?_, ?_, ?_⟩ <;>
      intro h <;> have := congrArg (fun x ↦ (f x).1) h <;> simp at this
  obtain ⟨c₁, c₂, hne, hall⟩ := eq_pair_of_two_le hT h3 h2
  rw [ColoringTemplate.natCard_conformsTo]
  calc
    ∏ e : (⊤ : SimpleGraph V).edgeSet, (T e).card
        = ∏ _e : (⊤ : SimpleGraph V).edgeSet, 2 :=
          Finset.prod_congr rfl fun e _ ↦ by rw [hall e, Finset.card_pair hne]
    _ = 2 ^ Fintype.card (⊤ : SimpleGraph V).edgeSet := by simp
    _ = 2 ^ (Fintype.card V).choose 2 := by
      rw [SimpleGraph.card_edgeSet, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]

end TopColoringTemplate

end PaletteUnionBounds

/-! ### 3. Color-Graph Correspondence for Complete-Graph Templates -/

section ColorGraphs

variable {V K : Type*}

namespace TopColoringTemplate

/-- The complete-graph coloring template associated to an indexed family of color graphs
`G : K → SimpleGraph V`, assigning to each unordered distinct pair `s(u, v)` (`u ≠ v`) the finite
palette `{k : K | (G k).Adj u v}`. -/
noncomputable def ofGraphs [Fintype K] (G : K → SimpleGraph V) : TopColoringTemplate V K := by
  classical
  exact EdgeLabeling.mk (fun u v _ ↦ Finset.univ.filter fun k ↦ (G k).Adj u v)
    (fun u v _ ↦ by ext k; simp [(G k).adj_comm])

/-- Definitional characterization of `TopColoringTemplate.ofGraphs` on adjacent vertex pairs when
each color graph has decidable adjacency. -/
lemma ofGraphs_def [Fintype K] (G : K → SimpleGraph V) [∀ k, DecidableRel (G k).Adj]
    {u v : V} (huv : u ≠ v) :
    (ofGraphs G).get u v huv = Finset.univ.filter fun k ↦ (G k).Adj u v := by
  dsimp only [ofGraphs]
  rw [EdgeLabeling.get_mk]
  ext k
  simp

@[simp, grind =]
lemma mem_ofGraphs_get_iff [Fintype K] {G : K → SimpleGraph V} {u v : V} {huv : u ≠ v} {k : K} :
    k ∈ (ofGraphs G).get u v huv ↔ (G k).Adj u v := by
  classical
  rw [ofGraphs_def]
  simp

@[simp, grind =]
lemma mem_ofGraphs_iff [Fintype K] {G : K → SimpleGraph V}
    {e : (⊤ : SimpleGraph V).edgeSet} {k : K} :
    k ∈ ofGraphs G e ↔ e.1 ∈ (G k).edgeSet := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | hf u v => exact mem_ofGraphs_get_iff.trans (SimpleGraph.mem_edgeSet (G := G k)).symm

/-- The `k`-th color graph of a complete-graph coloring template `T : TopColoringTemplate V K`,
whose edges are the pairs `u ≠ v` with `k ∈ T.get u v h`. -/
def colorGraph (T : TopColoringTemplate V K) (k : K) : SimpleGraph V where
  Adj u v := ∃ h : u ≠ v, k ∈ T.get u v h
  symm := ⟨fun _ _ ⟨h, hk⟩ ↦ ⟨h.symm, by rwa [EdgeLabeling.get_comm]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `TopColoringTemplate.colorGraph`. -/
lemma colorGraph_def (T : TopColoringTemplate V K) (k : K) :
    T.colorGraph k =
      { Adj := fun u v ↦ ∃ h : u ≠ v, k ∈ T.get u v h
        symm := ⟨fun _ _ ⟨h, hk⟩ ↦ ⟨h.symm, by rwa [EdgeLabeling.get_comm]⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  rfl

@[simp, grind =]
lemma colorGraph_adj_iff {T : TopColoringTemplate V K} {k : K} {u v : V} :
    (T.colorGraph k).Adj u v ↔ ∃ h : u ≠ v, k ∈ T.get u v h :=
  Iff.rfl

@[simp]
theorem colorGraph_ofGraphs [Fintype K] (G : K → SimpleGraph V) (k : K) :
    (ofGraphs G).colorGraph k = G k := by
  ext u v
  simp only [colorGraph_adj_iff, mem_ofGraphs_get_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(G k).ne_of_adj h, h⟩⟩

@[simp]
theorem ofGraphs_colorGraph [Fintype K] (T : TopColoringTemplate V K) :
    ofGraphs T.colorGraph = T := by
  refine EdgeLabeling.ext_get fun u v huv ↦ ?_
  have hne : u ≠ v := huv
  ext k
  simp [hne]

/-- Canonical equivalence between `K`-indexed families of simple graphs on `V` and complete-graph
coloring templates `TopColoringTemplate V K`. -/
noncomputable def equivColorGraphs [Fintype K] :
    (K → SimpleGraph V) ≃ TopColoringTemplate V K where
  toFun := ofGraphs
  invFun T := T.colorGraph
  left_inv G := funext (colorGraph_ofGraphs G)
  right_inv := ofGraphs_colorGraph

@[simp]
lemma equivColorGraphs_apply [Fintype K] (G : K → SimpleGraph V) :
    equivColorGraphs G = ofGraphs G :=
  rfl

@[simp]
lemma equivColorGraphs_symm_apply [Fintype K] (T : TopColoringTemplate V K) :
    equivColorGraphs.symm T = T.colorGraph :=
  rfl

/-- `ofGraphs G` is nonempty on every edge of `⊤` iff every distinct vertex pair is adjacent in at
least one color graph `G k`. -/
theorem isNonemptyTemplate_ofGraphs_iff [Fintype K] {G : K → SimpleGraph V} :
    (ofGraphs G).IsNonemptyTemplate ↔ ∀ ⦃u v : V⦄, u ≠ v → ∃ k : K, (G k).Adj u v := by
  rw [EdgeLabeling.isNonemptyTemplate_iff_get]
  simp only [Finset.Nonempty, mem_ofGraphs_get_iff, top_adj]

/-- `ofGraphs G` is nonempty on every edge of `⊤` iff the union `⨆ k, G k` of all color graphs is
the complete graph `⊤`. -/
theorem isNonemptyTemplate_ofGraphs_iff_iSup_eq_top [Fintype K] {G : K → SimpleGraph V} :
    (ofGraphs G).IsNonemptyTemplate ↔ ⨆ k, G k = ⊤ := by
  rw [isNonemptyTemplate_ofGraphs_iff, SimpleGraph.ext_iff]
  simp only [funext_iff, iSup_adj, top_adj, eq_iff_iff]
  exact ⟨fun h u v ↦ ⟨fun ⟨_, hk⟩ ↦ (G _).ne_of_adj hk, fun huv ↦ h huv⟩,
    fun h u v huv ↦ (h u v).mpr huv⟩

/-- `ofGraphs G` admits a rainbow triangle at `(u, v, w)` iff `u, v, w` are pairwise distinct and
admit pairwise distinct colors `k₁, k₂, k₃` with edges in `G k₁`, `G k₂`, `G k₃`. -/
theorem hasRainbowTriangleAt_ofGraphs_iff [Fintype K] {G : K → SimpleGraph V} {u v w : V} :
    (ofGraphs G).HasRainbowTriangleAt u v w ↔
      u ≠ v ∧ v ≠ w ∧ w ≠ u ∧
        ∃ k₁ k₂ k₃ : K, k₁ ≠ k₂ ∧ k₂ ≠ k₃ ∧ k₃ ≠ k₁ ∧
          (G k₁).Adj u v ∧ (G k₂).Adj v w ∧ (G k₃).Adj w u := by
  rw [EdgeLabeling.hasRainbowTriangleAt_iff]
  constructor
  · rintro ⟨huv, hvw, hwu, k₁, hk₁, k₂, hk₂, k₃, hk₃, h₁₂, h₂₃, h₃₁⟩
    exact ⟨huv, hvw, hwu, k₁, k₂, k₃, h₁₂, h₂₃, h₃₁, mem_ofGraphs_get_iff.mp hk₁,
      mem_ofGraphs_get_iff.mp hk₂, mem_ofGraphs_get_iff.mp hk₃⟩
  · rintro ⟨huv, hvw, hwu, k₁, k₂, k₃, h₁₂, h₂₃, h₃₁, ha₁, ha₂, ha₃⟩
    exact ⟨huv, hvw, hwu, k₁, mem_ofGraphs_get_iff.mpr ha₁, k₂, mem_ofGraphs_get_iff.mpr ha₂,
      k₃, mem_ofGraphs_get_iff.mpr ha₃, h₁₂, h₂₃, h₃₁⟩

/-- `ofGraphs G` is a Gallai template iff no three pairwise distinct vertices support a rainbow
triangle across pairwise distinct color graphs `G k₁`, `G k₂`, `G k₃`. -/
theorem isGallaiTemplate_ofGraphs_iff [Fintype K] {G : K → SimpleGraph V} :
    (ofGraphs G).IsGallaiTemplate ↔
      ∀ ⦃u v w : V⦄, u ≠ v → v ≠ w → w ≠ u →
        ∀ k₁ k₂ k₃ : K, k₁ ≠ k₂ → k₂ ≠ k₃ → k₃ ≠ k₁ →
          ¬ ((G k₁).Adj u v ∧ (G k₂).Adj v w ∧ (G k₃).Adj w u) := by
  simp only [EdgeLabeling.isGallaiTemplate_iff, hasRainbowTriangleAt_ofGraphs_iff]
  constructor
  · intro h u v w huv hvw hwu k₁ k₂ k₃ h₁₂ h₂₃ h₃₁ hadj
    exact h u v w ⟨huv, hvw, hwu, k₁, k₂, k₃, h₁₂, h₂₃, h₃₁, hadj⟩
  · rintro h u v w ⟨huv, hvw, hwu, k₁, k₂, k₃, h₁₂, h₂₃, h₃₁, hadj⟩
    exact h huv hvw hwu k₁ k₂ k₃ h₁₂ h₂₃ h₃₁ hadj

/-- Double-counting identity equating the sum of edge counts across all color graphs `G k` and the
sum of palette cardinalities across all edges of `⊤ : SimpleGraph V`. -/
theorem sum_natCard_edgeSet_eq_sum_card_ofGraphs [Fintype (⊤ : SimpleGraph V).edgeSet]
    [Fintype K] (G : K → SimpleGraph V) :
    ∑ k : K, Nat.card (G k).edgeSet =
      ∑ e : (⊤ : SimpleGraph V).edgeSet, (ofGraphs G e).card := by
  classical
  have htop : ∀ z : Sym2 V, ∀ k : K, z ∈ (G k).edgeSet → z ∈ (⊤ : SimpleGraph V).edgeSet := by
    intro z k hz
    induction z using Sym2.inductionOn with
    | hf u v => exact (G k).ne_of_adj hz
  have hcard : ∀ k : K, Nat.card (G k).edgeSet =
      ∑ e : (⊤ : SimpleGraph V).edgeSet, if k ∈ ofGraphs G e then 1 else 0 := fun k ↦ by
    let eqv : (G k).edgeSet ≃ {e : (⊤ : SimpleGraph V).edgeSet // k ∈ ofGraphs G e} :=
      { toFun := fun e ↦ ⟨⟨e.1, htop e.1 k e.2⟩, mem_ofGraphs_iff.mpr e.2⟩
        invFun := fun e ↦ ⟨e.1.1, mem_ofGraphs_iff.mp e.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> rfl
  simp_rw [hcard]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Finset.card_filter]
  congr 1
  ext k
  simp

end TopColoringTemplate

end ColorGraphs

/-! ### 4. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- A `2`-colored complete graph on `Fin 3` (`0` and `1` colors). -/
def topFinThreeTwoColor : TopEdgeLabeling (Fin 3) (Fin 3) :=
  EdgeLabeling.mk (fun u v _ ↦ if u.1 + v.1 ≤ 1 then 0 else 1) (fun _ _ _ ↦ by rw [add_comm])

/-- Positive witness: `topFinThreeTwoColor` is a Gallai coloring. -/
theorem isGallaiColoring_topFinThreeTwoColor : topFinThreeTwoColor.IsGallaiColoring := by
  rw [TopEdgeLabeling.isGallaiColoring_iff_two_eq]
  intro u v w huv hvw hwu
  fin_cases u <;> fin_cases v <;> fin_cases w <;>
    simp_all [topFinThreeTwoColor, EdgeLabeling.get_mk]

/-- The standard rainbow triangle on `Fin 3` (`0-1 ↦ 0`, `1-2 ↦ 1`, `0-2 ↦ 2`). -/
def topFinThreeRainbow : TopEdgeLabeling (Fin 3) (Fin 3) :=
  EdgeLabeling.mk (fun u v _ ↦
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 0
    else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 1
    else 2)
    (fun x y _ ↦ by fin_cases x <;> fin_cases y <;> rfl)

/-- Negative witness: `topFinThreeRainbow` is not a Gallai coloring. -/
theorem not_isGallaiColoring_topFinThreeRainbow : ¬ topFinThreeRainbow.IsGallaiColoring := by
  intro h
  apply h 0 1 2
  refine ⟨by decide, by decide, by decide, ?_⟩
  simp [topFinThreeRainbow, EdgeLabeling.get_mk]

/-- Constant `2`-color template `{0, 1}` on `K₃`. -/
def topFinThreeTwoTemplate : TopColoringTemplate (Fin 3) (Fin 3) :=
  ColoringTemplate.const (⊤ : SimpleGraph (Fin 3)) ({0, 1} : Finset (Fin 3))

/-- Positive template witness: `topFinThreeTwoTemplate` is a Gallai template. -/
theorem isGallaiTemplate_topFinThreeTwoTemplate : topFinThreeTwoTemplate.IsGallaiTemplate := by
  refine EdgeLabeling.IsGallaiTemplate.of_exists_two_colors ⟨0, 1, fun e c hc ↦ ?_⟩
  simpa [topFinThreeTwoTemplate, ColoringTemplate.const_apply] using hc

/-- Exact realization count for `topFinThreeTwoTemplate`: `2 ^ 3 = 8`. -/
theorem natCard_conformsTo_topFinThreeTwoTemplate :
    Nat.card {C : TopEdgeLabeling (Fin 3) (Fin 3) // C.ConformsTo topFinThreeTwoTemplate} = 8 := by
  have hT : topFinThreeTwoTemplate.IsGallaiTemplate := isGallaiTemplate_topFinThreeTwoTemplate
  have hV : 3 ≤ Fintype.card (Fin 3) := by decide
  have h2 : ∀ e : (⊤ : SimpleGraph (Fin 3)).edgeSet, 2 ≤ (topFinThreeTwoTemplate e).card :=
    fun _ ↦ by simp [topFinThreeTwoTemplate, ColoringTemplate.const_apply]
  simpa using TopColoringTemplate.natCard_conformsTo_eq_two_pow hT hV h2

/-- Full `3`-color template on `K₃`. -/
def topFinThreeAllTemplate : TopColoringTemplate (Fin 3) (Fin 3) :=
  ColoringTemplate.const (⊤ : SimpleGraph (Fin 3)) Finset.univ

/-- Negative template witness: `topFinThreeAllTemplate` is not a Gallai template. -/
theorem not_isGallaiTemplate_topFinThreeAllTemplate :
    ¬ topFinThreeAllTemplate.IsGallaiTemplate :=
  fun h ↦ not_isGallaiColoring_topFinThreeRainbow
    (h.conformsTo_isGallaiColoring (EdgeLabeling.conformsTo_iff.mpr fun _ ↦ Finset.mem_univ _))

/-- Asymmetric fan template on `K₃` with palettes `{0}` on `(0, 1)` and `(1, 2)` and `Finset.univ`
(`Fin r`) on `(0, 2)`, showing tightness of `max 8 r` in `triangle_prod_le` for all `r ≥ 1`. -/
def topFinThreeFanTemplate (r : ℕ) [NeZero r] : TopColoringTemplate (Fin 3) (Fin r) :=
  EdgeLabeling.mk (fun u v _ ↦
    if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then Finset.univ else {0})
    (fun x y _ ↦ by fin_cases x <;> fin_cases y <;> rfl)

/-- Positive asymmetric witness: `topFinThreeFanTemplate r` is a Gallai template for every
`r ≥ 1`. -/
theorem isGallaiTemplate_topFinThreeFanTemplate (r : ℕ) [NeZero r] :
    (topFinThreeFanTemplate r).IsGallaiTemplate := by
  intro u v w ⟨huv, hvw, hwu, c₁, hc₁, c₂, hc₂, c₃, hc₃, h₁₂, h₂₃, h₃₁⟩
  have hne₁ : u ≠ v := huv
  have hne₂ : v ≠ w := hvw
  have hne₃ : w ≠ u := hwu
  fin_cases u <;> fin_cases v <;> fin_cases w <;>
    simp_all [topFinThreeFanTemplate, EdgeLabeling.get_mk]

/-- Exact realization count for `topFinThreeFanTemplate r`: exactly `r` conforming colorings. -/
theorem natCard_conformsTo_topFinThreeFanTemplate (r : ℕ) [NeZero r] :
    Nat.card {C : TopEdgeLabeling (Fin 3) (Fin r) // C.ConformsTo (topFinThreeFanTemplate r)} =
      r := by
  rw [ColoringTemplate.natCard_conformsTo]
  let S : Finset (⊤ : SimpleGraph (Fin 3)).edgeSet :=
    {⟨s(0, 1), by decide⟩, ⟨s(1, 2), by decide⟩, ⟨s(0, 2), by decide⟩}
  have hSuniv : S = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | hf a b => fin_cases a <;> fin_cases b <;> simp [S, Sym2.eq_swap] at he ⊢
  rw [← hSuniv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton, ← Nat.mul_assoc]
  have h01 : topFinThreeFanTemplate r ⟨s(0, 1), by decide⟩ = ({0} : Finset (Fin r)) := rfl
  have h12 : topFinThreeFanTemplate r ⟨s(1, 2), by decide⟩ = ({0} : Finset (Fin r)) := rfl
  have h02 : topFinThreeFanTemplate r ⟨s(0, 2), by decide⟩ = (Finset.univ : Finset (Fin r)) := rfl
  rw [h01, h12, h02]
  simp

end Witnesses

end SimpleGraph
