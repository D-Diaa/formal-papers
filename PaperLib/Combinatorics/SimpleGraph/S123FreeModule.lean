module

public import PaperLib.Combinatorics.SimpleGraph.ColoredBipartite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Prime $S_{1,2,3}$-Free Bipartite Modules

This module develops the modular structural reductions for finite
`subdividedClawS123`-free colored bipartite graphs under standard Lean axioms. A finite colored
bipartite graph is *bipartite-prime* (`IsBipPrime`) if it is connected, co-connected, twin-free,
and admits no nontrivial bipartite $1$-join (`HasBipartiteOneJoin`).

## Main definitions

* `PaperLib.SimpleGraph.ColoredBipartiteGraph.IsTwinFree`: no two distinct vertices on the same
  side share the same neighborhood.
* `PaperLib.SimpleGraph.ColoredBipartiteGraph.HasBipartiteOneJoin`: existence of a nontrivial
  bipartition `(X₁, Y₁)` and `(X₁ᶜ, Y₁ᶜ)` with `|X₁| + |Y₁| ≥ 2`, `|X₁ᶜ| + |Y₁ᶜ| ≥ 2`,
  `X₁ × Y₁ᶜ` complete, and `X₁ᶜ × Y₁` empty.
* `PaperLib.SimpleGraph.ColoredBipartiteGraph.IsBipartiteModule`: a pair `(HX, HY)` such that
  every outside left vertex is complete or empty to `HY`, and every outside right vertex is
  complete or empty to `HX`.
* `PaperLib.SimpleGraph.ColoredBipartiteGraph.IsBipPrime`: connected, co-connected, twin-free,
  and bipartite-$1$-join-free.

## Main results

* `PaperLib.SimpleGraph.bipCompl_subdividedClawS123_iso`,
  `PaperLib.SimpleGraph.not_hasS123_bipCompl`: self-bipartite-complementarity of $S_{1,2,3}$.
* `PaperLib.SimpleGraph.eq_univ_of_isBipartiteModule_has2K2`: in a finite bipartite-prime
  $S_{1,2,3}$-free colored bipartite graph, any bipartite module containing an induced $2K_2$
  must be the entire graph.

## References

* V. V. Lozin, "Bipartite Graphs Without a Skew Star", *Discrete Math.* **257**:1 (2002), 83–100,
  `doi:10.1016/S0012-365X(02)00399-0`.
* V. V. Lozin and J. Volz, "The Clique-Width of Bipartite Graphs in Monogenic Classes",
  *Int. J. Found. Comput. Sci.* **19**:2 (2008), 477–489, `doi:10.1142/S0129054108005772`.
-/

public section

namespace PaperLib.SimpleGraph

open Finset

namespace ColoredBipartiteGraph

variable {X Y : Type*}

/-- A colored bipartite graph is *twin-free* if no two distinct vertices on the same side have
identical neighborhoods. -/
@[expose]
def IsTwinFree (G : ColoredBipartiteGraph X Y) : Prop :=
  (∀ x₁ x₂ : X, (∀ y : Y, G.Adj x₁ y ↔ G.Adj x₂ y) → x₁ = x₂) ∧
  (∀ y₁ y₂ : Y, (∀ x : X, G.Adj x y₁ ↔ G.Adj x y₂) → y₁ = y₂)

/-- A colored bipartite graph admits a *bipartite $1$-join* if there exist `X₁ : Set X` and
`Y₁ : Set Y` with `|X₁| + |Y₁| ≥ 2` and `|X₁ᶜ| + |Y₁ᶜ| ≥ 2` such that `X₁ × Y₁ᶜ` is complete
and `X₁ᶜ × Y₁` is empty. -/
@[expose]
def HasBipartiteOneJoin (G : ColoredBipartiteGraph X Y) : Prop :=
  ∃ (X₁ : Set X) (Y₁ : Set Y),
    2 ≤ X₁.ncard + Y₁.ncard ∧
    2 ≤ X₁ᶜ.ncard + Y₁ᶜ.ncard ∧
    (∀ x ∈ X₁, ∀ y ∈ Y₁ᶜ, G.Adj x y) ∧
    (∀ x ∈ X₁ᶜ, ∀ y ∈ Y₁, ¬G.Adj x y)

/-- A pair `(HX, HY)` is a *bipartite module* of `G` if every `x ∉ HX` is complete or empty to
`HY`, and every `y ∉ HY` is complete or empty to `HX`. -/
@[expose]
def IsBipartiteModule (G : ColoredBipartiteGraph X Y) (HX : Set X) (HY : Set Y) : Prop :=
  (∀ x ∉ HX, (∀ y ∈ HY, G.Adj x y) ∨ (∀ y ∈ HY, ¬G.Adj x y)) ∧
  (∀ y ∉ HY, (∀ x ∈ HX, G.Adj x y) ∨ (∀ x ∈ HX, ¬G.Adj x y))

/-- A colored bipartite graph is *bipartite-prime* if it is connected, co-connected,
twin-free, and admits no bipartite $1$-join. -/
@[expose]
def IsBipPrime (G : ColoredBipartiteGraph X Y) : Prop :=
  G.toSimpleGraph.Connected ∧ G.bipCompl.toSimpleGraph.Connected ∧
    G.IsTwinFree ∧ ¬G.HasBipartiteOneJoin

theorem IsTwinFree.swap {G : ColoredBipartiteGraph X Y} (h : G.IsTwinFree) : G.swap.IsTwinFree :=
  ⟨h.2, h.1⟩

theorem IsTwinFree.bipCompl {G : ColoredBipartiteGraph X Y} (h : G.IsTwinFree) :
    G.bipCompl.IsTwinFree :=
  ⟨fun x₁ x₂ hiff ↦ h.1 x₁ x₂ fun y ↦ not_iff_not.mp (hiff y),
   fun y₁ y₂ hiff ↦ h.2 y₁ y₂ fun x ↦ not_iff_not.mp (hiff x)⟩

@[simp]
theorem isBipartiteModule_empty_empty (G : ColoredBipartiteGraph X Y) :
    G.IsBipartiteModule ∅ ∅ :=
  ⟨fun _ _ ↦ Or.inl fun _ h ↦ h.elim, fun _ _ ↦ Or.inl fun _ h ↦ h.elim⟩

@[simp]
theorem isBipartiteModule_univ_univ (G : ColoredBipartiteGraph X Y) :
    G.IsBipartiteModule Set.univ Set.univ :=
  ⟨fun _ h ↦ (h trivial).elim, fun _ h ↦ (h trivial).elim⟩

@[simp]
theorem isTwinFree_swap_iff (G : ColoredBipartiteGraph X Y) :
    G.swap.IsTwinFree ↔ G.IsTwinFree :=
  ⟨fun h ↦ h.swap, fun h ↦ h.swap⟩

@[simp]
theorem isTwinFree_bipCompl_iff (G : ColoredBipartiteGraph X Y) :
    G.bipCompl.IsTwinFree ↔ G.IsTwinFree :=
  ⟨fun h ↦ by simpa using h.bipCompl, fun h ↦ h.bipCompl⟩

@[simp]
theorem hasBipartiteOneJoin_swap_iff (G : ColoredBipartiteGraph X Y) :
    G.swap.HasBipartiteOneJoin ↔ G.HasBipartiteOneJoin := by
  constructor
  · rintro ⟨Y₁, X₁, h1, h2, hcomp, hemp⟩
    refine ⟨X₁ᶜ, Y₁ᶜ, by simpa [add_comm] using h2, by simpa [add_comm] using h1, ?_, ?_⟩
    · intro x hx y hy; rw [compl_compl] at hy; exact hcomp y hy x hx
    · intro x hx y hy; rw [compl_compl] at hx; exact hemp y hy x hx
  · rintro ⟨X₁, Y₁, h1, h2, hcomp, hemp⟩
    refine ⟨Y₁ᶜ, X₁ᶜ, by simpa [add_comm] using h2, by simpa [add_comm] using h1, ?_, ?_⟩
    · intro y hy x hx; rw [compl_compl] at hx; exact hcomp x hx y hy
    · intro y hy x hx; rw [compl_compl] at hy; exact hemp x hx y hy

@[simp]
theorem hasBipartiteOneJoin_bipCompl_iff (G : ColoredBipartiteGraph X Y) :
    G.bipCompl.HasBipartiteOneJoin ↔ G.HasBipartiteOneJoin := by
  constructor
  · rintro ⟨X₁, Y₁, h1, h2, hcomp, hemp⟩
    refine ⟨X₁ᶜ, Y₁ᶜ, h2, by simpa using h1, ?_, ?_⟩
    · intro x hx y hy; rw [compl_compl] at hy; exact not_not.mp (hemp x hx y hy)
    · intro x hx y hy; rw [compl_compl] at hx; exact hcomp x hx y hy
  · rintro ⟨X₁, Y₁, h1, h2, hcomp, hemp⟩
    refine ⟨X₁ᶜ, Y₁ᶜ, h2, by simpa using h1, ?_, ?_⟩
    · intro x hx y hy; rw [compl_compl] at hy; exact hemp x hx y hy
    · intro x hx y hy; rw [compl_compl] at hx; exact fun h ↦ h (hcomp x hx y hy)

theorem IsBipPrime.swap {G : ColoredBipartiteGraph X Y} (h : G.IsBipPrime) :
    G.swap.IsBipPrime := by
  have hcon : ∀ {K : ColoredBipartiteGraph X Y},
      K.toSimpleGraph.Connected → K.swap.toSimpleGraph.Connected := by
    intro K hK
    let e : K.toSimpleGraph ≃g K.swap.toSimpleGraph :=
      { toEquiv := Equiv.sumComm X Y
        map_rel_iff' := by
          rintro (x | y) (x' | y') <;> simp }
    have : Nonempty (Y ⊕ X) := ⟨e (Classical.choice hK.nonempty)⟩
    refine ⟨fun p q ↦ ?_⟩
    obtain ⟨w⟩ := hK.preconnected (e.symm p) (e.symm q)
    have hr : K.swap.toSimpleGraph.Reachable (e (e.symm p)) (e (e.symm q)) := ⟨w.map e.toHom⟩
    simpa only [RelIso.apply_symm_apply] using hr
  have hbc : G.swap.bipCompl = G.bipCompl.swap := by ext ⟨y, x⟩; rfl
  exact ⟨hcon h.1, hbc ▸ hcon h.2.1, h.2.2.1.swap,
    mt (hasBipartiteOneJoin_swap_iff G).mp h.2.2.2⟩

theorem IsBipPrime.bipCompl {G : ColoredBipartiteGraph X Y}
    (h : G.IsBipPrime) : G.bipCompl.IsBipPrime := by
  have hbb : G.bipCompl.bipCompl = G := by ext ⟨x, y⟩; simp
  exact ⟨h.2.1, by simpa [hbb] using h.1, h.2.2.1.bipCompl,
    mt (hasBipartiteOneJoin_bipCompl_iff G).mp h.2.2.2⟩

end ColoredBipartiteGraph

/-! ### 1. Symmetries and Induced-Subgraph Builders for $S_{1,2,3}$ and $P_7$ -/

/-- `subdividedClawS123` is isomorphic to its own bipartite complement. -/
theorem bipCompl_subdividedClawS123_iso :
    IsColoredBipartiteIso subdividedClawS123 subdividedClawS123.bipCompl := by
  left
  let ex : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
  let ey : Fin 4 ≃ Fin 4 :=
    { toFun := fun j ↦ ⟨(j.1 + 2) % 4, Nat.mod_lt _ (by decide)⟩
      invFun := fun j ↦ ⟨(j.1 + 2) % 4, Nat.mod_lt _ (by decide)⟩
      left_inv := fun j ↦ by fin_cases j <;> decide
      right_inv := fun j ↦ by fin_cases j <;> decide }
  refine ⟨ex, ey, fun x y ↦ ?_⟩
  fin_cases x <;> fin_cases y <;>
    simp [ColoredBipartiteGraph.bipCompl_adj_iff, subdividedClawS123_adj_iff, ex, ey,
      Equiv.swap_apply_def]

/-- $S_{1,2,3}$-freeness is preserved under `swap`. -/
theorem not_hasS123_swap {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    (hfree : ¬HasInducedBipartiteSubgraph subdividedClawS123 G) :
    ¬HasInducedBipartiteSubgraph subdividedClawS123 G.swap := by
  rintro (h | h)
  · obtain ⟨f⟩ := h; exact hfree (Or.inr ⟨f⟩)
  · obtain ⟨f⟩ := h
    exact hfree (Or.inl ⟨⟨f.mapLeft, f.mapRight, fun x y ↦ f.map_adj_iff x y⟩⟩)

/-- $S_{1,2,3}$-freeness is preserved under `bipCompl`. -/
theorem not_hasS123_bipCompl {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    (hfree : ¬HasInducedBipartiteSubgraph subdividedClawS123 G) :
    ¬HasInducedBipartiteSubgraph subdividedClawS123 G.bipCompl := by
  intro h
  rcases bipCompl_subdividedClawS123_iso with ⟨ex, ey, hiff⟩ | ⟨ex, _, _⟩
  · rcases h with h | h
    · obtain ⟨f⟩ := h
      refine hfree (Or.inl ⟨⟨ex.toEmbedding.trans f.mapLeft, ey.toEmbedding.trans f.mapRight,
        fun x y ↦ ?_⟩⟩)
      have h1 := hiff x y; have h2 := f.map_adj_iff (ex x) (ey y)
      simp only [ColoredBipartiteGraph.bipCompl_adj_iff, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding] at h1 h2 ⊢
      rw [h1, h2, not_not]
    · obtain ⟨f⟩ := h
      refine hfree (Or.inr ⟨⟨ex.toEmbedding.trans f.mapLeft, ey.toEmbedding.trans f.mapRight,
        fun x y ↦ ?_⟩⟩)
      have h1 := hiff x y; have h2 := f.map_adj_iff (ex x) (ey y)
      simp only [ColoredBipartiteGraph.swap_adj_iff, ColoredBipartiteGraph.bipCompl_adj_iff,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at h1 h2 ⊢
      rw [h1, h2, not_not]
  · exact absurd (Fintype.card_congr ex) (by decide)

/-- $P_7$-freeness is preserved under `swap`. -/
theorem not_hasP7_swap {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    (hfree : ¬HasInducedBipartiteSubgraph bipartitePath7 G) :
    ¬HasInducedBipartiteSubgraph bipartitePath7 G.swap := by
  rintro (h | h)
  · obtain ⟨f⟩ := h; exact hfree (Or.inr ⟨f⟩)
  · obtain ⟨f⟩ := h
    exact hfree (Or.inl ⟨⟨f.mapLeft, f.mapRight, fun x y ↦ f.map_adj_iff x y⟩⟩)

/-- $P_7$-freeness is preserved under `bipCompl`. -/
theorem not_hasP7_bipCompl {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    (hfree : ¬HasInducedBipartiteSubgraph bipartitePath7 G) :
    ¬HasInducedBipartiteSubgraph bipartitePath7 G.bipCompl := by
  intro h
  rcases bipCompl_bipartitePath7_iso with ⟨ex, ey, hiff⟩ | ⟨ex, _, _⟩
  · rcases h with h | h
    · obtain ⟨f⟩ := h
      refine hfree (Or.inl ⟨⟨ex.toEmbedding.trans f.mapLeft, ey.toEmbedding.trans f.mapRight,
        fun x y ↦ ?_⟩⟩)
      have h1 := hiff x y; have h2 := f.map_adj_iff (ex x) (ey y)
      simp only [ColoredBipartiteGraph.bipCompl_adj_iff, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding] at h1 h2 ⊢
      rw [h1, h2, not_not]
    · obtain ⟨f⟩ := h
      refine hfree (Or.inr ⟨⟨ex.toEmbedding.trans f.mapLeft, ey.toEmbedding.trans f.mapRight,
        fun x y ↦ ?_⟩⟩)
      have h1 := hiff x y; have h2 := f.map_adj_iff (ex x) (ey y)
      simp only [ColoredBipartiteGraph.swap_adj_iff, ColoredBipartiteGraph.bipCompl_adj_iff,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at h1 h2 ⊢
      rw [h1, h2, not_not]
  · exact absurd (Fintype.card_congr ex) (by decide)

/-- Build an induced `subdividedClawS123` with center `x0 : X` (`x0-y0`, `x0-y1-x1`,
`x0-y2-x2-y3`). -/
theorem hasS123_left {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    {x0 x1 x2 : X} {y0 y1 y2 y3 : Y}
    (h00 : G.Adj x0 y0) (h01 : G.Adj x0 y1) (h02 : G.Adj x0 y2) (h03 : ¬G.Adj x0 y3)
    (h10 : ¬G.Adj x1 y0) (h11 : G.Adj x1 y1) (h12 : ¬G.Adj x1 y2) (h13 : ¬G.Adj x1 y3)
    (h20 : ¬G.Adj x2 y0) (h21 : ¬G.Adj x2 y1) (h22 : G.Adj x2 y2) (h23 : G.Adj x2 y3) :
    HasInducedBipartiteSubgraph subdividedClawS123 G := by
  let fx : Fin 3 → X := fun i ↦ match i with | 0 => x0 | 1 => x1 | 2 => x2
  let fy : Fin 4 → Y := fun j ↦ match j with | 0 => y0 | 1 => y1 | 2 => y2 | 3 => y3
  have hx : Function.Injective fx := by
    intro i j heq; fin_cases i <;> fin_cases j <;> dsimp only [fx] at heq
    · rfl
    · exact (h10 (heq ▸ h00)).elim
    · exact (h20 (heq ▸ h00)).elim
    · exact (h10 (heq.symm ▸ h00)).elim
    · rfl
    · exact (h21 (heq ▸ h11)).elim
    · exact (h20 (heq.symm ▸ h00)).elim
    · exact (h21 (heq.symm ▸ h11)).elim
    · rfl
  have hy : Function.Injective fy := by
    intro i j heq; fin_cases i <;> fin_cases j <;> dsimp only [fy] at heq
    · rfl
    · exact (h10 (heq ▸ h11)).elim
    · exact (h20 (heq ▸ h22)).elim
    · exact (h03 (heq ▸ h00)).elim
    · exact (h10 (heq.symm ▸ h11)).elim
    · rfl
    · exact (h12 (heq ▸ h11)).elim
    · exact (h03 (heq ▸ h01)).elim
    · exact (h20 (heq.symm ▸ h22)).elim
    · exact (h12 (heq.symm ▸ h11)).elim
    · rfl
    · exact (h03 (heq ▸ h02)).elim
    · exact (h03 (heq.symm ▸ h00)).elim
    · exact (h03 (heq.symm ▸ h01)).elim
    · exact (h03 (heq.symm ▸ h02)).elim
    · rfl
  refine Or.inl ⟨⟨⟨fx, hx⟩, ⟨fy, hy⟩, fun i j ↦ ?_⟩⟩
  fin_cases i <;> fin_cases j <;>
    simp [subdividedClawS123_adj_iff, fx, fy, h00, h01, h02, h03, h10, h11, h12, h13,
      h20, h21, h22, h23]

/-- Build an induced `subdividedClawS123` with center `y0 : Y` (`y0-x0`, `y0-x1-y1`,
`y0-x2-y2-x3`). -/
theorem hasS123_right {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    {y0 y1 y2 : Y} {x0 x1 x2 x3 : X}
    (h00 : G.Adj x0 y0) (h10 : G.Adj x1 y0) (h20 : G.Adj x2 y0) (h30 : ¬G.Adj x3 y0)
    (h01 : ¬G.Adj x0 y1) (h11 : G.Adj x1 y1) (h21 : ¬G.Adj x2 y1) (h31 : ¬G.Adj x3 y1)
    (h02 : ¬G.Adj x0 y2) (h12 : ¬G.Adj x1 y2) (h22 : G.Adj x2 y2) (h32 : G.Adj x3 y2) :
    HasInducedBipartiteSubgraph subdividedClawS123 G := by
  have h := hasS123_left (G := G.swap) (x0 := y0) (x1 := y1) (x2 := y2)
    (y0 := x0) (y1 := x1) (y2 := x2) (y3 := x3)
    h00 h10 h20 h30 h01 h11 h21 h31 h02 h12 h22 h32
  rcases h with h | h
  · obtain ⟨f⟩ := h; exact Or.inr ⟨f⟩
  · obtain ⟨f⟩ := h; exact Or.inl ⟨⟨f.mapLeft, f.mapRight, fun x y ↦ f.map_adj_iff x y⟩⟩

/-- Build an induced `bipartitePath7` on the left (`x0-y0-x1-y1-x2-y2-x3`). -/
theorem hasP7_left {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    {x0 x1 x2 x3 : X} {y0 y1 y2 : Y}
    (h00 : G.Adj x0 y0) (h01 : ¬G.Adj x0 y1) (h02 : ¬G.Adj x0 y2)
    (h10 : G.Adj x1 y0) (h11 : G.Adj x1 y1) (h12 : ¬G.Adj x1 y2)
    (h20 : ¬G.Adj x2 y0) (h21 : G.Adj x2 y1) (h22 : G.Adj x2 y2)
    (h30 : ¬G.Adj x3 y0) (h31 : ¬G.Adj x3 y1) (h32 : G.Adj x3 y2) :
    HasInducedBipartiteSubgraph bipartitePath7 G := by
  let fx : Fin 4 → X := fun i ↦ match i with | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3
  let fy : Fin 3 → Y := fun j ↦ match j with | 0 => y0 | 1 => y1 | 2 => y2
  have hx : Function.Injective fx := by
    intro i j heq; fin_cases i <;> fin_cases j <;> dsimp only [fx] at heq
    · rfl
    · exact (h01 (heq ▸ h11)).elim
    · exact (h20 (heq ▸ h00)).elim
    · exact (h30 (heq ▸ h00)).elim
    · exact (h01 (heq.symm ▸ h11)).elim
    · rfl
    · exact (h20 (heq ▸ h10)).elim
    · exact (h30 (heq ▸ h10)).elim
    · exact (h20 (heq.symm ▸ h00)).elim
    · exact (h20 (heq.symm ▸ h10)).elim
    · rfl
    · exact (h31 (heq ▸ h21)).elim
    · exact (h30 (heq.symm ▸ h00)).elim
    · exact (h30 (heq.symm ▸ h10)).elim
    · exact (h31 (heq.symm ▸ h21)).elim
    · rfl
  have hy : Function.Injective fy := by
    intro i j heq; fin_cases i <;> fin_cases j <;> dsimp only [fy] at heq
    · rfl
    · exact (h01 (heq ▸ h00)).elim
    · exact (h02 (heq ▸ h00)).elim
    · exact (h01 (heq.symm ▸ h00)).elim
    · rfl
    · exact (h12 (heq ▸ h11)).elim
    · exact (h02 (heq.symm ▸ h00)).elim
    · exact (h12 (heq.symm ▸ h11)).elim
    · rfl
  refine Or.inl ⟨⟨⟨fx, hx⟩, ⟨fy, hy⟩, fun i j ↦ ?_⟩⟩
  change (i.1 = j.1 ∨ i.1 = j.1 + 1) ↔ G.Adj (fx i) (fy j)
  fin_cases i <;> fin_cases j <;>
    simp [fx, fy, h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32]

/-! ### 2. Connected-Split and Empty/One-Join Exclusions -/

theorem exists_adj_notAdj_pair_of_reachable {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    {A : Set X} {B : Set Y} {y₁ y₂ : Y} (hy₁ : y₁ ∈ B) (hy₂ : y₂ ∈ B)
    (hreach : (G.induce A B).toSimpleGraph.Reachable (Sum.inr ⟨y₁, hy₁⟩) (Sum.inr ⟨y₂, hy₂⟩))
    {x₀ : X} (h1 : G.Adj x₀ y₁) (h2 : ¬G.Adj x₀ y₂) :
    ∃ a ∈ A, ∃ b₁ ∈ B, ∃ b₂ ∈ B,
      G.Adj a b₁ ∧ G.Adj a b₂ ∧ G.Adj x₀ b₁ ∧ ¬G.Adj x₀ b₂ := by
  obtain ⟨w⟩ := hreach
  suffices ∀ (n : ℕ) (u₁ u₂ : B) (p : (G.induce A B).toSimpleGraph.Walk (Sum.inr u₁) (Sum.inr u₂)),
      p.length = n → G.Adj x₀ u₁.1 → ¬G.Adj x₀ u₂.1 →
      ∃ a ∈ A, ∃ b₁ ∈ B, ∃ b₂ ∈ B,
        G.Adj a b₁ ∧ G.Adj a b₂ ∧ G.Adj x₀ b₁ ∧ ¬G.Adj x₀ b₂ by
    exact this w.length ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ w rfl h1 h2
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u₁ u₂ p hp hu₁ hu₂
    cases p with
    | nil => exact absurd hu₁ hu₂
    | @cons _ w₁ _ hstep rest =>
      rcases w₁ with a | b
      · cases rest with
        | @cons _ w₂ _ hstep2 rest2 =>
          rcases w₂ with a' | b'
          · exact False.elim hstep2
          · by_cases hb' : G.Adj x₀ b'.1
            · exact ih rest2.length (by simp [← hp]) b' u₂ rest2 rfl hb' hu₂
            · exact ⟨a.1, a.2, u₁.1, u₁.2, b'.1, b'.2, hstep, hstep2, hu₁, hb'⟩
      · exact False.elim hstep

/-- In a bipartite-prime graph, if `(X₁, Y₁)` has `X₁ × Y₁ᶜ` complete, `X₁ᶜ × Y₁` empty, and
`|X₁ᶜ| + |Y₁ᶜ| ≥ 2`, then `X₁ = ∅ ∧ Y₁ = ∅`. -/
theorem eq_empty_of_oneJoin_half {X Y : Type*} [Finite X] [Finite Y]
    {G : ColoredBipartiteGraph X Y} (hprime : G.IsBipPrime)
    {X₁ : Set X} {Y₁ : Set Y}
    (hother : 2 ≤ X₁ᶜ.ncard + Y₁ᶜ.ncard)
    (hcomp : ∀ x ∈ X₁, ∀ y ∈ Y₁ᶜ, G.Adj x y)
    (hemp : ∀ x ∈ X₁ᶜ, ∀ y ∈ Y₁, ¬G.Adj x y) :
    X₁ = ∅ ∧ Y₁ = ∅ := by
  have hlt2 : X₁.ncard + Y₁.ncard < 2 := by
    by_contra hge
    exact hprime.2.2.2 ⟨X₁, Y₁, by omega, hother, hcomp, hemp⟩
  by_cases hX : X₁.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hX
    have hX1 : 1 ≤ X₁.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x₀, hx₀⟩
    have hY0 : Y₁ = ∅ := by
      by_contra hne
      obtain ⟨y₀, hy₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
      have hY1 : 1 ≤ Y₁.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨y₀, hy₀⟩
      omega
    have hYne : Y₁ᶜ.Nonempty ∨ X₁ᶜ.Nonempty := by
      by_contra h; push Not at h
      rw [h.2, h.1] at hother; simp at hother
    have hall : ∀ y : Y, G.Adj x₀ y :=
      fun y ↦ hcomp x₀ hx₀ y (by rw [hY0]; simp)
    have hother_v : ∃ v : X ⊕ Y, v ≠ Sum.inl x₀ := by
      rcases hYne with ⟨y, _⟩ | ⟨x, hx⟩
      · exact ⟨Sum.inr y, by simp⟩
      · exact ⟨Sum.inl x, fun h ↦ hx (Sum.inl.inj h ▸ hx₀)⟩
    obtain ⟨v, hv⟩ := hother_v
    obtain ⟨w⟩ := hprime.2.1.preconnected (Sum.inl x₀) v
    cases w with
    | nil => exact absurd rfl hv
    | @cons _ u _ hadj _ =>
      rcases u with x' | y'
      · exact False.elim hadj
      · exact False.elim (hadj (hall y'))
  · have hX0 : X₁ = ∅ := Set.not_nonempty_iff_eq_empty.mp hX
    by_cases hY : Y₁.Nonempty
    · obtain ⟨y₀, hy₀⟩ := hY
      have hnone : ∀ x : X, ¬G.Adj x y₀ :=
        fun x ↦ hemp x (by rw [hX0]; simp) y₀ hy₀
      have hother_v : ∃ v : X ⊕ Y, v ≠ Sum.inr y₀ := by
        by_contra h; push Not at h
        have hXc : X₁ᶜ = ∅ := by
          ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro _
          exact Sum.inl_ne_inr (h (Sum.inl x))
        have hYc : Y₁ᶜ = ∅ := by
          ext y; simp only [Set.mem_empty_iff_false, iff_false]; intro hy
          exact hy (Sum.inr.inj (h (Sum.inr y)) ▸ hy₀)
        rw [hXc, hYc] at hother; simp at hother
      obtain ⟨v, hv⟩ := hother_v
      obtain ⟨w⟩ := hprime.1.preconnected (Sum.inr y₀) v
      cases w with
      | nil => exact absurd rfl hv
      | @cons _ u _ hadj _ =>
        rcases u with x' | y'
        · exact False.elim (hnone x' hadj)
        · exact False.elim hadj
    · exact ⟨hX0, Set.not_nonempty_iff_eq_empty.mp hY⟩

theorem exists_adj_right {X Y : Type*} [Nonempty Y] {G : ColoredBipartiteGraph X Y}
    (hconn : G.toSimpleGraph.Connected) (x : X) : ∃ y : Y, G.Adj x y := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨w⟩ := hconn.preconnected (Sum.inl x) (Sum.inr y₀)
  cases w with
  | @cons _ u _ hadj _ =>
    rcases u with x' | y'
    · exact False.elim hadj
    · exact ⟨y', hadj⟩

theorem exists_adj_left {X Y : Type*} [Nonempty X] {G : ColoredBipartiteGraph X Y}
    (hconn : G.toSimpleGraph.Connected) (y : Y) : ∃ x : X, G.Adj x y := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨w⟩ := hconn.preconnected (Sum.inr y) (Sum.inl x₀)
  cases w with
  | @cons _ u _ hadj _ =>
    rcases u with x' | y'
    · exact ⟨x', hadj⟩
    · exact False.elim hadj

theorem not_connected_of_split {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    {A : Set X} {B : Set Y} (hne1 : A.Nonempty ∨ B.Nonempty)
    (hne2 : Aᶜ.Nonempty ∨ Bᶜ.Nonempty)
    (h1 : ∀ x ∈ A, ∀ y ∈ Bᶜ, ¬G.Adj x y) (h2 : ∀ x ∈ Aᶜ, ∀ y ∈ B, ¬G.Adj x y) :
    ¬G.toSimpleGraph.Connected := by
  intro hconn
  let in1 : X ⊕ Y → Prop := fun u ↦ match u with | Sum.inl x => x ∈ A | Sum.inr y => y ∈ B
  have hv1 : ∃ u : X ⊕ Y, in1 u := by
    rcases hne1 with ⟨x, hx⟩ | ⟨y, hy⟩
    · exact ⟨Sum.inl x, hx⟩
    · exact ⟨Sum.inr y, hy⟩
  have hv2 : ∃ v : X ⊕ Y, ¬in1 v := by
    rcases hne2 with ⟨x, hx⟩ | ⟨y, hy⟩
    · exact ⟨Sum.inl x, hx⟩
    · exact ⟨Sum.inr y, hy⟩
  obtain ⟨u, hu⟩ := hv1
  obtain ⟨v, hv⟩ := hv2
  obtain ⟨w⟩ := hconn.preconnected u v
  have hstay : ∀ {p q : X ⊕ Y}, G.toSimpleGraph.Walk p q → in1 p → in1 q := by
    intro p q walk
    induction walk with
    | nil => exact id
    | @cons p r q hpr _ ih =>
      intro hp; refine ih ?_
      rcases p with x | y <;> rcases r with x' | y'
      · exact False.elim hpr
      · by_contra hy'; exact h1 x hp y' hy' hpr
      · by_contra hx'; exact h2 x' hx' y hp hpr
      · exact False.elim hpr
  exact hv (hstay w hu)

/-! ### 3. No-Proper-$2K_2$-Module Theorem -/

private lemma isBipartiteModule_partition {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    {HX : Set X} {HY : Set Y} (hmod : G.IsBipartiteModule HX HY) :
    (∀ x : X, x ∈ HX ∨ x ∈ ({x | x ∉ HX ∧ ∀ y ∈ HY, ¬G.Adj x y} : Set X) ∨
      x ∈ ({x | x ∉ HX ∧ ∀ y ∈ HY, G.Adj x y} : Set X)) ∧
    (∀ y : Y, y ∈ HY ∨ y ∈ ({y | y ∉ HY ∧ ∀ x ∈ HX, ¬G.Adj x y} : Set Y) ∨
      y ∈ ({y | y ∉ HY ∧ ∀ x ∈ HX, G.Adj x y} : Set Y)) := by
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · by_cases hx : x ∈ HX
    · exact Or.inl hx
    · rcases hmod.1 x hx with hc | he
      · exact Or.inr (Or.inr ⟨hx, hc⟩)
      · exact Or.inr (Or.inl ⟨hx, he⟩)
  · by_cases hy : y ∈ HY
    · exact Or.inl hy
    · rcases hmod.2 y hy with hc | he
      · exact Or.inr (Or.inr ⟨hy, hc⟩)
      · exact Or.inr (Or.inl ⟨hy, he⟩)

/-- Helper for Subcase 2a of the No-Proper-$2K_2$-Module Theorem: no edge `(ex, ey) ∈ EX × EY`
whose right endpoint misses all of `CX` can exist. -/
private lemma no_edge_EE_missing_CX {X Y : Type*} [Finite X] [Finite Y]
    {G : ColoredBipartiteGraph X Y}
    (hfree : ¬HasInducedBipartiteSubgraph subdividedClawS123 G)
    (hprime : G.IsBipPrime)
    {HX : Set X} {HY : Set Y} (hmod : G.IsBipartiteModule HX HY)
    {x0 x1 : X} {y0 y1 : Y}
    (hx0 : x0 ∈ HX) (hx1 : x1 ∈ HX) (hy0 : y0 ∈ HY) (hy1 : y1 ∈ HY)
    (h00 : G.Adj x0 y0) (h01 : ¬G.Adj x0 y1) (h10 : ¬G.Adj x1 y0) (_h11 : G.Adj x1 y1) :
    let EX : Set X := {x | x ∉ HX ∧ ∀ y ∈ HY, ¬G.Adj x y}
    let CX : Set X := {x | x ∉ HX ∧ ∀ y ∈ HY, G.Adj x y}
    let EY : Set Y := {y | y ∉ HY ∧ ∀ x ∈ HX, ¬G.Adj x y}
    ∀ x ∈ EX, ∀ y ∈ EY, G.Adj x y → ∃ cx ∈ CX, G.Adj cx y := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  intro EX CX EY
  let CY : Set Y := {y | y ∉ HY ∧ ∀ x ∈ HX, G.Adj x y}
  have hXpart : ∀ x : X, x ∈ HX ∨ x ∈ EX ∨ x ∈ CX := (isBipartiteModule_partition hmod).1
  have hYpart : ∀ y : Y, y ∈ HY ∨ y ∈ EY ∨ y ∈ CY := (isBipartiteModule_partition hmod).2
  have hF1Y : ∀ {cy : Y}, cy ∈ CY → ∀ {a₁ a₂ : X} (ha₁ : a₁ ∈ EX) (ha₂ : a₂ ∈ EX),
      (G.induce EX EY).toSimpleGraph.Reachable (Sum.inl ⟨a₁, ha₁⟩) (Sum.inl ⟨a₂, ha₂⟩) →
      (G.Adj a₁ cy ↔ G.Adj a₂ cy) := by
    intro cy hcy a₁ a₂ ha₁ ha₂ hr
    let e : (G.induce EX EY).toSimpleGraph ≃g (G.swap.induce EY EX).toSimpleGraph :=
      { toEquiv := Equiv.sumComm _ _
        map_rel_iff' := by
          rintro (u | v) (u' | v') <;> simp }
    have hr' : (G.swap.induce EY EX).toSimpleGraph.Reachable
        (Sum.inr ⟨a₁, ha₁⟩) (Sum.inr ⟨a₂, ha₂⟩) := by obtain ⟨w⟩ := hr; exact ⟨w.map e.toHom⟩
    constructor
    · intro h1; by_contra h2
      obtain ⟨b, hb, u₁, hu₁, u₂, hu₂, hbu₁, hbu₂, hcu₁, hcu₂⟩ :=
        exists_adj_notAdj_pair_of_reachable (G := G.swap) ha₁ ha₂ hr' h1 h2
      exact hfree (hasS123_right (y0 := cy) (y1 := y0) (y2 := b)
        (x0 := x1) (x1 := x0) (x2 := u₁) (x3 := u₂)
        (hcy.2 x1 hx1) (hcy.2 x0 hx0) hcu₁ hcu₂
        h10 h00 (hu₁.2 y0 hy0) (hu₂.2 y0 hy0)
        (hb.2 x1 hx1) (hb.2 x0 hx0) hbu₁ hbu₂)
    · intro h2; by_contra h1
      obtain ⟨b, hb, u₁, hu₁, u₂, hu₂, hbu₁, hbu₂, hcu₁, hcu₂⟩ :=
        exists_adj_notAdj_pair_of_reachable (G := G.swap) ha₂ ha₁ hr'.symm h2 h1
      exact hfree (hasS123_right (y0 := cy) (y1 := y0) (y2 := b)
        (x0 := x1) (x1 := x0) (x2 := u₁) (x3 := u₂)
        (hcy.2 x1 hx1) (hcy.2 x0 hx0) hcu₁ hcu₂
        h10 h00 (hu₁.2 y0 hy0) (hu₂.2 y0 hy0)
        (hb.2 x1 hx1) (hb.2 x0 hx0) hbu₁ hbu₂)
  have hF1X : ∀ {cx : X}, cx ∈ CX → ∀ {e₁ e₂ : Y} (he₁ : e₁ ∈ EY) (he₂ : e₂ ∈ EY),
      (G.induce EX EY).toSimpleGraph.Reachable (Sum.inr ⟨e₁, he₁⟩) (Sum.inr ⟨e₂, he₂⟩) →
      (G.Adj cx e₁ ↔ G.Adj cx e₂) := by
    intro cx hcx e₁ e₂ he₁ he₂ hr
    constructor
    · intro h1; by_contra h2
      obtain ⟨a, ha, b₁, hb₁, b₂, hb₂, hab₁, hab₂, hcb₁, hcb₂⟩ :=
        exists_adj_notAdj_pair_of_reachable he₁ he₂ hr h1 h2
      exact hfree (hasS123_left (x0 := cx) (x1 := x0) (x2 := a)
        (y0 := y1) (y1 := y0) (y2 := b₁) (y3 := b₂)
        (hcx.2 y1 hy1) (hcx.2 y0 hy0) hcb₁ hcb₂
        h01 h00 (hb₁.2 x0 hx0) (hb₂.2 x0 hx0)
        (ha.2 y1 hy1) (ha.2 y0 hy0) hab₁ hab₂)
    · intro h2; by_contra h1
      obtain ⟨a, ha, b₁, hb₁, b₂, hb₂, hab₁, hab₂, hcb₁, hcb₂⟩ :=
        exists_adj_notAdj_pair_of_reachable he₂ he₁ hr.symm h2 h1
      exact hfree (hasS123_left (x0 := cx) (x1 := x0) (x2 := a)
        (y0 := y1) (y1 := y0) (y2 := b₁) (y3 := b₂)
        (hcx.2 y1 hy1) (hcx.2 y0 hy0) hcb₁ hcb₂
        h01 h00 (hb₁.2 x0 hx0) (hb₂.2 x0 hx0)
        (ha.2 y1 hy1) (ha.2 y0 hy0) hab₁ hab₂)
  intro x_init hx_init y_init hy_init hxy_init
  by_contra hnoCX_init
  push Not at hnoCX_init
  let cand : Finset X := Finset.univ.filter fun x ↦
    x ∈ EX ∧ ∃ y ∈ EY, G.Adj x y ∧ ∀ cx ∈ CX, ¬G.Adj cx y
  have hcand_ne : cand.Nonempty :=
    ⟨x_init, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_init, y_init, hy_init, hxy_init,
      hnoCX_init⟩⟩
  let degCY (x : X) : ℕ := (Finset.univ.filter fun cy : Y ↦ cy ∈ CY ∧ G.Adj x cy).card
  obtain ⟨xS, hxS_mem, hxS_min⟩ := cand.exists_min_image degCY hcand_ne
  obtain ⟨hxS_EX, yS, hyS_EY, hxSyS, hyS_noCX⟩ := (Finset.mem_filter.mp hxS_mem).2
  let SY : Set Y := {cy ∈ CY | G.Adj xS cy}
  have hSY_ne : SY.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    -- Component of `xS` in `G[EX, EY]` is disconnected from the rest of `G`
    let A : Set X := {x | ∃ hx : x ∈ EX,
      (G.induce EX EY).toSimpleGraph.Reachable (Sum.inl ⟨xS, hxS_EX⟩) (Sum.inl ⟨x, hx⟩)}
    let B : Set Y := {y | ∃ hy : y ∈ EY,
      (G.induce EX EY).toSimpleGraph.Reachable (Sum.inl ⟨xS, hxS_EX⟩) (Sum.inr ⟨y, hy⟩)}
    refine not_connected_of_split (A := A) (B := B)
      (Or.inl ⟨xS, hxS_EX, SimpleGraph.Reachable.refl _⟩)
      (Or.inl ⟨x0, fun ⟨hx0E, _⟩ ↦ hx0E.1 hx0⟩) ?_ ?_ hprime.1
    · rintro x ⟨hxE, hr⟩ y hyB hxy
      rcases hYpart y with hyH | hyE | hyC
      · exact hxE.2 y hyH hxy
      · exact hyB ⟨hyE, hr.trans (SimpleGraph.Adj.reachable hxy)⟩
      · have h1 : G.Adj xS y := (hF1Y hyC hxS_EX hxE hr).mpr hxy
        have hmem : y ∈ SY := ⟨hyC, h1⟩
        rw [hemp] at hmem; exact hmem
    · rintro x hxA y ⟨hyE, hr⟩ hxy
      rcases hXpart x with hxH | hxE | hxC
      · exact hyE.2 x hxH hxy
      · exact hxA ⟨hxE, hr.trans (SimpleGraph.Adj.reachable hxy)⟩
      · have hr_yS : (G.induce EX EY).toSimpleGraph.Reachable
            (Sum.inr ⟨yS, hyS_EY⟩) (Sum.inr ⟨y, hyE⟩) :=
          (SimpleGraph.Adj.reachable (G := (G.induce EX EY).toSimpleGraph)
            (show (G.induce EX EY).toSimpleGraph.Adj (Sum.inl ⟨xS, hxS_EX⟩) (Sum.inr ⟨yS,
              hyS_EY⟩) from hxSyS)).symm.trans hr
        exact hyS_noCX x hxC ((hF1X hxC hyS_EY hyE hr_yS).mpr hxy)
  -- Every `cy ∈ SY` is complete to `CX`
  have hSY_CX : ∀ cy ∈ SY, ∀ cx ∈ CX, G.Adj cx cy := by
    intro cy hcy cx hcx
    by_contra hnc
    exact hfree (hasS123_right (y0 := cy) (y1 := yS) (y2 := y0)
      (x0 := x1) (x1 := xS) (x2 := x0) (x3 := cx)
      (hcy.1.2 x1 hx1) hcy.2 (hcy.1.2 x0 hx0) hnc
      (hyS_EY.2 x1 hx1) hxSyS (hyS_EY.2 x0 hx0) (hyS_noCX cx hcx)
      h10 (hxS_EX.2 y0 hy0) h00 (hcx.2 y0 hy0))
  let UX : Set X := {x ∈ EX | ∃ cy ∈ SY, ¬G.Adj x cy}
  have hUX_ne : UX.Nonempty := by
    obtain ⟨cy₀, hcy₀⟩ := hSY_ne
    have : Nonempty X := ⟨x0⟩
    obtain ⟨x', hx'⟩ := exists_adj_left hprime.2.1 cy₀
    change ¬G.Adj x' cy₀ at hx'
    rcases hXpart x' with hx'H | hx'E | hx'C
    · exact (hx' (hcy₀.1.2 x' hx'H)).elim
    · exact ⟨x', hx'E, cy₀, hcy₀, hx'⟩
    · exact (hx' (hSY_CX cy₀ hcy₀ x' hx'C)).elim
  -- Every `x' ∈ UX` only has neighbors inside `SY`
  have hUX_no_outside : ∀ x' ∈ UX, ∀ y' ∈ SYᶜ, ¬G.Adj x' y' := by
    intro x' ⟨hx'E, cy₀, hcy₀, hnx'c⟩ y' hy'nS hx'y'
    have hnx'yS : ¬G.Adj x' yS := by
      intro hx'yS
      have hr : (G.induce EX EY).toSimpleGraph.Reachable
          (Sum.inl ⟨xS, hxS_EX⟩) (Sum.inl ⟨x', hx'E⟩) :=
        (SimpleGraph.Adj.reachable (G := (G.induce EX EY).toSimpleGraph)
          (show (G.induce EX EY).toSimpleGraph.Adj (Sum.inl ⟨xS, hxS_EX⟩) (Sum.inr ⟨yS,
            hyS_EY⟩) from hxSyS)).trans
          (SimpleGraph.Adj.reachable (G := (G.induce EX EY).toSimpleGraph)
            (show (G.induce EX EY).toSimpleGraph.Adj (Sum.inl ⟨x', hx'E⟩) (Sum.inr ⟨yS,
              hyS_EY⟩) from hx'yS)).symm
      exact hnx'c ((hF1Y hcy₀.1 hxS_EX hx'E hr).mp hcy₀.2)
    rcases hYpart y' with hy'H | hy'E | hy'C
    · exact hx'E.2 y' hy'H hx'y'
    · -- `y' ∈ EY`: `y'` has no neighbor in `CX`, so `x' ∈ cand` with strictly smaller `degCY`
      have hnxSy' : ¬G.Adj xS y' := by
        intro hxSy'
        have hr : (G.induce EX EY).toSimpleGraph.Reachable
            (Sum.inl ⟨xS, hxS_EX⟩) (Sum.inl ⟨x', hx'E⟩) :=
          (SimpleGraph.Adj.reachable (G := (G.induce EX EY).toSimpleGraph)
            (show (G.induce EX EY).toSimpleGraph.Adj (Sum.inl ⟨xS, hxS_EX⟩) (Sum.inr ⟨y',
              hy'E⟩) from hxSy')).trans
            (SimpleGraph.Adj.reachable (G := (G.induce EX EY).toSimpleGraph)
              (show (G.induce EX EY).toSimpleGraph.Adj (Sum.inl ⟨x', hx'E⟩) (Sum.inr ⟨y',
                hy'E⟩) from hx'y')).symm
        exact hnx'c ((hF1Y hcy₀.1 hxS_EX hx'E hr).mp hcy₀.2)
      have hy'_noCX : ∀ cx ∈ CX, ¬G.Adj cx y' := by
        intro cx hcx hcxy'
        exact hfree (hasS123_right (y0 := cy₀) (y1 := yS) (y2 := y')
          (x0 := x0) (x1 := xS) (x2 := cx) (x3 := x')
          (hcy₀.1.2 x0 hx0) hcy₀.2 (hSY_CX cy₀ hcy₀ cx hcx) hnx'c
          (hyS_EY.2 x0 hx0) hxSyS (hyS_noCX cx hcx) hnx'yS
          (hy'E.2 x0 hx0) hnxSy' hcxy' hx'y')
      have hx'_cand : x' ∈ cand :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'E, y', hy'E, hx'y', hy'_noCX⟩
      have hlt : degCY x' < degCY xS := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun cy hcy ↦ ?_, fun heq ↦ ?_⟩
        · obtain ⟨hcyC, hx'cy⟩ := (Finset.mem_filter.mp hcy).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcyC, ?_⟩
          by_contra hnxScy
          exact hfree (hasS123_left (x0 := x0) (x1 := x') (x2 := xS)
            (y0 := y0) (y1 := cy) (y2 := cy₀) (y3 := yS)
            h00 (hcyC.2 x0 hx0) (hcy₀.1.2 x0 hx0) (hyS_EY.2 x0 hx0)
            (hx'E.2 y0 hy0) hx'cy hnx'c hnx'yS
            (hxS_EX.2 y0 hy0) hnxScy hcy₀.2 hxSyS)
        · have hmem : cy₀ ∈ Finset.univ.filter (fun cy : Y ↦ cy ∈ CY ∧ G.Adj xS cy) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy₀.1, hcy₀.2⟩
          rw [← heq] at hmem
          exact hnx'c (Finset.mem_filter.mp hmem).2.2
      exact absurd (hxS_min x' hx'_cand) (not_le_of_gt hlt)
    · -- `y' ∈ CY`: by `hF3Y`, `xS` must hit `y'`, contradicting `y' ∉ SY`
      refine hy'nS ⟨hy'C, ?_⟩
      by_contra hnxSy'
      exact hfree (hasS123_left (x0 := x0) (x1 := x') (x2 := xS)
        (y0 := y0) (y1 := y') (y2 := cy₀) (y3 := yS)
        h00 (hy'C.2 x0 hx0) (hcy₀.1.2 x0 hx0) (hyS_EY.2 x0 hx0)
        (hx'E.2 y0 hy0) hx'y' hnx'c hnx'yS
        (hxS_EX.2 y0 hy0) hnxSy' hcy₀.2 hxSyS)
  -- Now `(UXᶜ, SYᶜ)` is a bipartite 1-join!
  refine hprime.2.2.2 ⟨UXᶜ, SYᶜ, ?_, ?_, ?_, ?_⟩
  · have h1 : 1 ≤ UXᶜ.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x0, fun h ↦ h.1.1 hx0⟩
    have h2 : 1 ≤ SYᶜ.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨y0, fun h ↦ h.1.1 hy0⟩
    omega
  · rw [compl_compl, compl_compl]
    have h1 : 1 ≤ UX.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hUX_ne
    have h2 : 1 ≤ SY.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hSY_ne
    omega
  · intro x hx y hy; rw [compl_compl] at hy
    rcases hXpart x with hxH | hxE | hxC
    · exact hy.1.2 x hxH
    · by_contra hnx; exact hx ⟨hxE, y, hy, hnx⟩
    · exact hSY_CX y hy x hxC
  · intro x hx y hy; rw [compl_compl] at hx
    exact hUX_no_outside x hx y hy

/-- No edge in `EX × EY` can exist for a $2K_2$-module in a bipartite-prime
$S_{1,2,3}$-free graph. -/
private lemma no_edge_EE_of_module_has2K2 {X Y : Type*} [Finite X] [Finite Y]
    {G : ColoredBipartiteGraph X Y}
    (hfree : ¬HasInducedBipartiteSubgraph subdividedClawS123 G)
    (hprime : G.IsBipPrime)
    {HX : Set X} {HY : Set Y} (hmod : G.IsBipartiteModule HX HY)
    {x0 x1 : X} {y0 y1 : Y}
    (hx0 : x0 ∈ HX) (hx1 : x1 ∈ HX) (hy0 : y0 ∈ HY) (hy1 : y1 ∈ HY)
    (h00 : G.Adj x0 y0) (h01 : ¬G.Adj x0 y1) (h10 : ¬G.Adj x1 y0) (h11 : G.Adj x1 y1) :
    ∀ x ∉ HX, (∀ y ∈ HY, ¬G.Adj x y) →
      ∀ y ∉ HY, (∀ x' ∈ HX, ¬G.Adj x' y) → ¬G.Adj x y := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  let EX : Set X := {x | x ∉ HX ∧ ∀ y ∈ HY, ¬G.Adj x y}
  let CX : Set X := {x | x ∉ HX ∧ ∀ y ∈ HY, G.Adj x y}
  let EY : Set Y := {y | y ∉ HY ∧ ∀ x ∈ HX, ¬G.Adj x y}
  let CY : Set Y := {y | y ∉ HY ∧ ∀ x ∈ HX, G.Adj x y}
  have hXpart : ∀ x : X, x ∈ HX ∨ x ∈ EX ∨ x ∈ CX := (isBipartiteModule_partition hmod).1
  have hYpart : ∀ y : Y, y ∈ HY ∨ y ∈ EY ∨ y ∈ CY := (isBipartiteModule_partition hmod).2
  have hF2 : ∀ {ex : X} {ey : Y} {cx : X} {cy : Y},
      ex ∈ EX → ey ∈ EY → cx ∈ CX → cy ∈ CY → G.Adj ex ey → ¬G.Adj cx cy →
      (G.Adj cx ey ↔ G.Adj ex cy) := by
    intro ex ey cx cy hex hey hcx hcy hexy hnc
    constructor
    · intro hce; by_contra hnec
      exact hfree (hasS123_left (x0 := cx) (x1 := ex) (x2 := x0)
        (y0 := y1) (y1 := ey) (y2 := y0) (y3 := cy)
        (hcx.2 y1 hy1) hce (hcx.2 y0 hy0) hnc
        (hex.2 y1 hy1) hexy (hex.2 y0 hy0) hnec
        h01 (hey.2 x0 hx0) h00 (hcy.2 x0 hx0))
    · intro hec; by_contra hnce
      exact hfree (hasS123_right (y0 := cy) (y1 := ey) (y2 := y0)
        (x0 := x1) (x1 := ex) (x2 := x0) (x3 := cx)
        (hcy.2 x1 hx1) hec (hcy.2 x0 hx0) hnc
        (hey.2 x1 hx1) hexy (hey.2 x0 hx0) hnce
        h10 (hex.2 y0 hy0) h00 (hcx.2 y0 hy0))
  have hF3X : ∀ {c₁ c₂ a₁ : X} {e₁ e₂ : Y},
      c₁ ∈ CX → c₂ ∈ CX → a₁ ∈ EX → e₁ ∈ EY → e₂ ∈ EY →
      G.Adj a₁ e₁ → ¬G.Adj a₁ e₂ → G.Adj c₁ e₁ → ¬G.Adj c₁ e₂ → G.Adj c₂ e₂ → G.Adj c₂ e₁ := by
    intro c₁ c₂ a₁ e₁ e₂ hc₁ hc₂ ha₁ he₁ he₂ hae₁ hnae₂ hc₁e₁ hnc₁e₂ hc₂e₂
    by_contra hnc₂e₁
    exact hfree (hasS123_right (y0 := y0) (y1 := e₂) (y2 := e₁)
      (x0 := x0) (x1 := c₂) (x2 := c₁) (x3 := a₁)
      h00 (hc₂.2 y0 hy0) (hc₁.2 y0 hy0) (ha₁.2 y0 hy0)
      (he₂.2 x0 hx0) hc₂e₂ hnc₁e₂ hnae₂
      (he₁.2 x0 hx0) hnc₂e₁ hc₁e₁ hae₁)
  have hF3Y : ∀ {c₁ c₂ b₁ : Y} {a₁ a₂ : X},
      c₁ ∈ CY → c₂ ∈ CY → b₁ ∈ EY → a₁ ∈ EX → a₂ ∈ EX →
      G.Adj a₁ b₁ → ¬G.Adj a₂ b₁ → G.Adj a₁ c₁ → ¬G.Adj a₂ c₁ → G.Adj a₂ c₂ → G.Adj a₁ c₂ := by
    intro c₁ c₂ b₁ a₁ a₂ hc₁ hc₂ hb₁ ha₁ ha₂ hab₁ hna₂b hc₁a₁ hnc₁a₂ hc₂a₂
    by_contra hnc₂a₁
    exact hfree (hasS123_left (x0 := x0) (x1 := a₂) (x2 := a₁)
      (y0 := y0) (y1 := c₂) (y2 := c₁) (y3 := b₁)
      h00 (hc₂.2 x0 hx0) (hc₁.2 x0 hx0) (hb₁.2 x0 hx0)
      (ha₂.2 y0 hy0) hc₂a₂ hnc₁a₂ hna₂b
      (ha₁.2 y0 hy0) hnc₂a₁ hc₁a₁ hab₁)
  have hF1X : ∀ {cx : X}, cx ∈ CX → ∀ {e₁ e₂ : Y} (he₁ : e₁ ∈ EY) (he₂ : e₂ ∈ EY),
      (G.induce EX EY).toSimpleGraph.Reachable (Sum.inr ⟨e₁, he₁⟩) (Sum.inr ⟨e₂, he₂⟩) →
      (G.Adj cx e₁ ↔ G.Adj cx e₂) := by
    intro cx hcx e₁ e₂ he₁ he₂ hr
    constructor
    · intro h1; by_contra h2
      obtain ⟨a, ha, b₁, hb₁, b₂, hb₂, hab₁, hab₂, hcb₁, hcb₂⟩ :=
        exists_adj_notAdj_pair_of_reachable he₁ he₂ hr h1 h2
      exact hfree (hasS123_left (x0 := cx) (x1 := x0) (x2 := a)
        (y0 := y1) (y1 := y0) (y2 := b₁) (y3 := b₂)
        (hcx.2 y1 hy1) (hcx.2 y0 hy0) hcb₁ hcb₂
        h01 h00 (hb₁.2 x0 hx0) (hb₂.2 x0 hx0)
        (ha.2 y1 hy1) (ha.2 y0 hy0) hab₁ hab₂)
    · intro h2; by_contra h1
      obtain ⟨a, ha, b₁, hb₁, b₂, hb₂, hab₁, hab₂, hcb₁, hcb₂⟩ :=
        exists_adj_notAdj_pair_of_reachable he₂ he₁ hr.symm h2 h1
      exact hfree (hasS123_left (x0 := cx) (x1 := x0) (x2 := a)
        (y0 := y1) (y1 := y0) (y2 := b₁) (y3 := b₂)
        (hcx.2 y1 hy1) (hcx.2 y0 hy0) hcb₁ hcb₂
        h01 h00 (hb₁.2 x0 hx0) (hb₂.2 x0 hx0)
        (ha.2 y1 hy1) (ha.2 y0 hy0) hab₁ hab₂)
  have hF1Y : ∀ {cy : Y}, cy ∈ CY → ∀ {a₁ a₂ : X} (ha₁ : a₁ ∈ EX) (ha₂ : a₂ ∈ EX),
      (G.induce EX EY).toSimpleGraph.Reachable (Sum.inl ⟨a₁, ha₁⟩) (Sum.inl ⟨a₂, ha₂⟩) →
      (G.Adj a₁ cy ↔ G.Adj a₂ cy) := by
    intro cy hcy a₁ a₂ ha₁ ha₂ hr
    let e : (G.induce EX EY).toSimpleGraph ≃g (G.swap.induce EY EX).toSimpleGraph :=
      { toEquiv := Equiv.sumComm _ _
        map_rel_iff' := by
          rintro (u | v) (u' | v') <;> simp }
    have hr' : (G.swap.induce EY EX).toSimpleGraph.Reachable
        (Sum.inr ⟨a₁, ha₁⟩) (Sum.inr ⟨a₂, ha₂⟩) := by obtain ⟨w⟩ := hr; exact ⟨w.map e.toHom⟩
    constructor
    · intro h1; by_contra h2
      obtain ⟨b, hb, u₁, hu₁, u₂, hu₂, hbu₁, hbu₂, hcu₁, hcu₂⟩ :=
        exists_adj_notAdj_pair_of_reachable (G := G.swap) ha₁ ha₂ hr' h1 h2
      exact hfree (hasS123_right (y0 := cy) (y1 := y0) (y2 := b)
        (x0 := x1) (x1 := x0) (x2 := u₁) (x3 := u₂)
        (hcy.2 x1 hx1) (hcy.2 x0 hx0) hcu₁ hcu₂
        h10 h00 (hu₁.2 y0 hy0) (hu₂.2 y0 hy0)
        (hb.2 x1 hx1) (hb.2 x0 hx0) hbu₁ hbu₂)
    · intro h2; by_contra h1
      obtain ⟨b, hb, u₁, hu₁, u₂, hu₂, hbu₁, hbu₂, hcu₁, hcu₂⟩ :=
        exists_adj_notAdj_pair_of_reachable (G := G.swap) ha₂ ha₁ hr'.symm h2 h1
      exact hfree (hasS123_right (y0 := cy) (y1 := y0) (y2 := b)
        (x0 := x1) (x1 := x0) (x2 := u₁) (x3 := u₂)
        (hcy.2 x1 hx1) (hcy.2 x0 hx0) hcu₁ hcu₂
        h10 h00 (hu₁.2 y0 hy0) (hu₂.2 y0 hy0)
        (hb.2 x1 hx1) (hb.2 x0 hx0) hbu₁ hbu₂)
  -- Symmetric Fact 1 in `G.bipCompl`: every `ey ∈ EY` is complete/empty to each `bipCompl[CX, CY]`
  -- component
  have hF1X_bc : ∀ {ey : Y}, ey ∈ EY → ∀ {c₁ c₂ : X} (hc₁ : c₁ ∈ CX) (hc₂ : c₂ ∈ CX),
      (G.bipCompl.induce CX CY).toSimpleGraph.Reachable (Sum.inl ⟨c₁, hc₁⟩) (Sum.inl ⟨c₂, hc₂⟩) →
      (G.Adj c₁ ey ↔ G.Adj c₂ ey) := by
    intro ey hey c₁ c₂ hc₁ hc₂ hr
    let e : (G.bipCompl.induce CX CY).toSimpleGraph ≃g
        (G.bipCompl.swap.induce CY CX).toSimpleGraph :=
      { toEquiv := Equiv.sumComm _ _
        map_rel_iff' := by
          rintro (u | v) (u' | v') <;> simp }
    have hr' : (G.bipCompl.swap.induce CY CX).toSimpleGraph.Reachable
        (Sum.inr ⟨c₁, hc₁⟩) (Sum.inr ⟨c₂, hc₂⟩) := by obtain ⟨w⟩ := hr; exact ⟨w.map e.toHom⟩
    have hfree_bc : ¬HasInducedBipartiteSubgraph subdividedClawS123 G.bipCompl :=
      not_hasS123_bipCompl hfree
    constructor
    · intro h1; by_contra h2
      obtain ⟨d, hd, u₁, hu₁, u₂, hu₂, hdu₁, hdu₂, hcu₁, hcu₂⟩ :=
        exists_adj_notAdj_pair_of_reachable (G := G.bipCompl.swap) hc₂ hc₁ hr'.symm h2
          (not_not.mpr h1)
      exact hfree_bc (hasS123_right (G := G.bipCompl) (y0 := ey) (y1 := y0) (y2 := d)
        (x0 := x0) (x1 := x1) (x2 := u₁) (x3 := u₂)
        (hey.2 x0 hx0) (hey.2 x1 hx1) hcu₁ hcu₂
        (not_not.mpr h00) h10 (not_not.mpr (hu₁.2 y0 hy0)) (not_not.mpr (hu₂.2 y0 hy0))
        (not_not.mpr (hd.2 x0 hx0)) (not_not.mpr (hd.2 x1 hx1)) hdu₁ hdu₂)
    · intro h2; by_contra h1
      obtain ⟨d, hd, u₁, hu₁, u₂, hu₂, hdu₁, hdu₂, hcu₁, hcu₂⟩ :=
        exists_adj_notAdj_pair_of_reachable (G := G.bipCompl.swap) hc₁ hc₂ hr' h1
          (not_not.mpr h2)
      exact hfree_bc (hasS123_right (G := G.bipCompl) (y0 := ey) (y1 := y0) (y2 := d)
        (x0 := x0) (x1 := x1) (x2 := u₁) (x3 := u₂)
        (hey.2 x0 hx0) (hey.2 x1 hx1) hcu₁ hcu₂
        (not_not.mpr h00) h10 (not_not.mpr (hu₁.2 y0 hy0)) (not_not.mpr (hu₂.2 y0 hy0))
        (not_not.mpr (hd.2 x0 hx0)) (not_not.mpr (hd.2 x1 hx1)) hdu₁ hdu₂)
  have hF1Y_bc : ∀ {ex : X}, ex ∈ EX → ∀ {d₁ d₂ : Y} (hd₁ : d₁ ∈ CY) (hd₂ : d₂ ∈ CY),
      (G.bipCompl.induce CX CY).toSimpleGraph.Reachable (Sum.inr ⟨d₁, hd₁⟩) (Sum.inr ⟨d₂, hd₂⟩) →
      (G.Adj ex d₁ ↔ G.Adj ex d₂) := by
    intro ex hex d₁ d₂ hd₁ hd₂ hr
    have hfree_bc : ¬HasInducedBipartiteSubgraph subdividedClawS123 G.bipCompl :=
      not_hasS123_bipCompl hfree
    constructor
    · intro h1; by_contra h2
      obtain ⟨a, ha, b₁, hb₁, b₂, hb₂, hab₁, hab₂, hcb₁, hcb₂⟩ :=
        exists_adj_notAdj_pair_of_reachable (G := G.bipCompl) hd₂ hd₁ hr.symm h2 (not_not.mpr h1)
      exact hfree_bc (hasS123_left (G := G.bipCompl) (x0 := ex) (x1 := x1) (x2 := a)
        (y0 := y1) (y1 := y0) (y2 := b₁) (y3 := b₂)
        (hex.2 y1 hy1) (hex.2 y0 hy0) hcb₁ hcb₂
        (not_not.mpr h11) h10 (not_not.mpr (hb₁.2 x1 hx1)) (not_not.mpr (hb₂.2 x1 hx1))
        (not_not.mpr (ha.2 y1 hy1)) (not_not.mpr (ha.2 y0 hy0)) hab₁ hab₂)
    · intro h2; by_contra h1
      obtain ⟨a, ha, b₁, hb₁, b₂, hb₂, hab₁, hab₂, hcb₁, hcb₂⟩ :=
        exists_adj_notAdj_pair_of_reachable (G := G.bipCompl) hd₁ hd₂ hr h1 (not_not.mpr h2)
      exact hfree_bc (hasS123_left (G := G.bipCompl) (x0 := ex) (x1 := x1) (x2 := a)
        (y0 := y1) (y1 := y0) (y2 := b₁) (y3 := b₂)
        (hex.2 y1 hy1) (hex.2 y0 hy0) hcb₁ hcb₂
        (not_not.mpr h11) h10 (not_not.mpr (hb₁.2 x1 hx1)) (not_not.mpr (hb₂.2 x1 hx1))
        (not_not.mpr (ha.2 y1 hy1)) (not_not.mpr (ha.2 y0 hy0)) hab₁ hab₂)
  intro ex₀ hex₀_nh hex₀_e ey₀ hey₀_nh hey₀_e hxy₀
  let EYp : Set Y := {y ∈ EY | ∃ x ∈ EX, G.Adj x y}
  let EXp : Set X := {x ∈ EX | ∃ y ∈ EY, G.Adj x y}
  let EY0 : Set Y := {y ∈ EY | ∀ x ∈ EX, ¬G.Adj x y}
  let EX0 : Set X := {x ∈ EX | ∀ y ∈ EY, ¬G.Adj x y}
  have hEYp_hit : ∀ y ∈ EYp, ∃ cx ∈ CX, G.Adj cx y := fun y ⟨hyE, x, hxE, hxy⟩ ↦
    no_edge_EE_missing_CX hfree hprime hmod hx0 hx1 hy0 hy1 h00 h01 h10 h11 x hxE y hyE hxy
  have hEXp_hit : ∀ x ∈ EXp, ∃ cy ∈ CY, G.Adj x cy := fun x ⟨hxE, y, hyE, hxy⟩ ↦
    no_edge_EE_missing_CX (G := G.swap) (not_hasS123_swap hfree) hprime.swap
      ⟨hmod.2, hmod.1⟩ hy0 hy1 hx0 hx1 h00 h10 h01 h11 y hyE x hxE hxy
  -- Nesting gives nonempty `MX ⊆ CX` complete to `EYp`, and `MY ⊆ CY` complete to `EXp`
  let MX : Set X := {cx ∈ CX | ∀ y ∈ EYp, G.Adj cx y}
  let MY : Set Y := {cy ∈ CY | ∀ x ∈ EXp, G.Adj x cy}
  have hMX_ne : MX.Nonempty := by
    obtain ⟨cx₀, hcx₀, _⟩ := hEYp_hit ey₀ ⟨⟨hey₀_nh, hey₀_e⟩, ex₀, ⟨hex₀_nh, hex₀_e⟩, hxy₀⟩
    let CXf : Finset X := Finset.univ.filter (· ∈ CX)
    let degEYp (c : X) : ℕ := (Finset.univ.filter fun y : Y ↦ y ∈ EYp ∧ G.Adj c y).card
    obtain ⟨cM, hcM_f, hcM_max⟩ := CXf.exists_max_image degEYp
      ⟨cx₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcx₀⟩⟩
    have hcM : cM ∈ CX := (Finset.mem_filter.mp hcM_f).2
    refine ⟨cM, hcM, fun y hy ↦ ?_⟩
    by_contra hncMy
    obtain ⟨c2, hc2, hc2y⟩ := hEYp_hit y hy
    have hsub : ∀ y' ∈ EYp, G.Adj cM y' → G.Adj c2 y' := by
      intro y' hy' hcMy'
      obtain ⟨a₁, ha₁, ha₁y'⟩ := hy'.2
      have hna₁y : ¬G.Adj a₁ y := by
        intro ha₁y
        have hr : (G.induce EX EY).toSimpleGraph.Reachable
            (Sum.inr ⟨y', hy'.1⟩) (Sum.inr ⟨y, hy.1⟩) :=
          (SimpleGraph.Adj.reachable (G := (G.induce EX EY).toSimpleGraph)
            (show (G.induce EX EY).toSimpleGraph.Adj (Sum.inl ⟨a₁, ha₁⟩) (Sum.inr ⟨y',
              hy'.1⟩) from ha₁y')).symm.trans
            (SimpleGraph.Adj.reachable (G := (G.induce EX EY).toSimpleGraph)
              (show (G.induce EX EY).toSimpleGraph.Adj (Sum.inl ⟨a₁, ha₁⟩) (Sum.inr ⟨y,
                hy.1⟩) from ha₁y))
        exact hncMy ((hF1X hcM hy'.1 hy.1 hr).mp hcMy')
      exact hF3X hcM hc2 ha₁ hy'.1 hy.1 ha₁y' hna₁y hcMy' hncMy hc2y
    have hlt : degEYp cM < degEYp c2 := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun y' hy' ↦ ?_, fun heq ↦ ?_⟩
      · obtain ⟨hy'p, hcMy'⟩ := (Finset.mem_filter.mp hy').2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'p, hsub y' hy'p hcMy'⟩
      · have hmem : y ∈ Finset.univ.filter (fun z : Y ↦ z ∈ EYp ∧ G.Adj c2 z) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hc2y⟩
        rw [← heq] at hmem
        exact hncMy (Finset.mem_filter.mp hmem).2.2
    exact absurd (hcM_max c2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩)) (not_le_of_gt hlt)
  have hMY_ne : MY.Nonempty := by
    obtain ⟨cy₀, hcy₀, _⟩ := hEXp_hit ex₀ ⟨⟨hex₀_nh, hex₀_e⟩, ey₀, ⟨hey₀_nh, hey₀_e⟩, hxy₀⟩
    let CYf : Finset Y := Finset.univ.filter (· ∈ CY)
    let degEXp (c : Y) : ℕ := (Finset.univ.filter fun x : X ↦ x ∈ EXp ∧ G.Adj x c).card
    obtain ⟨cM, hcM_f, hcM_max⟩ := CYf.exists_max_image degEXp
      ⟨cy₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy₀⟩⟩
    have hcM : cM ∈ CY := (Finset.mem_filter.mp hcM_f).2
    refine ⟨cM, hcM, fun x hx ↦ ?_⟩
    by_contra hncMx
    obtain ⟨c2, hc2, hc2x⟩ := hEXp_hit x hx
    have hsub : ∀ x' ∈ EXp, G.Adj x' cM → G.Adj x' c2 := by
      intro x' hx' hcMx'
      obtain ⟨b₁, hb₁, hb₁x'⟩ := hx'.2
      have hnb₁x : ¬G.Adj x b₁ := by
        intro hxb₁
        have hr : (G.induce EX EY).toSimpleGraph.Reachable
            (Sum.inl ⟨x', hx'.1⟩) (Sum.inl ⟨x, hx.1⟩) :=
          (SimpleGraph.Adj.reachable (G := (G.induce EX EY).toSimpleGraph)
            (show (G.induce EX EY).toSimpleGraph.Adj (Sum.inl ⟨x', hx'.1⟩) (Sum.inr ⟨b₁,
              hb₁⟩) from hb₁x')).trans
            (SimpleGraph.Adj.reachable (G := (G.induce EX EY).toSimpleGraph)
              (show (G.induce EX EY).toSimpleGraph.Adj (Sum.inl ⟨x, hx.1⟩) (Sum.inr ⟨b₁,
                hb₁⟩) from hxb₁)).symm
        exact hncMx ((hF1Y hcM hx'.1 hx.1 hr).mp hcMx')
      exact hF3Y hcM hc2 hb₁ hx'.1 hx.1 hb₁x' hnb₁x hcMx' hncMx hc2x
    have hlt : degEXp cM < degEXp c2 := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x' hx' ↦ ?_, fun heq ↦ ?_⟩
      · obtain ⟨hx'p, hcMx'⟩ := (Finset.mem_filter.mp hx').2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'p, hsub x' hx'p hcMx'⟩
      · have hmem : x ∈ Finset.univ.filter (fun z : X ↦ z ∈ EXp ∧ G.Adj z c2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hc2x⟩
        rw [← heq] at hmem
        exact hncMx (Finset.mem_filter.mp hmem).2.2
    exact absurd (hcM_max c2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩)) (not_le_of_gt hlt)
  -- Vertices in `CX \ MX` miss every `y ∈ EY0` missed by some `cx ∈ MX`
  have hCX_miss_EY0 : ∀ cx ∈ MX, ∀ cx' ∈ CX, cx' ∉ MX → ∀ y ∈ EY0, ¬G.Adj cx y → ¬G.Adj cx' y := by
    intro cx hcx cx' hcx' hcx'nM y hy hncy hc'y
    have hex : ∃ e₁ ∈ EYp, ¬G.Adj cx' e₁ := by
      by_contra h; push Not at h; exact hcx'nM ⟨hcx', h⟩
    obtain ⟨e₁, he₁, hnc'e₁⟩ := hex
    obtain ⟨a₁, ha₁, ha₁e₁⟩ := he₁.2
    exact hnc'e₁ (hF3X hcx.1 hcx' ha₁ he₁.1 hy.1 ha₁e₁ (hy.2 a₁ ha₁) (hcx.2 e₁ he₁) hncy hc'y)
  have hCY_miss_EX0 : ∀ cy ∈ MY, ∀ cy' ∈ CY, cy' ∉ MY → ∀ x ∈ EX0, ¬G.Adj x cy → ¬G.Adj x cy' := by
    intro cy hcy cy' hcy' hcy'nM x hx hncx hxc'
    have hex : ∃ a₁ ∈ EXp, ¬G.Adj a₁ cy' := by
      by_contra h; push Not at h; exact hcy'nM ⟨hcy', h⟩
    obtain ⟨a₁, ha₁, hnc'a₁⟩ := hex
    obtain ⟨b₁, hb₁, ha₁b₁⟩ := ha₁.2
    exact hnc'a₁ (hF3Y hcy.1 hcy' hb₁ ha₁.1 hx.1 ha₁b₁ (hx.2 b₁ hb₁) (hcy.2 a₁ ha₁) hncx hxc')
  -- Subcase 2b-i: `MX × CY` is complete
  by_cases hMX_CY : ∀ cx ∈ MX, ∀ cy ∈ CY, G.Adj cx cy
  · let UY : Set Y := {y ∈ EY0 | ∃ cx ∈ MX, ¬G.Adj cx y}
    have hUY_ne : UY.Nonempty := by
      obtain ⟨cxStar, hcxStar⟩ := hMX_ne
      have : Nonempty Y := ⟨y0⟩
      obtain ⟨yStar, hyStar⟩ := exists_adj_right hprime.2.1 cxStar
      change ¬G.Adj cxStar yStar at hyStar
      rcases hYpart yStar with hyH | hyE | hyC
      · exact (hyStar (hcxStar.1.2 yStar hyH)).elim
      · by_cases hy' : ∃ x ∈ EX, G.Adj x yStar
        · exact (hyStar (hcxStar.2 yStar ⟨hyE, hy'⟩)).elim
        · push Not at hy'; exact ⟨yStar, ⟨hyE, hy'⟩, cxStar, hcxStar, hyStar⟩
      · exact (hyStar (hMX_CY cxStar hcxStar yStar hyC)).elim
    refine hprime.2.2.2 ⟨MX, UY, ?_, ?_, ?_, ?_⟩
    · have h1 : 1 ≤ MX.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hMX_ne
      have h2 : 1 ≤ UY.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hUY_ne
      omega
    · have h1 : 1 ≤ MXᶜ.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x0, fun h ↦ h.1.1 hx0⟩
      have h2 : 1 ≤ UYᶜ.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨y0, fun h ↦ h.1.1.1 hy0⟩
      omega
    · intro cx hcx y hy
      rcases hYpart y with hyH | hyE | hyC
      · exact hcx.1.2 y hyH
      · by_cases hy' : ∃ x ∈ EX, G.Adj x y
        · exact hcx.2 y ⟨hyE, hy'⟩
        · push Not at hy'; by_contra hnc; exact hy ⟨⟨hyE, hy'⟩, cx, hcx, hnc⟩
      · exact hMX_CY cx hcx y hyC
    · intro x hx y ⟨hy0E, cx, hcx, hncxy⟩
      rcases hXpart x with hxH | hxE | hxC
      · exact hy0E.1.2 x hxH
      · exact hy0E.2 x hxE
      · exact hCX_miss_EY0 cx hcx x hxC hx y hy0E hncxy
  · -- Subcase 2b-ii: there exist `cx ∈ MX, cy ∈ CY` with `¬G.Adj cx cy`
    push Not at hMX_CY
    obtain ⟨cx_w, hcx_w, cy_w, hcy_w, hncw⟩ := hMX_CY
    -- Any non-edge `(cx, cy) ∈ MX × CY` forces `cy ∈ MY`
    have hcy_MY_of_nadj : ∀ {cx : X} {cy : Y}, cx ∈ MX → cy ∈ CY → ¬G.Adj cx cy → cy ∈ MY := by
      intro cx cy hcx hcy hnc
      refine ⟨hcy, fun x ⟨hxE, y, hyE, hxy⟩ ↦ ?_⟩
      exact (hF2 hxE hyE hcx.1 hcy hxy hnc).mp (hcx.2 y ⟨hyE, x, hxE, hxy⟩)
    -- Every `cx ∈ MX, cy ∈ CY` with `¬G.Adj cx cy` has `(ZY cx).Nonempty ∨ (ZX cy).Nonempty`
    let ZY (cx : X) : Set Y := {y ∈ EY0 | ¬G.Adj cx y}
    let ZX (cy : Y) : Set X := {x ∈ EX0 | ¬G.Adj x cy}
    have hZ_ne : ∀ {cx : X} {cy : Y}, cx ∈ MX → cy ∈ CY → ¬G.Adj cx cy →
        (ZY cx).Nonempty ∨ (ZX cy).Nonempty := by
      intro cx cy hcx hcy hnc
      by_contra hboth; push Not at hboth
      have hZY0 : ZY cx = ∅ := hboth.1
      have hZX0 : ZX cy = ∅ := hboth.2
      let P : Set X := {x | ∃ hx : x ∈ CX,
        (G.bipCompl.induce CX CY).toSimpleGraph.Reachable (Sum.inl ⟨cx, hcx.1⟩) (Sum.inl ⟨x, hx⟩)}
      let Q : Set Y := {y | ∃ hy : y ∈ CY,
        (G.bipCompl.induce CX CY).toSimpleGraph.Reachable (Sum.inl ⟨cx, hcx.1⟩) (Sum.inr ⟨y, hy⟩)}
      refine not_connected_of_split (G := G.bipCompl) (A := P) (B := Q)
        (Or.inl ⟨cx, hcx.1, SimpleGraph.Reachable.refl _⟩)
        (Or.inl ⟨x0, fun ⟨hx0C, _⟩ ↦ hx0C.1 hx0⟩) ?_ ?_ hprime.2.1
      · rintro x ⟨hxC, hr⟩ y hyQ hnxy
        change ¬G.Adj x y at hnxy
        rcases hYpart y with hyH | hyE | hyC
        · exact hnxy (hxC.2 y hyH)
        · have hcxy : G.Adj cx y := by
            by_cases hyp : ∃ a ∈ EX, G.Adj a y
            · exact hcx.2 y ⟨hyE, hyp⟩
            · push Not at hyp; by_contra hncx
              have hmem : y ∈ ZY cx := ⟨⟨hyE, hyp⟩, hncx⟩
              rw [hZY0] at hmem; exact hmem
          exact hnxy ((hF1X_bc hyE hcx.1 hxC hr).mp hcxy)
        · exact hyQ ⟨hyC, hr.trans (SimpleGraph.Adj.reachable hnxy)⟩
      · rintro x hxP y ⟨hyC, hr⟩ hnxy
        change ¬G.Adj x y at hnxy
        rcases hXpart x with hxH | hxE | hxC
        · exact hnxy (hyC.2 x hxH)
        · have hcyM : cy ∈ MY := hcy_MY_of_nadj hcx hcy hnc
          have hxcy : G.Adj x cy := by
            by_cases hxp : ∃ b ∈ EY, G.Adj x b
            · exact hcyM.2 x ⟨hxE, hxp⟩
            · push Not at hxp; by_contra hncy
              have hmem : x ∈ ZX cy := ⟨⟨hxE, hxp⟩, hncy⟩
              rw [hZX0] at hmem; exact hmem
          have hr_cy : (G.bipCompl.induce CX CY).toSimpleGraph.Reachable
              (Sum.inr ⟨cy, hcy⟩) (Sum.inr ⟨y, hyC⟩) :=
            (SimpleGraph.Adj.reachable (G := (G.bipCompl.induce CX CY).toSimpleGraph)
              (show (G.bipCompl.induce CX CY).toSimpleGraph.Adj (Sum.inl ⟨cx, hcx.1⟩) (Sum.inr ⟨cy,
                hcy⟩) from hnc)).symm.trans hr
          exact hnxy ((hF1Y_bc hxE hcy hyC hr_cy).mp hxcy)
        · exact hxP ⟨hxC, hr.trans (SimpleGraph.Adj.reachable hnxy)⟩
    -- Key 4-line S123 (`Test 5x6`): if `cx₁ ∈ MX` misses `cy₁ ∈ CY` and `y ∈ EY0`, and `cx₂ ∈ CX`
    -- hits `cy₁` and `y`, then `cx₂` hits every `y' ∈ EY0` hit by `cx₁`
    have hT56X : ∀ {cx₁ cx₂ : X} {cy₁ : Y} {y y' : Y},
        cx₁ ∈ CX → cx₂ ∈ CX → cy₁ ∈ CY → y ∈ EY → y' ∈ EY →
        ¬G.Adj cx₁ cy₁ → G.Adj cx₂ cy₁ → ¬G.Adj cx₁ y → G.Adj cx₂ y → G.Adj cx₁ y' →
          G.Adj cx₂ y' := by
      intro cx₁ cx₂ cy₁ y y' hc1 hc2 hcy1 hy hy' h1c h2c h1y h2y h1y'
      by_contra h2y'
      exact hfree (hasS123_left (x0 := cx₂) (x1 := x0) (x2 := cx₁)
        (y0 := y) (y1 := cy₁) (y2 := y1) (y3 := y')
        h2y h2c (hc2.2 y1 hy1) h2y'
        (hy.2 x0 hx0) (hcy1.2 x0 hx0) h01 (hy'.2 x0 hx0)
        h1y h1c (hc1.2 y1 hy1) h1y')
    have hT56Y : ∀ {cy₁ cy₂ : Y} {cx₁ : X} {x x' : X},
        cy₁ ∈ CY → cy₂ ∈ CY → cx₁ ∈ CX → x ∈ EX → x' ∈ EX →
        ¬G.Adj cx₁ cy₁ → G.Adj cx₁ cy₂ → ¬G.Adj x cy₁ → G.Adj x cy₂ → G.Adj x' cy₁ →
          G.Adj x' cy₂ := by
      intro cy₁ cy₂ cx₁ x x' hc1 hc2 hcx1 hx hx' h1c h2c h1x h2x h1x'
      by_contra h2x'
      exact hfree (hasS123_right (y0 := cy₂) (y1 := y0) (y2 := cy₁)
        (x0 := x) (x1 := cx₁) (x2 := x1) (x3 := x')
        h2x h2c (hc2.2 x1 hx1) h2x'
        (hx.2 y0 hy0) (hcx1.2 y0 hy0) h10 (hx'.2 y0 hy0)
        h1x h1c (hc1.2 x1 hx1) h1x')
    -- Key alternating S123: `cx₁ -/- cy₁, cx₂ -/- cy₂, cx₁ - cy₂, cx₂ - cy₁, cx₁ - y', cx₂ -/- y',
    -- x -/- cy₁, x - cy₂`
    have hTalt : ∀ {cx₁ cx₂ x : X} {cy₁ cy₂ y' : Y},
        cx₁ ∈ CX → cx₂ ∈ CX → x ∈ EX → cy₁ ∈ CY → cy₂ ∈ CY → y' ∈ EY →
        ¬G.Adj x y' → ¬G.Adj cx₁ cy₁ → ¬G.Adj cx₂ cy₂ → G.Adj cx₁ cy₂ → G.Adj cx₂ cy₁ →
        G.Adj cx₁ y' → ¬G.Adj cx₂ y' → ¬G.Adj x cy₁ → ¬G.Adj x cy₂ := by
      intro cx₁ cx₂ x cy₁ cy₂ y' hc1 hc2 hx hd1 hd2 hy' hxy' h11' h22' h12' h21' h1y' h2y' hx1 hx2
      exact hfree (hasS123_left (x0 := cx₁) (x1 := x) (x2 := cx₂)
        (y0 := y') (y1 := cy₂) (y2 := y0) (y3 := cy₁)
        h1y' h12' (hc1.2 y0 hy0) h11'
        hxy' hx2 (hx.2 y0 hy0) hx1
        h2y' h22' (hc2.2 y0 hy0) h21')
    -- Split: does some `(cx, cy) ∈ MX × CY` with `¬G.Adj cx cy` have `ZY cx = ∅`?
    by_cases hZeroY : ∃ cx ∈ MX, ∃ cy ∈ CY, ¬G.Adj cx cy ∧ ZY cx = ∅
    · let candY : Finset Y := Finset.univ.filter fun cy ↦
        cy ∈ CY ∧ ∃ cx ∈ MX, ¬G.Adj cx cy ∧ ZY cx = ∅
      have hcandY_ne : candY.Nonempty := by
        obtain ⟨cx, hcx, cy, hcy, hnc, hz⟩ := hZeroY
        exact ⟨cy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy, cx, hcx, hnc, hz⟩⟩
      let szX (cy : Y) : ℕ := (Finset.univ.filter (· ∈ ZX cy)).card
      obtain ⟨cyS, hcyS_f, hcyS_min⟩ := candY.exists_min_image szX hcandY_ne
      obtain ⟨hcyS_CY, cxS, hcxS_MX, hncS, hZY_cxS⟩ := (Finset.mem_filter.mp hcyS_f).2
      have hcyS_MY : cyS ∈ MY := hcy_MY_of_nadj hcxS_MX hcyS_CY hncS
      have hZX_ne : (ZX cyS).Nonempty := (hZ_ne hcxS_MX hcyS_CY hncS).resolve_left
        (by rw [hZY_cxS]; exact Set.not_nonempty_empty)
      let MY0 : Set Y := {cy ∈ MY | (∀ cx ∈ CX, G.Adj cx cy) ∧ ∃ x ∈ ZX cyS, G.Adj x cy}
      -- No `cy' ∈ CY` with `∃ cx' ∈ CX, ¬G.Adj cx' cy'` can hit `x ∈ ZX cyS`
      have hZX_only_MY0 : ∀ x ∈ ZX cyS, ∀ y ∉ MY0, ¬G.Adj x y := by
        intro x hx y hy hxy
        rcases hYpart y with hyH | hyE | hyC
        · exact hx.1.1.2 y hyH hxy
        · exact hx.1.2 y hyE hxy
        · by_cases hyM : y ∈ MY
          · by_cases hallC : ∀ cx ∈ CX, G.Adj cx y
            · exact hy ⟨hyM, hallC, x, hx, hxy⟩
            · push Not at hallC; obtain ⟨cx', hcx', hnc'⟩ := hallC
              -- Check whether `y` is in the same `bipCompl[CX, CY]` component as `cyS`
              by_cases hreach : (G.bipCompl.induce CX CY).toSimpleGraph.Reachable
                  (Sum.inr ⟨cyS, hcyS_CY⟩) (Sum.inr ⟨y, hyC⟩)
              · exact hx.2 ((hF1Y_bc hx.1.1 hcyS_CY hyC hreach).mpr hxy)
              · -- Different component: `cxS - y` and `cx' - cyS`, and `cx' ∈ MX`!
                have hcxSy : G.Adj cxS y := by
                  by_contra hn; exact hreach
                    ((SimpleGraph.Adj.reachable (G := (G.bipCompl.induce CX CY).toSimpleGraph)
                      (show (G.bipCompl.induce CX CY).toSimpleGraph.Adj (Sum.inl ⟨cxS,
                        hcxS_MX.1⟩) (Sum.inr ⟨cyS,
                        hcyS_CY⟩) from hncS)).symm.trans
                      (SimpleGraph.Adj.reachable (G := (G.bipCompl.induce CX CY).toSimpleGraph)
                        (show (G.bipCompl.induce CX CY).toSimpleGraph.Adj (Sum.inl ⟨cxS,
                          hcxS_MX.1⟩) (Sum.inr ⟨y, hyC⟩) from hn)))
                have hcx'cyS : G.Adj cx' cyS := by
                  by_contra hn; exact hreach
                    ((SimpleGraph.Adj.reachable (G := (G.bipCompl.induce CX CY).toSimpleGraph)
                      (show (G.bipCompl.induce CX CY).toSimpleGraph.Adj (Sum.inl ⟨cx',
                        hcx'⟩) (Sum.inr ⟨cyS,
                        hcyS_CY⟩) from hn)).symm.trans
                      (SimpleGraph.Adj.reachable (G := (G.bipCompl.induce CX CY).toSimpleGraph)
                        (show (G.bipCompl.induce CX CY).toSimpleGraph.Adj (Sum.inl ⟨cx',
                          hcx'⟩) (Sum.inr ⟨y, hyC⟩) from hnc')))
                have hcx'_MX : cx' ∈ MX := by
                  refine ⟨hcx', fun e ⟨heE, a, haE, hae⟩ ↦ ?_⟩
                  exact (hF2 haE heE hcx' hyC hae hnc').mpr (hyM.2 a ⟨haE, e, heE, hae⟩)
                have hZY_cx' : ZY cx' = ∅ := by
                  by_contra hne
                  obtain ⟨y', hy'0, hnc'y'⟩ := Set.nonempty_iff_ne_empty.mpr hne
                  have hcxSy' : G.Adj cxS y' := by
                    by_contra hn; have : y' ∈ ZY cxS := ⟨hy'0, hn⟩; rw [hZY_cxS] at this; exact this
                  exact hTalt hcxS_MX.1 hcx' hx.1.1 hcyS_CY hyC hy'0.1 (hx.1.2 y' hy'0.1)
                    hncS hnc' hcxSy hcx'cyS hcxSy' hnc'y' hx.2 hxy
                -- Now `y ∈ candY`, and by `hT56Y`, `ZX y ⊊ ZX cyS`!
                have hy_cand : y ∈ candY :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyC, cx', hcx'_MX, hnc', hZY_cx'⟩
                have hlt : szX y < szX cyS := by
                  apply Finset.card_lt_card
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨fun x' hx' ↦ ?_, fun heq ↦ ?_⟩
                  · obtain ⟨hx'0, hnx'y⟩ := Finset.mem_filter.mp hx' |>.2
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'0, fun hx'cyS ↦ ?_⟩
                    exact hnx'y
                      (hT56Y hcyS_CY hyC hcxS_MX.1 hx.1.1 hx'0.1 hncS hcxSy hx.2 hxy hx'cyS)
                  · have hmem : x ∈ Finset.univ.filter (· ∈ ZX cyS) :=
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
                    rw [← heq] at hmem
                    exact (Finset.mem_filter.mp hmem).2.2 hxy
                exact absurd (hcyS_min y hy_cand) (not_le_of_gt hlt)
          · exact hCY_miss_EX0 cyS hcyS_MY y hyC hyM x hx.1 hx.2 hxy
      have hMY0_ne : MY0.Nonempty := by
        obtain ⟨x, hx⟩ := hZX_ne
        have : Nonempty Y := ⟨y0⟩
        obtain ⟨y, hxy⟩ := exists_adj_right hprime.1 x
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        exact hZX_only_MY0 x hx y (by rw [hemp]; exact Set.notMem_empty y) hxy
      -- Every `cy'' ∈ MY0` is complete to `(ZX cyS)ᶜ`
      have hMY0_comp : ∀ x ∈ (ZX cyS)ᶜ, ∀ y ∈ MY0, G.Adj x y := by
        intro x hx y ⟨hyM, hallC, x₁, hx₁, hx₁y⟩
        rcases hXpart x with hxH | hxE | hxC
        · exact hyM.1.2 x hxH
        · by_cases hxp : ∃ b ∈ EY, G.Adj x b
          · exact hyM.2 x ⟨hxE, hxp⟩
          · push Not at hxp
            have hxcyS : G.Adj x cyS := by by_contra hn; exact hx ⟨⟨hxE, hxp⟩, hn⟩
            exact hT56Y hcyS_CY hyM.1 hcxS_MX.1 hx₁.1.1 hxE hncS (hallC cxS hcxS_MX.1)
              hx₁.2 hx₁y hxcyS
        · exact hallC x hxC
      refine hprime.2.2.2 ⟨(ZX cyS)ᶜ, MY0ᶜ, ?_, ?_, ?_, ?_⟩
      · have h1 : 1 ≤ (ZX cyS)ᶜ.ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨x0, fun h ↦ h.1.1.1 hx0⟩
        have h2 : 1 ≤ MY0ᶜ.ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨y0, fun h ↦ h.1.1.1 hy0⟩
        omega
      · rw [compl_compl, compl_compl]
        have h1 : 1 ≤ (ZX cyS).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hZX_ne
        have h2 : 1 ≤ MY0.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hMY0_ne
        omega
      · intro x hx y hy; rw [compl_compl] at hy; exact hMY0_comp x hx y hy
      · intro x hx y hy; rw [compl_compl] at hx; exact hZX_only_MY0 x hx y hy
    · -- Case (β): every `(cx, cy) ∈ MX × CY` with `¬G.Adj cx cy` has `(ZY cx).Nonempty`
      push Not at hZeroY
      let candX : Finset X := Finset.univ.filter fun cx ↦
        cx ∈ MX ∧ ∃ cy ∈ CY, ¬G.Adj cx cy
      have hcandX_ne : candX.Nonempty :=
        ⟨cx_w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcx_w, cy_w, hcy_w, hncw⟩⟩
      let szY (cx : X) : ℕ := (Finset.univ.filter (· ∈ ZY cx)).card
      obtain ⟨cxS, hcxS_f, hcxS_min⟩ := candX.exists_min_image szY hcandX_ne
      obtain ⟨hcxS_MX, cyS, hcyS_CY, hncS⟩ := (Finset.mem_filter.mp hcxS_f).2
      have hZY_ne : (ZY cxS).Nonempty := hZeroY cxS hcxS_MX cyS hcyS_CY hncS
      let MX0 : Set X := {cx ∈ MX | (∀ cy ∈ CY, G.Adj cx cy) ∧ ∃ y ∈ ZY cxS, G.Adj cx y}
      have hZY_only_MX0 : ∀ x ∉ MX0, ∀ y ∈ ZY cxS, ¬G.Adj x y := by
        intro x hx y hy hxy
        rcases hXpart x with hxH | hxE | hxC
        · exact hy.1.1.2 x hxH hxy
        · exact hy.1.2 x hxE hxy
        · by_cases hxM : x ∈ MX
          · by_cases hallC : ∀ cy ∈ CY, G.Adj x cy
            · exact hx ⟨hxM, hallC, y, hy, hxy⟩
            · push Not at hallC; obtain ⟨cy', hcy', hnc'⟩ := hallC
              by_cases hreach : (G.bipCompl.induce CX CY).toSimpleGraph.Reachable
                  (Sum.inl ⟨cxS, hcxS_MX.1⟩) (Sum.inl ⟨x, hxC⟩)
              · exact hy.2 ((hF1X_bc hy.1.1 hcxS_MX.1 hxC hreach).mpr hxy)
              · have hxcyS : G.Adj x cyS := by
                  by_contra hn; exact hreach
                    ((SimpleGraph.Adj.reachable (G := (G.bipCompl.induce CX CY).toSimpleGraph)
                      (show (G.bipCompl.induce CX CY).toSimpleGraph.Adj (Sum.inl ⟨cxS,
                        hcxS_MX.1⟩) (Sum.inr ⟨cyS,
                        hcyS_CY⟩) from hncS)).trans
                      (SimpleGraph.Adj.reachable (G := (G.bipCompl.induce CX CY).toSimpleGraph)
                        (show (G.bipCompl.induce CX CY).toSimpleGraph.Adj (Sum.inl ⟨x,
                          hxC⟩) (Sum.inr ⟨cyS, hcyS_CY⟩) from hn)).symm)
                have hx_cand : x ∈ candX :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxM, cy', hcy', hnc'⟩
                have hlt : szY x < szY cxS := by
                  apply Finset.card_lt_card
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨fun y' hy' ↦ ?_, fun heq ↦ ?_⟩
                  · obtain ⟨hy'0, hnxy'⟩ := (Finset.mem_filter.mp hy').2
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'0, fun hcxSy' ↦ ?_⟩
                    exact hnxy'
                      (hT56X hcxS_MX.1 hxC hcyS_CY hy.1.1 hy'0.1 hncS hxcyS hy.2 hxy hcxSy')
                  · have hmem : y ∈ Finset.univ.filter (· ∈ ZY cxS) :=
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
                    rw [← heq] at hmem
                    exact (Finset.mem_filter.mp hmem).2.2 hxy
                exact absurd (hcxS_min x hx_cand) (not_le_of_gt hlt)
          · exact hCX_miss_EY0 cxS hcxS_MX x hxC hxM y hy.1 hy.2 hxy
      have hMX0_ne : MX0.Nonempty := by
        obtain ⟨y, hy⟩ := hZY_ne
        have : Nonempty X := ⟨x0⟩
        obtain ⟨x, hxy⟩ := exists_adj_left hprime.1 y
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        exact hZY_only_MX0 x (by rw [hemp]; exact Set.notMem_empty x) y hy hxy
      have hMX0_comp : ∀ x ∈ MX0, ∀ y ∈ (ZY cxS)ᶜ, G.Adj x y := by
        intro x ⟨hxM, hallC, y₁, hy₁, hxy₁⟩ y hy
        rcases hYpart y with hyH | hyE | hyC
        · exact hxM.1.2 y hyH
        · by_cases hyp : ∃ a ∈ EX, G.Adj a y
          · exact hxM.2 y ⟨hyE, hyp⟩
          · push Not at hyp
            have hcxSy : G.Adj cxS y := by by_contra hn; exact hy ⟨⟨hyE, hyp⟩, hn⟩
            exact hT56X hcxS_MX.1 hxM.1 hcyS_CY hy₁.1.1 hyE hncS (hallC cyS hcyS_CY)
              hy₁.2 hxy₁ hcxSy
        · exact hallC y hyC
      refine hprime.2.2.2 ⟨MX0, ZY cxS, ?_, ?_, hMX0_comp, hZY_only_MX0⟩
      · have h1 : 1 ≤ MX0.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hMX0_ne
        have h2 : 1 ≤ (ZY cxS).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hZY_ne
        omega
      · have h1 : 1 ≤ MX0ᶜ.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x0, fun h ↦ h.1.1.1 hx0⟩
        have h2 : 1 ≤ (ZY cxS)ᶜ.ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨y0, fun h ↦ h.1.1.1 hy0⟩
        omega

/-- **No-Proper-$2K_2$-Module Theorem**: in a finite bipartite-prime $S_{1,2,3}$-free colored
bipartite graph, any bipartite module `(HX, HY)` containing an induced $2K_2$ must equal
`(Set.univ, Set.univ)`. -/
theorem eq_univ_of_isBipartiteModule_has2K2 {X Y : Type*} [Finite X] [Finite Y]
    {G : ColoredBipartiteGraph X Y}
    (hfree : ¬HasInducedBipartiteSubgraph subdividedClawS123 G)
    (hprime : G.IsBipPrime)
    {HX : Set X} {HY : Set Y} (hmod : G.IsBipartiteModule HX HY)
    {x0 x1 : X} {y0 y1 : Y}
    (hx0 : x0 ∈ HX) (hx1 : x1 ∈ HX) (hy0 : y0 ∈ HY) (hy1 : y1 ∈ HY)
    (h00 : G.Adj x0 y0) (h01 : ¬G.Adj x0 y1) (h10 : ¬G.Adj x1 y0) (h11 : G.Adj x1 y1) :
    HX = Set.univ ∧ HY = Set.univ := by
  let EX : Set X := {x | x ∉ HX ∧ ∀ y ∈ HY, ¬G.Adj x y}
  let CX : Set X := {x | x ∉ HX ∧ ∀ y ∈ HY, G.Adj x y}
  let EY : Set Y := {y | y ∉ HY ∧ ∀ x ∈ HX, ¬G.Adj x y}
  let CY : Set Y := {y | y ∉ HY ∧ ∀ x ∈ HX, G.Adj x y}
  have hXpart : ∀ x : X, x ∈ HX ∨ x ∈ EX ∨ x ∈ CX := (isBipartiteModule_partition hmod).1
  have hYpart : ∀ y : Y, y ∈ HY ∨ y ∈ EY ∨ y ∈ CY := (isBipartiteModule_partition hmod).2
  have hnoEE : ∀ x ∈ EX, ∀ y ∈ EY, ¬G.Adj x y := fun x hx y hy ↦
    no_edge_EE_of_module_has2K2 hfree hprime hmod hx0 hx1 hy0 hy1 h00 h01 h10 h11
      x hx.1 hx.2 y hy.1 hy.2
  have hmod_bc : G.bipCompl.IsBipartiteModule HX HY :=
    ⟨fun x hx ↦ (hmod.1 x hx).symm.imp (fun h y hy ↦ h y hy) (fun h y hy h' ↦ h' (h y hy)),
     fun y hy ↦ (hmod.2 y hy).symm.imp (fun h x hx ↦ h x hx) (fun h x hx h' ↦ h' (h x hx))⟩
  have hallCC : ∀ x ∈ CX, ∀ y ∈ CY, G.Adj x y := by
    intro x hx y hy
    by_contra hnc
    exact no_edge_EE_of_module_has2K2 (G := G.bipCompl) (not_hasS123_bipCompl hfree)
      hprime.bipCompl hmod_bc hx0 hx1 hy1 hy0 h01 (not_not.mpr h00) (not_not.mpr h11) h10
      x hx.1 (fun z hz h' ↦ h' (hx.2 z hz)) y hy.1 (fun z hz h' ↦ h' (hy.2 z hz)) hnc
  -- Step 1: `(HX ∪ CX) × CY` complete and `EX × (HY ∪ EY)` empty → `EX = ∅ ∧ CY = ∅`
  have h1 := eq_empty_of_oneJoin_half hprime.bipCompl (X₁ := EX) (Y₁ := CY) (by
      have h1 : 1 ≤ EXᶜ.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x0, fun h ↦ h.1 hx0⟩
      have h2 : 1 ≤ CYᶜ.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨y0, fun h ↦ h.1 hy0⟩
      omega)
    (fun x hx y hy ↦ by
      rcases hYpart y with hyH | hyE | hyC
      · exact hx.2 y hyH
      · exact hnoEE x hx y hyE
      · exact (hy hyC).elim)
    (fun x hx y hy ↦ by
      change ¬¬G.Adj x y; rw [not_not]
      rcases hXpart x with hxH | hxE | hxC
      · exact hy.2 x hxH
      · exact (hx hxE).elim
      · exact hallCC x hxC y hy)
  -- Step 2: `CX × HY` complete and `HX × EY` empty → `CX = ∅ ∧ EY = ∅`
  have h2 := eq_empty_of_oneJoin_half hprime (X₁ := CX) (Y₁ := EY) (by
      have h1 : 1 ≤ CXᶜ.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x0, fun h ↦ h.1 hx0⟩
      have h2 : 1 ≤ EYᶜ.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨y0, fun h ↦ h.1 hy0⟩
      omega)
    (fun x hx y hy ↦ by
      rcases hYpart y with hyH | hyE | hyC
      · exact hx.2 y hyH
      · exact (hy hyE).elim
      · rw [h1.2] at hyC; exact hyC.elim)
    (fun x hx y hy ↦ by
      rcases hXpart x with hxH | hxE | hxC
      · exact hy.2 x hxH
      · rw [h1.1] at hxE; exact hxE.elim
      · exact (hx hxC).elim)
  constructor
  · ext x; simp only [Set.mem_univ, iff_true]
    rcases hXpart x with hxH | hxE | hxC
    · exact hxH
    · rw [h1.1] at hxE; exact hxE.elim
    · rw [h2.1] at hxC; exact hxC.elim
  · ext y; simp only [Set.mem_univ, iff_true]
    rcases hYpart y with hyH | hyE | hyC
    · exact hyH
    · rw [h2.2] at hyE; exact hyE.elim
    · rw [h1.2] at hyC; exact hyC.elim


end PaperLib.SimpleGraph
