module

public import PaperLib.Combinatorics.SpectralGraph.ShannonCapacity
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-!
# Strong-Product Packing Gadgets and Odd-Cycle Base Families

This module develops strong-product packing gadgets `PaperLib.SimpleGraph.StrongProdGadget` on
arbitrary simple graphs, their 4-tuple cardinality profiles and isomorphism invariance,
independence-number and Shannon zero-error capacity lower-bound extraction across strong graph
powers, and an explicit unconditional infinite family `PaperLib.SimpleGraph.oddCycleBaseGadget` on
all odd cycles $C_{2k+1}$ ($k \ge 2$).

## Main declarations

* `PaperLib.SimpleGraph.StrongProdGadget`: Strong-product packing gadget
  $\tau = (I, S, f_0, f_1, X)$ on a simple graph `G`.
* `PaperLib.SimpleGraph.StrongProdGadget.freeX`,
  `PaperLib.SimpleGraph.StrongProdGadget.profile`,
  `PaperLib.SimpleGraph.StrongProdGadget.evalProfile`: Uncovered auxiliary subset
  $X \setminus (N_G[f_0(S)] \cup N_G[f_1(S)])$, 4-tuple profile $\Pi(\tau)$, and decidable
  evaluator.
* `PaperLib.SimpleGraph.StrongProdGadget.mapIso`,
  `PaperLib.SimpleGraph.StrongProdGadget.profile_mapIso`: Graph isomorphism transport preserving
  gadget profiles.
* `PaperLib.SimpleGraph.StrongProdGadget.indepNum_ge`,
  `PaperLib.SimpleGraph.StrongProdGadget.shannonCapacity_rpow_ge`,
  `PaperLib.SimpleGraph.StrongProdGadget.shannonCapacity_ge_of_nat_pow`: Independence number and
  Shannon zero-error capacity lower bounds under standard Lean axioms.
* `PaperLib.SimpleGraph.oddCycleBaseGadget`,
  `PaperLib.SimpleGraph.oddCycleBaseGadget_profile`: Explicit unconditional gadget of profile
  $(k, 1, k, k - 2)$ on `cycleGraph (2 * k + 1)` ($k \ge 2$).
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Strong-Product Packing Gadgets and Structural API -/

/-- A **strong-product packing gadget** $\tau = (I, S, f_0, f_1, X)$ on a simple graph `G`
consists of finite vertex subsets `I, S, X` and maps `f₀, f₁ : S → V` such that `I` is
independent, `S ⊆ I`, for every `s ∈ S` exactly one of `f₀ s` and `f₁ s` equals `s` while
`N_G[f_i(s)] ∩ I = {s}` for `i ∈ {0, 1}`, `f₀(S)`, `f₁(S)`, and `X` are independent, and
`X ∩ N_G[f₀(S)] ∩ N_G[f₁(S)] = ∅`. -/
structure StrongProdGadget {V : Type*} (G : SimpleGraph V) where
  /-- Primary independent set `I ⊆ V(G)`. -/
  I : Finset V
  /-- Distinguished subset `S ⊆ I`. -/
  S : Finset V
  /-- First gadget map `f₀ : S → V(G)`. -/
  f₀ : S → V
  /-- Second gadget map `f₁ : S → V(G)`. -/
  f₁ : S → V
  /-- Auxiliary independent set `X ⊆ V(G)`. -/
  X : Finset V
  /-- `I` is independent in `G`. -/
  I_indep : G.IsIndepSet (I : Set V)
  /-- `S` is a subset of `I`. -/
  S_subset : S ⊆ I
  /-- For every `s ∈ S`, exactly one of `f₀ s` and `f₁ s` equals `s`. -/
  f_xor : ∀ s : S, Xor (f₀ s = s.1) (f₁ s = s.1)
  /-- For every `s ∈ S`, `N_G[f₀(s)] ∩ I = {s}`. -/
  f₀_inter : ∀ s : S, G.closedNeighborSet (f₀ s) ∩ (I : Set V) = {s.1}
  /-- For every `s ∈ S`, `N_G[f₁(s)] ∩ I = {s}`. -/
  f₁_inter : ∀ s : S, G.closedNeighborSet (f₁ s) ∩ (I : Set V) = {s.1}
  /-- `f₀(S)` is independent in `G`. -/
  f₀_indep : G.IsIndepSet (Set.range f₀)
  /-- `f₁(S)` is independent in `G`. -/
  f₁_indep : G.IsIndepSet (Set.range f₁)
  /-- `X` is independent in `G`. -/
  X_indep : G.IsIndepSet (X : Set V)
  /-- `X ∩ N_G[f₀(S)] ∩ N_G[f₁(S)] = ∅`. -/
  X_disj : (X : Set V) ∩ G.setClosedNeighborSet (Set.range f₀) ∩
    G.setClosedNeighborSet (Set.range f₁) = ∅

namespace StrongProdGadget

section Basic

variable {V : Type*} {G : SimpleGraph V} (τ : StrongProdGadget G)

/-- Extensionality for `PaperLib.SimpleGraph.StrongProdGadget`. -/
@[ext]
theorem ext {τ₁ τ₂ : StrongProdGadget G} (hI : τ₁.I = τ₂.I) (hS : τ₁.S = τ₂.S)
    (hX : τ₁.X = τ₂.X)
    (hf₀ : ∀ (s : V) (hs₁ : s ∈ τ₁.S) (hs₂ : s ∈ τ₂.S), τ₁.f₀ ⟨s, hs₁⟩ = τ₂.f₀ ⟨s, hs₂⟩)
    (hf₁ : ∀ (s : V) (hs₁ : s ∈ τ₁.S) (hs₂ : s ∈ τ₂.S), τ₁.f₁ ⟨s, hs₁⟩ = τ₂.f₁ ⟨s, hs₂⟩) :
    τ₁ = τ₂ := by
  rcases τ₁ with ⟨I₁, S₁, f0₁, f1₁, X₁, _, _, _, _, _, _, _, _, _⟩
  rcases τ₂ with ⟨I₂, S₂, f0₂, f1₂, X₂, _, _, _, _, _, _, _, _, _⟩
  dsimp only at hI hS hX hf₀ hf₁
  subst hI hS hX
  obtain rfl : f0₁ = f0₂ := funext fun ⟨s, hs⟩ ↦ hf₀ s hs hs
  obtain rfl : f1₁ = f1₂ := funext fun ⟨s, hs⟩ ↦ hf₁ s hs hs
  rfl

/-- Every element of `τ.S` belongs to `τ.I`. -/
theorem mem_I_of_mem_S {s : V} (hs : s ∈ τ.S) : s ∈ τ.I := τ.S_subset hs

/-- For every `s : τ.S`, either `τ.f₀ s = s` or `τ.f₁ s = s`. -/
theorem f₀_eq_or_f₁_eq (s : τ.S) : τ.f₀ s = s.1 ∨ τ.f₁ s = s.1 :=
  (τ.f_xor s).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)

/-- For every `s : τ.S`, `s ∈ N_G[τ.f₀ s]`. -/
theorem mem_closedNeighborSet_f₀ (s : τ.S) : s.1 ∈ G.closedNeighborSet (τ.f₀ s) := by
  have hmem : s.1 ∈ G.closedNeighborSet (τ.f₀ s) ∩ (τ.I : Set V) := by
    rw [τ.f₀_inter s]; exact Set.mem_singleton s.1
  exact hmem.1

/-- For every `s : τ.S`, `s ∈ N_G[τ.f₁ s]`. -/
theorem mem_closedNeighborSet_f₁ (s : τ.S) : s.1 ∈ G.closedNeighborSet (τ.f₁ s) := by
  have hmem : s.1 ∈ G.closedNeighborSet (τ.f₁ s) ∩ (τ.I : Set V) := by
    rw [τ.f₁_inter s]; exact Set.mem_singleton s.1
  exact hmem.1

/-- Every `s ∈ τ.S` lies in `N_G[τ.f₀(S)]`. -/
theorem mem_setClosedNeighborSet_f₀ {s : V} (hs : s ∈ τ.S) :
    s ∈ G.setClosedNeighborSet (Set.range τ.f₀) := by
  rw [setClosedNeighborSet_eq_biUnion_closedNeighborSet]
  exact Set.mem_biUnion ⟨⟨s, hs⟩, rfl⟩ (τ.mem_closedNeighborSet_f₀ ⟨s, hs⟩)

/-- Every `s ∈ τ.S` lies in `N_G[τ.f₁(S)]`. -/
theorem mem_setClosedNeighborSet_f₁ {s : V} (hs : s ∈ τ.S) :
    s ∈ G.setClosedNeighborSet (Set.range τ.f₁) := by
  rw [setClosedNeighborSet_eq_biUnion_closedNeighborSet]
  exact Set.mem_biUnion ⟨⟨s, hs⟩, rfl⟩ (τ.mem_closedNeighborSet_f₁ ⟨s, hs⟩)

/-- No vertex of `τ.S` can belong to `τ.X`. -/
theorem notMem_X_of_mem_S {s : V} (hs : s ∈ τ.S) : s ∉ τ.X := fun hx ↦ by
  have hmem : s ∈ (τ.X : Set V) ∩ G.setClosedNeighborSet (Set.range τ.f₀) ∩
      G.setClosedNeighborSet (Set.range τ.f₁) :=
    ⟨⟨hx, τ.mem_setClosedNeighborSet_f₀ hs⟩, τ.mem_setClosedNeighborSet_f₁ hs⟩
  rw [τ.X_disj] at hmem; exact hmem

/-- `τ.S` and `τ.X` are disjoint. -/
theorem disjoint_S_X : Disjoint τ.S τ.X :=
  Finset.disjoint_left.mpr fun _ hs ↦ τ.notMem_X_of_mem_S hs

/-- Any vertex `u ∈ τ.I` distinct from `s` lies outside both `N_G[τ.f₀ s]` and `N_G[τ.f₁ s]`. -/
theorem notMem_closedNeighborSet_of_mem_I {s : τ.S} {u : V} (hu : u ∈ τ.I) (hus : u ≠ s.1) :
    u ∉ G.closedNeighborSet (τ.f₀ s) ∧ u ∉ G.closedNeighborSet (τ.f₁ s) := by
  refine ⟨fun hmem ↦ hus ?_, fun hmem ↦ hus ?_⟩
  · have hinter : u ∈ G.closedNeighborSet (τ.f₀ s) ∩ (τ.I : Set V) := ⟨hmem, hu⟩
    rwa [τ.f₀_inter s, Set.mem_singleton_iff] at hinter
  · have hinter : u ∈ G.closedNeighborSet (τ.f₁ s) ∩ (τ.I : Set V) := ⟨hmem, hu⟩
    rwa [τ.f₁_inter s, Set.mem_singleton_iff] at hinter

/-- For any `s : τ.S` and any vertex `u ∈ τ.I \ {s}`, `u ∉ N_G[s]`. -/
theorem notMem_closedNeighborSet_s_of_mem_I {s : τ.S} {u : V} (hu : u ∈ τ.I) (hus : u ≠ s.1) :
    u ∉ G.closedNeighborSet s.1 := by
  rcases τ.f₀_eq_or_f₁_eq s with h0 | h1
  · exact h0 ▸ (τ.notMem_closedNeighborSet_of_mem_I hu hus).1
  · exact h1 ▸ (τ.notMem_closedNeighborSet_of_mem_I hu hus).2

/-- `τ.f₀` is injective because `N_G[τ.f₀ s] ∩ τ.I = {s}`. -/
theorem f₀_injective : Function.Injective τ.f₀ := fun s₁ s₂ h ↦ by
  have hs₂ : s₂.1 ∈ G.closedNeighborSet (τ.f₀ s₁) ∩ (τ.I : Set V) :=
    ⟨h ▸ τ.mem_closedNeighborSet_f₀ s₂, τ.mem_I_of_mem_S s₂.2⟩
  rw [τ.f₀_inter s₁, Set.mem_singleton_iff] at hs₂
  exact Subtype.ext hs₂.symm

/-- `τ.f₁` is injective because `N_G[τ.f₁ s] ∩ τ.I = {s}`. -/
theorem f₁_injective : Function.Injective τ.f₁ := fun s₁ s₂ h ↦ by
  have hs₂ : s₂.1 ∈ G.closedNeighborSet (τ.f₁ s₁) ∩ (τ.I : Set V) :=
    ⟨h ▸ τ.mem_closedNeighborSet_f₁ s₂, τ.mem_I_of_mem_S s₂.2⟩
  rw [τ.f₁_inter s₁, Set.mem_singleton_iff] at hs₂
  exact Subtype.ext hs₂.symm

/-- If `τ.f₀ s₁ = τ.f₁ s₂`, then `s₁ = s₂`. -/
theorem eq_of_f₀_eq_f₁ {s₁ s₂ : τ.S} (h : τ.f₀ s₁ = τ.f₁ s₂) : s₁ = s₂ := by
  have hs₂ : s₂.1 ∈ G.closedNeighborSet (τ.f₀ s₁) ∩ (τ.I : Set V) :=
    ⟨h ▸ τ.mem_closedNeighborSet_f₁ s₂, τ.mem_I_of_mem_S s₂.2⟩
  rw [τ.f₀_inter s₁, Set.mem_singleton_iff] at hs₂
  exact Subtype.ext hs₂.symm

/-- If `τ.f₀ s₁ = s₂.1`, then `s₁ = s₂`. -/
theorem eq_of_f₀_eq_val {s₁ s₂ : τ.S} (h : τ.f₀ s₁ = s₂.1) : s₁ = s₂ := by
  have hs₂ : s₂.1 ∈ G.closedNeighborSet (τ.f₀ s₁) ∩ (τ.I : Set V) :=
    ⟨h ▸ G.self_mem_closedNeighborSet s₂.1, τ.mem_I_of_mem_S s₂.2⟩
  rw [τ.f₀_inter s₁, Set.mem_singleton_iff] at hs₂
  exact Subtype.ext hs₂.symm

/-- If `τ.f₁ s₁ = s₂.1`, then `s₁ = s₂`. -/
theorem eq_of_f₁_eq_val {s₁ s₂ : τ.S} (h : τ.f₁ s₁ = s₂.1) : s₁ = s₂ := by
  have hs₂ : s₂.1 ∈ G.closedNeighborSet (τ.f₁ s₁) ∩ (τ.I : Set V) :=
    ⟨h ▸ G.self_mem_closedNeighborSet s₂.1, τ.mem_I_of_mem_S s₂.2⟩
  rw [τ.f₁_inter s₁, Set.mem_singleton_iff] at hs₂
  exact Subtype.ext hs₂.symm

/-- The subset $X \setminus (N_G[f_0(S)] \cup N_G[f_1(S)])$ of vertices in `τ.X` outside the
closed neighborhoods of both `τ.f₀(S)` and `τ.f₁(S)`. -/
noncomputable def freeX (τ : StrongProdGadget G) : Finset V := by
  classical
  exact τ.X.filter fun x ↦
    x ∉ G.setClosedNeighborSet (Set.range τ.f₀) ∪ G.setClosedNeighborSet (Set.range τ.f₁)

/-- Definitional unfolding of `PaperLib.SimpleGraph.StrongProdGadget.freeX`. -/
theorem freeX_def :
    τ.freeX =
      have := Classical.propDecidable
      τ.X.filter fun x ↦
        x ∉ G.setClosedNeighborSet (Set.range τ.f₀) ∪
          G.setClosedNeighborSet (Set.range τ.f₁) := by
  unfold freeX; congr

/-- Membership characterization for `PaperLib.SimpleGraph.StrongProdGadget.freeX`. -/
@[simp, grind =]
theorem mem_freeX {x : V} :
    x ∈ τ.freeX ↔
      x ∈ τ.X ∧ x ∉ G.setClosedNeighborSet (Set.range τ.f₀) ∧
        x ∉ G.setClosedNeighborSet (Set.range τ.f₁) := by
  classical
  simp only [freeX, Finset.mem_filter, Set.mem_union, not_or]

/-- Coercion of `τ.freeX` to `Set V`. -/
@[simp, norm_cast]
theorem coe_freeX :
    (τ.freeX : Set V) = (τ.X : Set V) \
      (G.setClosedNeighborSet (Set.range τ.f₀) ∪ G.setClosedNeighborSet (Set.range τ.f₁)) := by
  ext x; simp only [Finset.mem_coe, mem_freeX, Set.mem_sdiff, Set.mem_union, not_or]

/-- `τ.freeX` is a subset of `τ.X`. -/
theorem freeX_subset : τ.freeX ⊆ τ.X := by classical exact Finset.filter_subset _ _

/-- `τ.freeX.card ≤ τ.X.card`. -/
theorem freeX_card_le : τ.freeX.card ≤ τ.X.card := Finset.card_le_card τ.freeX_subset

/-- `τ.S.card ≤ τ.I.card`. -/
theorem S_card_le : τ.S.card ≤ τ.I.card := Finset.card_le_card τ.S_subset

/-- Every vertex `y ∈ τ.freeX` lies outside `N_G[τ.S]`. -/
theorem notMem_closedNeighborSet_S_of_mem_freeX {y : V} (hy : y ∈ τ.freeX) :
    y ∉ G.setClosedNeighborSet (τ.S : Set V) := by
  rw [mem_freeX] at hy
  rw [setClosedNeighborSet_eq_biUnion_closedNeighborSet, Set.mem_iUnion₂]
  rintro ⟨s, hs, hmem⟩
  rcases τ.f₀_eq_or_f₁_eq ⟨s, hs⟩ with h0 | h1
  · exact hy.2.1 (by
      rw [setClosedNeighborSet_eq_biUnion_closedNeighborSet]
      exact Set.mem_biUnion ⟨⟨s, hs⟩, rfl⟩ (h0 ▸ hmem))
  · exact hy.2.2 (by
      rw [setClosedNeighborSet_eq_biUnion_closedNeighborSet]
      exact Set.mem_biUnion ⟨⟨s, hs⟩, rfl⟩ (h1 ▸ hmem))

/-- The **profile** $\Pi(\tau) = (|I|, |S|, |X|, |X \setminus (N_G[f_0(S)] \cup N_G[f_1(S)])|)$
of a strong-product packing gadget `τ`. -/
noncomputable def profile (τ : StrongProdGadget G) : ℕ × ℕ × ℕ × ℕ :=
  (τ.I.card, τ.S.card, τ.X.card, τ.freeX.card)

/-- Definitional unfolding of `PaperLib.SimpleGraph.StrongProdGadget.profile`. -/
theorem profile_def : τ.profile = (τ.I.card, τ.S.card, τ.X.card, τ.freeX.card) := by
  unfold profile; rfl

@[simp, grind =] theorem profile_fst : τ.profile.1 = τ.I.card := by unfold profile; rfl

@[simp, grind =] theorem profile_snd_fst : τ.profile.2.1 = τ.S.card := by unfold profile; rfl

@[simp, grind =] theorem profile_snd_snd_fst : τ.profile.2.2.1 = τ.X.card := by
  unfold profile; rfl

@[simp, grind =] theorem profile_snd_snd_snd : τ.profile.2.2.2 = τ.freeX.card := by
  unfold profile; rfl

/-- In any strong-product packing gadget profile `(a, b, c, d)`, we have `b ≤ a`. -/
theorem profile_snd_le_fst : τ.profile.2.1 ≤ τ.profile.1 := τ.S_card_le

/-- In any strong-product packing gadget profile `(a, b, c, d)`, we have `d ≤ c`. -/
theorem profile_fourth_le_third : τ.profile.2.2.2 ≤ τ.profile.2.2.1 := τ.freeX_card_le

/-- Computable evaluator for the profile of a strong-product packing gadget on a graph with
decidable vertex equality and decidable adjacency. -/
@[expose]
def evalProfile [DecidableEq V] [DecidableRel G.Adj] (τ : StrongProdGadget G) :
    ℕ × ℕ × ℕ × ℕ :=
  (τ.I.card, τ.S.card, τ.X.card,
    (τ.X.filter fun x ↦
      (∀ s, ∀ hs : s ∈ τ.S, x ≠ τ.f₀ ⟨s, hs⟩ ∧ ¬ G.Adj (τ.f₀ ⟨s, hs⟩) x) ∧
      (∀ s, ∀ hs : s ∈ τ.S, x ≠ τ.f₁ ⟨s, hs⟩ ∧ ¬ G.Adj (τ.f₁ ⟨s, hs⟩) x)).card)

/-- `StrongProdGadget.evalProfile` agrees with `StrongProdGadget.profile`. -/
theorem evalProfile_eq [DecidableEq V] [DecidableRel G.Adj] (τ : StrongProdGadget G) :
    τ.evalProfile = τ.profile := by
  classical
  simp only [evalProfile, profile]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (congrArg Finset.card ?_)))
  ext x
  simp only [Finset.mem_filter, mem_freeX, not_or,
    setClosedNeighborSet_eq_biUnion_closedNeighborSet, Set.mem_iUnion, Set.mem_range,
    mem_closedNeighborSet, not_exists, forall_exists_index, Subtype.forall]
  constructor <;> rintro ⟨hx, h0, h1⟩ <;> refine ⟨hx, ?_, ?_⟩
  · exact fun _ a b h ↦ h ▸ h0 a b
  · exact fun _ a b h ↦ h ▸ h1 a b
  · exact fun a b ↦ h0 _ a b rfl
  · exact fun a b ↦ h1 _ a b rfl

end Basic

/-! ### 2. Graph Isomorphism Transport and Shannon Capacity Lower Bounds -/

section MapIsoAndCapacity

private lemma image_setClosedNeighborSet_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (A : Set V) :
    e '' G.setClosedNeighborSet A = H.setClosedNeighborSet (e '' A) := by
  ext w
  simp only [Set.mem_image, setClosedNeighborSet_eq_biUnion_closedNeighborSet, Set.mem_iUnion,
    exists_prop]
  constructor
  · rintro ⟨u, ⟨v, hv, huv⟩, rfl⟩
    refine ⟨e v, ⟨v, hv, rfl⟩, ?_⟩
    rw [← e.image_closedNeighborSet]; exact Set.mem_image_of_mem e huv
  · rintro ⟨w', ⟨v, hv, rfl⟩, hvw⟩
    rw [← e.image_closedNeighborSet] at hvw
    rcases hvw with ⟨u, huv, rfl⟩
    exact ⟨u, ⟨v, hv, huv⟩, rfl⟩

/-- Transport a strong-product packing gadget `τ` on `G` along a graph isomorphism
`e : G ≃g H`. -/
@[expose]
noncomputable def mapIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (τ : StrongProdGadget G) : StrongProdGadget H where
  I := τ.I.map e.toEquiv.toEmbedding
  S := τ.S.map e.toEquiv.toEmbedding
  f₀ := fun s ↦ e (τ.f₀ ⟨e.symm s.1, by
    rcases Finset.mem_map.mp s.2 with ⟨a, ha, hae⟩
    exact (e.symm_apply_eq.mpr hae.symm).symm ▸ ha⟩)
  f₁ := fun s ↦ e (τ.f₁ ⟨e.symm s.1, by
    rcases Finset.mem_map.mp s.2 with ⟨a, ha, hae⟩
    exact (e.symm_apply_eq.mpr hae.symm).symm ▸ ha⟩)
  X := τ.X.map e.toEquiv.toEmbedding
  I_indep := by
    rw [Finset.coe_map, isIndepSet_iff]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hadj
    exact τ.I_indep ha hb (fun h ↦ hab (congrArg e h)) (e.map_adj_iff.mp hadj)
  S_subset := Finset.map_subset_map.mpr τ.S_subset
  f_xor := fun ⟨w, hw⟩ ↦ by
    rcases Finset.mem_map.mp hw with ⟨s, hs, rfl⟩
    simp only [Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, e.symm_apply_apply]
    rcases τ.f_xor ⟨s, hs⟩ with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · exact Or.inl ⟨congrArg e h0, fun h ↦ h1 (e.injective h)⟩
    · exact Or.inr ⟨congrArg e h1, fun h ↦ h0 (e.injective h)⟩
  f₀_inter := fun ⟨w, hw⟩ ↦ by
    rcases Finset.mem_map.mp hw with ⟨s, hs, rfl⟩
    simp only [Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, e.symm_apply_apply, Finset.coe_map]
    change H.closedNeighborSet (e (τ.f₀ ⟨s, hs⟩)) ∩ (e '' (τ.I : Set V)) = {e s}
    rw [← e.image_closedNeighborSet, ← Set.image_inter e.injective, τ.f₀_inter ⟨s, hs⟩,
      Set.image_singleton]
  f₁_inter := fun ⟨w, hw⟩ ↦ by
    rcases Finset.mem_map.mp hw with ⟨s, hs, rfl⟩
    simp only [Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, e.symm_apply_apply, Finset.coe_map]
    change H.closedNeighborSet (e (τ.f₁ ⟨s, hs⟩)) ∩ (e '' (τ.I : Set V)) = {e s}
    rw [← e.image_closedNeighborSet, ← Set.image_inter e.injective, τ.f₁_inter ⟨s, hs⟩,
      Set.image_singleton]
  f₀_indep := by
    rw [isIndepSet_iff]
    rintro _ ⟨⟨w₁, hw₁⟩, rfl⟩ _ ⟨⟨w₂, hw₂⟩, rfl⟩ hne hadj
    exact τ.f₀_indep ⟨_, rfl⟩ ⟨_, rfl⟩ (fun h ↦ hne (congrArg e h)) (e.map_adj_iff.mp hadj)
  f₁_indep := by
    rw [isIndepSet_iff]
    rintro _ ⟨⟨w₁, hw₁⟩, rfl⟩ _ ⟨⟨w₂, hw₂⟩, rfl⟩ hne hadj
    exact τ.f₁_indep ⟨_, rfl⟩ ⟨_, rfl⟩ (fun h ↦ hne (congrArg e h)) (e.map_adj_iff.mp hadj)
  X_indep := by
    rw [Finset.coe_map, isIndepSet_iff]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hadj
    exact τ.X_indep ha hb (fun h ↦ hab (congrArg e h)) (e.map_adj_iff.mp hadj)
  X_disj := by
    have hr0 : Set.range (fun s : τ.S.map e.toEquiv.toEmbedding ↦ e (τ.f₀ ⟨e.symm s.1, by
        rcases Finset.mem_map.mp s.2 with ⟨a, ha, hae⟩
        exact (e.symm_apply_eq.mpr hae.symm).symm ▸ ha⟩)) = e '' Set.range τ.f₀ := by
      ext w
      simp only [Set.mem_range, Set.mem_image, Subtype.exists, Finset.mem_map,
        Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      exact ⟨by rintro ⟨w', ⟨a, ha, rfl⟩, rfl⟩; exact ⟨τ.f₀ ⟨a, ha⟩, ⟨a, ha, rfl⟩, by simp⟩,
        by rintro ⟨v, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨e a, ⟨a, ha, rfl⟩, by simp⟩⟩
    have hr1 : Set.range (fun s : τ.S.map e.toEquiv.toEmbedding ↦ e (τ.f₁ ⟨e.symm s.1, by
        rcases Finset.mem_map.mp s.2 with ⟨a, ha, hae⟩
        exact (e.symm_apply_eq.mpr hae.symm).symm ▸ ha⟩)) = e '' Set.range τ.f₁ := by
      ext w
      simp only [Set.mem_range, Set.mem_image, Subtype.exists, Finset.mem_map,
        Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      exact ⟨by rintro ⟨w', ⟨a, ha, rfl⟩, rfl⟩; exact ⟨τ.f₁ ⟨a, ha⟩, ⟨a, ha, rfl⟩, by simp⟩,
        by rintro ⟨v, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨e a, ⟨a, ha, rfl⟩, by simp⟩⟩
    have hX : ((τ.X.map e.toEquiv.toEmbedding : Finset W) : Set W) = e '' (τ.X : Set V) := by
      ext w; simp
    rw [hX, hr0, hr1, ← image_setClosedNeighborSet_iso e,
      ← image_setClosedNeighborSet_iso e, ← Set.image_inter e.injective,
      ← Set.image_inter e.injective, τ.X_disj, Set.image_empty]

private lemma mapIso_f₀_mem {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (τ : StrongProdGadget G) (s : V) (hs : s ∈ τ.S) :
    (τ.mapIso e).f₀ ⟨e s, Finset.mem_map.mpr ⟨s, hs, rfl⟩⟩ = e (τ.f₀ ⟨s, hs⟩) := by
  change e (τ.f₀ ⟨e.symm (e s), _⟩) = e (τ.f₀ ⟨s, hs⟩); simp

private lemma mapIso_f₁_mem {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (τ : StrongProdGadget G) (s : V) (hs : s ∈ τ.S) :
    (τ.mapIso e).f₁ ⟨e s, Finset.mem_map.mpr ⟨s, hs, rfl⟩⟩ = e (τ.f₁ ⟨s, hs⟩) := by
  change e (τ.f₁ ⟨e.symm (e s), _⟩) = e (τ.f₁ ⟨s, hs⟩); simp

private lemma freeX_mapIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (τ : StrongProdGadget G) :
    (τ.mapIso e).freeX = τ.freeX.map e.toEquiv.toEmbedding := by
  ext w; rw [mem_freeX, Finset.mem_map]; constructor
  · rintro ⟨hwX, hn0, hn1⟩
    rcases Finset.mem_map.mp hwX with ⟨x, hx, rfl⟩
    refine ⟨x, (mem_freeX τ).mpr ⟨hx, fun h0 ↦ hn0 ?_, fun h1 ↦ hn1 ?_⟩, rfl⟩
    · rw [setClosedNeighborSet_eq_biUnion_closedNeighborSet, Set.mem_iUnion₂] at h0 ⊢
      rcases h0 with ⟨_, ⟨s, rfl⟩, hxs⟩
      refine ⟨e (τ.f₀ s), ⟨⟨e s.1, Finset.mem_map.mpr ⟨s.1, s.2, rfl⟩⟩,
        mapIso_f₀_mem e τ s.1 s.2⟩, ?_⟩
      rw [← e.image_closedNeighborSet]; exact Set.mem_image_of_mem e hxs
    · rw [setClosedNeighborSet_eq_biUnion_closedNeighborSet, Set.mem_iUnion₂] at h1 ⊢
      rcases h1 with ⟨_, ⟨s, rfl⟩, hxs⟩
      refine ⟨e (τ.f₁ s), ⟨⟨e s.1, Finset.mem_map.mpr ⟨s.1, s.2, rfl⟩⟩,
        mapIso_f₁_mem e τ s.1 s.2⟩, ?_⟩
      rw [← e.image_closedNeighborSet]; exact Set.mem_image_of_mem e hxs
  · rintro ⟨x, hxF, rfl⟩
    have hxP := (mem_freeX τ).mp hxF
    refine ⟨Finset.mem_map.mpr ⟨x, hxP.1, rfl⟩, fun h0 ↦ hxP.2.1 ?_, fun h1 ↦ hxP.2.2 ?_⟩
    · rw [setClosedNeighborSet_eq_biUnion_closedNeighborSet, Set.mem_iUnion₂] at h0 ⊢
      rcases h0 with ⟨_, ⟨⟨w', hw'⟩, rfl⟩, hxw⟩
      rcases Finset.mem_map.mp hw' with ⟨s, hs, rfl⟩
      simp only [Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv] at hxw
      erw [mapIso_f₀_mem e τ s hs, ← e.image_closedNeighborSet] at hxw
      rcases hxw with ⟨u, hus, hu⟩
      exact ⟨τ.f₀ ⟨s, hs⟩, ⟨⟨s, hs⟩, rfl⟩, e.injective hu ▸ hus⟩
    · rw [setClosedNeighborSet_eq_biUnion_closedNeighborSet, Set.mem_iUnion₂] at h1 ⊢
      rcases h1 with ⟨_, ⟨⟨w', hw'⟩, rfl⟩, hxw⟩
      rcases Finset.mem_map.mp hw' with ⟨s, hs, rfl⟩
      simp only [Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv] at hxw
      erw [mapIso_f₁_mem e τ s hs, ← e.image_closedNeighborSet] at hxw
      rcases hxw with ⟨u, hus, hu⟩
      exact ⟨τ.f₁ ⟨s, hs⟩, ⟨⟨s, hs⟩, rfl⟩, e.injective hu ▸ hus⟩

/-- Graph isomorphism transport preserves the profile of a strong-product packing gadget. -/
@[simp]
theorem profile_mapIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (τ : StrongProdGadget G) :
    (τ.mapIso e).profile = τ.profile := by
  rw [profile_def, profile_def]
  have hI : (τ.mapIso e).I = τ.I.map e.toEquiv.toEmbedding := rfl
  have hS : (τ.mapIso e).S = τ.S.map e.toEquiv.toEmbedding := rfl
  have hX : (τ.mapIso e).X = τ.X.map e.toEquiv.toEmbedding := rfl
  rw [hI, hS, hX, freeX_mapIso, Finset.card_map, Finset.card_map, Finset.card_map,
    Finset.card_map]

/-- Every strong-product packing gadget `τ = (I, S, f₀, f₁, X)` on a finite graph `G` yields an
independent set `I` of cardinality `τ.profile.1 ≤ G.indepNum`. -/
theorem indepNum_ge {V : Type*} [Finite V] {G : SimpleGraph V} (τ : StrongProdGadget G) :
    τ.profile.1 ≤ G.indepNum := by
  rw [profile_fst]; exact τ.I_indep.card_le_indepNum

/-- Every strong-product packing gadget on `G.strongPow d` (`1 ≤ d`) yields the Shannon zero-error
capacity lower bound `(τ.profile.1 : ℝ) ^ (1 / (d : ℝ)) ≤ G.shannonCapacity`. -/
theorem shannonCapacity_rpow_ge {V : Type*} [Finite V] {G : SimpleGraph V} {d : ℕ} (hd : 1 ≤ d)
    (τ : StrongProdGadget (G.strongPow d)) :
    (τ.profile.1 : ℝ) ^ (1 / (d : ℝ)) ≤ G.shannonCapacity := by
  have hind : (τ.profile.1 : ℝ) ≤ ((G.strongPow d).indepNum : ℝ) := by
    exact_mod_cast τ.indepNum_ge
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hind (by positivity)).trans
    (G.indepNum_rpow_le_shannonCapacity hd)

/-- Rational lower bound on `G.shannonCapacity` from an integer power comparison
`num ^ d ≤ τ.profile.1 * den ^ d` on `G.strongPow d` (`1 ≤ d`, `0 < den`). -/
theorem shannonCapacity_ge_of_nat_pow {V : Type*} [Finite V] {G : SimpleGraph V} {d : ℕ}
    (hd : 1 ≤ d) (τ : StrongProdGadget (G.strongPow d)) {num den : ℕ} (hden : 0 < den)
    (hle : num ^ d ≤ τ.profile.1 * den ^ d) :
    (num : ℝ) / (den : ℝ) ≤ G.shannonCapacity := by
  have hden_pos : (0 : ℝ) < den := Nat.cast_pos.mpr hden
  have hbase : ((num : ℝ) / (den : ℝ)) ^ d ≤ (τ.profile.1 : ℝ) := by
    rw [div_pow, div_le_iff₀ (pow_pos hden_pos d)]; exact_mod_cast hle
  have hrpow := Real.rpow_le_rpow (z := 1 / (d : ℝ)) (by positivity) hbase (by positivity)
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hd_ne,
    Real.rpow_one] at hrpow
  exact hrpow.trans (τ.shannonCapacity_rpow_ge hd)

end MapIsoAndCapacity

end StrongProdGadget

/-! ### 3. Explicit Odd-Cycle Base Gadget Family -/

section OddCycleBaseGadget

private lemma mem_oddCycleEvenSet_raw {k : ℕ} {x : Fin (2 * k + 1)} :
    x ∈ ((Finset.range k).attach.image fun j ↦
      ⟨2 * j.1, by have := Finset.mem_range.mp j.2; omega⟩ :
        Finset (Fin (2 * k + 1))) ↔
      x.val % 2 = 0 ∧ x.val < 2 * k := by
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_range]
  exact ⟨by rintro ⟨j, hj, rfl⟩; dsimp only; exact ⟨by omega, by omega⟩,
    fun ⟨_hmod, _hlt⟩ ↦ ⟨x.val / 2, by omega, Fin.ext (by dsimp only; omega)⟩⟩

private lemma mem_oddCycleOddSet_raw {k : ℕ} {x : Fin (2 * k + 1)} :
    x ∈ ((Finset.range k).attach.image fun j ↦
      ⟨2 * j.1 + 1, by have := Finset.mem_range.mp j.2; omega⟩ :
        Finset (Fin (2 * k + 1))) ↔
      x.val % 2 = 1 ∧ x.val < 2 * k := by
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_range]
  exact ⟨by rintro ⟨j, hj, rfl⟩; dsimp only; exact ⟨by omega, by omega⟩,
    fun ⟨_hmod, _hlt⟩ ↦ ⟨x.val / 2, by omega, Fin.ext (by dsimp only; omega)⟩⟩

private def oddCycleEvenSet (k : ℕ) : Finset (Fin (2 * k + 1)) :=
  (Finset.range k).attach.image fun j ↦
    ⟨2 * j.1, by have := Finset.mem_range.mp j.2; omega⟩

private def oddCycleOddSet (k : ℕ) : Finset (Fin (2 * k + 1)) :=
  (Finset.range k).attach.image fun j ↦
    ⟨2 * j.1 + 1, by have := Finset.mem_range.mp j.2; omega⟩

private lemma mem_oddCycleEvenSet {k : ℕ} {x : Fin (2 * k + 1)} :
    x ∈ oddCycleEvenSet k ↔ x.val % 2 = 0 ∧ x.val < 2 * k :=
  mem_oddCycleEvenSet_raw

private lemma mem_oddCycleOddSet {k : ℕ} {x : Fin (2 * k + 1)} :
    x ∈ oddCycleOddSet k ↔ x.val % 2 = 1 ∧ x.val < 2 * k :=
  mem_oddCycleOddSet_raw

private lemma cycleGraph_adj_iff_val {n : ℕ} (hn : 2 ≤ n) (u v : Fin n) :
    (cycleGraph n).Adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
        (u.val = 0 ∧ v.val + 1 = n) ∨ (v.val = 0 ∧ u.val + 1 = n) := by
  rw [cycleGraph_adj']
  have hu := u.isLt; have hv := v.isLt
  have hsub1 : (u - v).val = (n + u.val - v.val) % n := by
    rw [Fin.val_sub, show n - v.val + u.val = n + u.val - v.val by omega]
  have hsub2 : (v - u).val = (n + v.val - u.val) % n := by
    rw [Fin.val_sub, show n - u.val + v.val = n + v.val - u.val by omega]
  rw [hsub1, hsub2]
  constructor
  · rintro (h | h)
    · rcases le_or_gt v.val u.val with hle | hlt
      · rw [show n + u.val - v.val = n + (u.val - v.val) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)] at h
        right; left; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h; right; right; left; omega
    · rcases le_or_gt u.val v.val with hle | hlt
      · rw [show n + v.val - u.val = n + (v.val - u.val) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)] at h
        left; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h; right; right; right; omega
  · rintro (h | h | ⟨hu0, hv1⟩ | ⟨hv0, hu1⟩)
    · right; rw [show n + v.val - u.val = n + 1 by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
    · left; rw [show n + u.val - v.val = n + 1 by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
    · left; rw [show n + u.val - v.val = 1 by omega, Nat.mod_eq_of_lt (by omega)]
    · right; rw [show n + v.val - u.val = 1 by omega, Nat.mod_eq_of_lt (by omega)]

/-- Explicit unconditional strong-product packing gadget on `cycleGraph (2 * k + 1)` for every
`2 ≤ k`, with `I = {0, 2, ..., 2k - 2}`, `S = {0}`, `f₀(0) = 0`, `f₁(0) = 2k`, and
`X = {1, 3, ..., 2k - 1}`. -/
@[expose]
def oddCycleBaseGadget (k : ℕ) (hk : 2 ≤ k) : StrongProdGadget (cycleGraph (2 * k + 1)) where
  I := (Finset.range k).attach.image fun j ↦
    ⟨2 * j.1, by have := Finset.mem_range.mp j.2; omega⟩
  S := {(0 : Fin (2 * k + 1))}
  f₀ := fun _ ↦ (0 : Fin (2 * k + 1))
  f₁ := fun _ ↦ ⟨2 * k, by omega⟩
  X := (Finset.range k).attach.image fun j ↦
    ⟨2 * j.1 + 1, by have := Finset.mem_range.mp j.2; omega⟩
  I_indep := by
    rw [isIndepSet_iff]; intro u hu v hv _ hadj
    rw [Finset.mem_coe, mem_oddCycleEvenSet_raw] at hu hv
    rw [cycleGraph_adj_iff_val (by omega)] at hadj; omega
  S_subset := by
    intro s hs; rw [Finset.mem_singleton] at hs; subst hs
    rw [mem_oddCycleEvenSet_raw, Fin.val_zero]; exact ⟨by simp, by omega⟩
  f_xor := by
    intro ⟨s, hs⟩; rw [Finset.mem_singleton] at hs; subst hs
    refine Or.inl ⟨rfl, fun h ↦ ?_⟩
    have hv := congrArg Fin.val h; simp only [Fin.val_zero] at hv; omega
  f₀_inter := fun ⟨s, hs⟩ ↦ by
    obtain rfl : s = 0 := Finset.mem_singleton.mp hs
    ext x
    simp only [Set.mem_inter_iff, mem_closedNeighborSet, Finset.mem_coe, mem_oddCycleEvenSet_raw,
      Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | hadj, hxmod, hxlt⟩
      · rfl
      · rw [cycleGraph_adj_iff_val (by omega), Fin.val_zero] at hadj
        exact Fin.ext (by rw [Fin.val_zero]; omega)
    · rintro rfl; rw [Fin.val_zero]; exact ⟨Or.inl rfl, by simp, by omega⟩
  f₁_inter := fun ⟨s, hs⟩ ↦ by
    obtain rfl : s = 0 := Finset.mem_singleton.mp hs
    ext x
    simp only [Set.mem_inter_iff, mem_closedNeighborSet, Finset.mem_coe, mem_oddCycleEvenSet_raw,
      Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨heq | hadj, hxmod, hxlt⟩
      · have hv := congrArg Fin.val heq; dsimp only at hv; omega
      · rw [cycleGraph_adj_iff_val (by omega)] at hadj; dsimp only at hadj
        exact Fin.ext (by rw [Fin.val_zero]; omega)
    · rintro rfl; rw [Fin.val_zero]
      refine ⟨Or.inr ?_, by simp, by omega⟩
      rw [cycleGraph_adj_iff_val (by omega)]; exact Or.inr (Or.inr (Or.inr ⟨Fin.val_zero _, rfl⟩))
  f₀_indep := by
    rw [isIndepSet_iff]; rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ hne; exact False.elim (hne rfl)
  f₁_indep := by
    rw [isIndepSet_iff]; rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ hne; exact False.elim (hne rfl)
  X_indep := by
    rw [isIndepSet_iff]; intro u hu v hv _ hadj
    rw [Finset.mem_coe, mem_oddCycleOddSet_raw] at hu hv
    rw [cycleGraph_adj_iff_val (by omega)] at hadj; omega
  X_disj := by
    ext x
    simp only [Set.mem_inter_iff, Finset.mem_coe, mem_oddCycleOddSet_raw,
      setClosedNeighborSet_eq_biUnion_closedNeighborSet, Set.mem_iUnion, Set.mem_range,
      mem_closedNeighborSet, Subtype.exists, Finset.mem_singleton, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨⟨⟨hxmod, hxlt⟩, ⟨_, ⟨_, _, rfl⟩, h0⟩⟩, ⟨_, ⟨_, _, rfl⟩, h1⟩⟩
    rcases h0 with rfl | h0 <;> rcases h1 with h1 | h1
    · rw [Fin.val_zero] at hxmod; omega
    · rw [Fin.val_zero] at hxmod; omega
    · have hv := congrArg Fin.val h1; dsimp only at hv; omega
    · rw [cycleGraph_adj_iff_val (by omega), Fin.val_zero] at h0
      rw [cycleGraph_adj_iff_val (by omega)] at h1; dsimp only at h1; omega

/-- Exact profile of `PaperLib.SimpleGraph.oddCycleBaseGadget`:
`(oddCycleBaseGadget k hk).profile = (k, 1, k, k - 2)` for every `2 ≤ k`. -/
theorem oddCycleBaseGadget_profile (k : ℕ) (hk : 2 ≤ k) :
    (oddCycleBaseGadget k hk).profile = (k, 1, k, k - 2) := by
  have hI : (oddCycleBaseGadget k hk).I.card = k := by
    change (oddCycleEvenSet k).card = k
    rw [oddCycleEvenSet, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
    intro u v h; have hv := congrArg Fin.val h; dsimp only at hv; exact Subtype.ext (by omega)
  have hS : (oddCycleBaseGadget k hk).S.card = 1 :=
    Finset.card_singleton (0 : Fin (2 * k + 1))
  have hX : (oddCycleBaseGadget k hk).X.card = k := by
    change (oddCycleOddSet k).card = k
    rw [oddCycleOddSet, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
    intro u v h; have hv := congrArg Fin.val h; dsimp only at hv; exact Subtype.ext (by omega)
  have hfree : (oddCycleBaseGadget k hk).freeX =
      (oddCycleOddSet k).filter fun x : Fin (2 * k + 1) ↦ x.val ≠ 1 ∧ x.val ≠ 2 * k - 1 := by
    ext x
    rw [StrongProdGadget.mem_freeX, Finset.mem_filter]
    simp only [setClosedNeighborSet_eq_biUnion_closedNeighborSet, Set.mem_iUnion, Set.mem_range,
      mem_closedNeighborSet, Subtype.exists, not_exists]
    have hX_mem : x ∈ (oddCycleBaseGadget k hk).X ↔ x ∈ oddCycleOddSet k := Iff.rfl
    have hS_mem : ∀ s : Fin (2 * k + 1), s ∈ (oddCycleBaseGadget k hk).S ↔ s = 0 :=
      fun _ ↦ Finset.mem_singleton
    have hf0 : ∀ (s : Fin (2 * k + 1)) (hs : s ∈ (oddCycleBaseGadget k hk).S),
        (oddCycleBaseGadget k hk).f₀ ⟨s, hs⟩ = 0 := fun _ _ ↦ rfl
    have hf1 : ∀ (s : Fin (2 * k + 1)) (hs : s ∈ (oddCycleBaseGadget k hk).S),
        (oddCycleBaseGadget k hk).f₁ ⟨s, hs⟩ = ⟨2 * k, by omega⟩ := fun _ _ ↦ rfl
    rw [hX_mem, mem_oddCycleOddSet]; simp only [hf0, hf1, hS_mem]
    constructor
    · rintro ⟨hx, h0, h1⟩
      refine ⟨hx, fun hx1 ↦ h0 0 ⟨0, rfl, rfl⟩ (Or.inr ?_),
        fun hxk ↦ h1 ⟨2 * k, by omega⟩ ⟨0, rfl, rfl⟩ (Or.inr ?_)⟩
      · rw [cycleGraph_adj_iff_val (by omega), Fin.val_zero]; left; omega
      · rw [cycleGraph_adj_iff_val (by omega)]; right; left; dsimp only; omega
    · rintro ⟨⟨hxmod, hxlt⟩, hx1, hxk⟩
      refine ⟨⟨hxmod, hxlt⟩, ?_, ?_⟩
      · rintro y ⟨_, rfl, rfl⟩ (rfl | h0)
        · rw [Fin.val_zero] at hxmod; omega
        · rw [cycleGraph_adj_iff_val (by omega), Fin.val_zero] at h0; omega
      · rintro y ⟨_, rfl, rfl⟩ (heq | h1)
        · have hv := congrArg Fin.val heq; dsimp only at hv; omega
        · rw [cycleGraph_adj_iff_val (by omega)] at h1; dsimp only at h1; omega
  have hfree_card : (oddCycleBaseGadget k hk).freeX.card = k - 2 := by
    rw [hfree]
    have hsplit : oddCycleOddSet k =
        (oddCycleOddSet k).filter (fun x : Fin (2 * k + 1) ↦ x.val ≠ 1 ∧ x.val ≠ 2 * k - 1) ∪
          {⟨1, by omega⟩, ⟨2 * k - 1, by omega⟩} := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        mem_oddCycleOddSet, Fin.ext_iff]
      omega
    have hdisj : Disjoint
        ((oddCycleOddSet k).filter fun x : Fin (2 * k + 1) ↦ x.val ≠ 1 ∧ x.val ≠ 2 * k - 1)
        {⟨1, by omega⟩, ⟨2 * k - 1, by omega⟩} := by
      rw [Finset.disjoint_left]; intro x hx hpair
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        at hx hpair
      omega
    have hpair_card : ({⟨1, by omega⟩, ⟨2 * k - 1, by omega⟩} :
        Finset (Fin (2 * k + 1))).card = 2 := Finset.card_pair fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only at hv; omega
    have hcard_eq := congrArg Finset.card hsplit
    rw [Finset.card_union_of_disjoint hdisj, hpair_card] at hcard_eq
    have hodd_card : (oddCycleOddSet k).card = k := hX
    omega
  rw [StrongProdGadget.profile_def, hI, hS, hX, hfree_card]

end OddCycleBaseGadget

end PaperLib.SimpleGraph
