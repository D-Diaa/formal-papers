module

public import PaperLib.Combinatorics.Hypergraph.TightPath
public import PaperLib.Combinatorics.Ramsey.ConnectedCycle.SliceInduced

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Double Tight-Path Counting, Good-Endpoint Chunks, and Bridgeable Simplex Pairs

Second-moment polyadic counting on `bothEndsDoublePath k M` (`3 ≤ k`, `3 * k ≤ M`), obtained by
gluing two copies of `tightPath k M` along both their initial `(k - 1)`-prefix and terminal
`(k - 1)`-suffix:

1. **Double tight-path hypergraph (`bothEndsDoublePath`)**: exact branch disjointness, projection
   `ccProjBoth` injective on every hyperedge, and the exact polynomial identity
   `expectedPartiteCopies (bothEndsDoublePath hk hM) n d dke_b * E_end ^ 2 = E_path ^ 2`.
2. **Cauchy–Schwarz bridge density (`exists_bridgeable_tightPath_pairs`)**: in any regular
   `M`-partite `k`-complex `(J, Q)` (`#(Q u) = n ≥ n₀`), at least `99 / 100` of all supported
   endpoint pairs `(x, y) ∈ ccTupleStart ×ˢ ccTupleEnd` belong to `ccBridgeablePairs`.
3. **Good-endpoint chunk selection and one-sided good partner sets**:
   `exists_tightPath_copy_between_good_sets`, `ccGoodLeft`, `ccGoodRight`,
   `card_ccGoodLeft_ge`, and `card_ccGoodRight_ge`.

## Main declarations

- `Combinatorics.ccEmbBoth₁`, `Combinatorics.ccEmbBoth₂`, `Combinatorics.ccProjBoth`,
  `Combinatorics.bothEndsDoublePath`
- `Combinatorics.ccStartIdx`, `Combinatorics.ccEndIdx`, `Combinatorics.ccTupleAt`,
  `Combinatorics.ccTupleStart`, `Combinatorics.ccTupleEnd`, `Combinatorics.ccBridgeablePairs`
- `Combinatorics.exists_bridgeable_tightPath_pairs`
- `Combinatorics.exists_tightPath_copy_between_good_sets`
- `Combinatorics.ccGoodLeft`, `Combinatorics.ccGoodRight`,
  `Combinatorics.card_ccGoodLeft_ge`, `Combinatorics.card_ccGoodRight_ge`
-/

@[expose] public section

open Finset

namespace Combinatorics

open TauCeti TauCeti.UniformHypergraph TauCeti.HypergraphComplex

section DoublePath

/-- First-branch vertex embedding `Fin M → Fin (2 * M - 2 * (k - 1))` (`3 ≤ k`, `3 * k ≤ M`). -/
def ccEmbBoth₁ {k M : ℕ} (hk : 3 ≤ k) (hM : 3 * k ≤ M) (u : Fin M) :
    Fin (2 * M - 2 * (k - 1)) :=
  ⟨u.1, by omega⟩

/-- Second-branch vertex embedding `Fin M → Fin (2 * M - 2 * (k - 1))` sharing prefix
`0 .. k - 2` and suffix `M - (k - 1) .. M - 1` with `ccEmbBoth₁` and mapping interior vertices to
`M .. 2 * M - 2 * (k - 1) - 1`. -/
def ccEmbBoth₂ {k M : ℕ} (hk : 3 ≤ k) (hM : 3 * k ≤ M) (u : Fin M) :
    Fin (2 * M - 2 * (k - 1)) :=
  ⟨if u.1 < k - 1 then u.1
    else if M - (k - 1) ≤ u.1 then u.1
    else M + (u.1 - (k - 1)), by
    have hu := u.2
    split_ifs with h1 h2
    · omega
    · omega
    · omega⟩

/-- Canonical part projection `Fin (2 * M - 2 * (k - 1)) → Fin M` folding both branches back onto
`Fin M`. -/
def ccProjBoth {k M : ℕ} (hk : 3 ≤ k) (hM : 3 * k ≤ M)
    (w : Fin (2 * M - 2 * (k - 1))) : Fin M :=
  if h : w.1 < M then
    ⟨w.1, h⟩
  else
    ⟨(k - 1) + (w.1 - M), by omega⟩

private lemma injective_ccEmbBoth₁ {k M : ℕ} (hk : 3 ≤ k) (hM : 3 * k ≤ M) :
    Function.Injective (ccEmbBoth₁ hk hM) := by
  intro u₁ u₂ hEq
  exact Fin.ext (by simpa [ccEmbBoth₁] using congrArg Fin.val hEq)

private lemma injective_ccEmbBoth₂ {k M : ℕ} (hk : 3 ≤ k) (hM : 3 * k ≤ M) :
    Function.Injective (ccEmbBoth₂ hk hM) := by
  intro u₁ u₂ hEq
  have hval := congrArg Fin.val hEq
  dsimp [ccEmbBoth₂] at hval
  split_ifs at hval with h1a h1b h2a h2b h2c
  all_goals exact Fin.ext (by omega)

private lemma ccProjBoth_emb₁ {k M : ℕ} (hk : 3 ≤ k) (hM : 3 * k ≤ M) (u : Fin M) :
    ccProjBoth hk hM (ccEmbBoth₁ hk hM u) = u := by
  dsimp [ccProjBoth, ccEmbBoth₁]
  simp only [u.2, ↓reduceDIte]

private lemma ccProjBoth_emb₂ {k M : ℕ} (hk : 3 ≤ k) (hM : 3 * k ≤ M) (u : Fin M) :
    ccProjBoth hk hM (ccEmbBoth₂ hk hM u) = u := by
  dsimp [ccProjBoth, ccEmbBoth₂]
  by_cases h1 : u.1 < k - 1
  · simp only [h1, ↓reduceIte, u.2, ↓reduceDIte]
  · by_cases h2 : M - (k - 1) ≤ u.1
    · simp only [h1, h2, ↓reduceIte, u.2, ↓reduceDIte]
    · have hge : ¬ (M + (u.1 - (k - 1)) < M) := by omega
      simp only [h1, h2, ↓reduceIte, hge, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      omega

/-- Two copies of `tightPath k M` glued along their initial `(k - 1)`-tuple and terminal
`(k - 1)`-tuple on `Fin (2 * M - 2 * (k - 1))`. -/
def bothEndsDoublePath {k M : ℕ} (hk : 3 ≤ k) (hM : 3 * k ≤ M) :
    UniformHypergraph k (Fin (2 * M - 2 * (k - 1))) where
  edges :=
    (tightPath k M).edges.image (fun e ↦ e.image (ccEmbBoth₁ hk hM)) ∪
      (tightPath k M).edges.image (fun e ↦ e.image (ccEmbBoth₂ hk hM))
  edge_card f hf := by
    rcases mem_union.mp hf with hf1 | hf2
    · rcases mem_image.mp hf1 with ⟨e, he, rfl⟩
      rw [card_image_of_injective e (injective_ccEmbBoth₁ hk hM)]
      exact (tightPath k M).edge_card e he
    · rcases mem_image.mp hf2 with ⟨e, he, rfl⟩
      rw [card_image_of_injective e (injective_ccEmbBoth₂ hk hM)]
      exact (tightPath k M).edge_card e he

private lemma disjoint_branches_bothEnds {k M : ℕ} (hk : 3 ≤ k) (hM : 3 * k ≤ M) :
    Disjoint ((tightPath k M).edges.image (fun e ↦ e.image (ccEmbBoth₁ hk hM)))
      ((tightPath k M).edges.image (fun e ↦ e.image (ccEmbBoth₂ hk hM))) := by
  refine Finset.disjoint_left.mpr fun f hf1 hf2 ↦ ?_
  rcases mem_image.mp hf1 with ⟨e₁, _, rfl⟩
  rcases mem_image.mp hf2 with ⟨e₂, he₂, hEq⟩
  rcases mem_tightPath_edges_iff.mp he₂ with ⟨i, hi, rfl⟩
  let u_mid : Fin M := ⟨if i < k - 1 then k - 1 else i, by
    split_ifs with hlt
    · omega
    · omega⟩
  have hu_mem : u_mid ∈ tightPathEdge k M i := by
    rw [mem_tightPathEdge_iff]
    dsimp [u_mid]
    split_ifs with hlt
    · omega
    · omega
  have hu_bounds : k - 1 ≤ u_mid.1 ∧ u_mid.1 < M - (k - 1) := by
    dsimp [u_mid]
    split_ifs with hlt
    · omega
    · omega
  have hw_mem1 : ccEmbBoth₂ hk hM u_mid ∈ e₁.image (ccEmbBoth₁ hk hM) :=
    hEq ▸ mem_image_of_mem (ccEmbBoth₂ hk hM) hu_mem
  rcases mem_image.mp hw_mem1 with ⟨u₁, _, hu₁_eq⟩
  have hval := congrArg Fin.val hu₁_eq
  dsimp [ccEmbBoth₁, ccEmbBoth₂] at hval
  have hnot1 : ¬ (u_mid.1 < k - 1) := by omega
  have hnot2 : ¬ (M - (k - 1) ≤ u_mid.1) := by omega
  simp only [hnot1, hnot2, ↓reduceIte] at hval
  have hu₁_lt : u₁.1 < M := u₁.2
  omega

private lemma injOn_ccProjBoth_of_mem_edges {k M : ℕ} (hk : 3 ≤ k) (hM : 3 * k ≤ M)
    {f : Finset (Fin (2 * M - 2 * (k - 1)))} (hf : f ∈ (bothEndsDoublePath hk hM).edges) :
    Set.InjOn (ccProjBoth hk hM) (f : Set (Fin (2 * M - 2 * (k - 1)))) ∧
      f.image (ccProjBoth hk hM) ∈ (tightPath k M).edges := by
  rcases mem_union.mp hf with hf1 | hf2
  · rcases mem_image.mp hf1 with ⟨e, he, rfl⟩
    have himg : (e.image (ccEmbBoth₁ hk hM)).image (ccProjBoth hk hM) = e := by
      rw [image_image]
      have hcomp : (ccProjBoth hk hM) ∘ (ccEmbBoth₁ hk hM) = id :=
        funext (ccProjBoth_emb₁ hk hM)
      rw [hcomp, image_id]
    refine ⟨fun w₁ hw₁ w₂ hw₂ hEq ↦ ?_, by rwa [himg]⟩
    rcases mem_image.mp hw₁ with ⟨u₁, _, rfl⟩
    rcases mem_image.mp hw₂ with ⟨u₂, _, rfl⟩
    rw [ccProjBoth_emb₁, ccProjBoth_emb₁] at hEq
    rw [hEq]
  · rcases mem_image.mp hf2 with ⟨e, he, rfl⟩
    have himg : (e.image (ccEmbBoth₂ hk hM)).image (ccProjBoth hk hM) = e := by
      rw [image_image]
      have hcomp : (ccProjBoth hk hM) ∘ (ccEmbBoth₂ hk hM) = id :=
        funext (ccProjBoth_emb₂ hk hM)
      rw [hcomp, image_id]
    refine ⟨fun w₁ hw₁ w₂ hw₂ hEq ↦ ?_, by rwa [himg]⟩
    rcases mem_image.mp hw₁ with ⟨u₁, _, rfl⟩
    rcases mem_image.mp hw₂ with ⟨u₂, _, rfl⟩
    rw [ccProjBoth_emb₂, ccProjBoth_emb₂] at hEq
    rw [hEq]

private def covSubsets {k m : ℕ} (F : UniformHypergraph k (Fin m)) (j : ℕ) :
    Finset (Finset (Fin m)) :=
  ((univ : Finset (Fin m)).powersetCard j).filter fun S ↦ ∃ e ∈ F.edges, S ⊆ e

private lemma card_covSubsets_bothEnds {k M j : ℕ} (hk : 3 ≤ k) (hM : 3 * k ≤ M)
    (hj : j ∈ Icc 2 (k - 1)) :
    #(covSubsets (bothEndsDoublePath hk hM) j) + 2 * ((k - 1).choose j) =
      2 * #(covSubsets (tightPath k M) j) := by
  obtain ⟨hj2, hjk1⟩ := mem_Icc.mp hj
  set M₂ := 2 * M - 2 * (k - 1)
  let C₀ := covSubsets (tightPath k M) j
  let C₁ := C₀.image (fun S ↦ S.image (ccEmbBoth₁ hk hM))
  let C₂ := C₀.image (fun S ↦ S.image (ccEmbBoth₂ hk hM))
  have hC₁_card : #C₁ = #C₀ :=
    card_image_of_injective C₀ (image_injective (injective_ccEmbBoth₁ hk hM))
  have hC₂_card : #C₂ = #C₀ :=
    card_image_of_injective C₀ (image_injective (injective_ccEmbBoth₂ hk hM))
  have hunion_eq : covSubsets (bothEndsDoublePath hk hM) j = C₁ ∪ C₂ := by
    ext S
    simp only [covSubsets, mem_filter, mem_powersetCard, subset_univ, true_and, mem_union, C₁, C₂,
      C₀, mem_image]
    constructor
    · rintro ⟨hSc, f, hf, hSf⟩
      rcases mem_union.mp hf with hf1 | hf2
      · rcases mem_image.mp hf1 with ⟨e, he, rfl⟩
        let S₀ := S.image (ccProjBoth hk hM)
        have hS₀_img : S₀.image (ccEmbBoth₁ hk hM) = S := by
          ext w
          simp only [S₀, mem_image]
          refine ⟨fun ⟨_, ⟨w', hw'S, rfl⟩, hEq⟩ ↦ ?_, fun hwS ↦ ?_⟩
          · rcases mem_image.mp (hSf hw'S) with ⟨u, _, rfl⟩
            rw [ccProjBoth_emb₁] at hEq
            exact hEq ▸ hw'S
          · rcases mem_image.mp (hSf hwS) with ⟨u, _, rfl⟩
            exact ⟨u, ⟨ccEmbBoth₁ hk hM u, hwS, ccProjBoth_emb₁ hk hM u⟩, rfl⟩
        have hS₀_card : #S₀ = j := by
          rw [← card_image_of_injective S₀ (injective_ccEmbBoth₁ hk hM), hS₀_img, hSc]
        have hS₀_sub : S₀ ⊆ e := by
          intro u hu
          rcases mem_image.mp hu with ⟨w, hwS, rfl⟩
          rcases mem_image.mp (hSf hwS) with ⟨u', hu'e, rfl⟩
          rwa [ccProjBoth_emb₁]
        exact Or.inl ⟨S₀, ⟨hS₀_card, e, he, hS₀_sub⟩, hS₀_img⟩
      · rcases mem_image.mp hf2 with ⟨e, he, rfl⟩
        let S₀ := S.image (ccProjBoth hk hM)
        have hS₀_img : S₀.image (ccEmbBoth₂ hk hM) = S := by
          ext w
          simp only [S₀, mem_image]
          refine ⟨fun ⟨_, ⟨w', hw'S, rfl⟩, hEq⟩ ↦ ?_, fun hwS ↦ ?_⟩
          · rcases mem_image.mp (hSf hw'S) with ⟨u, _, rfl⟩
            rw [ccProjBoth_emb₂] at hEq
            exact hEq ▸ hw'S
          · rcases mem_image.mp (hSf hwS) with ⟨u, _, rfl⟩
            exact ⟨u, ⟨ccEmbBoth₂ hk hM u, hwS, ccProjBoth_emb₂ hk hM u⟩, rfl⟩
        have hS₀_card : #S₀ = j := by
          rw [← card_image_of_injective S₀ (injective_ccEmbBoth₂ hk hM), hS₀_img, hSc]
        have hS₀_sub : S₀ ⊆ e := by
          intro u hu
          rcases mem_image.mp hu with ⟨w, hwS, rfl⟩
          rcases mem_image.mp (hSf hwS) with ⟨u', hu'e, rfl⟩
          rwa [ccProjBoth_emb₂]
        exact Or.inr ⟨S₀, ⟨hS₀_card, e, he, hS₀_sub⟩, hS₀_img⟩
    · rintro (⟨S₀, ⟨hS₀c, e, he, hS₀e⟩, rfl⟩ | ⟨S₀, ⟨hS₀c, e, he, hS₀e⟩, rfl⟩)
      · exact ⟨by rw [card_image_of_injective S₀ (injective_ccEmbBoth₁ hk hM), hS₀c],
          e.image (ccEmbBoth₁ hk hM), mem_union_left _ (mem_image_of_mem _ he),
          image_subset_image hS₀e⟩
      · exact ⟨by rw [card_image_of_injective S₀ (injective_ccEmbBoth₂ hk hM), hS₀c],
          e.image (ccEmbBoth₂ hk hM), mem_union_right _ (mem_image_of_mem _ he),
          image_subset_image hS₀e⟩
  let X_set : Finset (Fin M₂) := univ.filter (fun w ↦ w.1 < k - 1)
  let Y_set : Finset (Fin M₂) := univ.filter (fun w ↦ M - (k - 1) ≤ w.1 ∧ w.1 < M)
  have hX_card : #X_set = k - 1 := by
    have hbij : #X_set = #(range (k - 1)) := by
      refine card_bij (fun w _ ↦ w.1)
        (fun w hw ↦ mem_range.mpr (mem_filter.mp hw).2)
        (fun _ _ _ _ hEq ↦ Fin.ext hEq)
        (fun a ha ↦ by
          have har := mem_range.mp ha
          exact ⟨⟨a, by omega⟩, mem_filter.mpr ⟨mem_univ _, har⟩, rfl⟩)
    rw [hbij, card_range]
  have hY_card : #Y_set = k - 1 := by
    have hbij : #Y_set = #(range (k - 1)) := by
      refine card_bij (fun w _ ↦ w.1 - (M - (k - 1)))
        (fun w hw ↦ by
          have h := (mem_filter.mp hw).2
          exact mem_range.mpr (by omega))
        (fun w₁ hw₁ w₂ hw₂ hEq ↦ by
          have h1 := (mem_filter.mp hw₁).2
          have h2 := (mem_filter.mp hw₂).2
          exact Fin.ext (by omega))
        (fun a ha ↦ by
          have har := mem_range.mp ha
          refine ⟨⟨M - (k - 1) + a, by omega⟩,
            mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
          · dsimp
            omega
          · dsimp
            omega
          · dsimp
            omega)
    rw [hbij, card_range]
  have hinter_eq : C₁ ∩ C₂ = X_set.powersetCard j ∪ Y_set.powersetCard j := by
    ext S
    simp only [mem_inter, mem_union, mem_powersetCard]
    constructor
    · rintro ⟨hS1, hS2⟩
      rcases mem_image.mp hS1 with ⟨S₁, hS₁_mem, hS₁_eq⟩
      rcases mem_image.mp hS2 with ⟨S₂, _, hS₂_eq⟩
      obtain ⟨hS₁_pow, e₁, he₁, hS₁_sub⟩ := mem_filter.mp hS₁_mem
      have hSc : #S = j := by
        rw [← hS₁_eq, card_image_of_injective S₁ (injective_ccEmbBoth₁ hk hM),
          (mem_powersetCard.mp hS₁_pow).2]
      rcases mem_tightPath_edges_iff.mp he₁ with ⟨i₁, hi₁, rfl⟩
      have hw_cases : ∀ w ∈ S, w.1 < k - 1 ∨ (M - (k - 1) ≤ w.1 ∧ w.1 < M) := by
        intro w hwS
        have hw1 : w ∈ S₁.image (ccEmbBoth₁ hk hM) := hS₁_eq ▸ hwS
        have hw2 : w ∈ S₂.image (ccEmbBoth₂ hk hM) := hS₂_eq ▸ hwS
        rcases mem_image.mp hw1 with ⟨u₁, _, rfl⟩
        rcases mem_image.mp hw2 with ⟨u₂, _, hu₂_eq⟩
        have hval := congrArg Fin.val hu₂_eq
        dsimp [ccEmbBoth₁, ccEmbBoth₂] at hval
        by_cases ha : u₂.1 < k - 1
        · simp only [ha, ↓reduceIte] at hval
          exact Or.inl (hval ▸ ha)
        · by_cases hb : M - (k - 1) ≤ u₂.1
          · simp only [ha, hb, ↓reduceIte] at hval
            exact Or.inr ⟨hval ▸ hb, u₁.2⟩
          · simp only [ha, hb, ↓reduceIte] at hval
            have hu₁_lt : u₁.1 < M := u₁.2
            omega
      obtain ⟨w₀, hw₀⟩ := card_pos.mp (by omega : 0 < #S)
      rcases hw_cases w₀ hw₀ with hw₀X | hw₀Y
      · refine Or.inl ⟨fun w hwS ↦ mem_filter.mpr ⟨mem_univ w, ?_⟩, hSc⟩
        rcases hw_cases w hwS with hwX | hwY
        · exact hwX
        · have hw₀_im : w₀ ∈ S₁.image (ccEmbBoth₁ hk hM) := hS₁_eq ▸ hw₀
          have hw_im : w ∈ S₁.image (ccEmbBoth₁ hk hM) := hS₁_eq ▸ hwS
          rcases mem_image.mp hw₀_im with ⟨u₀, hu₀S, rfl⟩
          rcases mem_image.mp hw_im with ⟨u, huS, rfl⟩
          have hu₀_e := mem_tightPathEdge_iff.mp (hS₁_sub hu₀S)
          have hu_e := mem_tightPathEdge_iff.mp (hS₁_sub huS)
          dsimp [ccEmbBoth₁] at hw₀X hwY
          omega
      · refine Or.inr ⟨fun w hwS ↦ mem_filter.mpr ⟨mem_univ w, ?_⟩, hSc⟩
        rcases hw_cases w hwS with hwX | hwY
        · have hw₀_im : w₀ ∈ S₁.image (ccEmbBoth₁ hk hM) := hS₁_eq ▸ hw₀
          have hw_im : w ∈ S₁.image (ccEmbBoth₁ hk hM) := hS₁_eq ▸ hwS
          rcases mem_image.mp hw₀_im with ⟨u₀, hu₀S, rfl⟩
          rcases mem_image.mp hw_im with ⟨u, huS, rfl⟩
          have hu₀_e := mem_tightPathEdge_iff.mp (hS₁_sub hu₀S)
          have hu_e := mem_tightPathEdge_iff.mp (hS₁_sub huS)
          dsimp [ccEmbBoth₁] at hw₀Y hwX
          omega
        · exact hwY
    · rintro (⟨hSX, hSc⟩ | ⟨hSY, hSc⟩)
      · let S₀ := S.image (ccProjBoth hk hM)
        have hS₀_e1 : S₀.image (ccEmbBoth₁ hk hM) = S := by
          ext w
          simp only [S₀, mem_image]
          refine ⟨fun ⟨_, ⟨w', hw'S, rfl⟩, hEq⟩ ↦ ?_, fun hwS ↦ ?_⟩
          · have hw'lt : w'.1 < k - 1 := (mem_filter.mp (hSX hw'S)).2
            have hw'M : w'.1 < M := by omega
            have h1 : ccEmbBoth₁ hk hM (ccProjBoth hk hM w') = w' := by
              dsimp [ccEmbBoth₁, ccProjBoth]
              simp only [hw'M, ↓reduceDIte]
            exact (hEq.symm.trans h1) ▸ hw'S
          · have hwlt : w.1 < k - 1 := (mem_filter.mp (hSX hwS)).2
            have hwM : w.1 < M := by omega
            refine ⟨ccProjBoth hk hM w, ⟨w, hwS, rfl⟩, ?_⟩
            dsimp [ccEmbBoth₁, ccProjBoth]
            simp only [hwM, ↓reduceDIte]
        have hS₀_e2 : S₀.image (ccEmbBoth₂ hk hM) = S := by
          rw [← hS₀_e1]
          refine image_congr fun u hu ↦ ?_
          rcases mem_image.mp hu with ⟨w, hwS, rfl⟩
          have hwlt : w.1 < k - 1 := (mem_filter.mp (hSX hwS)).2
          have hwM : w.1 < M := by omega
          dsimp [ccEmbBoth₁, ccEmbBoth₂, ccProjBoth]
          simp only [hwM, ↓reduceDIte, hwlt, ↓reduceIte]
        have hS₀_card : #S₀ = j := by
          rw [← card_image_of_injective S₀ (injective_ccEmbBoth₁ hk hM), hS₀_e1, hSc]
        have hS₀_cov : S₀ ∈ C₀ := by
          refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ S₀, hS₀_card⟩,
            tightPathEdge k M 0, mem_tightPath_edges_iff.mpr ⟨0, by omega, rfl⟩, fun u hu ↦ ?_⟩
          rcases mem_image.mp hu with ⟨w, hwS, rfl⟩
          have hwlt : w.1 < k - 1 := (mem_filter.mp (hSX hwS)).2
          have hwM : w.1 < M := by omega
          rw [mem_tightPathEdge_iff]
          dsimp [ccProjBoth]
          simp only [hwM, ↓reduceDIte]
          omega
        exact ⟨mem_image.mpr ⟨S₀, hS₀_cov, hS₀_e1⟩, mem_image.mpr ⟨S₀, hS₀_cov, hS₀_e2⟩⟩
      · let S₀ := S.image (ccProjBoth hk hM)
        have hS₀_e1 : S₀.image (ccEmbBoth₁ hk hM) = S := by
          ext w
          simp only [S₀, mem_image]
          refine ⟨fun ⟨_, ⟨w', hw'S, rfl⟩, hEq⟩ ↦ ?_, fun hwS ↦ ?_⟩
          · have hw'M : w'.1 < M := (mem_filter.mp (hSY hw'S)).2.2
            have h1 : ccEmbBoth₁ hk hM (ccProjBoth hk hM w') = w' := by
              dsimp [ccEmbBoth₁, ccProjBoth]
              simp only [hw'M, ↓reduceDIte]
            exact (hEq.symm.trans h1) ▸ hw'S
          · have hwM : w.1 < M := (mem_filter.mp (hSY hwS)).2.2
            refine ⟨ccProjBoth hk hM w, ⟨w, hwS, rfl⟩, ?_⟩
            dsimp [ccEmbBoth₁, ccProjBoth]
            simp only [hwM, ↓reduceDIte]
        have hS₀_e2 : S₀.image (ccEmbBoth₂ hk hM) = S := by
          rw [← hS₀_e1]
          refine image_congr fun u hu ↦ ?_
          rcases mem_image.mp hu with ⟨w, hwS, rfl⟩
          obtain ⟨hwge, hwM⟩ := (mem_filter.mp (hSY hwS)).2
          have hnotlt : ¬ (w.1 < k - 1) := by omega
          dsimp [ccEmbBoth₁, ccEmbBoth₂, ccProjBoth]
          simp only [hwM, ↓reduceDIte, hnotlt, hwge, ↓reduceIte]
        have hS₀_card : #S₀ = j := by
          rw [← card_image_of_injective S₀ (injective_ccEmbBoth₁ hk hM), hS₀_e1, hSc]
        have hS₀_cov : S₀ ∈ C₀ := by
          refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ S₀, hS₀_card⟩,
            tightPathEdge k M (M - k), mem_tightPath_edges_iff.mpr ⟨M - k, by omega, rfl⟩,
            fun u hu ↦ ?_⟩
          rcases mem_image.mp hu with ⟨w, hwS, rfl⟩
          obtain ⟨hwge, hwM⟩ := (mem_filter.mp (hSY hwS)).2
          rw [mem_tightPathEdge_iff]
          dsimp [ccProjBoth]
          simp only [hwM, ↓reduceDIte]
          omega
        exact ⟨mem_image.mpr ⟨S₀, hS₀_cov, hS₀_e1⟩, mem_image.mpr ⟨S₀, hS₀_cov, hS₀_e2⟩⟩
  have hdisj_XY : Disjoint (X_set.powersetCard j) (Y_set.powersetCard j) := by
    refine Finset.disjoint_left.mpr fun S hSX hSY ↦ ?_
    have hSc : #S = j := (mem_powersetCard.mp hSX).2
    obtain ⟨w, hwS⟩ := card_pos.mp (by omega : 0 < #S)
    have h1 := (mem_filter.mp ((mem_powersetCard.mp hSX).1 hwS)).2
    have h2 := (mem_filter.mp ((mem_powersetCard.mp hSY).1 hwS)).2.1
    omega
  have hinter_card : #(C₁ ∩ C₂) = 2 * ((k - 1).choose j) := by
    rw [hinter_eq, card_union_of_disjoint hdisj_XY, card_powersetCard, card_powersetCard, hX_card,
      hY_card, two_mul]
  have hsum := card_union_add_card_inter C₁ C₂
  rw [← hunion_eq, hinter_card, hC₁_card, hC₂_card, ← two_mul] at hsum
  exact hsum

private lemma expectedPartiteCopies_bothEnds_mul_sq {k M n : ℕ} (hk : 3 ≤ k) (hM : 3 * k ≤ M)
    (d : ℕ → ℝ) (dke : Finset (Fin M) → ℝ) :
    expectedPartiteCopies (bothEndsDoublePath hk hM) n d
        (fun f ↦ dke (f.image (ccProjBoth hk hM))) *
      ((n : ℝ) ^ (k - 1) * ∏ j ∈ Icc 2 (k - 1), (d j) ^ ((k - 1).choose j)) ^ 2 =
      (expectedPartiteCopies (tightPath k M) n d dke) ^ 2 := by
  rw [expectedPartiteCopies_def, expectedPartiteCopies_def]
  have hprod_dke : (∏ f ∈ (bothEndsDoublePath hk hM).edges, dke (f.image (ccProjBoth hk hM))) =
      (∏ e ∈ (tightPath k M).edges, dke e) ^ 2 := by
    dsimp [bothEndsDoublePath]
    rw [prod_union (disjoint_branches_bothEnds hk hM),
      prod_image (image_injective (injective_ccEmbBoth₁ hk hM)).injOn,
      prod_image (image_injective (injective_ccEmbBoth₂ hk hM)).injOn]
    have h1 : ∀ e ∈ (tightPath k M).edges,
        (e.image (ccEmbBoth₁ hk hM)).image (ccProjBoth hk hM) = e := by
      intro e _
      rw [image_image, show (ccProjBoth hk hM) ∘ (ccEmbBoth₁ hk hM) = id from
        funext (ccProjBoth_emb₁ hk hM), image_id]
    have h2 : ∀ e ∈ (tightPath k M).edges,
        (e.image (ccEmbBoth₂ hk hM)).image (ccProjBoth hk hM) = e := by
      intro e _
      rw [image_image, show (ccProjBoth hk hM) ∘ (ccEmbBoth₂ hk hM) = id from
        funext (ccProjBoth_emb₂ hk hM), image_id]
    rw [prod_congr rfl fun e he ↦ congrArg dke (h1 e he),
      prod_congr rfl fun e he ↦ congrArg dke (h2 e he), sq]
  have hprod_d : (∏ j ∈ Icc 2 (k - 1), (d j) ^ #(covSubsets (bothEndsDoublePath hk hM) j)) *
      (∏ j ∈ Icc 2 (k - 1), (d j) ^ ((k - 1).choose j)) ^ 2 =
      (∏ j ∈ Icc 2 (k - 1), (d j) ^ #(covSubsets (tightPath k M) j)) ^ 2 := by
    rw [sq, ← prod_mul_distrib, ← prod_mul_distrib, sq, ← prod_mul_distrib]
    refine prod_congr rfl fun j hj ↦ ?_
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    have hcov := card_covSubsets_bothEnds hk hM hj
    omega
  have hpow_n : (n : ℝ) ^ (2 * M - 2 * (k - 1)) * ((n : ℝ) ^ (k - 1)) ^ 2 =
      ((n : ℝ) ^ M) ^ 2 := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    omega
  change (n : ℝ) ^ (2 * M - 2 * (k - 1)) *
      (∏ j ∈ Icc 2 (k - 1), (d j) ^ #(covSubsets (bothEndsDoublePath hk hM) j)) *
      (∏ f ∈ (bothEndsDoublePath hk hM).edges, dke (f.image (ccProjBoth hk hM))) *
      ((n : ℝ) ^ (k - 1) * ∏ j ∈ Icc 2 (k - 1), (d j) ^ ((k - 1).choose j)) ^ 2 =
    ((n : ℝ) ^ M * (∏ j ∈ Icc 2 (k - 1), (d j) ^ #(covSubsets (tightPath k M) j)) *
      (∏ e ∈ (tightPath k M).edges, dke e)) ^ 2
  calc (n : ℝ) ^ (2 * M - 2 * (k - 1)) *
        (∏ j ∈ Icc 2 (k - 1), (d j) ^ #(covSubsets (bothEndsDoublePath hk hM) j)) *
        (∏ f ∈ (bothEndsDoublePath hk hM).edges, dke (f.image (ccProjBoth hk hM))) *
        ((n : ℝ) ^ (k - 1) * ∏ j ∈ Icc 2 (k - 1), (d j) ^ ((k - 1).choose j)) ^ 2
      = ((n : ℝ) ^ (2 * M - 2 * (k - 1)) * ((n : ℝ) ^ (k - 1)) ^ 2) *
          ((∏ j ∈ Icc 2 (k - 1), (d j) ^ #(covSubsets (bothEndsDoublePath hk hM) j)) *
            (∏ j ∈ Icc 2 (k - 1), (d j) ^ ((k - 1).choose j)) ^ 2) *
          (∏ f ∈ (bothEndsDoublePath hk hM).edges, dke (f.image (ccProjBoth hk hM))) := by ring
    _ = ((n : ℝ) ^ M) ^ 2 *
          (∏ j ∈ Icc 2 (k - 1), (d j) ^ #(covSubsets (tightPath k M) j)) ^ 2 *
          (∏ e ∈ (tightPath k M).edges, dke e) ^ 2 := by rw [hpow_n, hprod_d, hprod_dke]
    _ = ((n : ℝ) ^ M * (∏ j ∈ Icc 2 (k - 1), (d j) ^ #(covSubsets (tightPath k M) j)) *
          (∏ e ∈ (tightPath k M).edges, dke e)) ^ 2 := by ring

/-- Left `(k - 1)`-prefix embedding `Fin (k - 1) → Fin M` (`k - 1 ≤ M`). -/
def ccStartIdx {k M : ℕ} (hM : k - 1 ≤ M) (u : Fin (k - 1)) : Fin M :=
  ⟨u.1, by omega⟩

/-- Pointwise formula for `ccStartIdx hM u`. -/
@[grind =] lemma ccStartIdx_apply {k M : ℕ} (hM : k - 1 ≤ M) (u : Fin (k - 1)) :
    ccStartIdx hM u = ⟨u.1, by omega⟩ :=
  rfl

/-- Underlying natural index of `ccStartIdx hM u`. -/
@[simp, grind =] lemma val_ccStartIdx {k M : ℕ} (hM : k - 1 ≤ M) (u : Fin (k - 1)) :
    (ccStartIdx hM u).1 = u.1 :=
  rfl

/-- Right `(k - 1)`-suffix embedding `Fin (k - 1) → Fin M` (`k - 1 ≤ M`). -/
def ccEndIdx {k M : ℕ} (hM : k - 1 ≤ M) (u : Fin (k - 1)) : Fin M :=
  ⟨M - (k - 1) + u.1, by omega⟩

/-- Pointwise formula for `ccEndIdx hM u`. -/
@[grind =] lemma ccEndIdx_apply {k M : ℕ} (hM : k - 1 ≤ M) (u : Fin (k - 1)) :
    ccEndIdx hM u = ⟨M - (k - 1) + u.1, by omega⟩ :=
  rfl

/-- Underlying natural index of `ccEndIdx hM u`. -/
@[simp, grind =] lemma val_ccEndIdx {k M : ℕ} (hM : k - 1 ≤ M) (u : Fin (k - 1)) :
    (ccEndIdx hM u).1 = M - (k - 1) + u.1 :=
  rfl

/-- Supported `(k - 1)`-face tuples in `∏ u : Fin (k - 1), Q (emb u)`. -/
def ccTupleAt {k M : ℕ} (emb : Fin (k - 1) → Fin M) {V : Type*} [DecidableEq V]
    (J : HypergraphComplex k V) (Q : Fin M → Finset V) : Finset (Fin (k - 1) → V) :=
  (Fintype.piFinset fun u : Fin (k - 1) ↦ Q (emb u)).filter fun x ↦
    univ.image x ∈ J.faces (k - 1) (Nat.sub_le k 1)

/-- Definitional unfolding of `ccTupleAt emb J Q`. -/
@[grind =] lemma ccTupleAt_def {k M : ℕ} (emb : Fin (k - 1) → Fin M)
    {V : Type*} [DecidableEq V] (J : HypergraphComplex k V) (Q : Fin M → Finset V) :
    ccTupleAt emb J Q =
      (Fintype.piFinset fun u : Fin (k - 1) ↦ Q (emb u)).filter fun x ↦
        univ.image x ∈ J.faces (k - 1) (Nat.sub_le k 1) :=
  rfl

/-- Supported `(k - 1)`-face tuples in the initial `(k - 1)` parts `(Q 0, ..., Q (k - 2))`. -/
def ccTupleStart {k M : ℕ} (hM : k - 1 ≤ M) {V : Type*} [DecidableEq V]
    (J : HypergraphComplex k V) (Q : Fin M → Finset V) : Finset (Fin (k - 1) → V) :=
  ccTupleAt (ccStartIdx hM) J Q

/-- Definitional unfolding of `ccTupleStart hM J Q`. -/
@[grind =] lemma ccTupleStart_def {k M : ℕ} (hM : k - 1 ≤ M)
    {V : Type*} [DecidableEq V] (J : HypergraphComplex k V) (Q : Fin M → Finset V) :
    ccTupleStart hM J Q = ccTupleAt (ccStartIdx hM) J Q :=
  rfl

/-- Supported `(k - 1)`-face tuples in the terminal `(k - 1)` parts
`(Q (M - (k - 1)), ..., Q (M - 1))`. -/
def ccTupleEnd {k M : ℕ} (hM : k - 1 ≤ M) {V : Type*} [DecidableEq V]
    (J : HypergraphComplex k V) (Q : Fin M → Finset V) : Finset (Fin (k - 1) → V) :=
  ccTupleAt (ccEndIdx hM) J Q

/-- Definitional unfolding of `ccTupleEnd hM J Q`. -/
@[grind =] lemma ccTupleEnd_def {k M : ℕ} (hM : k - 1 ≤ M)
    {V : Type*} [DecidableEq V] (J : HypergraphComplex k V) (Q : Fin M → Finset V) :
    ccTupleEnd hM J Q = ccTupleAt (ccEndIdx hM) J Q :=
  rfl

/-- Endpoint pairs `(x, y) ∈ ccTupleStart ×ˢ ccTupleEnd` realized by at least one canonical partite
copy `v ∈ J.canonicalPartiteCopies Q (tightPath k M)`. -/
def ccBridgeablePairs {k M : ℕ} (hM : k - 1 ≤ M) {V : Type*} [DecidableEq V]
    (J : HypergraphComplex k V) (Q : Fin M → Finset V) :
    Finset ((Fin (k - 1) → V) × (Fin (k - 1) → V)) :=
  (J.canonicalPartiteCopies Q (tightPath k M)).image fun v ↦
    (fun u ↦ v (ccStartIdx hM u), fun u ↦ v (ccEndIdx hM u))

private def truncComplex {k : ℕ} {V : Type*} (J : HypergraphComplex k V) :
    HypergraphComplex (k - 1) V where
  faces j hj := J.faces j (hj.trans (Nat.sub_le k 1))
  face_card j hj := J.face_card j (hj.trans (Nat.sub_le k 1))
  down_closed j hj f hf g hgf hgk :=
    J.down_closed j (hj.trans (Nat.sub_le k 1)) f hf g hgf (hgk.trans (Nat.sub_le k 1))
  empty_mem := J.empty_mem

private lemma isPartitePolyadicRegular_truncComplex {k M : ℕ} {V : Type*}
    [DecidableEq V] {J : HypergraphComplex k V} {Q : Fin M → Finset V}
    {S : Finset (Fin M)} (hSk1 : #S ≤ k - 1) {δ d : ℝ} {r : ℕ}
    (hreg : J.IsPartitePolyadicRegular Q S (hSk1.trans (Nat.sub_le k 1)) δ d r) :
    (truncComplex J).IsPartitePolyadicRegular Q S hSk1 δ d r := by
  have hcl : (truncComplex J).partiteSupportedCliques Q S hSk1 =
      J.partiteSupportedCliques Q S (hSk1.trans (Nat.sub_le k 1)) := by
    ext e
    rw [mem_partiteSupportedCliques, mem_partiteSupportedCliques]
    rfl
  rw [isPartitePolyadicRegular_iff] at hreg ⊢
  intro Qtup hQtup hUpos hUge
  rw [hcl] at hUge
  exact hreg Qtup hQtup hUpos hUge

private lemma ccBridgeablePairs_subset_product {k M : ℕ} (hk : 3 ≤ k) (hM : 3 * k ≤ M)
    {V : Type*} [DecidableEq V] {J : HypergraphComplex k V} {Q : Fin M → Finset V}
    (hQ_disj : Pairwise fun i i' ↦ Disjoint (Q i) (Q i')) :
    ccBridgeablePairs (by omega : k - 1 ≤ M) J Q ⊆
      ccTupleStart (by omega : k - 1 ≤ M) J Q ×ˢ ccTupleEnd (by omega : k - 1 ≤ M) J Q := by
  intro p hp
  rcases mem_image.mp hp with ⟨v, hv, rfl⟩
  obtain ⟨hvQ, hvedges⟩ := mem_canonicalPartiteCopies.mp hv
  have hv_inj : Function.Injective v := injective_of_mem_disjoint_parts hQ_disj hvQ
  have hM1 : k - 1 ≤ M := by omega
  refine mem_product.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun u ↦ hvQ _, ?_⟩,
    mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun u ↦ hvQ _, ?_⟩⟩
  · have he0 : tightPathEdge k M 0 ∈ (tightPath k M).edges :=
      mem_tightPath_edges_iff.mpr ⟨0, by omega, rfl⟩
    have hf0 := hvedges _ he0
    have hsub : (univ.image fun u ↦ v (ccStartIdx hM1 u)) ⊆ (tightPathEdge k M 0).image v := by
      intro z hz
      rcases mem_image.mp hz with ⟨u, _, rfl⟩
      refine mem_image_of_mem v (mem_tightPathEdge_iff.mpr ?_)
      dsimp [ccStartIdx]
      omega
    have hcard : #(univ.image fun u ↦ v (ccStartIdx hM1 u)) = k - 1 := by
      have hinj : Function.Injective (fun u ↦ v (ccStartIdx hM1 u)) :=
        hv_inj.comp fun u₁ u₂ hEq ↦ Fin.ext (by simpa [ccStartIdx] using congrArg Fin.val hEq)
      rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    have hcard_le : #(univ.image fun u ↦ v (ccStartIdx hM1 u)) ≤ k :=
      hcard.le.trans (Nat.sub_le k 1)
    have hdown := J.down_closed k le_rfl _ hf0 _ hsub hcard_le
    rwa [PolyadicCounting.faces_eq_of_eq J (hb := Nat.sub_le k 1) hcard] at hdown
  · have heM : tightPathEdge k M (M - k) ∈ (tightPath k M).edges :=
      mem_tightPath_edges_iff.mpr ⟨M - k, by omega, rfl⟩
    have hfM := hvedges _ heM
    have hsub : (univ.image fun u ↦ v (ccEndIdx hM1 u)) ⊆ (tightPathEdge k M (M - k)).image v := by
      intro z hz
      rcases mem_image.mp hz with ⟨u, _, rfl⟩
      refine mem_image_of_mem v (mem_tightPathEdge_iff.mpr ?_)
      dsimp [ccEndIdx]
      omega
    have hcard : #(univ.image fun u ↦ v (ccEndIdx hM1 u)) = k - 1 := by
      have hinj : Function.Injective (fun u ↦ v (ccEndIdx hM1 u)) :=
        hv_inj.comp fun u₁ u₂ hEq ↦ by
          have hv' : (ccEndIdx hM1 u₁).1 = (ccEndIdx hM1 u₂).1 := congrArg Fin.val hEq
          dsimp [ccEndIdx] at hv'
          exact Fin.ext (by omega)
      rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    have hcard_le : #(univ.image fun u ↦ v (ccEndIdx hM1 u)) ≤ k :=
      hcard.le.trans (Nat.sub_le k 1)
    have hdown := J.down_closed k le_rfl _ hfM _ hsub hcard_le
    rwa [PolyadicCounting.faces_eq_of_eq J (hb := Nat.sub_le k 1) hcard] at hdown

private lemma card_sameEnds_eq_card_liftBoth {k M : ℕ} (hk : 3 ≤ k) (hM : 3 * k ≤ M)
    {V : Type*} [DecidableEq V] {J : HypergraphComplex k V} {Q : Fin M → Finset V}
    (hQ_disj : Pairwise fun i i' ↦ Disjoint (Q i) (Q i')) :
    #(((J.canonicalPartiteCopies Q (tightPath k M)) ×ˢ
        (J.canonicalPartiteCopies Q (tightPath k M))).filter fun q ↦
      (fun u ↦ q.1 (ccStartIdx (by omega : k - 1 ≤ M) u),
          fun u ↦ q.1 (ccEndIdx (by omega : k - 1 ≤ M) u)) =
        (fun u ↦ q.2 (ccStartIdx (by omega : k - 1 ≤ M) u),
          fun u ↦ q.2 (ccEndIdx (by omega : k - 1 ≤ M) u))) =
      #((liftComplex J Q (ccProjBoth hk hM)).canonicalPartiteCopies
        (liftParts Q (ccProjBoth hk hM)) (bothEndsDoublePath hk hM)) := by
  have hM1 : k - 1 ≤ M := by omega
  let P_c := J.canonicalPartiteCopies Q (tightPath k M)
  let π_b := ccProjBoth hk hM
  have hF_inj : ∀ f ∈ (bothEndsDoublePath hk hM).edges, Set.InjOn π_b (f : Set _) :=
    fun _ hf ↦ (injOn_ccProjBoth_of_mem_edges hk hM hf).1
  symm
  refine card_bij
    (fun w _ ↦ (fun u ↦ (w (ccEmbBoth₁ hk hM u)).1, fun u ↦ (w (ccEmbBoth₂ hk hM u)).1))
    (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ hEq ↦ ?_) (fun q hq ↦ ?_)
  · obtain ⟨hw_mem, hw_edges⟩ :=
      (mem_canonicalPartiteCopies_liftComplex hQ_disj hF_inj).mp hw
    have hv1 : (fun u ↦ (w (ccEmbBoth₁ hk hM u)).1) ∈ P_c := by
      refine mem_canonicalPartiteCopies.mpr ⟨fun u ↦ ?_, fun e he ↦ ?_⟩
      · have h := (hw_mem (ccEmbBoth₁ hk hM u)).1
        dsimp only [π_b] at h
        rwa [ccProjBoth_emb₁] at h
      · have hf : e.image (ccEmbBoth₁ hk hM) ∈ (bothEndsDoublePath hk hM).edges :=
          mem_union_left _ (mem_image_of_mem _ he)
        have h := hw_edges _ hf
        rwa [image_image] at h
    have hv2 : (fun u ↦ (w (ccEmbBoth₂ hk hM u)).1) ∈ P_c := by
      refine mem_canonicalPartiteCopies.mpr ⟨fun u ↦ ?_, fun e he ↦ ?_⟩
      · have h := (hw_mem (ccEmbBoth₂ hk hM u)).1
        dsimp only [π_b] at h
        rwa [ccProjBoth_emb₂] at h
      · have hf : e.image (ccEmbBoth₂ hk hM) ∈ (bothEndsDoublePath hk hM).edges :=
          mem_union_right _ (mem_image_of_mem _ he)
        have h := hw_edges _ hf
        rwa [image_image] at h
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hv1, hv2⟩, Prod.ext (funext fun u ↦ ?_)
      (funext fun u ↦ ?_)⟩
    · have hem : ccEmbBoth₁ hk hM (ccStartIdx hM1 u) = ccEmbBoth₂ hk hM (ccStartIdx hM1 u) := by
        dsimp [ccEmbBoth₁, ccEmbBoth₂, ccStartIdx]
        simp only [u.2, ↓reduceIte]
      dsimp only
      rw [hem]
    · have hem : ccEmbBoth₁ hk hM (ccEndIdx hM1 u) = ccEmbBoth₂ hk hM (ccEndIdx hM1 u) := by
        dsimp [ccEmbBoth₁, ccEmbBoth₂, ccEndIdx]
        have hnot1 : ¬ (M - (k - 1) + u.1 < k - 1) := by omega
        have hge2 : M - (k - 1) ≤ M - (k - 1) + u.1 := by omega
        simp only [hnot1, hge2, ↓reduceIte]
      dsimp only
      rw [hem]
  · obtain ⟨hw₁_mem, _⟩ := (mem_canonicalPartiteCopies_liftComplex hQ_disj hF_inj).mp hw₁
    obtain ⟨hw₂_mem, _⟩ := (mem_canonicalPartiteCopies_liftComplex hQ_disj hF_inj).mp hw₂
    have hEq1 := congrArg Prod.fst hEq
    have hEq2 := congrArg Prod.snd hEq
    funext z
    refine Prod.ext ?_ ((hw₁_mem z).2.trans (hw₂_mem z).2.symm)
    by_cases hz : z.1 < M
    · have hemb : ccEmbBoth₁ hk hM ⟨z.1, hz⟩ = z := rfl
      rw [← hemb]
      exact congrFun hEq1 ⟨z.1, hz⟩
    · let u : Fin M := ⟨(k - 1) + (z.1 - M), by omega⟩
      have hemb : ccEmbBoth₂ hk hM u = z := by
        dsimp [ccEmbBoth₂, u]
        have hn1 : ¬ ((k - 1) + (z.1 - M) < k - 1) := by omega
        have hn2 : ¬ (M - (k - 1) ≤ (k - 1) + (z.1 - M)) := by omega
        simp only [hn1, hn2, ↓reduceIte]
        apply Fin.ext
        dsimp only
        have hz2 := z.2
        omega
      rw [← hemb]
      exact congrFun hEq2 u
  · obtain ⟨hq_prod, hq_end⟩ := mem_filter.mp hq
    obtain ⟨hv1, hv2⟩ := mem_product.mp hq_prod
    obtain ⟨hv1_Q, hv1_e⟩ := mem_canonicalPartiteCopies.mp hv1
    obtain ⟨hv2_Q, hv2_e⟩ := mem_canonicalPartiteCopies.mp hv2
    have hstart_eq := congrArg Prod.fst hq_end
    have hend_eq := congrArg Prod.snd hq_end
    let w : Fin (2 * M - 2 * (k - 1)) → V × Fin (2 * M - 2 * (k - 1)) := fun z ↦
      (if h : z.1 < M then q.1 ⟨z.1, h⟩ else q.2 ⟨(k - 1) + (z.1 - M), by omega⟩, z)
    have hw_b1 : ∀ u : Fin M, (w (ccEmbBoth₁ hk hM u)).1 = q.1 u := by
      intro u
      dsimp [w, ccEmbBoth₁]
      simp only [u.2, ↓reduceDIte]
    have hw_b2 : ∀ u : Fin M, (w (ccEmbBoth₂ hk hM u)).1 = q.2 u := by
      intro u
      dsimp [w, ccEmbBoth₂]
      by_cases hu1 : u.1 < k - 1
      · simp only [hu1, ↓reduceIte, u.2, ↓reduceDIte]
        exact congrFun hstart_eq ⟨u.1, hu1⟩
      · by_cases hu2 : M - (k - 1) ≤ u.1
        · simp only [hu1, hu2, ↓reduceIte, u.2, ↓reduceDIte]
          have hidx : u = ccEndIdx hM1 ⟨u.1 - (M - (k - 1)), by omega⟩ := by
            apply Fin.ext
            dsimp [ccEndIdx]
            omega
          change q.1 u = q.2 u
          rw [hidx]
          exact congrFun hend_eq ⟨u.1 - (M - (k - 1)), by omega⟩
        · have hge : ¬ (M + (u.1 - (k - 1)) < M) := by omega
          simp only [hu1, hu2, ↓reduceIte, hge, ↓reduceDIte]
          refine congrArg q.2 ?_
          apply Fin.ext
          dsimp only
          omega
    refine ⟨w, (mem_canonicalPartiteCopies_liftComplex hQ_disj hF_inj).mpr ⟨fun z ↦ ?_,
      fun f hf ↦ ?_⟩, Prod.ext (funext hw_b1) (funext hw_b2)⟩
    · refine ⟨?_, rfl⟩
      dsimp [w, π_b, ccProjBoth]
      split_ifs with hz
      · exact hv1_Q ⟨z.1, hz⟩
      · exact hv2_Q ⟨(k - 1) + (z.1 - M), by omega⟩
    · rcases mem_union.mp hf with hf1 | hf2
      · rcases mem_image.mp hf1 with ⟨e, he, rfl⟩
        rw [image_image]
        have hcomp : ((fun z ↦ (w z).1) ∘ ccEmbBoth₁ hk hM) = q.1 := funext hw_b1
        rw [hcomp]
        exact hv1_e e he
      · rcases mem_image.mp hf2 with ⟨e, he, rfl⟩
        rw [image_image]
        have hcomp : ((fun z ↦ (w z).1) ∘ ccEmbBoth₂ hk hM) = q.2 := funext hw_b2
        rw [hcomp]
        exact hv2_e e he

/-- **Second-moment bridgeable-pair density theorem**: for every `3 ≤ k` and `3 * k ≤ M`, there
exists `δk > 0` such that for every lower-level complexity `a : ℕ → ℕ` (`1 ≤ a j`), there exist
`δ_low > 0`, `r ≥ 1`, and `n₀ ≥ 1` such that in any regular `M`-partite `k`-complex `(J, Q)` of
part size `n ≥ n₀` with top densities `dke e ∈ [1/2, 1]` on `(tightPath k M).edges`, both
`ccTupleStart` and `ccTupleEnd` are nonempty and at least `99 / 100` of all pairs in
`ccTupleStart ×ˢ ccTupleEnd` belong to `ccBridgeablePairs`. -/
theorem exists_bridgeable_tightPath_pairs.{u} {k M : ℕ} (hk : 3 ≤ k) (hM : 3 * k ≤ M) :
    ∃ δk : ℝ, 0 < δk ∧
      ∀ a : ℕ → ℕ, (∀ j ∈ Icc 2 (k - 1), 1 ≤ a j) →
        ∃ (δ_low : ℝ) (r n₀ : ℕ), 0 < δ_low ∧ δ_low ≤ 1 ∧ 1 ≤ r ∧ 1 ≤ n₀ ∧
          ∀ (V : Type u) [DecidableEq V] (n : ℕ) (Q : Fin M → Finset V)
            (J : HypergraphComplex k V) (dke : Finset (Fin M) → ℝ),
            n₀ ≤ n → (∀ u : Fin M, #(Q u) = n) → J.IsPartiteComplex Q →
            (∀ j (hj : j ∈ Icc 2 (k - 1)) (S : Finset (Fin M)) (hSj : #S = j),
              (∃ e ∈ (tightPath k M).edges, S ⊆ e) →
              J.IsPartitePolyadicRegular Q S
                (hSj.le.trans ((mem_Icc.mp hj).2.trans (Nat.sub_le k 1)))
                δ_low (1 / (a j : ℝ)) 1) →
            (∀ e (he : e ∈ (tightPath k M).edges), 1 / 2 ≤ dke e ∧ dke e ≤ 1 ∧
              J.IsPartitePolyadicRegular Q e ((tightPath k M).edge_card e he).le δk (dke e) r) →
            (ccTupleStart (by omega : k - 1 ≤ M) J Q).Nonempty ∧
            (ccTupleEnd (by omega : k - 1 ≤ M) J Q).Nonempty ∧
            (99 / 100 : ℝ) *
              ((#(ccTupleStart (by omega : k - 1 ≤ M) J Q) : ℝ) *
                (#(ccTupleEnd (by omega : k - 1 ≤ M) J Q) : ℝ)) ≤
              (#(ccBridgeablePairs (by omega : k - 1 ≤ M) J Q) : ℝ) := by
  classical
  let ε : ℝ := 1 / 1000
  have hε_pos : 0 < ε := by norm_num [ε]
  obtain ⟨δk₁, hδk₁_pos, hcnt₁⟩ :=
    dense_hypergraph_counting.{u} (by omega : 2 ≤ k) (tightPath k M) hε_pos
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  obtain ⟨δk₂, hδk₂_pos, hcnt₂⟩ :=
    dense_hypergraph_counting.{u} (by omega : 2 ≤ k) (bothEndsDoublePath hk hM) hε_pos
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  let δk : ℝ := min δk₁ δk₂
  refine ⟨δk, lt_min hδk₁_pos hδk₂_pos, fun a ha ↦ ?_⟩
  let d : ℕ → ℝ := fun j ↦ if j ∈ Icc 2 (k - 1) then 1 / (a j : ℝ) else 1
  have hd_bounds : ∀ j ∈ Icc 2 (k - 1), 0 < d j ∧ d j ≤ 1 := by
    intro j hj
    dsimp [d]
    simp only [hj, ↓reduceIte]
    have haj : 1 ≤ a j := ha j hj
    exact ⟨one_div_pos.mpr (Nat.cast_pos.mpr haj),
      (div_le_one (Nat.cast_pos.mpr haj)).mpr (by exact_mod_cast haj)⟩
  obtain ⟨δ₁, r₁, n₁, hδ₁, hr₁, hn₁, hmain₁⟩ := hcnt₁ d hd_bounds
  obtain ⟨δ₂, r₂, n₂, hδ₂, hr₂, hn₂, hmain₂⟩ := hcnt₂ d hd_bounds
  have hdk_sub : 0 < d (k - 1) ∧ d (k - 1) ≤ 1 :=
    hd_bounds (k - 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  obtain ⟨δk_s, hδk_s_pos, hcnt_s⟩ :=
    dense_hypergraph_counting.{u} (by omega : 2 ≤ k - 1) (complete (k - 1) (Fin (k - 1)))
      hε_pos hdk_sub.1 hdk_sub.2
  have hd_sub_bounds : ∀ j ∈ Icc 2 (k - 1 - 1), 0 < d j ∧ d j ≤ 1 :=
    fun j hj ↦ hd_bounds j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans (by omega)⟩)
  obtain ⟨δ_s, r_s, n_s, hδ_s, hr_s, hn_s, hmain_s⟩ := hcnt_s d hd_sub_bounds
  let δ_up : ℝ := (δk_s * δk_s) / ((2 ^ r_s : ℕ) : ℝ)
  have hδ_up_pos : 0 < δ_up := by positivity
  let δ_low : ℝ := min 1 (min (min δ₁ δ₂) (min δ_s δ_up))
  have hδ_low_pos : 0 < δ_low :=
    lt_min zero_lt_one (lt_min (lt_min hδ₁ hδ₂) (lt_min hδ_s hδ_up_pos))
  have hδ_low_le1 : δ_low ≤ 1 := min_le_left _ _
  have hδ_low_δ₁ : δ_low ≤ δ₁ :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_low_δ₂ : δ_low ≤ δ₂ :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_low_δs : δ_low ≤ δ_s :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_low_up : δ_low ≤ δ_up :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let r : ℕ := max r₁ r₂
  let n₀ : ℕ := max n₁ (max n₂ n_s)
  refine ⟨δ_low, r, n₀, hδ_low_pos, hδ_low_le1, le_max_of_le_left hr₁,
    le_max_of_le_left hn₁, ?_⟩
  intro V _ n Q J dke hn hQ_card hJ_part hlow htop
  have hQ_disj : Pairwise fun i i' ↦ Disjoint (Q i) (Q i') := (isPartiteComplex_iff.mp hJ_part).1
  have hM1 : k - 1 ≤ M := by omega
  have hn_pos : 1 ≤ n := hn₁.trans ((le_max_left _ _).trans hn)
  have hd_eq : ∀ j ∈ Icc 2 (k - 1), d j = 1 / (a j : ℝ) := by
    intro j hj
    dsimp [d]
    simp only [hj, ↓reduceIte]
  have hcnt_path : |(#(J.canonicalPartiteCopies Q (tightPath k M)) : ℝ) -
      expectedPartiteCopies (tightPath k M) n d dke| ≤
      ε * expectedPartiteCopies (tightPath k M) n d dke := by
    refine hmain₁ V n Q J dke ((le_max_left _ _).trans hn) hQ_card hJ_part
      (fun j hj S hSj hcov ↦ ?_) (fun e he ↦ ?_)
    · rw [hd_eq j hj]
      exact PolyadicCounting.isPartitePolyadicRegular_mono_delta hδ_low_δ₁
        (hlow j hj S hSj hcov)
    · obtain ⟨hd1, hd2, hreg_e⟩ := htop e he
      exact ⟨hd1, hd2, PolyadicCounting.isPartitePolyadicRegular_mono_r hr₁ (le_max_left _ _)
        (PolyadicCounting.isPartitePolyadicRegular_mono_delta (min_le_left _ _) hreg_e)⟩
  let π_b := ccProjBoth hk hM
  let J_lift := liftComplex J Q π_b
  let Q_lift := liftParts Q π_b
  let dke_b : Finset (Fin (2 * M - 2 * (k - 1))) → ℝ := fun f ↦ dke (f.image π_b)
  have hcnt_both : |(#(J_lift.canonicalPartiteCopies Q_lift (bothEndsDoublePath hk hM)) : ℝ) -
      expectedPartiteCopies (bothEndsDoublePath hk hM) n d dke_b| ≤
      ε * expectedPartiteCopies (bothEndsDoublePath hk hM) n d dke_b := by
    obtain ⟨hJl_part, hQl_card⟩ := isPartiteComplex_liftComplex hJ_part π_b
    refine hmain₂ (V × Fin (2 * M - 2 * (k - 1))) n Q_lift J_lift dke_b
      (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
      (fun w ↦ (hQl_card w).trans (hQ_card (π_b w))) hJl_part
      (fun j hj S hSj hcov ↦ ?_) (fun f hf ↦ ?_)
    · rcases hcov with ⟨f, hf, hSf⟩
      obtain ⟨hinj_f, hf_img⟩ := injOn_ccProjBoth_of_mem_edges hk hM hf
      have hinj_S : Set.InjOn π_b (S : Set _) := hinj_f.mono hSf
      have hSimg_j : #(S.image π_b) = j := by rw [card_image_of_injOn hinj_S, hSj]
      have hSimg_cov : ∃ e ∈ (tightPath k M).edges, S.image π_b ⊆ e :=
        ⟨f.image π_b, hf_img, image_subset_image hSf⟩
      have hreg_down := hlow j hj (S.image π_b) hSimg_j hSimg_cov
      rw [← hd_eq j hj] at hreg_down
      have hreg_δ₂ := PolyadicCounting.isPartitePolyadicRegular_mono_delta hδ_low_δ₂ hreg_down
      exact isPartitePolyadicRegular_liftComplex hJ_part π_b
        (hSj.symm ▸ (mem_Icc.mp hj).1)
        (hSj.le.trans ((mem_Icc.mp hj).2.trans (Nat.sub_le k 1)))
        hinj_S (hSimg_j.le.trans ((mem_Icc.mp hj).2.trans (Nat.sub_le k 1))) hreg_δ₂
    · obtain ⟨hinj_f, hf_img⟩ := injOn_ccProjBoth_of_mem_edges hk hM hf
      obtain ⟨hd1, hd2, hreg_e⟩ := htop (f.image π_b) hf_img
      have hfc : #f = k := (bothEndsDoublePath hk hM).edge_card f hf
      have hf2 : 2 ≤ #f := hfc.symm ▸ (by omega : 2 ≤ k)
      have hreg_r₂ := PolyadicCounting.isPartitePolyadicRegular_mono_r hr₂ (le_max_right _ _)
        (PolyadicCounting.isPartitePolyadicRegular_mono_delta (min_le_right _ _) hreg_e)
      exact ⟨hd1, hd2, isPartitePolyadicRegular_liftComplex hJ_part π_b
        hf2 hfc.le hinj_f ((tightPath k M).edge_card _ hf_img).le hreg_r₂⟩
  let E_end : ℝ := (n : ℝ) ^ (k - 1) * ∏ j ∈ Icc 2 (k - 1), (d j) ^ ((k - 1).choose j)
  have hE_end_pos : 0 < E_end :=
    mul_pos (pow_pos (Nat.cast_pos.mpr hn_pos) _)
      (prod_pos fun j hj ↦ pow_pos (hd_bounds j hj).1 _)
  have hcount_end : ∀ (emb_end : Fin (k - 1) → Fin M) (hinj_end : Function.Injective emb_end)
      (he_end : ∃ e ∈ (tightPath k M).edges, (univ.image emb_end) ⊆ e),
      |(#(ccTupleAt emb_end J Q) : ℝ) - E_end| ≤ ε * E_end := by
    intro emb_end hinj_end ⟨e_cov, he_cov_mem, he_cov_sub⟩
    let J_tr := truncComplex J
    have hJtr_part : J_tr.IsPartiteComplex Q := by
      obtain ⟨hdQ, hfQ, h1Q⟩ := isPartiteComplex_iff.mp hJ_part
      exact isPartiteComplex_iff.mpr
        ⟨hdQ, fun j hj f hf ↦ hfQ j (hj.trans (Nat.sub_le k 1)) f hf,
          fun h1 ↦ h1Q (h1.trans (Nat.sub_le k 1))⟩
    let J_end := liftComplex J_tr Q emb_end
    let Q_end := liftParts Q emb_end
    obtain ⟨hJe_part, hQe_card⟩ := isPartiteComplex_liftComplex hJtr_part emb_end
    have hcard_bij : #(ccTupleAt emb_end J Q) =
        #(J_end.canonicalPartiteCopies Q_end (complete (k - 1) (Fin (k - 1)))) := by
      have hF_inj : ∀ e ∈ (complete (k - 1) (Fin (k - 1))).edges,
          Set.InjOn emb_end (e : Set _) := fun _ _ ↦ hinj_end.injOn
      refine card_bij (fun x _ u ↦ (x u, u)) (fun x hx ↦ ?_) (fun x₁ _ x₂ _ hEq ↦ ?_)
        (fun w hw ↦ ?_)
      · obtain ⟨hxQ, hxf⟩ := mem_filter.mp hx
        refine (mem_canonicalPartiteCopies_liftComplex hQ_disj hF_inj).mpr
          ⟨fun u ↦ ⟨Fintype.mem_piFinset.mp hxQ u, rfl⟩, fun e he ↦ ?_⟩
        have he_eq : e = univ := by
          refine eq_univ_of_card e ?_
          rw [Fintype.card_fin]
          exact mem_edges_complete.mp he
        exact he_eq ▸ hxf
      · funext u
        exact congrArg Prod.fst (congrFun hEq u)
      · obtain ⟨hwQ, hwf⟩ :=
          (mem_canonicalPartiteCopies_liftComplex hQ_disj hF_inj).mp hw
        have huniv_e : (univ : Finset (Fin (k - 1))) ∈
            (complete (k - 1) (Fin (k - 1))).edges := by
          rw [mem_edges_complete, card_univ, Fintype.card_fin]
        refine ⟨fun u ↦ (w u).1, mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun u ↦ (hwQ u).1, hwf univ huniv_e⟩,
          funext fun u ↦ Prod.ext rfl (hwQ u).2.symm⟩
    have hcnt_e := hmain_s (V × Fin (k - 1)) n Q_end J_end (fun _ ↦ d (k - 1))
      (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
      (fun u ↦ (hQe_card u).trans (hQ_card (emb_end u))) hJe_part
      (fun j hj S hSj _ ↦ by
        have hinj_S : Set.InjOn emb_end (S : Set _) := hinj_end.injOn.mono (subset_univ S)
        have hSimg_j : #(S.image emb_end) = j := by rw [card_image_of_injOn hinj_S, hSj]
        have hj_full : j ∈ Icc 2 (k - 1) :=
          mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans (by omega)⟩
        have hcov_S : ∃ e ∈ (tightPath k M).edges, S.image emb_end ⊆ e :=
          ⟨e_cov, he_cov_mem, (image_subset_image (subset_univ S)).trans he_cov_sub⟩
        have hreg_down := hlow j hj_full (S.image emb_end) hSimg_j hcov_S
        rw [← hd_eq j hj_full] at hreg_down
        have hreg_δs := PolyadicCounting.isPartitePolyadicRegular_mono_delta hδ_low_δs hreg_down
        have hreg_tr := isPartitePolyadicRegular_truncComplex
          (hSimg_j.le.trans (mem_Icc.mp hj_full).2) hreg_δs
        exact isPartitePolyadicRegular_liftComplex hJtr_part emb_end
          (hSj.symm ▸ (mem_Icc.mp hj).1)
          (hSj.le.trans ((mem_Icc.mp hj).2.trans (Nat.sub_le (k - 1) 1)))
          hinj_S (hSimg_j.le.trans (mem_Icc.mp hj_full).2) hreg_tr)
      (fun e he ↦ by
        refine ⟨le_rfl, hdk_sub.2, ?_⟩
        have he_eq : e = univ := by
          refine eq_univ_of_card e ?_
          rw [Fintype.card_fin]
          exact mem_edges_complete.mp he
        subst he_eq
        have hinj_u : Set.InjOn emb_end ((univ : Finset (Fin (k - 1))) : Set _) := hinj_end.injOn
        have hU_card : #(univ.image emb_end) = k - 1 := by
          rw [card_image_of_injOn hinj_u, card_univ, Fintype.card_fin]
        have hk1_mem : k - 1 ∈ Icc 2 (k - 1) := mem_Icc.mpr ⟨by omega, le_rfl⟩
        have hreg_u := hlow (k - 1) hk1_mem (univ.image emb_end) hU_card
          ⟨e_cov, he_cov_mem, he_cov_sub⟩
        rw [← hd_eq (k - 1) hk1_mem] at hreg_u
        have hreg_up := PolyadicCounting.isPartitePolyadicRegular_mono_delta hδ_low_up hreg_u
        have hpow_ne : ((2 ^ r_s : ℕ) : ℝ) ≠ 0 := by positivity
        have hup_bound : ((2 ^ r_s : ℕ) : ℝ) * δ_up ≤ δk_s * δk_s := by
          dsimp [δ_up]
          rw [mul_div_cancel₀ _ hpow_ne]
        have hreg_rs := PolyadicCounting.isPartitePolyadicRegular_of_one
          hδ_up_pos.le hδk_s_pos hdk_sub.1.le hdk_sub.2 hup_bound hreg_up
        have hreg_tr := isPartitePolyadicRegular_truncComplex hU_card.le hreg_rs
        have hu2 : 2 ≤ #(univ : Finset (Fin (k - 1))) := by
          rw [card_univ, Fintype.card_fin]
          omega
        exact isPartitePolyadicRegular_liftComplex hJtr_part emb_end
          hu2 (by rw [card_univ, Fintype.card_fin])
          hinj_u hU_card.le hreg_tr)
    have hexp_eq : expectedPartiteCopies (complete (k - 1) (Fin (k - 1))) n d
        (fun _ ↦ d (k - 1)) = E_end := by
      rw [expectedPartiteCopies_def]
      have hedges_eq : (complete (k - 1) (Fin (k - 1))).edges = {univ} := by
        ext e
        rw [mem_edges_complete, mem_singleton]
        refine ⟨fun hc ↦ eq_univ_of_card e ?_,
          fun hEq ↦ by rw [hEq, card_univ, Fintype.card_fin]⟩
        rw [Fintype.card_fin]
        exact hc
      have hcov_eq : ∀ j ∈ Icc 2 (k - 1 - 1),
          #(((univ : Finset (Fin (k - 1))).powersetCard j).filter fun S ↦
            ∃ e ∈ (complete (k - 1) (Fin (k - 1))).edges, S ⊆ e) = (k - 1).choose j := by
        intro j _
        have hfilt : (((univ : Finset (Fin (k - 1))).powersetCard j).filter fun S ↦
            ∃ e ∈ (complete (k - 1) (Fin (k - 1))).edges, S ⊆ e) =
            (univ : Finset (Fin (k - 1))).powersetCard j :=
          filter_true_of_mem fun S _ ↦ ⟨univ, hedges_eq ▸ mem_singleton_self _, subset_univ S⟩
        rw [hfilt, card_powersetCard, card_univ, Fintype.card_fin]
      rw [prod_congr rfl fun j hj ↦ by rw [hcov_eq j hj], hedges_eq, prod_singleton]
      dsimp [E_end]
      have hk_split : k - 1 = (k - 1 - 1) + 1 := by omega
      have hprod_split : (∏ j ∈ Icc 2 (k - 1), (d j) ^ ((k - 1).choose j)) =
          (∏ j ∈ Icc 2 (k - 1 - 1), (d j) ^ ((k - 1).choose j)) * d (k - 1) := by
        conv_lhs => rw [hk_split, prod_Icc_succ_top (by omega : 2 ≤ (k - 1 - 1) + 1)]
        rw [← hk_split, Nat.choose_self, pow_one]
      rw [hprod_split]
      ring
    rwa [← hcard_bij, hexp_eq] at hcnt_e
  have hcnt_start : |(#(ccTupleStart hM1 J Q) : ℝ) - E_end| ≤ ε * E_end := by
    refine hcount_end (ccStartIdx hM1)
      (fun u₁ u₂ hEq ↦ Fin.ext (by simpa [ccStartIdx] using congrArg Fin.val hEq))
      ⟨tightPathEdge k M 0, mem_tightPath_edges_iff.mpr ⟨0, by omega, rfl⟩, fun w hw ↦ ?_⟩
    rcases mem_image.mp hw with ⟨u, _, rfl⟩
    rw [mem_tightPathEdge_iff]
    dsimp [ccStartIdx]
    omega
  have hcnt_end_tup : |(#(ccTupleEnd hM1 J Q) : ℝ) - E_end| ≤ ε * E_end := by
    refine hcount_end (ccEndIdx hM1) (fun u₁ u₂ hEq ↦ by
      have hv : (ccEndIdx hM1 u₁).1 = (ccEndIdx hM1 u₂).1 := congrArg Fin.val hEq
      dsimp [ccEndIdx] at hv
      exact Fin.ext (by omega))
      ⟨tightPathEdge k M (M - k), mem_tightPath_edges_iff.mpr ⟨M - k, by omega, rfl⟩,
        fun w hw ↦ ?_⟩
    rcases mem_image.mp hw with ⟨u, _, rfl⟩
    rw [mem_tightPathEdge_iff]
    dsimp [ccEndIdx]
    omega
  have hstart_pos_r : (0 : ℝ) < (#(ccTupleStart hM1 J Q) : ℝ) := by
    have hlb := (abs_le.mp hcnt_start).1
    dsimp [ε] at hlb
    linarith
  have hend_pos_r : (0 : ℝ) < (#(ccTupleEnd hM1 J Q) : ℝ) := by
    have hlb := (abs_le.mp hcnt_end_tup).1
    dsimp [ε] at hlb
    linarith
  have hstart_ne : (ccTupleStart hM1 J Q).Nonempty :=
    card_pos.mp (Nat.cast_pos.mp hstart_pos_r)
  have hend_ne : (ccTupleEnd hM1 J Q).Nonempty :=
    card_pos.mp (Nat.cast_pos.mp hend_pos_r)
  refine ⟨hstart_ne, hend_ne, ?_⟩
  let P_c := J.canonicalPartiteCopies Q (tightPath k M)
  let endP := fun v : Fin M → V ↦ (fun u ↦ v (ccStartIdx hM1 u), fun u ↦ v (ccEndIdx hM1 u))
  set B := ccBridgeablePairs hM1 J Q
  have hPc_sum : #P_c = ∑ p ∈ B, #(P_c.filter fun v ↦ endP v = p) := by
    have hbi : P_c = B.biUnion (fun p ↦ P_c.filter fun v ↦ endP v = p) := by
      ext v
      simp only [B, ccBridgeablePairs, mem_biUnion, mem_image, mem_filter]
      exact ⟨fun hv ↦ ⟨endP v, ⟨v, hv, rfl⟩, hv, rfl⟩, fun ⟨_, _, hv, _⟩ ↦ hv⟩
    conv_lhs => rw [hbi]
    exact card_biUnion fun p₁ _ p₂ _ hne ↦
      Finset.disjoint_left.mpr fun v hv1 hv2 ↦
        hne ((mem_filter.mp hv1).2.symm.trans (mem_filter.mp hv2).2)
  have hsq_sum_eq : ∑ p ∈ B, (#(P_c.filter fun v ↦ endP v = p)) ^ 2 =
      #(J_lift.canonicalPartiteCopies Q_lift (bothEndsDoublePath hk hM)) := by
    rw [← card_sameEnds_eq_card_liftBoth hk hM hQ_disj]
    have hbi2 : ((P_c ×ˢ P_c).filter fun q ↦ endP q.1 = endP q.2) =
        B.biUnion (fun p ↦ (P_c.filter fun v ↦ endP v = p) ×ˢ
          (P_c.filter fun v ↦ endP v = p)) := by
      ext q
      simp only [B, ccBridgeablePairs, mem_filter, mem_product, mem_biUnion, mem_image]
      constructor
      · rintro ⟨⟨hq1, hq2⟩, hEq⟩
        exact ⟨endP q.1, ⟨q.1, hq1, rfl⟩, ⟨hq1, rfl⟩, ⟨hq2, hEq.symm⟩⟩
      · rintro ⟨p, _, ⟨hq1, h1⟩, ⟨hq2, h2⟩⟩
        exact ⟨⟨hq1, hq2⟩, h1.trans h2.symm⟩
    rw [hbi2, card_biUnion]
    · refine sum_congr rfl fun p _ ↦ ?_
      rw [card_product, sq]
    · intro p₁ _ p₂ _ hne
      refine Finset.disjoint_left.mpr fun q hq1 hq2 ↦ hne ?_
      have h1 := (mem_filter.mp (mem_product.mp hq1).1).2
      have h2 := (mem_filter.mp (mem_product.mp hq2).1).2
      exact h1.symm.trans h2
  have hcs : (#P_c : ℝ) ^ 2 ≤
      (#B : ℝ) * (#(J_lift.canonicalPartiteCopies Q_lift (bothEndsDoublePath hk hM)) : ℝ) := by
    have h1 : (∑ p ∈ B, (#(P_c.filter fun v ↦ endP v = p) : ℝ)) ^ 2 ≤
        (#B : ℝ) * ∑ p ∈ B, (#(P_c.filter fun v ↦ endP v = p) : ℝ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hsum_r : (∑ p ∈ B, (#(P_c.filter fun v ↦ endP v = p) : ℝ)) = (#P_c : ℝ) := by
      rw [← Nat.cast_sum, ← hPc_sum]
    have hsq_r : (∑ p ∈ B, (#(P_c.filter fun v ↦ endP v = p) : ℝ) ^ 2) =
        (#(J_lift.canonicalPartiteCopies Q_lift (bothEndsDoublePath hk hM)) : ℝ) := by
      norm_cast
    rwa [hsum_r, hsq_r] at h1
  set E_p := expectedPartiteCopies (tightPath k M) n d dke
  set E_b := expectedPartiteCopies (bothEndsDoublePath hk hM) n d dke_b
  have hEp_pos : 0 < E_p := by
    dsimp only [E_p]
    rw [expectedPartiteCopies_def]
    exact mul_pos (mul_pos (pow_pos (Nat.cast_pos.mpr hn_pos) _)
      (prod_pos fun j hj ↦ pow_pos (hd_bounds j hj).1 _))
      (prod_pos fun e he ↦ lt_of_lt_of_le (by norm_num) (htop e he).1)
  have hEb_id : E_b * E_end ^ 2 = E_p ^ 2 := expectedPartiteCopies_bothEnds_mul_sq hk hM d dke
  have hPc_lb : (999 / 1000 : ℝ) * E_p ≤ (#P_c : ℝ) := by
    have h := (abs_le.mp hcnt_path).1
    dsimp [ε] at h
    linarith
  have hJl_ub : (#(J_lift.canonicalPartiteCopies Q_lift (bothEndsDoublePath hk hM)) : ℝ) ≤
      (1001 / 1000 : ℝ) * E_b := by
    have h := (abs_le.mp hcnt_both).2
    dsimp [ε] at h
    linarith
  have hS_ub : (#(ccTupleStart hM1 J Q) : ℝ) ≤ (1001 / 1000 : ℝ) * E_end := by
    have h := (abs_le.mp hcnt_start).2
    dsimp [ε] at h
    linarith
  have hE_ub : (#(ccTupleEnd hM1 J Q) : ℝ) ≤ (1001 / 1000 : ℝ) * E_end := by
    have h := (abs_le.mp hcnt_end_tup).2
    dsimp [ε] at h
    linarith
  have hSE_ub : (#(ccTupleStart hM1 J Q) : ℝ) * (#(ccTupleEnd hM1 J Q) : ℝ) ≤
      (1001 / 1000 : ℝ) ^ 2 * E_end ^ 2 := by
    calc (#(ccTupleStart hM1 J Q) : ℝ) * (#(ccTupleEnd hM1 J Q) : ℝ)
        ≤ ((1001 / 1000 : ℝ) * E_end) * ((1001 / 1000 : ℝ) * E_end) :=
          mul_le_mul hS_ub hE_ub (Nat.cast_nonneg _) (by positivity)
      _ = (1001 / 1000 : ℝ) ^ 2 * E_end ^ 2 := by ring
  have hB_mul : ((999 / 1000 : ℝ) ^ 2 * E_end ^ 2) * E_p ^ 2 ≤
      ((1001 / 1000 : ℝ) * (#B : ℝ)) * E_p ^ 2 := by
    have hsq_lb : ((999 / 1000 : ℝ) * E_p) ^ 2 ≤ (#P_c : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hPc_lb 2
    have hcs_ub : (#P_c : ℝ) ^ 2 ≤ (#B : ℝ) * ((1001 / 1000 : ℝ) * E_b) :=
      hcs.trans (mul_le_mul_of_nonneg_left hJl_ub (Nat.cast_nonneg _))
    have hmul_E := mul_le_mul_of_nonneg_right (hsq_lb.trans hcs_ub) (sq_nonneg E_end)
    calc ((999 / 1000 : ℝ) ^ 2 * E_end ^ 2) * E_p ^ 2
        = ((999 / 1000 : ℝ) * E_p) ^ 2 * E_end ^ 2 := by ring
      _ ≤ ((#B : ℝ) * ((1001 / 1000 : ℝ) * E_b)) * E_end ^ 2 := hmul_E
      _ = ((1001 / 1000 : ℝ) * (#B : ℝ)) * (E_b * E_end ^ 2) := by ring
      _ = ((1001 / 1000 : ℝ) * (#B : ℝ)) * E_p ^ 2 := by rw [hEb_id]
  have hEp2_pos : 0 < E_p ^ 2 := pow_pos hEp_pos 2
  have hB_lb : (999 / 1000 : ℝ) ^ 2 * E_end ^ 2 ≤ (1001 / 1000 : ℝ) * (#B : ℝ) :=
    le_of_mul_le_mul_right hB_mul hEp2_pos
  nlinarith

/-- Whenever `ccBridgeablePairs` covers at least `99 / 100` of `ccTupleStart ×ˢ ccTupleEnd` and
`GoodStart ⊆ ccTupleStart`, `GoodEnd ⊆ ccTupleEnd` are nonempty subsets of relative density at
least `9 / 10`, there exists a canonical partite copy
`v ∈ J.canonicalPartiteCopies Q (tightPath k M)` starting in `GoodStart` and ending in
`GoodEnd`. -/
theorem exists_tightPath_copy_between_good_sets {k M : ℕ} (hk : 3 ≤ k) (hM : 3 * k ≤ M)
    {V : Type*} [DecidableEq V] {J : HypergraphComplex k V} {Q : Fin M → Finset V}
    (hQ_disj : Pairwise fun i i' ↦ Disjoint (Q i) (Q i'))
    (hstart_ne : (ccTupleStart (by omega : k - 1 ≤ M) J Q).Nonempty)
    (hend_ne : (ccTupleEnd (by omega : k - 1 ≤ M) J Q).Nonempty)
    (hbridge_ge : (99 / 100 : ℝ) *
      ((#(ccTupleStart (by omega : k - 1 ≤ M) J Q) : ℝ) *
        (#(ccTupleEnd (by omega : k - 1 ≤ M) J Q) : ℝ)) ≤
      (#(ccBridgeablePairs (by omega : k - 1 ≤ M) J Q) : ℝ))
    {GoodStart GoodEnd : Finset (Fin (k - 1) → V)}
    (hGS_sub : GoodStart ⊆ ccTupleStart (by omega : k - 1 ≤ M) J Q)
    (hGE_sub : GoodEnd ⊆ ccTupleEnd (by omega : k - 1 ≤ M) J Q)
    (hGS_ge : (9 / 10 : ℝ) * (#(ccTupleStart (by omega : k - 1 ≤ M) J Q) : ℝ) ≤ (#GoodStart : ℝ))
    (hGE_ge : (9 / 10 : ℝ) * (#(ccTupleEnd (by omega : k - 1 ≤ M) J Q) : ℝ) ≤ (#GoodEnd : ℝ)) :
    ∃ v ∈ J.canonicalPartiteCopies Q (tightPath k M),
      (fun u ↦ v (ccStartIdx (by omega : k - 1 ≤ M) u)) ∈ GoodStart ∧
      (fun u ↦ v (ccEndIdx (by omega : k - 1 ≤ M) u)) ∈ GoodEnd := by
  have hM1 : k - 1 ≤ M := by omega
  set S_all := ccTupleStart hM1 J Q
  set E_all := ccTupleEnd hM1 J Q
  set B := ccBridgeablePairs hM1 J Q
  have hB_sub : B ⊆ S_all ×ˢ E_all := ccBridgeablePairs_subset_product hk hM hQ_disj
  have hG_sub : GoodStart ×ˢ GoodEnd ⊆ S_all ×ˢ E_all := product_subset_product hGS_sub hGE_sub
  have hprod_pos : (0 : ℝ) < (#S_all : ℝ) * (#E_all : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (card_pos.mpr hstart_ne))
      (Nat.cast_pos.mpr (card_pos.mpr hend_ne))
  have hG_ge : (81 / 100 : ℝ) * ((#S_all : ℝ) * (#E_all : ℝ)) ≤ (#(GoodStart ×ˢ GoodEnd) : ℝ) := by
    rw [card_product, Nat.cast_mul]
    calc (81 / 100 : ℝ) * ((#S_all : ℝ) * (#E_all : ℝ))
        = ((9 / 10 : ℝ) * (#S_all : ℝ)) * ((9 / 10 : ℝ) * (#E_all : ℝ)) := by ring
      _ ≤ (#GoodStart : ℝ) * (#GoodEnd : ℝ) :=
          mul_le_mul hGS_ge hGE_ge (by positivity) (Nat.cast_nonneg _)
  have hunion_le : (#((GoodStart ×ˢ GoodEnd) ∪ B) : ℝ) ≤ (#S_all : ℝ) * (#E_all : ℝ) := by
    rw [← Nat.cast_mul, ← card_product]
    exact_mod_cast card_le_card (union_subset hG_sub hB_sub)
  have hsum_ie : (#((GoodStart ×ˢ GoodEnd) ∪ B) : ℝ) + (#((GoodStart ×ˢ GoodEnd) ∩ B) : ℝ) =
      (#(GoodStart ×ˢ GoodEnd) : ℝ) + (#B : ℝ) := by
    exact_mod_cast card_union_add_card_inter (GoodStart ×ˢ GoodEnd) B
  have hinter_pos_r : (0 : ℝ) < (#((GoodStart ×ˢ GoodEnd) ∩ B) : ℝ) := by linarith
  obtain ⟨p, hp⟩ := card_pos.mp (Nat.cast_pos.mp hinter_pos_r)
  obtain ⟨hpG, hpB⟩ := mem_inter.mp hp
  rcases mem_image.mp hpB with ⟨v, hv, rfl⟩
  exact ⟨v, hv, (mem_product.mp hpG).1, (mem_product.mp hpG).2⟩

/-- Left-endpoint tuples `x ∈ ccTupleStart` that are bridgeable to at least `9 / 10` of
`ccTupleEnd`. -/
noncomputable def ccGoodLeft {k M : ℕ} (hM : k - 1 ≤ M) {V : Type*} [DecidableEq V]
    (J : HypergraphComplex k V) (Q : Fin M → Finset V) : Finset (Fin (k - 1) → V) :=
  (ccTupleStart hM J Q).filter fun x ↦
    (9 / 10 : ℝ) * (#(ccTupleEnd hM J Q) : ℝ) ≤
      (#((ccTupleEnd hM J Q).filter fun y ↦ (x, y) ∈ ccBridgeablePairs hM J Q) : ℝ)

/-- Right-endpoint tuples `y ∈ ccTupleEnd` that are bridgeable from at least `9 / 10` of
`ccTupleStart`. -/
noncomputable def ccGoodRight {k M : ℕ} (hM : k - 1 ≤ M) {V : Type*} [DecidableEq V]
    (J : HypergraphComplex k V) (Q : Fin M → Finset V) : Finset (Fin (k - 1) → V) :=
  (ccTupleEnd hM J Q).filter fun y ↦
    (9 / 10 : ℝ) * (#(ccTupleStart hM J Q) : ℝ) ≤
      (#((ccTupleStart hM J Q).filter fun x ↦ (x, y) ∈ ccBridgeablePairs hM J Q) : ℝ)

/-- Whenever `ccBridgeablePairs` covers at least `99 / 100` of `ccTupleStart ×ˢ ccTupleEnd` and
`ccTupleEnd` is nonempty, `ccGoodLeft` has size at least `(9 / 10) * #ccTupleStart`. -/
theorem card_ccGoodLeft_ge {k M : ℕ} (hk : 3 ≤ k) (hM : 3 * k ≤ M)
    {V : Type*} [DecidableEq V] {J : HypergraphComplex k V} {Q : Fin M → Finset V}
    (hQ_disj : Pairwise fun i i' ↦ Disjoint (Q i) (Q i'))
    (hend_ne : (ccTupleEnd (by omega : k - 1 ≤ M) J Q).Nonempty)
    (hbridge_ge : (99 / 100 : ℝ) *
      ((#(ccTupleStart (by omega : k - 1 ≤ M) J Q) : ℝ) *
        (#(ccTupleEnd (by omega : k - 1 ≤ M) J Q) : ℝ)) ≤
      (#(ccBridgeablePairs (by omega : k - 1 ≤ M) J Q) : ℝ)) :
    (9 / 10 : ℝ) * (#(ccTupleStart (by omega : k - 1 ≤ M) J Q) : ℝ) ≤
      (#(ccGoodLeft (by omega : k - 1 ≤ M) J Q) : ℝ) := by
  have hM1 : k - 1 ≤ M := by omega
  set S_all := ccTupleStart hM1 J Q
  set E_all := ccTupleEnd hM1 J Q
  set B := ccBridgeablePairs hM1 J Q
  set G_L := ccGoodLeft hM1 J Q
  have hB_sub : B ⊆ S_all ×ˢ E_all := ccBridgeablePairs_subset_product hk hM hQ_disj
  have hB_eq : #B = ∑ x ∈ S_all, #(E_all.filter fun y ↦ (x, y) ∈ B) := by
    have hbi : B = S_all.biUnion (fun x ↦
        (E_all.filter fun y ↦ (x, y) ∈ B).image (fun y ↦ (x, y))) := by
      ext p
      simp only [mem_biUnion, mem_image, mem_filter]
      constructor
      · intro hp
        obtain ⟨hpS, hpE⟩ := mem_product.mp (hB_sub hp)
        exact ⟨p.1, hpS, p.2, ⟨hpE, hp⟩, Prod.eta p⟩
      · rintro ⟨x, _, y, ⟨_, hxy⟩, rfl⟩
        exact hxy
    conv_lhs => rw [hbi]
    rw [card_biUnion]
    · refine sum_congr rfl fun x _ ↦ ?_
      exact card_image_of_injective _ fun _ _ hEq ↦ congrArg Prod.snd hEq
    · intro x₁ _ x₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ hne ?_
      rcases mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases mem_image.mp hp2 with ⟨_, _, hEq⟩
      exact (congrArg Prod.fst hEq).symm
  let Bad_L := S_all.filter fun x ↦
    ¬ ((9 / 10 : ℝ) * (#E_all : ℝ) ≤ (#(E_all.filter fun y ↦ (x, y) ∈ B) : ℝ))
  have hsplit := sum_filter_add_sum_filter_not S_all
    (fun x ↦ (9 / 10 : ℝ) * (#E_all : ℝ) ≤ (#(E_all.filter fun y ↦ (x, y) ∈ B) : ℝ))
    (fun x ↦ (#(E_all.filter fun y ↦ (x, y) ∈ B) : ℝ))
  change (∑ x ∈ G_L, (#(E_all.filter fun y ↦ (x, y) ∈ B) : ℝ)) +
      (∑ x ∈ Bad_L, (#(E_all.filter fun y ↦ (x, y) ∈ B) : ℝ)) =
      ∑ x ∈ S_all, (#(E_all.filter fun y ↦ (x, y) ∈ B) : ℝ) at hsplit
  have hsum_good : ∑ x ∈ G_L, (#(E_all.filter fun y ↦ (x, y) ∈ B) : ℝ) ≤
      (#G_L : ℝ) * (#E_all : ℝ) := by
    calc ∑ x ∈ G_L, (#(E_all.filter fun y ↦ (x, y) ∈ B) : ℝ)
        ≤ ∑ _x ∈ G_L, (#E_all : ℝ) :=
          sum_le_sum fun x _ ↦ by exact_mod_cast card_le_card (filter_subset _ _)
      _ = (#G_L : ℝ) * (#E_all : ℝ) := by rw [sum_const, nsmul_eq_mul]
  have hsum_bad : ∑ x ∈ Bad_L, (#(E_all.filter fun y ↦ (x, y) ∈ B) : ℝ) ≤
      (#Bad_L : ℝ) * ((9 / 10 : ℝ) * (#E_all : ℝ)) := by
    calc ∑ x ∈ Bad_L, (#(E_all.filter fun y ↦ (x, y) ∈ B) : ℝ)
        ≤ ∑ _x ∈ Bad_L, (9 / 10 : ℝ) * (#E_all : ℝ) :=
          sum_le_sum fun x hx ↦ le_of_not_ge (mem_filter.mp hx).2
      _ = (#Bad_L : ℝ) * ((9 / 10 : ℝ) * (#E_all : ℝ)) := by rw [sum_const, nsmul_eq_mul]
  have hcard_part : (#G_L : ℝ) + (#Bad_L : ℝ) = (#S_all : ℝ) := by
    have h1 := sum_filter_add_sum_filter_not S_all
      (fun x ↦ (9 / 10 : ℝ) * (#E_all : ℝ) ≤ (#(E_all.filter fun y ↦ (x, y) ∈ B) : ℝ))
      (fun _ ↦ (1 : ℝ))
    change (∑ _ ∈ G_L, (1 : ℝ)) + (∑ _ ∈ Bad_L, (1 : ℝ)) = ∑ _ ∈ S_all, (1 : ℝ) at h1
    simpa only [sum_const, nsmul_eq_mul, mul_one] using h1
  have hB_r : (#B : ℝ) = ∑ x ∈ S_all, (#(E_all.filter fun y ↦ (x, y) ∈ B) : ℝ) := by
    rw [hB_eq, Nat.cast_sum]
  have hE_pos : (0 : ℝ) < (#E_all : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hend_ne)
  have hcomb : (99 / 100 : ℝ) * ((#S_all : ℝ) * (#E_all : ℝ)) ≤
      (#G_L : ℝ) * (#E_all : ℝ) + (#Bad_L : ℝ) * ((9 / 10 : ℝ) * (#E_all : ℝ)) := by
    linarith
  nlinarith

/-- Whenever `ccBridgeablePairs` covers at least `99 / 100` of `ccTupleStart ×ˢ ccTupleEnd` and
`ccTupleStart` is nonempty, `ccGoodRight` has size at least `(9 / 10) * #ccTupleEnd`. -/
theorem card_ccGoodRight_ge {k M : ℕ} (hk : 3 ≤ k) (hM : 3 * k ≤ M)
    {V : Type*} [DecidableEq V] {J : HypergraphComplex k V} {Q : Fin M → Finset V}
    (hQ_disj : Pairwise fun i i' ↦ Disjoint (Q i) (Q i'))
    (hstart_ne : (ccTupleStart (by omega : k - 1 ≤ M) J Q).Nonempty)
    (hbridge_ge : (99 / 100 : ℝ) *
      ((#(ccTupleStart (by omega : k - 1 ≤ M) J Q) : ℝ) *
        (#(ccTupleEnd (by omega : k - 1 ≤ M) J Q) : ℝ)) ≤
      (#(ccBridgeablePairs (by omega : k - 1 ≤ M) J Q) : ℝ)) :
    (9 / 10 : ℝ) * (#(ccTupleEnd (by omega : k - 1 ≤ M) J Q) : ℝ) ≤
      (#(ccGoodRight (by omega : k - 1 ≤ M) J Q) : ℝ) := by
  have hM1 : k - 1 ≤ M := by omega
  set S_all := ccTupleStart hM1 J Q
  set E_all := ccTupleEnd hM1 J Q
  set B := ccBridgeablePairs hM1 J Q
  set G_R := ccGoodRight hM1 J Q
  have hB_sub : B ⊆ S_all ×ˢ E_all := ccBridgeablePairs_subset_product hk hM hQ_disj
  have hB_eq : #B = ∑ y ∈ E_all, #(S_all.filter fun x ↦ (x, y) ∈ B) := by
    have hbi : B = E_all.biUnion (fun y ↦
        (S_all.filter fun x ↦ (x, y) ∈ B).image (fun x ↦ (x, y))) := by
      ext p
      simp only [mem_biUnion, mem_image, mem_filter]
      constructor
      · intro hp
        obtain ⟨hpS, hpE⟩ := mem_product.mp (hB_sub hp)
        exact ⟨p.2, hpE, p.1, ⟨hpS, hp⟩, Prod.eta p⟩
      · rintro ⟨y, _, x, ⟨_, hxy⟩, rfl⟩
        exact hxy
    conv_lhs => rw [hbi]
    rw [card_biUnion]
    · refine sum_congr rfl fun y _ ↦ ?_
      exact card_image_of_injective _ fun _ _ hEq ↦ congrArg Prod.fst hEq
    · intro y₁ _ y₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ hne ?_
      rcases mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases mem_image.mp hp2 with ⟨_, _, hEq⟩
      exact (congrArg Prod.snd hEq).symm
  let Bad_R := E_all.filter fun y ↦
    ¬ ((9 / 10 : ℝ) * (#S_all : ℝ) ≤ (#(S_all.filter fun x ↦ (x, y) ∈ B) : ℝ))
  have hsplit := sum_filter_add_sum_filter_not E_all
    (fun y ↦ (9 / 10 : ℝ) * (#S_all : ℝ) ≤ (#(S_all.filter fun x ↦ (x, y) ∈ B) : ℝ))
    (fun y ↦ (#(S_all.filter fun x ↦ (x, y) ∈ B) : ℝ))
  change (∑ y ∈ G_R, (#(S_all.filter fun x ↦ (x, y) ∈ B) : ℝ)) +
      (∑ y ∈ Bad_R, (#(S_all.filter fun x ↦ (x, y) ∈ B) : ℝ)) =
      ∑ y ∈ E_all, (#(S_all.filter fun x ↦ (x, y) ∈ B) : ℝ) at hsplit
  have hsum_good : ∑ y ∈ G_R, (#(S_all.filter fun x ↦ (x, y) ∈ B) : ℝ) ≤
      (#G_R : ℝ) * (#S_all : ℝ) := by
    calc ∑ y ∈ G_R, (#(S_all.filter fun x ↦ (x, y) ∈ B) : ℝ)
        ≤ ∑ _y ∈ G_R, (#S_all : ℝ) :=
          sum_le_sum fun y _ ↦ by exact_mod_cast card_le_card (filter_subset _ _)
      _ = (#G_R : ℝ) * (#S_all : ℝ) := by rw [sum_const, nsmul_eq_mul]
  have hsum_bad : ∑ y ∈ Bad_R, (#(S_all.filter fun x ↦ (x, y) ∈ B) : ℝ) ≤
      (#Bad_R : ℝ) * ((9 / 10 : ℝ) * (#S_all : ℝ)) := by
    calc ∑ y ∈ Bad_R, (#(S_all.filter fun x ↦ (x, y) ∈ B) : ℝ)
        ≤ ∑ _y ∈ Bad_R, (9 / 10 : ℝ) * (#S_all : ℝ) :=
          sum_le_sum fun y hy ↦ le_of_not_ge (mem_filter.mp hy).2
      _ = (#Bad_R : ℝ) * ((9 / 10 : ℝ) * (#S_all : ℝ)) := by rw [sum_const, nsmul_eq_mul]
  have hcard_part : (#G_R : ℝ) + (#Bad_R : ℝ) = (#E_all : ℝ) := by
    have h1 := sum_filter_add_sum_filter_not E_all
      (fun y ↦ (9 / 10 : ℝ) * (#S_all : ℝ) ≤ (#(S_all.filter fun x ↦ (x, y) ∈ B) : ℝ))
      (fun _ ↦ (1 : ℝ))
    change (∑ _ ∈ G_R, (1 : ℝ)) + (∑ _ ∈ Bad_R, (1 : ℝ)) = ∑ _ ∈ E_all, (1 : ℝ) at h1
    simpa only [sum_const, nsmul_eq_mul, mul_one] using h1
  have hB_r : (#B : ℝ) = ∑ y ∈ E_all, (#(S_all.filter fun x ↦ (x, y) ∈ B) : ℝ) := by
    rw [hB_eq, Nat.cast_sum]
  have hS_pos : (0 : ℝ) < (#S_all : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hstart_ne)
  have hcomb : (99 / 100 : ℝ) * ((#S_all : ℝ) * (#E_all : ℝ)) ≤
      (#G_R : ℝ) * (#S_all : ℝ) + (#Bad_R : ℝ) * ((9 / 10 : ℝ) * (#S_all : ℝ)) := by
    linarith
  nlinarith

end DoublePath

end Combinatorics
