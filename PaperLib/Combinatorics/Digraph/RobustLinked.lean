module

public import PaperLib.Combinatorics.Digraph.OrientedPathCycle
public import PaperLib.Combinatorics.Digraph.RobustExpander

import PaperLib.Combinatorics.Digraph.RobustHamilton
import PaperLib.Combinatorics.Digraph.RobustOrientedConnect
import PaperLib.Combinatorics.Digraph.RobustSplitting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal `k`-Linkedness and Long Oriented-Path Connectivity in Robust Out-Expanders

This module proves two core structural results for robust out-expanders, building on
`Digraph.exists_orientedPath_between_avoiding_of_isRobustOutExpander`,
`Digraph.exists_split_robustOutExpander`, and
`Digraph.exists_hamilton_orientedPath_between_of_isRobustOutExpander`:

1. **Universal `k`-linkedness
   (`Digraph.exists_disjoint_orientedPaths_of_isRobustOutExpander`,
   `Digraph.exists_disjoint_isOrientedPath_copies_of_isRobustOutExpander`)**:
   in the hierarchy `0 < 1 / n₀ ≪ β ≪ ν ≪ τ ≪ η`, every robust `(ν, τ)`-out-expander `D` on
   `n ≥ n₀` vertices with `δ^0(D) ≥ η * n`, any `k ≤ 1 / β ^ 2`, any partition
   `∑ i, |Q_i| = n` with `|Q_i| ≥ 1 / β`, and any `2k` distinct endpoints `u_i, v_i`, admits
   pairwise vertex-disjoint copies `P_i` of `Q_i` in `D` starting at `u_i` and ending at `v_i`.
2. **Strengthened short-to-long oriented-path connector and cycle corollaries
   (`Digraph.exists_long_orientedPath_between_of_isRobustOutExpander`,
   `Digraph.exists_long_isOrientedPath_copy_between_of_isRobustOutExpander`,
   `Digraph.exists_orientedCycle_copy_of_length_of_isRobustOutExpander`,
   `Digraph.exists_isOrientedCycle_copy_of_length_of_isRobustOutExpander`)**:
   in the hierarchy `0 < 1 / n₀ ≪ ν ≪ τ ≪ η`, every robust `(ν, τ)`-out-expander `D` on
   `n ≥ n₀` vertices with `δ^0(D) ≥ η * n` contains, between any distinct `x ≠ y`, a copy of
   every oriented path of order `⌈2 / ν ^ 3⌉₊ < k ≤ n`, and consequently contains a copy of every
   oriented cycle of order `⌈2 / ν ^ 3⌉₊ < m ≤ n`.
3. **Non-vacuity and sharpness witnesses**:
   active positive witness on `(⊤ : Digraph (Fin 4)).loopless` and negative sharpness
   counterexamples on `(⊥ : Digraph (Fin 4))` and on disjoint cliques on `Fin 6`.

## Main declarations

* `Digraph.exists_disjoint_orientedPaths_of_isRobustOutExpander`
* `Digraph.exists_disjoint_isOrientedPath_copies_of_isRobustOutExpander`
* `Digraph.exists_long_orientedPath_between_of_isRobustOutExpander`
* `Digraph.exists_long_isOrientedPath_copy_between_of_isRobustOutExpander`
* `Digraph.exists_orientedCycle_copy_of_length_of_isRobustOutExpander`
* `Digraph.exists_isOrientedCycle_copy_of_length_of_isRobustOutExpander`
* `Digraph.exists_disjoint_orientedPaths_top_loopless_fin4`
* `Digraph.not_exists_disjoint_orientedPaths_bot_fin4`
* `Digraph.not_exists_disjoint_orientedPaths_disjoint_cliques_fin6`
* `Digraph.not_containsOrientedPathFromTo_disjoint_cliques_fin6_any`
-/

public section

open Finset

namespace Digraph

/-! ### Section 1: Adjoining Small Sets, Deletion Resilience, and Short-Path Extraction -/

section Helpers

private def copyOrientedPathOfFun {V : Type*} {D : Digraph V} {L : ℕ} {dirs : Fin L → Bool}
    (f : Fin (L + 1) → V) (hf_inj : Function.Injective f)
    (hf_adj : ∀ i : Fin L,
      if dirs i then D.Adj (f i.castSucc) (f i.succ) else D.Adj (f i.succ) (f i.castSucc)) :
    (orientedPath L dirs).Copy D where
  toHom := ⟨f, fun {a b} hab ↦ by
    rw [orientedPath_adj] at hab
    rcases hab with ⟨ha, hba, hd⟩ | ⟨hb, hab', hd⟩
    · have h := hf_adj ⟨a.val, ha⟩
      simp only [hd, ↓reduceIte] at h
      rwa [show (⟨a.val, ha⟩ : Fin L).castSucc = a from Fin.ext rfl,
        show (⟨a.val, ha⟩ : Fin L).succ = b from Fin.ext hba.symm] at h
    · have h := hf_adj ⟨b.val, hb⟩
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
      rwa [show (⟨b.val, hb⟩ : Fin L).castSucc = b from Fin.ext rfl,
        show (⟨b.val, hb⟩ : Fin L).succ = a from Fin.ext hab'.symm] at h⟩
  injective' := hf_inj

private lemma containsOrientedPathFromTo_of_eq {V : Type*} {D : Digraph V} {k₁ k₂ : ℕ}
    (h : k₁ = k₂) {dirs : Fin k₁ → Bool} {x y : V}
    (hp : D.ContainsOrientedPathFromTo (fun i : Fin k₂ ↦ dirs (i.cast h.symm)) x y) :
    D.ContainsOrientedPathFromTo dirs x y := by
  subst h; exact hp

private lemma pathGraph_mapEquiv_finCongr {m n : ℕ} (h : m = n) {D : Digraph (Fin m)}
    (hD : D.IsOrientationOf (SimpleGraph.pathGraph m)) :
    (D.mapEquiv (finCongr h)).IsOrientationOf (SimpleGraph.pathGraph n) := by
  subst h; refine ⟨fun _ _ huv hvu ↦ hD.1 huv hvu, ?_⟩
  rw [toSimpleGraphInclusive_mapEquiv, ← hD.2]; ext i j; simp

private lemma rpow_twelve_third {δ : ℝ} (hδ : 0 < δ) : (δ ^ 12) ^ ((1 : ℝ) / 3) = δ ^ 4 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le,
    show ((12 : ℕ) : ℝ) * ((1 : ℝ) / 3) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma rpow_twelve_fourth {δ : ℝ} (hδ : 0 < δ) : (δ ^ 12) ^ ((1 : ℝ) / 4) = δ ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le,
    show ((12 : ℕ) : ℝ) * ((1 : ℝ) / 4) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma card_compl_finset {V : Type*} [Fintype V] [DecidableEq V] (F : Finset V) :
    Fintype.card ↑((F : Set V)ᶜ) = Fintype.card V - #F := by
  have h1 : Fintype.card ↑((F : Set V)ᶜ) = #(univ \ F) := by
    rw [← card_univ]
    refine Finset.card_bij (fun x _ ↦ x.1) (fun x _ ↦ mem_sdiff.mpr ⟨mem_univ x.1, x.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ⟨⟨v, (mem_sdiff.mp hv).2⟩, mem_univ _, rfl⟩)
  rw [h1, card_sdiff_of_subset (subset_univ F), card_univ]

/-- Deleting a subset `F` of size at most `δ * |V|` with `0 ≤ δ ≤ min (1/2) (min (ν/2) (η/2))`
preserves robust out-expansion up to `(ν / 2, 2 * τ)` and minimum semidegree up to `η / 2`. -/
private lemma isRobustOutExpander_and_minSemidegree_induce_compl {V : Type*} [Fintype V]
    [DecidableEq V] {D : Digraph V} {F : Finset V} {ν τ η δ : ℝ}
    (hD : D.IsRobustOutExpander ν τ) (hdeg : η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ))
    (hν0 : 0 < ν) (hτ0 : 0 < τ) (hδ0 : 0 ≤ δ) (hδ_half : δ ≤ 1 / 2)
    (hδ_ν : δ ≤ ν / 2) (hδ_η : δ ≤ η / 2) (hV_pos : 0 < Fintype.card V)
    (hF : (#F : ℝ) ≤ δ * (Fintype.card V : ℝ)) :
    (D.induce (F : Set V)ᶜ).IsRobustOutExpander (ν / 2) (2 * τ) ∧
    (η / 2) * (Fintype.card ↑((F : Set V)ᶜ) : ℝ) ≤ ((D.induce (F : Set V)ᶜ).minSemidegree : ℝ) := by
  have hparam := (isRobustOutExpander_iff_isRobustParamOutExpander.mp hD).induce_compl
    hF hδ0 (by linarith only [hδ_half]) (by linarith only [hδ_ν, hν0]) hν0.le hτ0.le
  have hτ_div : τ / (1 - δ) ≤ 2 * τ :=
    (div_le_iff₀ (by linarith only [hδ_half])).mpr
      ((by ring : τ = (2 * τ) * (1 / 2)).le.trans
        (mul_le_mul_of_nonneg_left (by linarith only [hδ_half]) (by positivity)))
  have hF_lt : #F < Fintype.card V := Nat.cast_lt.mp (hF.trans_lt (by
    have : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV_pos
    nlinarith only [hδ_half, this]))
  have hF_ne : ((F : Set V)ᶜ).Nonempty := by
    have hcard : 0 < #(univ \ F) := by rw [card_sdiff_of_subset (subset_univ F), card_univ]; omega
    obtain ⟨v, hv⟩ := card_pos.mp hcard; exact ⟨v, (mem_sdiff.mp hv).2⟩
  refine ⟨isRobustOutExpander_iff_isRobustParamOutExpander.mpr
    (hparam.mono le_rfl (by linarith only [hδ_ν]) (by linarith only [hδ_ν]) hτ_div), ?_⟩
  have h1 := sub_mul_card_compl_le_minSemidegree_induce_compl hF_ne hdeg hF
    (by linarith only [hδ0, hδ_η])
  exact (mul_le_mul_of_nonneg_right (by linarith only [hδ_η] : η / 2 ≤ η - δ)
    (Nat.cast_nonneg _)).trans h1

/-- Adjoining a small disjoint vertex set `B` (`#B ≤ min (τ' * #W) ((ν' / 4) * #W)`) to a robust
`(ν', τ')`-out-expander `D[W]` where every vertex in `W ∪ B` sends and receives at least `c * #W`
arcs to/from `W` yields a robust `(ν' / 2, 2 * τ')`-out-expander `D[W ∪ B]` with minimum
semidegree at least `(c / 2) * |W ∪ B|`. -/
private lemma isRobustOutExpander_and_minSemidegree_induce_union {V : Type*} [DecidableEq V]
    (D : Digraph V) {W B : Finset V} (hdisj : Disjoint W B) {ν' τ' c : ℝ}
    (hν'0 : 0 < ν') (hν'1 : ν' ≤ 1) (hτ'0 : 0 < τ') (hτ'1 : τ' ≤ 1) (hc0 : 0 ≤ c)
    (hW_pos : 0 < #W) (hW_exp : (D.induce (W : Set V)).IsRobustOutExpander ν' τ')
    (hB_tau : (#B : ℝ) ≤ τ' * (#W : ℝ)) (hB_nu : (#B : ℝ) ≤ (ν' / 4) * (#W : ℝ))
    (hdeg : ∀ x ∈ W ∪ B,
      c * (#W : ℝ) ≤ ((D.outNeighborSet x ∩ (W : Set V)).ncard : ℝ) ∧
      c * (#W : ℝ) ≤ ((D.inNeighborSet x ∩ (W : Set V)).ncard : ℝ)) :
    (D.induce ((W ∪ B : Finset V) : Set V)).IsRobustOutExpander (ν' / 2) (2 * τ') ∧
    (c / 2) * (Fintype.card ↑((W ∪ B : Finset V) : Set V) : ℝ) ≤
      ((D.induce ((W ∪ B : Finset V) : Set V)).minSemidegree : ℝ) := by
  classical
  set U : Finset V := W ∪ B
  have hcard_U : Fintype.card ↑(U : Set V) = #W + #B :=
    (Fintype.card_coe U).trans (card_union_of_disjoint hdisj)
  have hcard_W : Fintype.card ↑(W : Set V) = #W := Fintype.card_coe W
  have hB_le_W : (#B : ℝ) ≤ (#W : ℝ) :=
    hB_tau.trans ((mul_le_mul_of_nonneg_right hτ'1 (Nat.cast_nonneg _)).trans_eq (one_mul _))
  have hW_sub_U : W ⊆ U := subset_union_left
  refine ⟨?_, ?_⟩
  · rw [isRobustOutExpander_iff]; intro S' hlow hhigh
    rw [hcard_U] at hlow hhigh ⊢; push_cast at hlow hhigh ⊢
    let eU : ↑(U : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let eW : ↑(W : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let S : Finset V := S'.map eU
    have hS_sub_U : S ⊆ U := fun v hv ↦ let ⟨x, _, hx⟩ := mem_map.mp hv; hx ▸ x.2
    let SW : Finset V := S ∩ W
    have hSW_le : (#SW : ℝ) ≤ (#S : ℝ) := Nat.cast_le.mpr (card_le_card inter_subset_left)
    have hSW_ge : (#S : ℝ) - (#B : ℝ) ≤ (#SW : ℝ) := by
      have hsub : S \ W ⊆ B := fun v hv ↦
        (mem_union.mp (hS_sub_U (mem_sdiff.mp hv).1)).resolve_left (mem_sdiff.mp hv).2
      have hcast : (#(S \ W) : ℝ) + (#SW : ℝ) = (#S : ℝ) := by
        exact_mod_cast card_sdiff_add_card_inter S W
      have hle_r : (#(S \ W) : ℝ) ≤ (#B : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
      linarith only [hcast, hle_r]
    let S'_W : Finset ↑(W : Set V) := W.attach.filter fun x ↦ x.1 ∈ SW
    have hS'_W_map : S'_W.map eW = SW := by
      ext v; simp only [S'_W, mem_map, mem_filter, eW, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨x, ⟨_, hx⟩, hxv⟩ ↦ hxv ▸ hx,
        fun hv ↦ ⟨⟨v, (mem_inter.mp hv).2⟩, ⟨mem_attach _ _, hv⟩, rfl⟩⟩
    have hS'_W_card : #S'_W = #SW := by rw [← hS'_W_map, card_map]
    have hS_card_r : (#S : ℝ) = (#S' : ℝ) := by exact_mod_cast card_map eU
    have hτB : 0 ≤ 2 * τ' * (#B : ℝ) := by positivity
    have hexp := isRobustOutExpander_iff.mp hW_exp S'_W
      (by rw [hcard_W, hS'_W_card]; linarith only [hlow, hSW_ge, hS_card_r, hB_tau, hτB])
      (by rw [hcard_W, hS'_W_card]; linarith only [hhigh, hSW_le, hS_card_r, hB_tau, hτB])
    rw [hcard_W, hS'_W_card] at hexp
    let emb : ↑(W : Set V) ↪ ↑(U : Set V) :=
      ⟨fun x ↦ ⟨x.1, mem_coe.mpr (hW_sub_U (mem_coe.mp x.2))⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (fun z : ↑(U : Set V) ↦ z.1) h)⟩
    have hRN_sub : ((D.induce (W : Set V)).robustOutNeighborhood ν' S'_W).map emb ⊆
        (D.induce (U : Set V)).robustOutNeighborhood (ν' / 2) S' := fun z hz ↦ by
      rcases mem_map.mp hz with ⟨x, hxRN, rfl⟩
      rw [mem_robustOutNeighborhood_iff, hcard_U]; push_cast
      have hx := mem_robustOutNeighborhood_iff.mp hxRN; rw [hcard_W] at hx
      have hnc_le : ((D.induce (W : Set V)).inNeighborSet x ∩ (S'_W : Set _)).ncard ≤
          ((D.induce (U : Set V)).inNeighborSet (emb x) ∩ (S' : Set _)).ncard := by
        rw [← Set.ncard_image_of_injective _ emb.injective]
        refine Set.ncard_le_ncard ?_ (Set.toFinite _)
        rintro y ⟨w, ⟨hwx, hwS⟩, rfl⟩
        refine ⟨by simpa [emb] using hwx, ?_⟩
        rcases mem_map.mp (mem_inter.mp (mem_filter.mp hwS).2).1 with ⟨u, huS', huw⟩
        exact (Subtype.ext huw : u = emb w) ▸ huS'
      have hnc_le_r : (((D.induce (W : Set V)).inNeighborSet x ∩ (S'_W : Set _)).ncard : ℝ) ≤
          (((D.induce (U : Set V)).inNeighborSet (emb x) ∩ (S' : Set _)).ncard : ℝ) :=
        Nat.cast_le.mpr hnc_le
      nlinarith only [hx, hnc_le_r, hB_le_W, hν'0]
    have hRN_card : (#((D.induce (W : Set V)).robustOutNeighborhood ν' S'_W) : ℝ) ≤
        (#((D.induce (U : Set V)).robustOutNeighborhood (ν' / 2) S') : ℝ) :=
      Nat.cast_le.mpr (card_map emb ▸ card_le_card hRN_sub)
    nlinarith only [hexp, hRN_card, hSW_ge, hS_card_r, hB_nu, hν'0, hν'1]
  · have : Nonempty ↑(U : Set V) := let ⟨w, hw⟩ := card_pos.mp hW_pos; ⟨⟨w, hW_sub_U hw⟩⟩
    rw [real_le_minSemidegree_iff, hcard_U]; push_cast; intro x
    have hdx := hdeg x.1 x.2
    have hout_le : (D.outNeighborSet x.1 ∩ (W : Set V)).ncard ≤
        (D.induce (U : Set V)).outDegree x := by
      rw [outDegree_def, ← Set.ncard_image_of_injective _ Subtype.val_injective]
      exact Set.ncard_le_ncard (fun w ⟨hxw, hwW⟩ ↦
        ⟨⟨w, mem_coe.mpr (hW_sub_U (mem_coe.mp hwW))⟩,
          mem_outNeighborSet_iff.mpr (induce_adj.mpr (mem_outNeighborSet_iff.mp hxw)), rfl⟩)
        (Set.toFinite _)
    have hin_le : (D.inNeighborSet x.1 ∩ (W : Set V)).ncard ≤
        (D.induce (U : Set V)).inDegree x := by
      rw [inDegree_def, ← Set.ncard_image_of_injective _ Subtype.val_injective]
      exact Set.ncard_le_ncard (fun w ⟨hwx, hwW⟩ ↦
        ⟨⟨w, mem_coe.mpr (hW_sub_U (mem_coe.mp hwW))⟩,
          mem_inNeighborSet_iff.mpr (induce_adj.mpr (mem_inNeighborSet_iff.mp hwx)), rfl⟩)
        (Set.toFinite _)
    have hout_r : ((D.outNeighborSet x.1 ∩ (W : Set V)).ncard : ℝ) ≤
        ((D.induce (U : Set V)).outDegree x : ℝ) := Nat.cast_le.mpr hout_le
    have hin_r : ((D.inNeighborSet x.1 ∩ (W : Set V)).ncard : ℝ) ≤
        ((D.induce (U : Set V)).inDegree x : ℝ) := Nat.cast_le.mpr hin_le
    exact ⟨by nlinarith only [hdx.1, hout_r, hB_le_W, hc0],
      by nlinarith only [hdx.2, hin_r, hB_le_W, hc0]⟩

/-- Sequential extraction of pairwise vertex-disjoint short oriented paths avoiding all remaining
prescribed endpoints, via `Digraph.exists_orientedPath_between_avoiding_of_isRobustOutExpander`. -/
private lemma exists_disjoint_short_orientedPaths {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {ν τ η : ℝ} (hD : D.IsRobustOutExpander ν τ)
    (hdeg : η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ))
    (hν0 : 0 < ν) (hν4 : ν ≤ 1 / 4) (hντ : ν ≤ τ) (hτη : 2 * τ < η)
    (hντη : ν ^ 2 / 2 < τ * η) (h4τ : 4 * τ < 1)
    {k : ℕ} (m : Fin k → ℕ) (dirs : ∀ i : Fin k, Fin (m i) → Bool)
    (u v : Fin k → V) (huv : Function.Injective (Sum.elim u v)) (I : Finset (Fin k))
    (hlo : ∀ i ∈ I, Nat.ceil (2 / ν ^ 3) ≤ m i)
    (hhi : ∀ i ∈ I, (m i : ℝ) ≤ ν ^ 3 * (Fintype.card V : ℝ) / 4)
    (hsum_nu : ((∑ i ∈ I, (m i + 1) : ℕ) : ℝ) + 2 * (k : ℝ) ≤
      (ν ^ 2 / 8) * (Fintype.card V : ℝ))
    (hsum_tau : ((∑ i ∈ I, (m i + 1) : ℕ) : ℝ) + 2 * (k : ℝ) + 3 ≤
      (1 - 4 * τ) * (Fintype.card V : ℝ)) :
    ∃ P : ∀ i : Fin k, i ∈ I → (orientedPath (m i) (dirs i)).Copy D,
      (∀ (i : Fin k) (hi : i ∈ I), P i hi 0 = u i ∧ P i hi (Fin.last (m i)) = v i) ∧
      (∀ (i j : Fin k) (hi : i ∈ I) (hj : j ∈ I), i ≠ j →
        Disjoint (univ.image (P i hi)) (univ.image (P j hj))) ∧
      (∀ (i : Fin k) (hi : i ∈ I) (r : Fin k), r ≠ i →
        u r ∉ univ.image (P i hi) ∧ v r ∉ univ.image (P i hi)) := by
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨fun _ hi ↦ (notMem_empty _ hi).elim, fun _ hi ↦ (notMem_empty _ hi).elim,
      fun _ _ hi _ _ ↦ (notMem_empty _ hi).elim, fun _ hi _ _ ↦ (notMem_empty _ hi).elim⟩
  | @insert a s has ih =>
    have hsum_le : ((∑ i ∈ s, (m i + 1) : ℕ) : ℝ) ≤ ((∑ i ∈ insert a s, (m i + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (sum_le_sum_of_subset (subset_insert a s))
    obtain ⟨Ps, hPs_end, hPs_disj, hPs_av⟩ :=
      ih (fun i hi ↦ hlo i (mem_insert_of_mem hi)) (fun i hi ↦ hhi i (mem_insert_of_mem hi))
        (by linarith only [hsum_le, hsum_nu]) (by linarith only [hsum_le, hsum_tau])
    let Sprev : Finset V := s.attach.biUnion fun ⟨i, hi⟩ ↦ univ.image (Ps i hi)
    let Eall : Finset V := univ.image u ∪ univ.image v
    let F : Finset V := Sprev ∪ (Eall \ {u a, v a})
    have hSprev_card : #Sprev ≤ ∑ i ∈ s, (m i + 1) :=
      calc #Sprev ≤ ∑ x ∈ s.attach, #(univ.image (Ps x.1 x.2)) := card_biUnion_le
        _ = ∑ x ∈ s.attach, (m x.1 + 1) := sum_congr rfl fun x _ ↦ by
            rw [card_image_of_injective univ (Ps x.1 x.2).injective, card_univ, Fintype.card_fin]
        _ = ∑ i ∈ s, (m i + 1) := sum_attach s (fun i ↦ m i + 1)
    have hEall_card : #Eall ≤ 2 * k := by
      have h1 : #(univ.image u) ≤ k := card_image_le.trans_eq (by simp)
      have h2 : #(univ.image v) ≤ k := card_image_le.trans_eq (by simp)
      have h3 := card_union_le (univ.image u) (univ.image v)
      change #(univ.image u ∪ univ.image v) ≤ 2 * k; omega
    have hF_card : (#F : ℝ) ≤ ((∑ i ∈ insert a s, (m i + 1) : ℕ) : ℝ) + 2 * (k : ℝ) := by
      have h1 : #F ≤ #Sprev + #Eall :=
        (card_union_le _ _).trans (Nat.add_le_add_left (card_le_card sdiff_subset) _)
      have h2 : ∑ i ∈ s, (m i + 1) ≤ ∑ i ∈ insert a s, (m i + 1) :=
        sum_le_sum_of_subset (subset_insert a s)
      exact_mod_cast (show #F ≤ (∑ i ∈ insert a s, (m i + 1)) + 2 * k by omega)
    have hua_not_F : u a ∉ F := by
      simp only [F, mem_union, mem_sdiff, mem_insert, mem_singleton, true_or, not_true_eq_false,
        and_false, or_false, Sprev, mem_biUnion, mem_attach, true_and, not_exists]
      rintro ⟨i, hi⟩; exact (hPs_av i hi a (fun h ↦ has (h ▸ hi))).1
    have hva_not_F : v a ∉ F := by
      simp only [F, mem_union, mem_sdiff, mem_insert, mem_singleton, or_true, not_true_eq_false,
        and_false, or_false, Sprev, mem_biUnion, mem_attach, true_and, not_exists]
      rintro ⟨i, hi⟩; exact (hPs_av i hi a (fun h ↦ has (h ▸ hi))).2
    have huva : u a ≠ v a := fun h ↦ by
      cases huv (show Sum.elim u v (Sum.inl a) = Sum.elim u v (Sum.inr a) from h)
    obtain ⟨fa, hfa_inj, hfa_av, hfa0, hfalast, hfa_adj⟩ :=
      exists_orientedPath_between_avoiding_of_isRobustOutExpander hD hdeg hν0 hν4 hντ hτη hντη h4τ
        (F := F) (by linarith only [hF_card, hsum_nu]) (by linarith only [hF_card, hsum_tau])
        hua_not_F hva_not_F huva (hlo a (mem_insert_self a s))
        (hhi a (mem_insert_self a s)) (dirs a)
    let Pa : (orientedPath (m a) (dirs a)).Copy D := copyOrientedPathOfFun fa hfa_inj hfa_adj
    have hPa_disj_s : ∀ (j : Fin k) (hj : j ∈ s),
        Disjoint (univ.image Pa) (univ.image (Ps j hj)) := fun j hj ↦
      disjoint_left.mpr fun w hw1 hw2 ↦ by
        obtain ⟨t, _, rfl⟩ := mem_image.mp hw1
        exact hfa_av t (mem_union_left _ (mem_biUnion.mpr ⟨⟨j, hj⟩, mem_attach _ _, hw2⟩))
    have hPa_av : ∀ r : Fin k, r ≠ a → u r ∉ univ.image Pa ∧ v r ∉ univ.image Pa := fun r hra ↦ by
      have hur_ne_ua : u r ≠ u a := fun h ↦ hra (Sum.inl.inj (huv h))
      have hur_ne_va : u r ≠ v a := fun h ↦ by
        cases huv (show Sum.elim u v (Sum.inl r) = Sum.elim u v (Sum.inr a) from h)
      have hvr_ne_ua : v r ≠ u a := fun h ↦ by
        cases huv (show Sum.elim u v (Sum.inr r) = Sum.elim u v (Sum.inl a) from h)
      have hvr_ne_va : v r ≠ v a := fun h ↦ hra (Sum.inr.inj (huv h))
      refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
      · obtain ⟨t, _, ht⟩ := mem_image.mp hm
        exact hfa_av t (by
          change Pa t ∈ F; rw [ht]
          exact mem_union_right _ (mem_sdiff.mpr
            ⟨mem_union_left _ (mem_image_of_mem u (mem_univ r)), by simp [hur_ne_ua, hur_ne_va]⟩))
      · obtain ⟨t, _, ht⟩ := mem_image.mp hm
        exact hfa_av t (by
          change Pa t ∈ F; rw [ht]
          exact mem_union_right _ (mem_sdiff.mpr
            ⟨mem_union_right _ (mem_image_of_mem v (mem_univ r)), by simp [hvr_ne_ua, hvr_ne_va]⟩))
    let P : ∀ i : Fin k, i ∈ insert a s → (orientedPath (m i) (dirs i)).Copy D := fun i hi ↦
      if h : i = a then h ▸ Pa else Ps i ((mem_insert.mp hi).resolve_left h)
    refine ⟨P, fun i hi ↦ ?_, fun i j hi hj hij ↦ ?_, fun i hi r hri ↦ ?_⟩
    · by_cases h : i = a
      · subst h; simp only [P, ↓reduceDIte]; exact ⟨hfa0, hfalast⟩
      · simp only [P, h, ↓reduceDIte]; exact hPs_end i ((mem_insert.mp hi).resolve_left h)
    · by_cases hi' : i = a
      · subst hi'; simp only [P, ↓reduceDIte, hij.symm]
        exact hPa_disj_s j ((mem_insert.mp hj).resolve_left hij.symm)
      · by_cases hj' : j = a
        · subst hj'; simp only [P, hi', ↓reduceDIte]
          exact (hPa_disj_s i ((mem_insert.mp hi).resolve_left hi')).symm
        · simp only [P, hi', hj', ↓reduceDIte]
          exact hPs_disj i j ((mem_insert.mp hi).resolve_left hi')
            ((mem_insert.mp hj).resolve_left hj') hij
    · by_cases h : i = a
      · subst h; simp only [P, ↓reduceDIte]; exact hPa_av r hri
      · simp only [P, h, ↓reduceDIte]; exact hPs_av i ((mem_insert.mp hi).resolve_left h) r hri

end Helpers

/-! ### Section 2: Universal `k`-Linkedness for Robust Out-Expanders -/

section UniversalLinked

/-- Core combinatorial body of universal `k`-linkedness once all quantitative constants and
splitting and Hamilton-connectivity hypotheses have been instantiated. -/
private lemma exists_disjoint_orientedPaths_core.{u} {V : Type u} [Fintype V]
    (D : Digraph V) {η τ τ' ν ν' β δ : ℝ} {n_split n_ham : ℕ}
    (hD : D.IsRobustOutExpander ν τ) (hdeg : η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ))
    (hτ0 : 0 < τ) (hτ'0 : 0 < τ') (hτ'1 : τ' ≤ 1) (hν0 : 0 < ν) (hν4 : ν ≤ 1 / 4)
    (hντ : ν ≤ τ) (hτη : 2 * τ < η) (hντη : ν ^ 2 / 2 < τ * η) (h4τ : 4 * τ < 1)
    (hν'0 : 0 < ν') (hν'1 : ν' ≤ 1) (hβ0 : 0 < β) (hβ_ν3 : β ≤ ν ^ 3 / 8) (hβ_4 : β ≤ 1 / 4)
    (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hδ_ν2 : δ ≤ β ^ 2 * ν ^ 2 / 32)
    (hδ_τ : δ ≤ β ^ 2 * (1 - 4 * τ) / 8) (hδ_ν3 : δ ≤ ν ^ 3 / 4)
    (hδ_del : δ ≤ β ^ 2 * min (1 / 2) (min (ν / 2) (η / 2)))
    (hn2 : 2 ≤ Fintype.card V) (hn_sp : 2 * n_split ≤ Fintype.card V)
    (h4_w0 : 4 ≤ (Fintype.card V : ℝ) * (β ^ 2 * δ ^ 3))
    (h6_tau : 6 ≤ (Fintype.card V : ℝ) * (1 - 4 * τ))
    (h4_gap : 4 ≤ (Fintype.card V : ℝ) * δ ^ 3)
    (h4_tau' : 4 ≤ (Fintype.card V : ℝ) * (τ' * δ ^ 4))
    (h16_nu' : 16 ≤ (Fintype.card V : ℝ) * (ν' * δ ^ 4))
    (hnham_le : (n_ham : ℝ) ≤ (Fintype.card V : ℝ) * δ ^ 3)
    (hsplit_inst : ∀ {W_ty : Type u} [Fintype W_ty] (G : Digraph W_ty),
      n_split ≤ Fintype.card W_ty → G.IsRobustOutExpander (ν / 2) (2 * τ) →
      (η / 2) * (Fintype.card W_ty : ℝ) ≤ (G.minSemidegree : ℝ) →
      ∀ {t : ℕ} (m : Fin t → ℕ) (W₀ : Finset W_ty),
        (∀ i : Fin t, (δ ^ 12) ^ ((1 : ℝ) / 3) * (Fintype.card W_ty : ℝ) ≤ (m i : ℝ)) →
        (#W₀ : ℝ) ≤ (δ ^ 12) ^ ((1 : ℝ) / 4) * (Fintype.card W_ty : ℝ) →
        #W₀ + ∑ i : Fin t, m i = Fintype.card W_ty →
        ∃ W : Fin t → Finset W_ty,
          (∀ i : Fin t, Disjoint W₀ (W i)) ∧
          (∀ i j : Fin t, i ≠ j → Disjoint (W i) (W j)) ∧
          (∀ v : W_ty, v ∈ W₀ ∨ ∃ i : Fin t, v ∈ W i) ∧
          (∀ i : Fin t, #(W i) = m i) ∧
          (∀ i : Fin t, (G.induce (W i : Set W_ty)).IsRobustOutExpander ν' τ') ∧
          (∀ i : Fin t, ∀ x : W_ty,
            ((η / 2) / 4) * (m i : ℝ) ≤ ((G.outNeighborSet x ∩ (W i : Set W_ty)).ncard : ℝ) ∧
            ((η / 2) / 4) * (m i : ℝ) ≤ ((G.inNeighborSet x ∩ (W i : Set W_ty)).ncard : ℝ)))
    (hham_inst : ∀ {W_ty : Type u} [Fintype W_ty] [DecidableEq W_ty] (G : Digraph W_ty),
      n_ham ≤ Fintype.card W_ty → G.IsRobustOutExpander (ν' / 2) (2 * τ') →
      (η / 16) * (Fintype.card W_ty : ℝ) ≤ (G.minSemidegree : ℝ) →
      ∀ {x y : W_ty}, x ≠ y → ∀ (dirs : Fin (Fintype.card W_ty - 1) → Bool),
        G.ContainsOrientedPathFromTo dirs x y)
    {k : ℕ} (hk_le : (k : ℝ) ≤ 1 / β ^ 2) (m : Fin k → ℕ)
    (hm_lo : ∀ i : Fin k, (1 / β : ℝ) ≤ ((m i + 1 : ℕ) : ℝ))
    (hsum : (∑ i : Fin k, (m i + 1)) = Fintype.card V)
    (dirs : ∀ i : Fin k, Fin (m i) → Bool) (u v : Fin k → V)
    (huv : Function.Injective (Sum.elim u v)) :
    ∃ P : ∀ i : Fin k, (orientedPath (m i) (dirs i)).Copy D,
      (∀ i : Fin k, P i 0 = u i ∧ P i (Fin.last (m i)) = v i) ∧
      (∀ i j : Fin k, i ≠ j → Disjoint (Set.range (P i)) (Set.range (P j))) := by
  classical
  set n : ℕ := Fintype.card V
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hη0 : 0 < η := by linarith only [hτ0, hτη]
  have hδ3_le_δ : δ ^ 3 ≤ δ := pow_le_of_le_one hδ0.le (by linarith only [hδ_half]) (by decide)
  have hε13 : (δ ^ 12) ^ ((1 : ℝ) / 3) = δ ^ 4 := rpow_twelve_third hδ0
  have hε14 : (δ ^ 12) ^ ((1 : ℝ) / 4) = δ ^ 3 := rpow_twelve_fourth hδ0
  have hm_ge3 : ∀ i : Fin k, 3 ≤ m i := fun i ↦ by
    have h1 : (4 : ℝ) ≤ 1 / β := (le_div_iff₀ hβ0).mpr (by linarith only [hβ_4])
    have h2 : 4 ≤ m i + 1 := Nat.cast_le.mp (h1.trans (hm_lo i))
    omega
  have hm_ceil : ∀ i : Fin k, Nat.ceil (2 / ν ^ 3) ≤ m i := fun i ↦ by
    have h1 : 8 / ν ^ 3 ≤ 1 / β :=
      (div_le_div_iff₀ (by positivity) hβ0).mpr (by linarith only [hβ_ν3])
    have h2 : (Nat.ceil (2 / ν ^ 3) : ℝ) < 2 / ν ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hν3 : ν ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hν0.le hν4 3
    have h6 : (2 : ℝ) < 6 / ν ^ 3 :=
      (lt_div_iff₀ (by positivity)).mpr (by norm_num at hν3; linarith only [hν3])
    have h3 : (Nat.ceil (2 / ν ^ 3) : ℝ) + 1 < ((m i + 1 : ℕ) : ℝ) := by
      have heq : 8 / ν ^ 3 = 2 / ν ^ 3 + 6 / ν ^ 3 := by ring
      linarith only [h1, h2, h6, heq, hm_lo i]
    have h4 : Nat.ceil (2 / ν ^ 3) + 1 < m i + 1 := by exact_mod_cast h3
    omega
  -- Split indices into short (`m i + 1 ≤ δ ^ 3 * n`) and long (`δ ^ 3 * n < m i + 1`).
  let I_short : Finset (Fin k) := univ.filter fun i ↦ ((m i + 1 : ℕ) : ℝ) ≤ δ ^ 3 * (n : ℝ)
  let I_long : Finset (Fin k) := univ.filter fun i ↦ δ ^ 3 * (n : ℝ) < ((m i + 1 : ℕ) : ℝ)
  have hshort_sum_ub : ((∑ i ∈ I_short, (m i + 1) : ℕ) : ℝ) ≤ (1 / β ^ 2) * δ ^ 3 * (n : ℝ) := by
    calc ((∑ i ∈ I_short, (m i + 1) : ℕ) : ℝ)
        = ∑ i ∈ I_short, ((m i + 1 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ∑ _i ∈ I_short, (δ ^ 3 * (n : ℝ)) := sum_le_sum fun i hi ↦ (mem_filter.mp hi).2
      _ = (#I_short : ℝ) * (δ ^ 3 * (n : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * (δ ^ 3 * (n : ℝ)) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (card_le_univ I_short).trans_eq (by simp)) (by positivity)
      _ ≤ (1 / β ^ 2) * (δ ^ 3 * (n : ℝ)) := mul_le_mul_of_nonneg_right hk_le (by positivity)
      _ = (1 / β ^ 2) * δ ^ 3 * (n : ℝ) := by ring
  have h2k_ub : 2 * (k : ℝ) ≤ (1 / β ^ 2) * δ ^ 3 * (n : ℝ) := by
    have h1 : 2 * (k : ℝ) ≤ 2 / β ^ 2 := by
      linarith only [hk_le, show 2 * (1 / β ^ 2) = 2 / β ^ 2 by ring]
    have h2 : 2 / β ^ 2 ≤ ((n : ℝ) * δ ^ 3) / β ^ 2 :=
      div_le_div_of_nonneg_right (by linarith only [h4_gap]) (by positivity)
    linarith only [h1, h2,
      show (1 / β ^ 2) * δ ^ 3 * (n : ℝ) = ((n : ℝ) * δ ^ 3) / β ^ 2 by ring]
  have h2β_nu : (2 / β ^ 2) * δ ^ 3 ≤ ν ^ 2 / 8 := by
    have h1 := mul_le_mul_of_nonneg_left (hδ3_le_δ.trans hδ_ν2)
      (by positivity : (0 : ℝ) ≤ 2 / β ^ 2)
    have h2 : (2 / β ^ 2) * (β ^ 2 * ν ^ 2 / 32) = ν ^ 2 / 16 := by field_simp [hβ0.ne']; ring
    linarith only [h1, h2, sq_nonneg ν]
  have h2β_tau : (2 / β ^ 2) * δ ^ 3 ≤ (1 - 4 * τ) / 4 := by
    have h1 := mul_le_mul_of_nonneg_left (hδ3_le_δ.trans hδ_τ)
      (by positivity : (0 : ℝ) ≤ 2 / β ^ 2)
    have h2 : (2 / β ^ 2) * (β ^ 2 * (1 - 4 * τ) / 8) = (1 - 4 * τ) / 4 := by
      field_simp [hβ0.ne']; ring
    linarith only [h1, h2]
  have hsum_2β : ((∑ i ∈ I_short, (m i + 1) : ℕ) : ℝ) + 2 * (k : ℝ) ≤
      ((2 / β ^ 2) * δ ^ 3) * (n : ℝ) := by
    linarith only [hshort_sum_ub, h2k_ub,
      show (1 / β ^ 2) * δ ^ 3 * (n : ℝ) + (1 / β ^ 2) * δ ^ 3 * (n : ℝ) =
        ((2 / β ^ 2) * δ ^ 3) * (n : ℝ) by ring]
  have hsum_nu : ((∑ i ∈ I_short, (m i + 1) : ℕ) : ℝ) + 2 * (k : ℝ) ≤ (ν ^ 2 / 8) * (n : ℝ) :=
    hsum_2β.trans (mul_le_mul_of_nonneg_right h2β_nu hn_pos.le)
  have hsum_tau : ((∑ i ∈ I_short, (m i + 1) : ℕ) : ℝ) + 2 * (k : ℝ) + 3 ≤
      (1 - 4 * τ) * (n : ℝ) := by
    have h1 := hsum_2β.trans (mul_le_mul_of_nonneg_right h2β_tau hn_pos.le)
    linarith only [h1, h6_tau]
  obtain ⟨P_short, hPs_end, hPs_disj, hPs_av⟩ :=
    exists_disjoint_short_orientedPaths hD hdeg hν0 hν4 hντ hτη hντη h4τ m dirs u v huv I_short
      (fun i _ ↦ hm_ceil i)
      (fun i hi ↦ by
        have hle := (mem_filter.mp hi).2; push_cast at hle
        have h2 := mul_le_mul_of_nonneg_right (hδ3_le_δ.trans hδ_ν3) hn_pos.le
        linarith only [hle, h2])
      hsum_nu hsum_tau
  -- Delete all vertices used by the short paths and pass to `D' = D.induce (S_short)ᶜ`.
  let S_short : Finset V := I_short.attach.biUnion fun ⟨i, hi⟩ ↦ univ.image (P_short i hi)
  have hS_short_card : #S_short = ∑ i ∈ I_short, (m i + 1) := by
    rw [card_biUnion (fun x _ y _ hxy ↦ hPs_disj x.1 y.1 x.2 y.2 (fun h ↦ hxy (Subtype.ext h)))]
    calc ∑ x ∈ I_short.attach, #(univ.image (P_short x.1 x.2))
        = ∑ x ∈ I_short.attach, (m x.1 + 1) := sum_congr rfl fun x _ ↦ by
            rw [card_image_of_injective univ (P_short x.1 x.2).injective,
              card_univ, Fintype.card_fin]
      _ = ∑ i ∈ I_short, (m i + 1) := sum_attach I_short (fun i ↦ m i + 1)
  let δ_del : ℝ := (1 / β ^ 2) * δ ^ 3
  have hδ_del_le : δ_del ≤ min (1 / 2) (min (ν / 2) (η / 2)) := by
    have h1 := mul_le_mul_of_nonneg_left (hδ3_le_δ.trans hδ_del)
      (by positivity : (0 : ℝ) ≤ 1 / β ^ 2)
    have h2 : (1 / β ^ 2) * (β ^ 2 * min (1 / 2) (min (ν / 2) (η / 2))) =
        min (1 / 2) (min (ν / 2) (η / 2)) := by field_simp [hβ0.ne']
    exact h1.trans_eq h2
  have hS_short_ub : (#S_short : ℝ) ≤ δ_del * (n : ℝ) := by rw [hS_short_card]; exact hshort_sum_ub
  let D' : Digraph ↑((S_short : Set V)ᶜ) := D.induce (S_short : Set V)ᶜ
  have ⟨hD'_exp, hD'_deg⟩ := isRobustOutExpander_and_minSemidegree_induce_compl hD hdeg hν0 hτ0
    (by positivity) (hδ_del_le.trans (min_le_left _ _))
    (hδ_del_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hδ_del_le.trans ((min_le_right _ _).trans (min_le_right _ _))) hn_pos_nat hS_short_ub
  set n' : ℕ := Fintype.card ↑((S_short : Set V)ᶜ)
  have hn'_eq : n' = n - #S_short := card_compl_finset S_short
  have hn'_sum : n' + #S_short = n := hn'_eq ▸ Nat.sub_add_cancel (card_le_univ S_short)
  have hn'_ge_half : (n : ℝ) / 2 ≤ (n' : ℝ) := by
    have h1 : (n' : ℝ) + (#S_short : ℝ) = (n : ℝ) := by exact_mod_cast hn'_sum
    have h2 : δ_del ≤ 1 / 2 := hδ_del_le.trans (min_le_left _ _)
    nlinarith only [h1, hS_short_ub, h2, hn_pos]
  have hn'_le_n : (n' : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega : n' ≤ n)
  have hn_split_le : n_split ≤ n' :=
    (Nat.cast_le (α := ℝ)).mp (by
      have h1 : 2 * (n_split : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_sp
      linarith only [h1, hn'_ge_half])
  -- Prepare `W₀` and size specification for splitting `D'` among `I_long`.
  have hlong_endpoints : ∀ i ∈ I_long, u i ∈ (S_short : Set V)ᶜ ∧ v i ∈ (S_short : Set V)ᶜ := by
    intro i hi
    have hi_not_s : i ∉ I_short := fun hs ↦ by
      have h1 := (mem_filter.mp hs).2; have h2 := (mem_filter.mp hi).2; linarith only [h1, h2]
    simp only [Set.mem_compl_iff, mem_coe, S_short, mem_biUnion, mem_attach, true_and, not_exists]
    exact ⟨fun ⟨j, hj⟩ ↦ (hPs_av j hj i (fun h ↦ hi_not_s (h ▸ hj))).1,
      fun ⟨j, hj⟩ ↦ (hPs_av j hj i (fun h ↦ hi_not_s (h ▸ hj))).2⟩
  set t : ℕ := #I_long
  let eL : Fin t ≃ ↑I_long := I_long.equivFin.symm
  let u' : Fin t → ↑((S_short : Set V)ᶜ) := fun r ↦ ⟨u (eL r).1, (hlong_endpoints _ (eL r).2).1⟩
  let v' : Fin t → ↑((S_short : Set V)ᶜ) := fun r ↦ ⟨v (eL r).1, (hlong_endpoints _ (eL r).2).2⟩
  have huv' : Function.Injective (Sum.elim u' v') := by
    intro a b hab
    have hval : Sum.elim u v (Sum.map (fun r ↦ (eL r).1) (fun r ↦ (eL r).1) a) =
        Sum.elim u v (Sum.map (fun r ↦ (eL r).1) (fun r ↦ (eL r).1) b) := by
      cases a <;> cases b <;> simpa [u', v'] using congrArg Subtype.val hab
    have hmap := huv hval
    cases a <;> cases b
    · exact congrArg Sum.inl (eL.injective (Subtype.ext (Sum.inl.inj hmap)))
    · cases hmap
    · cases hmap
    · exact congrArg Sum.inr (eL.injective (Subtype.ext (Sum.inr.inj hmap)))
  let B_pair : Fin t → Finset ↑((S_short : Set V)ᶜ) := fun r ↦ {u' r, v' r}
  have hB_disj : ∀ r₁ r₂ : Fin t, r₁ ≠ r₂ → Disjoint (B_pair r₁) (B_pair r₂) := fun r₁ r₂ hne ↦ by
    refine disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    simp only [B_pair, mem_insert, mem_singleton] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
    · exact hne (Sum.inl.inj (huv' h))
    · cases huv' (show Sum.elim u' v' (Sum.inl r₁) = Sum.elim u' v' (Sum.inr r₂) from h)
    · cases huv' (show Sum.elim u' v' (Sum.inr r₁) = Sum.elim u' v' (Sum.inl r₂) from h)
    · exact hne (Sum.inr.inj (huv' h))
  have hB_card : ∀ r : Fin t, #(B_pair r) = 2 := fun r ↦
    card_pair fun h ↦ by
      cases huv' (show Sum.elim u' v' (Sum.inl r) = Sum.elim u' v' (Sum.inr r) from h)
  let W₀ : Finset ↑((S_short : Set V)ᶜ) := univ.biUnion B_pair
  have hW₀_card : #W₀ = 2 * t := by
    rw [card_biUnion fun a _ b _ hab ↦ hB_disj a b hab]
    simp_rw [hB_card, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
  let m_long : Fin t → ℕ := fun r ↦ m (eL r).1 - 1
  have hsum_long : #W₀ + ∑ r : Fin t, m_long r = n' := by
    have hdisj_sl : Disjoint I_short I_long :=
      disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith only [h1, h2]
    have hunion_sl : I_short ∪ I_long = univ := by
      ext i; simp only [I_short, I_long, mem_union, mem_filter, mem_univ, true_and]
      exact iff_true_intro (le_or_gt ((m i + 1 : ℕ) : ℝ) (δ ^ 3 * (n : ℝ)))
    have hpart : ∑ i ∈ I_short, (m i + 1) + ∑ i ∈ I_long, (m i + 1) = n := by
      rw [← sum_union hdisj_sl, hunion_sl, hsum]
    have hlong_eq : ∑ r : Fin t, (m_long r + 2) = ∑ i ∈ I_long, (m i + 1) :=
      calc ∑ r : Fin t, (m_long r + 2)
          = ∑ r : Fin t, (m (eL r).1 + 1) := sum_congr rfl fun r _ ↦ by
              have := hm_ge3 (eL r).1; dsimp [m_long]; omega
        _ = ∑ x : ↑I_long, (m x.1 + 1) := Equiv.sum_comp eL (fun x : ↑I_long ↦ m x.1 + 1)
        _ = ∑ i ∈ I_long, (m i + 1) := sum_coe_sort I_long (fun i ↦ m i + 1)
    have h2t : ∑ r : Fin t, (m_long r + 2) = 2 * t + ∑ r : Fin t, m_long r := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
    rw [hW₀_card]; omega
  have hW₀_ub : (#W₀ : ℝ) ≤ (δ ^ 12) ^ ((1 : ℝ) / 4) * (n' : ℝ) := by
    rw [hε14, hW₀_card]
    have ht_le_k : (t : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (card_le_univ I_long).trans_eq (by simp)
    have h2 : 2 / β ^ 2 ≤ δ ^ 3 * ((n : ℝ) / 2) := (div_le_iff₀ (by positivity)).mpr
      (by linarith only [h4_w0, show δ ^ 3 * ((n : ℝ) / 2) * β ^ 2 =
        ((n : ℝ) * (β ^ 2 * δ ^ 3)) / 2 by ring])
    have h3 : δ ^ 3 * ((n : ℝ) / 2) ≤ δ ^ 3 * (n' : ℝ) :=
      mul_le_mul_of_nonneg_left hn'_ge_half (by positivity)
    push_cast
    linarith only [ht_le_k, hk_le, h2, h3, show 2 * (1 / β ^ 2) = 2 / β ^ 2 by ring]
  have hmlong_lb : ∀ r : Fin t, (δ ^ 12) ^ ((1 : ℝ) / 3) * (n' : ℝ) ≤ (m_long r : ℝ) := fun r ↦ by
    rw [hε13]
    have hgt : δ ^ 3 * (n : ℝ) < ((m (eL r).1 + 1 : ℕ) : ℝ) := (mem_filter.mp (eL r).2).2
    have h3 := hm_ge3 (eL r).1
    have hcast : ((m_long r : ℕ) : ℝ) + 2 = ((m (eL r).1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by dsimp [m_long]; omega : m_long r + 2 = m (eL r).1 + 1)
    have hδ4_le : δ ^ 4 ≤ δ ^ 3 / 2 := by
      have hsq : δ ^ 4 = δ * δ ^ 3 := by ring
      nlinarith only [hδ_half, hsq, show (0 : ℝ) ≤ δ ^ 3 by positivity]
    have h1 : δ ^ 4 * (n' : ℝ) ≤ (δ ^ 3 / 2) * (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hn'_le_n (by positivity)).trans
        (mul_le_mul_of_nonneg_right hδ4_le hn_pos.le)
    linarith only [hgt, hcast, h1, h4_gap]
  obtain ⟨W, hW_disj0, hW_disj, _, hW_card, hW_exp, hW_deg⟩ :=
    hsplit_inst D' hn_split_le hD'_exp hD'_deg m_long W₀ hmlong_lb hW₀_ub hsum_long
  -- Adjoin `{u' r, v' r}` to each `W r` and embed the Hamilton oriented path in each piece.
  have hP_long_ex : ∀ (i : Fin k) (hi : i ∈ I_long),
      ∃ P : (orientedPath (m i) (dirs i)).Copy D,
        P 0 = u i ∧ P (Fin.last (m i)) = v i ∧
        Set.range P ⊆ Subtype.val '' ((W (eL.symm ⟨i, hi⟩) ∪ B_pair (eL.symm ⟨i, hi⟩) :
          Finset ↑((S_short : Set V)ᶜ)) : Set ↑((S_short : Set V)ᶜ)) := by
    intro i hi
    set r : Fin t := eL.symm ⟨i, hi⟩
    have her : (eL r).1 = i := congrArg Subtype.val (eL.apply_symm_apply ⟨i, hi⟩)
    have hdisj_r : Disjoint (W r) (B_pair r) :=
      (hW_disj0 r).symm.mono_right (subset_biUnion_of_mem B_pair (mem_univ r))
    have hWr_ge : δ ^ 4 * ((n : ℝ) / 2) ≤ (#(W r) : ℝ) := by
      have hm := hmlong_lb r; rw [hε13] at hm
      rw [hW_card r]
      exact (mul_le_mul_of_nonneg_left hn'_ge_half (by positivity)).trans hm
    have hWr_pos : 0 < #(W r) :=
      Nat.cast_pos.mp (lt_of_lt_of_le (by positivity : (0 : ℝ) < δ ^ 4 * ((n : ℝ) / 2)) hWr_ge)
    have hBr_tau : (#(B_pair r) : ℝ) ≤ τ' * (#(W r) : ℝ) := by
      rw [hB_card r]; push_cast
      have h1 := mul_le_mul_of_nonneg_left hWr_ge hτ'0.le
      linarith only [h1, h4_tau',
        show τ' * (δ ^ 4 * ((n : ℝ) / 2)) = (n : ℝ) * (τ' * δ ^ 4) / 2 by ring]
    have hBr_nu : (#(B_pair r) : ℝ) ≤ (ν' / 4) * (#(W r) : ℝ) := by
      rw [hB_card r]; push_cast
      have h1 := mul_le_mul_of_nonneg_left hWr_ge (by positivity : (0 : ℝ) ≤ ν' / 4)
      linarith only [h1, h16_nu',
        show (ν' / 4) * (δ ^ 4 * ((n : ℝ) / 2)) = (n : ℝ) * (ν' * δ ^ 4) / 8 by ring]
    have ⟨hUr_exp, hUr_deg⟩ := isRobustOutExpander_and_minSemidegree_induce_union D' hdisj_r
      hν'0 hν'1 hτ'0 hτ'1 (by positivity : (0 : ℝ) ≤ (η / 2) / 4) hWr_pos (hW_exp r)
      hBr_tau hBr_nu (fun x _ ↦ by simpa [hW_card r] using hW_deg r x)
    set Ur : Finset ↑((S_short : Set V)ᶜ) := W r ∪ B_pair r
    have hUr_card : Fintype.card ↑(Ur : Set ↑((S_short : Set V)ᶜ)) = m i + 1 := by
      calc Fintype.card ↑(Ur : Set ↑((S_short : Set V)ᶜ)) = #Ur := Fintype.card_coe Ur
        _ = #(W r) + #(B_pair r) := card_union_of_disjoint hdisj_r
        _ = m i + 1 := by
          rw [hW_card r, hB_card r]; dsimp [m_long]; rw [her]; have := hm_ge3 i; omega
    have hnham_r : n_ham ≤ Fintype.card ↑(Ur : Set ↑((S_short : Set V)ᶜ)) := by
      rw [hUr_card]
      exact (Nat.cast_le (α := ℝ)).mp (by linarith only [hnham_le, (mem_filter.mp hi).2])
    have hUr_deg16 : (η / 16) * (Fintype.card ↑(Ur : Set ↑((S_short : Set V)ᶜ)) : ℝ) ≤
        ((D'.induce (Ur : Set ↑((S_short : Set V)ᶜ))).minSemidegree : ℝ) := by
      simpa [show ((η / 2) / 4) / 2 = η / 16 by ring] using hUr_deg
    have hu_in_Ur : u' r ∈ Ur := mem_union_right _ (mem_insert_self _ _)
    have hv_in_Ur : v' r ∈ Ur := mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
    have huv_r_ne : (⟨u' r, hu_in_Ur⟩ : ↑(Ur : Set _)) ≠ ⟨v' r, hv_in_Ur⟩ := fun h ↦ by
      cases huv' (show Sum.elim u' v' (Sum.inl r) = Sum.elim u' v' (Sum.inr r) from
        congrArg Subtype.val h)
    have hmi_eq : m i = Fintype.card ↑(Ur : Set ↑((S_short : Set V)ᶜ)) - 1 := by omega
    obtain ⟨f, hf0, hflast⟩ := containsOrientedPathFromTo_of_eq hmi_eq
      (hham_inst (D'.induce (Ur : Set ↑((S_short : Set V)ᶜ))) hnham_r hUr_exp hUr_deg16 huv_r_ne
        (fun j ↦ dirs i (j.cast hmi_eq.symm)))
    let liftCopy : (D'.induce (Ur : Set ↑((S_short : Set V)ᶜ))).Copy D :=
      (Copy.induce D (S_short : Set V)ᶜ).comp (Copy.induce D' (Ur : Set ↑((S_short : Set V)ᶜ)))
    refine ⟨liftCopy.comp f, ?_, ?_, fun w ⟨a, ha⟩ ↦ ha ▸ ⟨(f a).1, (f a).2, rfl⟩⟩
    · simp only [Copy.comp_apply, hf0, liftCopy, Copy.induce_apply, u', her]
    · simp only [Copy.comp_apply, hflast, liftCopy, Copy.induce_apply, v', her]
  choose P_long hPl_0 hPl_last hPl_range using hP_long_ex
  have hmem_long : ∀ {i : Fin k}, i ∉ I_short → i ∈ I_long := fun {i} hi ↦ by
    simp only [I_short, mem_filter, mem_univ, true_and, not_le] at hi
    exact mem_filter.mpr ⟨mem_univ i, hi⟩
  let P : ∀ i : Fin k, (orientedPath (m i) (dirs i)).Copy D := fun i ↦
    if hi : i ∈ I_short then P_short i hi else P_long i (hmem_long hi)
  have hrange_short : ∀ (i : Fin k) (hi : i ∈ I_short),
      Set.range (P i) = ((univ.image (P_short i hi) : Finset V) : Set V) := fun i hi ↦ by
    ext w; simp [P, hi]
  have hrange_short_sub : ∀ (i : Fin k) (hi : i ∈ I_short), Set.range (P i) ⊆ (S_short : Set V) :=
    fun i hi w hw ↦ by
      rw [hrange_short i hi] at hw
      exact mem_coe.mpr (mem_biUnion.mpr ⟨⟨i, hi⟩, mem_attach _ _, mem_coe.mp hw⟩)
  have hrange_long_sub : ∀ (i : Fin k) (hi : i ∉ I_short),
      Set.range (P i) ⊆ Subtype.val '' ((W (eL.symm ⟨i, hmem_long hi⟩) ∪
        B_pair (eL.symm ⟨i, hmem_long hi⟩) : Finset ↑((S_short : Set V)ᶜ)) :
        Set ↑((S_short : Set V)ᶜ)) := fun i hi ↦ by
    simpa only [P, hi, ↓reduceDIte] using hPl_range i (hmem_long hi)
  refine ⟨P, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · by_cases hi : i ∈ I_short
    · simp only [P, hi, ↓reduceDIte]; exact hPs_end i hi
    · simp only [P, hi, ↓reduceDIte]; exact ⟨hPl_0 i (hmem_long hi), hPl_last i (hmem_long hi)⟩
  · by_cases hi : i ∈ I_short <;> by_cases hj : j ∈ I_short
    · rw [hrange_short i hi, hrange_short j hj]
      exact Finset.disjoint_coe.mpr (hPs_disj i j hi hj hij)
    · exact Set.disjoint_left.mpr fun w hwi hwj ↦
        let ⟨z, _, hz⟩ := hrange_long_sub j hj hwj; z.2 (hz ▸ hrange_short_sub i hi hwi)
    · exact Set.disjoint_right.mpr fun w hwj hwi ↦
        let ⟨z, _, hz⟩ := hrange_long_sub i hi hwi; z.2 (hz ▸ hrange_short_sub j hj hwj)
    · refine Set.disjoint_left.mpr fun w hwi hwj ↦ ?_
      rcases hrange_long_sub i hi hwi with ⟨z₁, hz₁, rfl⟩
      rcases hrange_long_sub j hj hwj with ⟨z₂, hz₂, hzEq⟩
      have hz : z₁ = z₂ := Subtype.ext hzEq.symm; subst hz
      have hne_r : eL.symm ⟨i, hmem_long hi⟩ ≠ eL.symm ⟨j, hmem_long hj⟩ := fun h ↦
        hij (congrArg Subtype.val (eL.symm.injective h))
      rcases mem_union.mp (mem_coe.mp hz₁) with h1 | h1 <;>
        rcases mem_union.mp (mem_coe.mp hz₂) with h2 | h2
      · exact disjoint_left.mp (hW_disj _ _ hne_r) h1 h2
      · exact disjoint_left.mp (hW_disj0 _) (mem_biUnion.mpr ⟨_, mem_univ _, h2⟩) h1
      · exact disjoint_left.mp (hW_disj0 _) (mem_biUnion.mpr ⟨_, mem_univ _, h1⟩) h2
      · exact disjoint_left.mp (hB_disj _ _ hne_r) h1 h2

/-- **Universal `k`-linkedness for robust out-expanders (canonical `orientedPath` form)**:
in the hierarchy `0 < 1 / n₀ ≪ β ≪ ν ≪ τ ≪ η`, every robust `(ν, τ)`-out-expander `D` on `V`
with `n₀ ≤ |V|` and `δ^0(D) ≥ η * |V|`, any `k ≤ 1 / β ^ 2`, any partition `∑ i, (m i + 1) = |V|`
with `1 / β ≤ m i + 1`, any orientation tuples `dirs i : Fin (m i) → Bool`, and any `2k` pairwise
distinct endpoints `u i, v i : V`, admits pairwise vertex-disjoint copies
`P i : (orientedPath (m i) (dirs i)).Copy D` with `P i 0 = u i` and
`P i (Fin.last (m i)) = v i`. -/
theorem exists_disjoint_orientedPaths_of_isRobustOutExpander.{u} {η : ℝ} (hη : 0 < η) :
    ∃ τ₀ > 0, ∀ {τ : ℝ}, 0 < τ → τ ≤ τ₀ →
      ∃ ν₀ > 0, ∀ {ν : ℝ}, 0 < ν → ν ≤ ν₀ →
        ∃ β₀ > 0, ∀ {β : ℝ}, 0 < β → β ≤ β₀ →
          ∃ n₀ : ℕ, 2 ≤ n₀ ∧
            ∀ {V : Type u} [Fintype V] (D : Digraph V),
              n₀ ≤ Fintype.card V → D.IsRobustOutExpander ν τ →
              η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ) →
              ∀ {k : ℕ}, (k : ℝ) ≤ 1 / β ^ 2 →
                ∀ (m : Fin k → ℕ),
                  (∀ i : Fin k, (1 / β : ℝ) ≤ ((m i + 1 : ℕ) : ℝ)) →
                  (∑ i : Fin k, (m i + 1)) = Fintype.card V →
                  ∀ (dirs : ∀ i : Fin k, Fin (m i) → Bool) (u v : Fin k → V),
                    Function.Injective (Sum.elim u v) →
                    ∃ P : ∀ i : Fin k, (orientedPath (m i) (dirs i)).Copy D,
                      (∀ i : Fin k, P i 0 = u i ∧ P i (Fin.last (m i)) = v i) ∧
                      (∀ i j : Fin k, i ≠ j →
                        Disjoint (Set.range (P i)) (Set.range (P j))) := by
  obtain ⟨τ_ham, hτ_ham, hham⟩ :=
    exists_hamilton_orientedPath_between_of_isRobustOutExpander.{u} (by positivity : 0 < η / 16)
  obtain ⟨τ'_split, hτ'_split, hsplit⟩ :=
    exists_split_robustOutExpander.{u} (by positivity : 0 < η / 2)
  let τ' : ℝ := min (τ_ham / 2) (min τ'_split (1 / 4))
  have hτ'0 : 0 < τ' := lt_min (by positivity) (lt_min hτ'_split (by norm_num))
  have hτ'_le_ham : 2 * τ' ≤ τ_ham := by
    have h : τ' ≤ τ_ham / 2 := min_le_left _ _; linarith only [h]
  have hτ'_le_1 : τ' ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))
  obtain ⟨τ_split, hτ_split, hsplit_τ⟩ := hsplit hτ'0 ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨ν_ham, hν_ham, hham_ν⟩ := hham (by positivity : 0 < 2 * τ') hτ'_le_ham
  let τ₀ : ℝ := min (τ_split / 2) (min (η / 3) (1 / 8))
  refine ⟨τ₀, lt_min (by positivity) (lt_min (by positivity) (by norm_num)),
    fun {τ} hτ0 hττ₀ ↦ ?_⟩
  have h2τ_le_split : 2 * τ ≤ τ_split := by
    have h : τ ≤ τ_split / 2 := hττ₀.trans (min_le_left _ _); linarith only [h]
  have hτ_le_η3 : τ ≤ η / 3 := hττ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ_le_8 : τ ≤ 1 / 8 := hττ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hτη : 2 * τ < η := by linarith only [hτ_le_η3, hη]
  have h4τ : 4 * τ < 1 := by linarith only [hτ_le_8]
  obtain ⟨ν_split, hν_split, hsplit_ν⟩ := hsplit_τ (by positivity : 0 < 2 * τ) h2τ_le_split
  let ν₀ : ℝ := min (2 * ν_split) (min (τ / 2) (1 / 4))
  refine ⟨ν₀, lt_min (by positivity) (lt_min (by positivity) (by norm_num)),
    fun {ν} hν0 hνν₀ ↦ ?_⟩
  have hν_half_split : ν / 2 ≤ ν_split := by
    have h : ν ≤ 2 * ν_split := hνν₀.trans (min_le_left _ _); linarith only [h]
  have hντ : ν ≤ τ := by
    have h : ν ≤ τ / 2 := hνν₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [h, hτ0]
  have hν4 : ν ≤ 1 / 4 := hνν₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hντη : ν ^ 2 / 2 < τ * η := by
    have h1 : ν ^ 2 ≤ τ ^ 2 := sq_le_sq' (by linarith only [hν0, hντ]) hντ
    have h2 : τ ^ 2 ≤ τ * (η / 3) := by rw [sq]; exact mul_le_mul_of_nonneg_left hτ_le_η3 hτ0.le
    linarith only [h1, h2, mul_pos hτ0 hη]
  obtain ⟨ε_split, hε_split, hsplit_ε⟩ := hsplit_ν (half_pos hν0) hν_half_split
  refine ⟨min (ν ^ 3 / 8) (1 / 4), lt_min (by positivity) (by norm_num), fun {β} hβ0 hββ₀ ↦ ?_⟩
  let δ : ℝ := min (1 / 2) (min ε_split (min (β ^ 2 * ν ^ 2 / 32)
    (min (β ^ 2 * (1 - 4 * τ) / 8) (min (ν ^ 3 / 4)
      (β ^ 2 * min (1 / 2) (min (ν / 2) (η / 2)))))))
  have h14τ : 0 < 1 - 4 * τ := sub_pos.mpr h4τ
  have hδ0 : 0 < δ := lt_min (by norm_num) (lt_min hε_split (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity)
      (mul_pos (by positivity) (lt_min (by norm_num) (lt_min (by positivity) (by positivity))))))))
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_εs : δ ≤ ε_split := (min_le_right _ _).trans (min_le_left _ _)
  have hδ12_le_δ : δ ^ 12 ≤ δ := pow_le_of_le_one hδ0.le (by linarith only [hδ_half]) (by decide)
  obtain ⟨ν'_split, hν'_split, hsplit_ν'⟩ :=
    hsplit_ε (by positivity : 0 < δ ^ 12) (hδ12_le_δ.trans hδ_εs)
  let ν' : ℝ := min ν'_split (min (2 * ν_ham) 1)
  have hν'0 : 0 < ν' := lt_min hν'_split (lt_min (by positivity) zero_lt_one)
  have hν'1 : ν' ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hν'_ham_le : ν' / 2 ≤ ν_ham := by
    have h : ν' ≤ 2 * ν_ham := (min_le_right _ _).trans (min_le_left _ _); linarith only [h]
  obtain ⟨n_split, _, hsplit_inst⟩ := hsplit_ν' hν'0 (min_le_left _ _)
  obtain ⟨n_ham, _, hham_inst⟩ := hham_ν (half_pos hν'0) hν'_ham_le
  let B : ℝ := max (max (4 / (β ^ 2 * δ ^ 3)) (6 / (1 - 4 * τ)))
    (max (4 / δ ^ 3) (max (4 / (τ' * δ ^ 4)) (max (16 / (ν' * δ ^ 4)) ((n_ham : ℝ) / δ ^ 3))))
  let n₀ : ℕ := max 2 (max (2 * n_split) (Nat.ceil B + 1))
  refine ⟨n₀, le_max_left _ _, fun {V} _ D hn₀ hD hdeg {k} hk_le m hm_lo hsum dirs u v huv ↦ ?_⟩
  classical
  have hBn : B < (Fintype.card V : ℝ) := by
    have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have h2 : (Nat.ceil B : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans hn₀))
    linarith only [h1, h2]
  simp only [B, max_lt_iff] at hBn
  obtain ⟨⟨hB_w0, hB_tau⟩, hB_gap, hB_tau', hB_nu', hB_ham⟩ := hBn
  exact exists_disjoint_orientedPaths_core D hD hdeg hτ0 hτ'0 hτ'_le_1 hν0 hν4 hντ hτη hντη h4τ
    hν'0 hν'1 hβ0 (hββ₀.trans (min_le_left _ _)) (hββ₀.trans (min_le_right _ _)) hδ0 hδ_half
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))))
    ((le_max_left _ _).trans hn₀) ((le_max_left _ _).trans ((le_max_right _ _).trans hn₀))
    ((div_le_iff₀ (by positivity)).mp hB_w0.le) ((div_le_iff₀ h14τ).mp hB_tau.le)
    ((div_le_iff₀ (by positivity)).mp hB_gap.le) ((div_le_iff₀ (by positivity)).mp hB_tau'.le)
    ((div_le_iff₀ (by positivity)).mp hB_nu'.le) ((div_le_iff₀ (by positivity)).mp hB_ham.le)
    hsplit_inst hham_inst hk_le m hm_lo hsum dirs u v huv

/-- **Universal `k`-linkedness for robust out-expanders (general `IsOrientedPath` form)**:
in the hierarchy `0 < 1 / n₀ ≪ β ≪ ν ≪ τ ≪ η`, every robust `(ν, τ)`-out-expander `D` on `V`
with `n₀ ≤ |V|` and `δ^0(D) ≥ η * |V|`, any `k ≤ 1 / β ^ 2`, any family of oriented paths `Q i`
on `U i` witnessed by equivalences `e i : U i ≃ Fin |U i|` orienting `SimpleGraph.pathGraph |U i|`
with `1 / β ≤ |U i|` and `∑ i, |U i| = |V|`, and any `2k` pairwise distinct endpoints
`u i, v i : V`, admits pairwise vertex-disjoint copies `P i : (Q i).Copy D` mapping
`(e i).symm ⟨0, _⟩` to `u i` and `(e i).symm ⟨|U i| - 1, _⟩` to `v i`. -/
theorem exists_disjoint_isOrientedPath_copies_of_isRobustOutExpander.{u, v}
    {η : ℝ} (hη : 0 < η) :
    ∃ τ₀ > 0, ∀ {τ : ℝ}, 0 < τ → τ ≤ τ₀ →
      ∃ ν₀ > 0, ∀ {ν : ℝ}, 0 < ν → ν ≤ ν₀ →
        ∃ β₀ > 0, ∀ {β : ℝ}, 0 < β → β ≤ β₀ →
          ∃ n₀ : ℕ, 2 ≤ n₀ ∧
            ∀ {V : Type u} [Fintype V] (D : Digraph V),
              n₀ ≤ Fintype.card V → D.IsRobustOutExpander ν τ →
              η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ) →
              ∀ {k : ℕ}, (k : ℝ) ≤ 1 / β ^ 2 →
                ∀ {U : Fin k → Type v} [∀ i, Fintype (U i)] (Q : ∀ i, Digraph (U i)),
                  (∀ i : Fin k, (1 / β : ℝ) ≤ (Fintype.card (U i) : ℝ)) →
                  (∑ i : Fin k, Fintype.card (U i)) = Fintype.card V →
                  ∀ (e : ∀ i, U i ≃ Fin (Fintype.card (U i))),
                    (∀ i, ((Q i).mapEquiv (e i)).IsOrientationOf
                      (SimpleGraph.pathGraph (Fintype.card (U i)))) →
                    ∀ (u v : Fin k → V), Function.Injective (Sum.elim u v) →
                      ∃ (P : ∀ i : Fin k, (Q i).Copy D) (hU : ∀ i, 0 < Fintype.card (U i)),
                        (∀ i : Fin k,
                          P i ((e i).symm ⟨0, hU i⟩) = u i ∧
                          P i ((e i).symm ⟨Fintype.card (U i) - 1, Nat.sub_lt (hU i) one_pos⟩) =
                            v i) ∧
                        (∀ i j : Fin k, i ≠ j → Disjoint (Set.range (P i)) (Set.range (P j))) := by
  obtain ⟨τ₀, hτ₀, h1⟩ := exists_disjoint_orientedPaths_of_isRobustOutExpander.{u} hη
  refine ⟨τ₀, hτ₀, fun {τ} hτ0 hττ₀ ↦ ?_⟩
  obtain ⟨ν₀, hν₀, h2⟩ := h1 hτ0 hττ₀
  refine ⟨ν₀, hν₀, fun {ν} hν0 hνν₀ ↦ ?_⟩
  obtain ⟨β₀, hβ₀, h3⟩ := h2 hν0 hνν₀
  refine ⟨min β₀ 1, lt_min hβ₀ zero_lt_one, fun {β} hβ0 hββ₀ ↦ ?_⟩
  obtain ⟨n₀, hn₀2, h4⟩ := h3 hβ0 (hββ₀.trans (min_le_left _ _))
  refine ⟨n₀, hn₀2, fun {V} _ D hn₀ hD hdeg {k} hk_le {U} _ Q hU_lo hU_sum e he u v huv ↦ ?_⟩
  have hβ1 : β ≤ 1 := hββ₀.trans (min_le_right _ _)
  have hU_pos : ∀ i : Fin k, 0 < Fintype.card (U i) := fun i ↦
    Nat.cast_pos.mp
      (lt_of_lt_of_le zero_lt_one (((le_div_iff₀ hβ0).mpr (by linarith)).trans (hU_lo i)))
  let m : Fin k → ℕ := fun i ↦ Fintype.card (U i) - 1
  have hm_eq : ∀ i : Fin k, m i + 1 = Fintype.card (U i) := fun i ↦ Nat.sub_add_cancel (hU_pos i)
  have hdirs_ex : ∀ i : Fin k, ∃ dirs : Fin (m i) → Bool,
      (Q i).mapEquiv ((e i).trans (finCongr (hm_eq i).symm)) = orientedPath (m i) dirs := fun i ↦
    exists_eq_orientedPath_of_isOrientationOf (by
      rw [show (Q i).mapEquiv ((e i).trans (finCongr (hm_eq i).symm)) =
        ((Q i).mapEquiv (e i)).mapEquiv (finCongr (hm_eq i).symm) by ext a b; simp]
      exact pathGraph_mapEquiv_finCongr (hm_eq i).symm (he i))
  choose dirs hdirs using hdirs_ex
  let φ : ∀ i : Fin k, (Q i).Iso (orientedPath (m i) (dirs i)) := fun i ↦
    { toEquiv := (e i).trans (finCongr (hm_eq i).symm)
      map_rel_iff' := fun {a b} ↦ by
        rw [← hdirs i, mapEquiv_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply] }
  obtain ⟨P', hP'_end, hP'_disj⟩ := h4 D hn₀ hD hdeg hk_le m
    (fun i ↦ by rw [hm_eq i]; exact hU_lo i) (by simp_rw [hm_eq]; exact hU_sum) dirs u v huv
  let P : ∀ i : Fin k, (Q i).Copy D := fun i ↦ (P' i).comp (Copy.ofIso (φ i))
  refine ⟨P, hU_pos, fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
  · simp only [P, Copy.comp_apply, Copy.ofIso_apply, φ, RelIso.coe_fn_mk]
    rw [show ((e i).trans (finCongr (hm_eq i).symm)) ((e i).symm ⟨0, hU_pos i⟩) = 0 from by
      ext; simp]
    exact (hP'_end i).1
  · simp only [P, Copy.comp_apply, Copy.ofIso_apply, φ, RelIso.coe_fn_mk]
    rw [show ((e i).trans (finCongr (hm_eq i).symm))
        ((e i).symm ⟨Fintype.card (U i) - 1, Nat.sub_lt (hU_pos i) one_pos⟩) =
        Fin.last (m i) from by ext; simp [m]]
    exact (hP'_end i).2
  · have hrg : ∀ r : Fin k, Set.range (P r) = Set.range (P' r) := fun r ↦ by
      ext w; simp only [Set.mem_range, P, Copy.comp_apply, Copy.ofIso_apply]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨φ r a, ha⟩, fun ⟨b, hb⟩ ↦ ⟨(φ r).symm b, by simpa using hb⟩⟩
    rw [hrg i, hrg j]; exact hP'_disj i j hij

end UniversalLinked

/-! ### Section 3: Short-to-Long Oriented-Path Connector and Cycle Corollaries -/

section LongConnectAndCycles

/-- Core three-regime case split for the short-to-long oriented-path connector once constants
and splitting and Hamilton-connectivity hypotheses have been instantiated. -/
private lemma exists_long_orientedPath_between_core.{u} {V : Type u} [Fintype V]
    (D : Digraph V) {η τ τ' ν ν' δ : ℝ} {n_split n_ham_sp n_ham_del : ℕ}
    (hD : D.IsRobustOutExpander ν τ) (hdeg : η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ))
    (hτ0 : 0 < τ) (hτ'0 : 0 < τ') (hτ'1 : τ' ≤ 1) (hν0 : 0 < ν) (hν4 : ν ≤ 1 / 4)
    (hντ : ν ≤ τ) (hτη : 2 * τ < η) (hντη : ν ^ 2 / 2 < τ * η) (h4τ : 4 * τ < 1)
    (hν'0 : 0 < ν') (hν'1 : ν' ≤ 1) (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hδ_ν3 : δ ≤ ν ^ 3 / 8) (hδ_ν2 : δ ≤ ν / 2) (hδ_η2 : δ ≤ η / 2)
    (hn_sp : n_split ≤ Fintype.card V)
    (h3_tau : 3 ≤ (1 - 4 * τ) * (Fintype.card V : ℝ))
    (h2_d3 : 2 ≤ δ ^ 3 * (Fintype.card V : ℝ))
    (h8_nu3 : 8 ≤ ν ^ 3 * (Fintype.card V : ℝ))
    (h2_tau' : 2 ≤ τ' * (δ ^ 4 * (Fintype.card V : ℝ)))
    (h8_nu' : 8 ≤ ν' * (δ ^ 4 * (Fintype.card V : ℝ)))
    (hnham_sp_le : (n_ham_sp : ℝ) ≤ ν ^ 3 * (Fintype.card V : ℝ) / 4)
    (hnham_del_le : 2 * (n_ham_del : ℝ) ≤ (Fintype.card V : ℝ))
    (hsplit_inst : ∀ {W_ty : Type u} [Fintype W_ty] (G : Digraph W_ty),
      n_split ≤ Fintype.card W_ty → G.IsRobustOutExpander ν τ →
      η * (Fintype.card W_ty : ℝ) ≤ (G.minSemidegree : ℝ) →
      ∀ {t : ℕ} (m : Fin t → ℕ) (W₀ : Finset W_ty),
        (∀ i : Fin t, (δ ^ 12) ^ ((1 : ℝ) / 3) * (Fintype.card W_ty : ℝ) ≤ (m i : ℝ)) →
        (#W₀ : ℝ) ≤ (δ ^ 12) ^ ((1 : ℝ) / 4) * (Fintype.card W_ty : ℝ) →
        #W₀ + ∑ i : Fin t, m i = Fintype.card W_ty →
        ∃ W : Fin t → Finset W_ty,
          (∀ i : Fin t, Disjoint W₀ (W i)) ∧
          (∀ i j : Fin t, i ≠ j → Disjoint (W i) (W j)) ∧
          (∀ v : W_ty, v ∈ W₀ ∨ ∃ i : Fin t, v ∈ W i) ∧
          (∀ i : Fin t, #(W i) = m i) ∧
          (∀ i : Fin t, (G.induce (W i : Set W_ty)).IsRobustOutExpander ν' τ') ∧
          (∀ i : Fin t, ∀ x : W_ty,
            (η / 4) * (m i : ℝ) ≤ ((G.outNeighborSet x ∩ (W i : Set W_ty)).ncard : ℝ) ∧
            (η / 4) * (m i : ℝ) ≤ ((G.inNeighborSet x ∩ (W i : Set W_ty)).ncard : ℝ)))
    (hham_sp : ∀ {W_ty : Type u} [Fintype W_ty] [DecidableEq W_ty] (G : Digraph W_ty),
      n_ham_sp ≤ Fintype.card W_ty → G.IsRobustOutExpander (ν' / 2) (2 * τ') →
      (η / 8) * (Fintype.card W_ty : ℝ) ≤ (G.minSemidegree : ℝ) →
      ∀ {x y : W_ty}, x ≠ y → ∀ (dirs : Fin (Fintype.card W_ty - 1) → Bool),
        G.ContainsOrientedPathFromTo dirs x y)
    (hham_del : ∀ {W_ty : Type u} [Fintype W_ty] [DecidableEq W_ty] (G : Digraph W_ty),
      n_ham_del ≤ Fintype.card W_ty → G.IsRobustOutExpander (ν / 2) (2 * τ) →
      (η / 8) * (Fintype.card W_ty : ℝ) ≤ (G.minSemidegree : ℝ) →
      ∀ {x y : W_ty}, x ≠ y → ∀ (dirs : Fin (Fintype.card W_ty - 1) → Bool),
        G.ContainsOrientedPathFromTo dirs x y)
    {x y : V} (hxy : x ≠ y) {k : ℕ} (hk_lo : Nat.ceil (2 / ν ^ 3) < k) (hk_hi : k ≤ Fintype.card V)
    (dirs : Fin (k - 1) → Bool) :
    D.ContainsOrientedPathFromTo dirs x y := by
  classical
  set n : ℕ := Fintype.card V
  have hk_ge2 : 2 ≤ k := by have := Nat.ceil_pos.mpr (by positivity : 0 < 2 / ν ^ 3); omega
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hη0 : 0 < η := by linarith only [hτ0, hτη]
  have hδ4_le_δ : δ ^ 4 ≤ δ := pow_le_of_le_one hδ0.le (by linarith only [hδ_half]) (by decide)
  have hε13 : (δ ^ 12) ^ ((1 : ℝ) / 3) = δ ^ 4 := rpow_twelve_third hδ0
  have hε14 : (δ ^ 12) ^ ((1 : ℝ) / 4) = δ ^ 3 := rpow_twelve_fourth hδ0
  -- Case 1: short range `k - 1 ≤ ν ^ 3 * n / 4`.
  by_cases hshort : ((k - 1 : ℕ) : ℝ) ≤ ν ^ 3 * (n : ℝ) / 4
  · obtain ⟨f, hf_inj, hf0, hflast, hf_adj⟩ :=
      exists_orientedPath_between_of_isRobustOutExpander hD hdeg hν0 hν4 hντ hτη hντη h4τ h3_tau
        hxy (by omega : Nat.ceil (2 / ν ^ 3) ≤ k - 1) hshort dirs
    exact ⟨copyOrientedPathOfFun f hf_inj hf_adj, hf0, hflast⟩
  · push Not at hshort
    -- Case 2: intermediate range `ν ^ 3 * n / 4 < k - 1` and `k < (1 - δ ^ 4) * n`.
    by_cases hmid : (k : ℝ) < (1 - δ ^ 4) * (n : ℝ)
    · let W₀ : Finset V := {x, y}
      have hW₀_card : #W₀ = 2 := card_pair hxy
      let m : Fin 2 → ℕ := fun i ↦ if i.val = 0 then k - 2 else n - k
      have hW₀_sum : #W₀ + ∑ i : Fin 2, m i = n := by
        rw [hW₀_card, Fin.sum_univ_two]; dsimp [m]; omega
      have hm_lb : ∀ i : Fin 2, (δ ^ 12) ^ ((1 : ℝ) / 3) * (n : ℝ) ≤ (m i : ℝ) := fun i ↦ by
        rw [hε13]; fin_cases i
        · dsimp [m]
          have hcast : ((k - 2 : ℕ) : ℝ) + 1 = ((k - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : (k - 2) + 1 = k - 1)
          have h1 : δ ^ 4 * (n : ℝ) ≤ (ν ^ 3 / 8) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (hδ4_le_δ.trans hδ_ν3) hn_pos.le
          linarith only [hcast, hshort, h1, h8_nu3]
        · dsimp [m]; rw [Nat.cast_sub hk_hi]; linarith only [hmid]
      have hW₀_ub : (#W₀ : ℝ) ≤ (δ ^ 12) ^ ((1 : ℝ) / 4) * (n : ℝ) := by
        rw [hε14, hW₀_card]; exact_mod_cast h2_d3
      obtain ⟨W, hW_disj0, _, _, hW_card, hW_exp, hW_deg⟩ :=
        hsplit_inst D hn_sp hD hdeg m W₀ hm_lb hW₀_ub hW₀_sum
      have hW0_ge : δ ^ 4 * (n : ℝ) ≤ (#(W 0) : ℝ) := by
        rw [hW_card 0]; have h0 := hm_lb 0; rwa [hε13] at h0
      have hW0_pos : 0 < #(W 0) :=
        Nat.cast_pos.mp (lt_of_lt_of_le (by positivity : (0 : ℝ) < δ ^ 4 * (n : ℝ)) hW0_ge)
      have hB_tau : (#W₀ : ℝ) ≤ τ' * (#(W 0) : ℝ) := by
        rw [hW₀_card]; push_cast
        exact h2_tau'.trans (mul_le_mul_of_nonneg_left hW0_ge hτ'0.le)
      have hB_nu : (#W₀ : ℝ) ≤ (ν' / 4) * (#(W 0) : ℝ) := by
        rw [hW₀_card]; push_cast
        have h1 := mul_le_mul_of_nonneg_left hW0_ge (by positivity : (0 : ℝ) ≤ ν' / 4)
        linarith only [h1, h8_nu']
      have ⟨hU_exp, hU_deg⟩ := isRobustOutExpander_and_minSemidegree_induce_union D
        (hW_disj0 0).symm hν'0 hν'1 hτ'0 hτ'1 (by positivity : (0 : ℝ) ≤ η / 4) hW0_pos
        (hW_exp 0) hB_tau hB_nu (fun z _ ↦ by simpa [hW_card 0] using hW_deg 0 z)
      set U : Finset V := W 0 ∪ W₀
      have hU_card : Fintype.card ↑(U : Set V) = k := by
        calc Fintype.card ↑(U : Set V) = #U := Fintype.card_coe U
          _ = #(W 0) + #W₀ := card_union_of_disjoint (hW_disj0 0).symm
          _ = k := by rw [hW_card 0, hW₀_card]; dsimp [m]; omega
      have hnham_k : n_ham_sp ≤ Fintype.card ↑(U : Set V) := by
        rw [hU_card]
        have hk_ge : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k 1)
        exact (Nat.cast_le (α := ℝ)).mp (by linarith only [hnham_sp_le, hshort, hk_ge])
      have hU_deg8 : (η / 8) * (Fintype.card ↑(U : Set V) : ℝ) ≤
          ((D.induce (U : Set V)).minSemidegree : ℝ) := by
        simpa [show (η / 4) / 2 = η / 8 by ring] using hU_deg
      have hxU : x ∈ U := mem_union_right _ (mem_insert_self x {y})
      have hyU : y ∈ U := mem_union_right _ (mem_insert_of_mem (mem_singleton_self y))
      have hxyU : (⟨x, hxU⟩ : ↑(U : Set V)) ≠ ⟨y, hyU⟩ := fun h ↦ hxy (congrArg Subtype.val h)
      have hkm1 : k - 1 = Fintype.card ↑(U : Set V) - 1 := by omega
      obtain ⟨f, hf0, hflast⟩ := containsOrientedPathFromTo_of_eq hkm1
        (hham_sp (D.induce (U : Set V)) hnham_k hU_exp hU_deg8 hxyU
          (fun j ↦ dirs (j.cast hkm1.symm)))
      exact ⟨(Copy.induce D (U : Set V)).comp f,
        by simp only [Copy.comp_apply, hf0, Copy.induce_apply],
        by simp only [Copy.comp_apply, hflast, Copy.induce_apply]⟩
    -- Case 3: nearly spanning range `(1 - δ ^ 4) * n ≤ k ≤ n`.
    · push Not at hmid
      have hrem_le : n - k ≤ #(univ \ ({x, y} : Finset V)) := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair hxy]; omega
      obtain ⟨F, hF_sub, hF_card⟩ := exists_subset_card_eq hrem_le
      have hxF : x ∈ (F : Set V)ᶜ := fun hx ↦
        (mem_sdiff.mp (hF_sub hx)).2 (mem_insert_self x {y})
      have hyF : y ∈ (F : Set V)ᶜ := fun hy ↦
        (mem_sdiff.mp (hF_sub hy)).2 (mem_insert_of_mem (mem_singleton_self y))
      have hF_ub : (#F : ℝ) ≤ δ ^ 4 * (n : ℝ) := by
        rw [hF_card, Nat.cast_sub hk_hi]; linarith only [hmid]
      have ⟨hD'_exp, hD'_deg⟩ := isRobustOutExpander_and_minSemidegree_induce_compl hD hdeg
        hν0 hτ0 (by positivity) (hδ4_le_δ.trans hδ_half) (hδ4_le_δ.trans hδ_ν2)
        (hδ4_le_δ.trans hδ_η2) hn_pos_nat hF_ub
      have hcard_D' : Fintype.card ↑((F : Set V)ᶜ) = k := by
        rw [card_compl_finset F, hF_card]; omega
      have hnham_k : n_ham_del ≤ Fintype.card ↑((F : Set V)ᶜ) := by
        rw [hcard_D']
        have h1 : δ ^ 4 * (n : ℝ) ≤ (1 / 2) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (hδ4_le_δ.trans hδ_half) hn_pos.le
        exact (Nat.cast_le (α := ℝ)).mp (by linarith only [hmid, h1, hnham_del_le])
      have hD'_deg8 : (η / 8) * (Fintype.card ↑((F : Set V)ᶜ) : ℝ) ≤
          ((D.induce (F : Set V)ᶜ).minSemidegree : ℝ) :=
        (mul_le_mul_of_nonneg_right (by linarith only [hη0] : η / 8 ≤ η / 2)
          (Nat.cast_nonneg _)).trans hD'_deg
      have hxy' : (⟨x, hxF⟩ : ↑((F : Set V)ᶜ)) ≠ ⟨y, hyF⟩ := fun h ↦ hxy (congrArg Subtype.val h)
      have hkm1 : k - 1 = Fintype.card ↑((F : Set V)ᶜ) - 1 := by omega
      obtain ⟨f, hf0, hflast⟩ := containsOrientedPathFromTo_of_eq hkm1
        (hham_del (D.induce (F : Set V)ᶜ) hnham_k hD'_exp hD'_deg8 hxy'
          (fun j ↦ dirs (j.cast hkm1.symm)))
      exact ⟨(Copy.induce D (F : Set V)ᶜ).comp f,
        by simp only [Copy.comp_apply, hf0, Copy.induce_apply],
        by simp only [Copy.comp_apply, hflast, Copy.induce_apply]⟩

/-- **Strengthened short-to-long oriented-path connector (canonical `orientedPath` form)**:
in the hierarchy `0 < 1 / n₀ ≪ ν ≪ τ ≪ η`, every robust `(ν, τ)`-out-expander `D` on `V` with
`n₀ ≤ |V|` and `δ^0(D) ≥ η * |V|`, any distinct `x ≠ y : V`, any vertex order
`⌈2 / ν ^ 3⌉₊ < k ≤ |V|`, and any orientation `dirs : Fin (k - 1) → Bool`, satisfies
`D.ContainsOrientedPathFromTo dirs x y`. -/
theorem exists_long_orientedPath_between_of_isRobustOutExpander.{u} {η : ℝ} (hη : 0 < η) :
    ∃ τ₀ > 0, ∀ {τ : ℝ}, 0 < τ → τ ≤ τ₀ →
      ∃ ν₀ > 0, ∀ {ν : ℝ}, 0 < ν → ν ≤ ν₀ →
        ∃ n₀ : ℕ, 2 ≤ n₀ ∧
          ∀ {V : Type u} [Fintype V] (D : Digraph V),
            n₀ ≤ Fintype.card V → D.IsRobustOutExpander ν τ →
            η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ) →
            ∀ {x y : V}, x ≠ y →
            ∀ {k : ℕ}, Nat.ceil (2 / ν ^ 3) < k → k ≤ Fintype.card V →
              ∀ (dirs : Fin (k - 1) → Bool), D.ContainsOrientedPathFromTo dirs x y := by
  obtain ⟨τ_ham, hτ_ham, hham⟩ :=
    exists_hamilton_orientedPath_between_of_isRobustOutExpander.{u} (by positivity : 0 < η / 8)
  obtain ⟨τ'_split, hτ'_split, hsplit⟩ := exists_split_robustOutExpander.{u} hη
  let τ' : ℝ := min (τ_ham / 2) (min τ'_split (1 / 4))
  have hτ'0 : 0 < τ' := lt_min (by positivity) (lt_min hτ'_split (by norm_num))
  have hτ'_le_ham : 2 * τ' ≤ τ_ham := by
    have h : τ' ≤ τ_ham / 2 := min_le_left _ _; linarith only [h]
  have hτ'_le_1 : τ' ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))
  obtain ⟨τ_split, hτ_split, hsplit_τ⟩ := hsplit hτ'0 ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨ν_ham_sp, hν_ham_sp, hham_sp_ν⟩ := hham (by positivity : 0 < 2 * τ') hτ'_le_ham
  let τ₀ : ℝ := min (τ_ham / 2) (min τ_split (min (η / 3) (1 / 8)))
  refine ⟨τ₀, lt_min (by positivity) (lt_min hτ_split (lt_min (by positivity) (by norm_num))),
    fun {τ} hτ0 hττ₀ ↦ ?_⟩
  have h2τ_le_ham : 2 * τ ≤ τ_ham := by
    have h : τ ≤ τ_ham / 2 := hττ₀.trans (min_le_left _ _); linarith only [h]
  have hτ_le_η3 : τ ≤ η / 3 :=
    hττ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hτ_le_8 : τ ≤ 1 / 8 :=
    hττ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hτη : 2 * τ < η := by linarith only [hτ_le_η3, hη]
  have h4τ : 4 * τ < 1 := by linarith only [hτ_le_8]
  obtain ⟨ν_ham_del, hν_ham_del, hham_del_ν⟩ := hham (by positivity : 0 < 2 * τ) h2τ_le_ham
  obtain ⟨ν_split, hν_split, hsplit_ν⟩ :=
    hsplit_τ hτ0 (hττ₀.trans ((min_le_right _ _).trans (min_le_left _ _)))
  let ν₀ : ℝ := min (2 * ν_ham_del) (min ν_split (min (τ / 2) (1 / 4)))
  refine ⟨ν₀, lt_min (by positivity) (lt_min hν_split (lt_min (by positivity) (by norm_num))),
    fun {ν} hν0 hνν₀ ↦ ?_⟩
  have hν_half_del : ν / 2 ≤ ν_ham_del := by
    have h : ν ≤ 2 * ν_ham_del := hνν₀.trans (min_le_left _ _); linarith only [h]
  have hντ : ν ≤ τ := by
    have h : ν ≤ τ / 2 :=
      hνν₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith only [h, hτ0]
  have hν4 : ν ≤ 1 / 4 :=
    hνν₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hντη : ν ^ 2 / 2 < τ * η := by
    have h1 : ν ^ 2 ≤ τ ^ 2 := sq_le_sq' (by linarith only [hν0, hντ]) hντ
    have h2 : τ ^ 2 ≤ τ * (η / 3) := by rw [sq]; exact mul_le_mul_of_nonneg_left hτ_le_η3 hτ0.le
    linarith only [h1, h2, mul_pos hτ0 hη]
  obtain ⟨n_ham_del, _, hham_del⟩ := hham_del_ν (half_pos hν0) hν_half_del
  obtain ⟨ε_split, hε_split, hsplit_ε⟩ :=
    hsplit_ν hν0 (hνν₀.trans ((min_le_right _ _).trans (min_le_left _ _)))
  let δ : ℝ := min (1 / 2) (min ε_split (min (ν ^ 3 / 8) (min (ν / 2) (η / 2))))
  have hδ0 : 0 < δ := lt_min (by norm_num) (lt_min hε_split (lt_min (by positivity)
    (lt_min (by positivity) (by positivity))))
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ12_le_δ : δ ^ 12 ≤ δ := pow_le_of_le_one hδ0.le (by linarith only [hδ_half]) (by decide)
  obtain ⟨ν'_split, hν'_split, hsplit_ν'⟩ :=
    hsplit_ε (by positivity : 0 < δ ^ 12)
      (hδ12_le_δ.trans ((min_le_right _ _).trans (min_le_left _ _)))
  let ν' : ℝ := min ν'_split (min (2 * ν_ham_sp) 1)
  have hν'0 : 0 < ν' := lt_min hν'_split (lt_min (by positivity) zero_lt_one)
  have hν'1 : ν' ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hν'_ham_le : ν' / 2 ≤ ν_ham_sp := by
    have h : ν' ≤ 2 * ν_ham_sp := (min_le_right _ _).trans (min_le_left _ _); linarith only [h]
  obtain ⟨n_split, _, hsplit_inst⟩ := hsplit_ν' hν'0 (min_le_left _ _)
  obtain ⟨n_ham_sp, _, hham_sp⟩ := hham_sp_ν (half_pos hν'0) hν'_ham_le
  let B : ℝ := max (max (3 / (1 - 4 * τ)) (2 / δ ^ 3))
    (max (8 / ν ^ 3) (max (2 / (τ' * δ ^ 4))
      (max (8 / (ν' * δ ^ 4)) (max (4 * (n_ham_sp : ℝ) / ν ^ 3) (2 * (n_ham_del : ℝ))))))
  let n₀ : ℕ := max 2 (max n_split (Nat.ceil B + 1))
  refine ⟨n₀, le_max_left _ _, fun {V} _ D hn₀ hD hdeg {x y} hxy {k} hk_lo hk_hi dirs ↦ ?_⟩
  classical
  have hBn : B < (Fintype.card V : ℝ) := by
    have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have h2 : (Nat.ceil B : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans hn₀))
    linarith only [h1, h2]
  simp only [B, max_lt_iff] at hBn
  obtain ⟨⟨hB_tau, hB_d3⟩, hB_nu3, hB_tau', hB_nu', hB_sp, hB_del⟩ := hBn
  have hδ_ν3 : δ ≤ ν ^ 3 / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_ν2 : δ ≤ ν / 2 :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_η2 : δ ≤ η / 2 :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  exact exists_long_orientedPath_between_core D hD hdeg hτ0 hτ'0 hτ'_le_1 hν0 hν4 hντ hτη hντη
    h4τ hν'0 hν'1 hδ0 hδ_half hδ_ν3 hδ_ν2 hδ_η2
    ((le_max_left _ _).trans ((le_max_right _ _).trans hn₀))
    (by have := (div_le_iff₀ (sub_pos.mpr h4τ)).mp hB_tau.le; linarith only [this])
    (by have := (div_le_iff₀ (by positivity : 0 < δ ^ 3)).mp hB_d3.le; linarith only [this])
    (by have := (div_le_iff₀ (by positivity : 0 < ν ^ 3)).mp hB_nu3.le; linarith only [this])
    (by have := (div_le_iff₀ (by positivity : 0 < τ' * δ ^ 4)).mp hB_tau'.le; linarith only [this])
    (by have := (div_le_iff₀ (by positivity : 0 < ν' * δ ^ 4)).mp hB_nu'.le; linarith only [this])
    (by have := (div_le_iff₀ (by positivity : 0 < ν ^ 3)).mp hB_sp.le; linarith only [this])
    hB_del.le hsplit_inst hham_sp hham_del hxy hk_lo hk_hi dirs

/-- **Strengthened short-to-long oriented-path connector (general `IsOrientedPath` form)**:
in the hierarchy `0 < 1 / n₀ ≪ ν ≪ τ ≪ η`, every robust `(ν, τ)`-out-expander `D` on `V` with
`n₀ ≤ |V|` and `δ^0(D) ≥ η * |V|`, any distinct `x ≠ y : V`, and any oriented path `P` on `U`
with `⌈2 / ν ^ 3⌉₊ < |U| ≤ |V|` witnessed by `e : U ≃ Fin |U|` orienting
`SimpleGraph.pathGraph |U|`, admits a copy `f : P.Copy D` mapping `e.symm ⟨0, _⟩` to `x` and
`e.symm ⟨|U| - 1, _⟩` to `y`. -/
theorem exists_long_isOrientedPath_copy_between_of_isRobustOutExpander.{u, v}
    {η : ℝ} (hη : 0 < η) :
    ∃ τ₀ > 0, ∀ {τ : ℝ}, 0 < τ → τ ≤ τ₀ →
      ∃ ν₀ > 0, ∀ {ν : ℝ}, 0 < ν → ν ≤ ν₀ →
        ∃ n₀ : ℕ, 2 ≤ n₀ ∧
          ∀ {V : Type u} [Fintype V] (D : Digraph V),
            n₀ ≤ Fintype.card V → D.IsRobustOutExpander ν τ →
            η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ) →
            ∀ {x y : V}, x ≠ y →
            ∀ {U : Type v} [Fintype U] (P : Digraph U),
              Nat.ceil (2 / ν ^ 3) < Fintype.card U →
              Fintype.card U ≤ Fintype.card V →
              ∀ (e : U ≃ Fin (Fintype.card U)),
                (P.mapEquiv e).IsOrientationOf (SimpleGraph.pathGraph (Fintype.card U)) →
                ∃ (f : P.Copy D) (hU : 0 < Fintype.card U),
                  f (e.symm ⟨0, hU⟩) = x ∧
                  f (e.symm ⟨Fintype.card U - 1, Nat.sub_lt hU one_pos⟩) = y := by
  obtain ⟨τ₀, hτ₀, h1⟩ := exists_long_orientedPath_between_of_isRobustOutExpander.{u} hη
  refine ⟨τ₀, hτ₀, fun {τ} hτ0 hττ₀ ↦ ?_⟩
  obtain ⟨ν₀, hν₀, h2⟩ := h1 hτ0 hττ₀
  refine ⟨ν₀, hν₀, fun {ν} hν0 hνν₀ ↦ ?_⟩
  obtain ⟨n₀, hn₀2, h3⟩ := h2 hν0 hνν₀
  refine ⟨n₀, hn₀2, fun {V} _ D hn₀ hD hdeg {x y} hxy {U} _ P hU_lo hU_hi e he ↦ ?_⟩
  have hU : 0 < Fintype.card U := by
    have := Nat.ceil_pos.mpr (by positivity : 0 < 2 / ν ^ 3); omega
  have hcast : Fintype.card U = Fintype.card U - 1 + 1 := (Nat.sub_add_cancel hU).symm
  let e' : U ≃ Fin (Fintype.card U - 1 + 1) := e.trans (finCongr hcast)
  have he' : (P.mapEquiv e').IsOrientationOf (SimpleGraph.pathGraph (Fintype.card U - 1 + 1)) := by
    rw [show P.mapEquiv e' = (P.mapEquiv e).mapEquiv (finCongr hcast) by ext i j; simp [e']]
    exact pathGraph_mapEquiv_finCongr hcast he
  obtain ⟨dirs, hdirs⟩ := exists_eq_orientedPath_of_isOrientationOf he'
  obtain ⟨f, hf0, hflast⟩ := h3 D hn₀ hD hdeg hxy hU_lo hU_hi dirs
  let φ : P.Iso (orientedPath (Fintype.card U - 1) dirs) :=
    { toEquiv := e'
      map_rel_iff' := fun {a b} ↦ by
        rw [← hdirs, mapEquiv_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply] }
  refine ⟨f.comp (Copy.ofIso φ), hU, ?_, ?_⟩
  · simp only [Copy.comp_apply, Copy.ofIso_apply, φ, RelIso.coe_fn_mk]
    rw [show e' (e.symm ⟨0, hU⟩) = 0 from by ext; simp [e']]; exact hf0
  · simp only [Copy.comp_apply, Copy.ofIso_apply, φ, RelIso.coe_fn_mk]
    rw [show e' (e.symm ⟨Fintype.card U - 1, Nat.sub_lt hU one_pos⟩) =
      Fin.last (Fintype.card U - 1) from by ext; simp [e']]; exact hflast

/-- **Arbitrary-length oriented cycles in robust out-expanders (canonical `orientedCycle` form)**:
in the hierarchy `0 < 1 / n₀ ≪ ν ≪ τ ≪ η`, every robust `(ν, τ)`-out-expander `D` on `V` with
`n₀ ≤ |V|` and `δ^0(D) ≥ η * |V|` contains a copy of `orientedCycle m dirs` for every length
`⌈2 / ν ^ 3⌉₊ < m ≤ |V|` and every orientation `dirs : ZMod m → Bool`. -/
theorem exists_orientedCycle_copy_of_length_of_isRobustOutExpander.{u} {η : ℝ} (hη : 0 < η) :
    ∃ τ₀ > 0, ∀ {τ : ℝ}, 0 < τ → τ ≤ τ₀ →
      ∃ ν₀ > 0, ∀ {ν : ℝ}, 0 < ν → ν ≤ ν₀ →
        ∃ n₀ : ℕ, 3 ≤ n₀ ∧
          ∀ {V : Type u} [Fintype V] (D : Digraph V),
            n₀ ≤ Fintype.card V → D.IsRobustOutExpander ν τ →
            η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ) →
            ∀ {m : ℕ}, Nat.ceil (2 / ν ^ 3) < m → m ≤ Fintype.card V →
              ∀ (dirs : ZMod m → Bool), (orientedCycle m dirs).ContainsCopy D := by
  obtain ⟨τ₀, hτ₀, h1⟩ := exists_long_orientedPath_between_of_isRobustOutExpander.{u} hη
  refine ⟨τ₀, hτ₀, fun {τ} hτ0 hττ₀ ↦ ?_⟩
  obtain ⟨ν₀, hν₀, h2⟩ := h1 hτ0 hττ₀
  refine ⟨min ν₀ (1 / 2), lt_min hν₀ (by norm_num), fun {ν} hν0 hνν₀ ↦ ?_⟩
  obtain ⟨n₁, _, h3⟩ := h2 hν0 (hνν₀.trans (min_le_left _ _))
  refine ⟨max 3 (max n₁ (Nat.ceil (2 / η) + 1)), le_max_left _ _,
    fun {V} _ D hn₀ hD hdeg {m} hm_lo hm_hi dirs ↦ ?_⟩
  classical
  have hn1 : n₁ ≤ Fintype.card V := (le_max_left _ _).trans ((le_max_right _ _).trans hn₀)
  have hm3 : 3 ≤ m := by
    have hν3 : ν ^ 3 ≤ (1 / 2 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hν0.le (hνν₀.trans (min_le_right _ _)) 3
    have h2 : (2 : ℝ) ≤ 2 / ν ^ 3 :=
      (le_div_iff₀ (by positivity)).mpr (by norm_num at hν3; linarith)
    have h4 : 2 ≤ Nat.ceil (2 / ν ^ 3) := Nat.cast_le.mp (h2.trans (Nat.le_ceil _))
    omega
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨by omega⟩
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let x : V := Classical.arbitrary V
  have hdeg_ge2 : 2 ≤ D.outDegree x ∧ 2 ≤ D.inDegree x := by
    have h1 : 2 / η ≤ (Nat.ceil (2 / η) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 / η) : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans hn₀))
    have h3 : (2 : ℝ) ≤ η * (Fintype.card V : ℝ) := by
      have := (div_le_iff₀ hη).mp (by linarith only [h1, h2] : 2 / η ≤ (Fintype.card V : ℝ))
      linarith only [this]
    have hx := real_le_minSemidegree_iff.mp hdeg x
    exact ⟨Nat.cast_le.mp (h3.trans hx.1), Nat.cast_le.mp (h3.trans hx.2)⟩
  have hy_ex : ∃ y : V, x ≠ y ∧
      if dirs ((m - 1 : ℕ) : ZMod m) then D.Adj y x else D.Adj x y := by
    cases hd : dirs ((m - 1 : ℕ) : ZMod m)
    · have hcard : 1 < #(univ.filter fun y ↦ D.Adj x y) := by
        rw [← D.outDegree_eq_card_filter]; omega
      obtain ⟨y, hy, hyne⟩ := exists_mem_ne hcard x
      exact ⟨y, hyne.symm, by simpa using (mem_filter.mp hy).2⟩
    · have hcard : 1 < #(univ.filter fun y ↦ D.Adj y x) := by
        rw [← D.inDegree_eq_card_filter]; omega
      obtain ⟨y, hy, hyne⟩ := exists_mem_ne hcard x
      exact ⟨y, hyne.symm, by simpa using (mem_filter.mp hy).2⟩
  obtain ⟨y, hxy, hclose⟩ := hy_ex
  let dirs_p : Fin (m - 1) → Bool := fun i ↦ dirs (i.val : ZMod m)
  obtain ⟨f, hf0, hflast⟩ := h3 D hn1 hD hdeg hxy hm_lo hm_hi dirs_p
  let g : ZMod m → V := fun z ↦ f ⟨z.val, by have := ZMod.val_lt z; omega⟩
  have hg_inj : Function.Injective g := fun a b hab ↦
    ZMod.val_injective m (congrArg Fin.val (f.injective hab))
  have hz_add1 : ∀ z : ZMod m, (z + 1).val = (z.val + 1) % m := fun z ↦ by
    rw [ZMod.val_add, ZMod.val_one]
  refine ⟨⟨⟨g, fun {a b} hab ↦ ?_⟩, hg_inj⟩⟩
  rw [orientedCycle_adj] at hab
  rcases hab with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
  · by_cases hlt : a.val + 1 < m
    · have h1 : (a + 1).val = a.val + 1 := by rw [hz_add1, Nat.mod_eq_of_lt hlt]
      refine f.map_adj (by
        rw [orientedPath_adj]; refine Or.inl ⟨by dsimp; omega, h1, ?_⟩
        dsimp [dirs_p]; rwa [ZMod.natCast_zmod_val])
    · have ha_eq : a.val = m - 1 := by have := ZMod.val_lt a; omega
      have ha_z : a = ((m - 1 : ℕ) : ZMod m) := by rw [← ha_eq, ZMod.natCast_zmod_val]
      have ha1_val : (a + 1).val = 0 := by
        rw [hz_add1, show a.val + 1 = m by omega, Nat.mod_self]
      have hga : g a = y := by
        dsimp [g]
        rw [show (⟨a.val, by have := ZMod.val_lt a; omega⟩ : Fin (m - 1 + 1)) =
          Fin.last (m - 1) from Fin.ext ha_eq, hflast]
      have hga1 : g (a + 1) = x := by
        dsimp [g]
        rw [show (⟨(a + 1).val, by have := ZMod.val_lt (a + 1); omega⟩ : Fin (m - 1 + 1)) =
          0 from Fin.ext ha1_val, hf0]
      rw [hga, hga1]; rw [ha_z] at hd; simpa [hd] using hclose
  · by_cases hlt : b.val + 1 < m
    · have h1 : (b + 1).val = b.val + 1 := by rw [hz_add1, Nat.mod_eq_of_lt hlt]
      refine f.map_adj (by
        rw [orientedPath_adj]; refine Or.inr ⟨by dsimp; omega, h1, ?_⟩
        dsimp [dirs_p]; rwa [ZMod.natCast_zmod_val])
    · have hb_eq : b.val = m - 1 := by have := ZMod.val_lt b; omega
      have hb_z : b = ((m - 1 : ℕ) : ZMod m) := by rw [← hb_eq, ZMod.natCast_zmod_val]
      have hb1_val : (b + 1).val = 0 := by
        rw [hz_add1, show b.val + 1 = m by omega, Nat.mod_self]
      have hgb : g b = y := by
        dsimp [g]
        rw [show (⟨b.val, by have := ZMod.val_lt b; omega⟩ : Fin (m - 1 + 1)) =
          Fin.last (m - 1) from Fin.ext hb_eq, hflast]
      have hgb1 : g (b + 1) = x := by
        dsimp [g]
        rw [show (⟨(b + 1).val, by have := ZMod.val_lt (b + 1); omega⟩ : Fin (m - 1 + 1)) =
          0 from Fin.ext hb1_val, hf0]
      rw [hgb, hgb1]; rw [hb_z] at hd; simpa [hd] using hclose

/-- **Arbitrary-length oriented cycles in robust out-expanders (general `IsOrientedCycle` form)**:
in the hierarchy `0 < 1 / n₀ ≪ ν ≪ τ ≪ η`, every robust `(ν, τ)`-out-expander `D` on `V` with
`n₀ ≤ |V|` and `δ^0(D) ≥ η * |V|` contains a copy of every oriented cycle `C` on `U` with
`⌈2 / ν ^ 3⌉₊ < |U| ≤ |V|`. -/
theorem exists_isOrientedCycle_copy_of_length_of_isRobustOutExpander.{u, v} {η : ℝ} (hη : 0 < η) :
    ∃ τ₀ > 0, ∀ {τ : ℝ}, 0 < τ → τ ≤ τ₀ →
      ∃ ν₀ > 0, ∀ {ν : ℝ}, 0 < ν → ν ≤ ν₀ →
        ∃ n₀ : ℕ, 3 ≤ n₀ ∧
          ∀ {V : Type u} [Fintype V] (D : Digraph V),
            n₀ ≤ Fintype.card V → D.IsRobustOutExpander ν τ →
            η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ) →
            ∀ {U : Type v} [Fintype U] (C : Digraph U),
              C.IsOrientedCycle → Nat.ceil (2 / ν ^ 3) < Fintype.card U →
              Fintype.card U ≤ Fintype.card V → C.ContainsCopy D := by
  obtain ⟨τ₀, hτ₀, h1⟩ := exists_orientedCycle_copy_of_length_of_isRobustOutExpander.{u} hη
  refine ⟨τ₀, hτ₀, fun {τ} hτ0 hττ₀ ↦ ?_⟩
  obtain ⟨ν₀, hν₀, h2⟩ := h1 hτ0 hττ₀
  refine ⟨ν₀, hν₀, fun {ν} hν0 hνν₀ ↦ ?_⟩
  obtain ⟨n₀, hn₀3, h3⟩ := h2 hν0 hνν₀
  refine ⟨n₀, hn₀3, fun {V} _ D hn₀ hD hdeg {U} _ C hC hU_lo hU_hi ↦ ?_⟩
  obtain ⟨dirs, ⟨φ⟩⟩ := hC.exists_iso_orientedCycle
  exact φ.containsCopy_iff_left.mpr (h3 D hn₀ hD hdeg hU_lo hU_hi dirs)

end LongConnectAndCycles

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Active positive witness on `Fin 4`: `(⊤ : Digraph (Fin 4)).loopless` admits pairwise disjoint
oriented `2`-vertex paths (`m = ![1, 1]`) connecting `0` to `1` and `2` to `3` for every pair of
orientations `dirs`. -/
theorem exists_disjoint_orientedPaths_top_loopless_fin4
    (dirs : ∀ i : Fin 2, Fin (![1, 1] i) → Bool) :
    ∃ P : ∀ i : Fin 2, (orientedPath (![1, 1] i) (dirs i)).Copy (⊤ : Digraph (Fin 4)).loopless,
      (∀ i : Fin 2, P i 0 = ![0, 2] i ∧ P i (Fin.last (![1, 1] i)) = ![1, 3] i) ∧
      (∀ i j : Fin 2, i ≠ j → Disjoint (Set.range (P i)) (Set.range (P j))) := by
  let f₀ : Fin 2 → Fin 4 := ![0, 1]
  let f₁ : Fin 2 → Fin 4 := ![2, 3]
  have hf₀_inj : Function.Injective f₀ := by decide
  have hf₁_inj : Function.Injective f₁ := by decide
  let P₀ : (orientedPath 1 (dirs 0)).Copy (⊤ : Digraph (Fin 4)).loopless :=
    copyOrientedPathOfFun f₀ hf₀_inj fun i ↦ by
      fin_cases i; dsimp; split_ifs <;> exact ⟨trivial, hf₀_inj.ne (by decide)⟩
  let P₁ : (orientedPath 1 (dirs 1)).Copy (⊤ : Digraph (Fin 4)).loopless :=
    copyOrientedPathOfFun f₁ hf₁_inj fun i ↦ by
      fin_cases i; dsimp; split_ifs <;> exact ⟨trivial, hf₁_inj.ne (by decide)⟩
  refine ⟨fun i ↦ match i with | 0 => P₀ | 1 => P₁, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> exact ⟨rfl, rfl⟩
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · refine Set.disjoint_left.mpr fun w hw0 hw1 ↦ ?_
      rcases hw0 with ⟨a, rfl⟩; rcases hw1 with ⟨b, hb⟩
      fin_cases a <;> fin_cases b <;> cases hb
    · refine Set.disjoint_left.mpr fun w hw1 hw0 ↦ ?_
      rcases hw1 with ⟨a, rfl⟩; rcases hw0 with ⟨b, hb⟩
      fin_cases a <;> fin_cases b <;> cases hb
    · exact (hij rfl).elim

/-- Negative sharpness witness (failure of minimum semidegree): `(⊥ : Digraph (Fin 4))` admits no
pair of disjoint oriented `2`-vertex paths connecting `0` to `1` and `2` to `3`. -/
theorem not_exists_disjoint_orientedPaths_bot_fin4
    (dirs : ∀ i : Fin 2, Fin (![1, 1] i) → Bool) :
    ¬ ∃ P : ∀ i : Fin 2, (orientedPath (![1, 1] i) (dirs i)).Copy (⊥ : Digraph (Fin 4)),
      (∀ i : Fin 2, P i 0 = ![0, 2] i ∧ P i (Fin.last (![1, 1] i)) = ![1, 3] i) ∧
      (∀ i j : Fin 2, i ≠ j → Disjoint (Set.range (P i)) (Set.range (P j))) := by
  rintro ⟨P, _, _⟩
  let d₀ : Fin 1 → Bool := dirs 0
  let P₀ : (orientedPath 1 d₀).Copy (⊥ : Digraph (Fin 4)) := P 0
  cases hd : d₀ 0
  · exact P₀.map_adj (u := (1 : Fin 2)) (v := 0)
      (by rw [orientedPath_adj]; exact Or.inr ⟨by decide, rfl, hd⟩)
  · exact P₀.map_adj (u := 0) (v := (1 : Fin 2))
      (by rw [orientedPath_adj]; exact Or.inl ⟨by decide, rfl, hd⟩)

/-- Negative sharpness witness (failure of expansion): the disjoint union of two complete loopless
digraphs on `Fin 6` (which has minimum semidegree `2 = (1 / 3) * 6`) contains no oriented path of
any positive length `L ≥ 1` from `0` to `3`. -/
theorem not_containsOrientedPathFromTo_disjoint_cliques_fin6_any {L : ℕ} (hL : 1 ≤ L)
    (dirs : Fin L → Bool) :
    let D : Digraph (Fin 6) := { Adj := fun a b ↦ a ≠ b ∧ (a.val < 3 ↔ b.val < 3) };
    ¬ D.ContainsOrientedPathFromTo dirs 0 3 := by
  intro D ⟨f, hf0, hfL⟩
  have hinv : ∀ (r : ℕ) (hr : r ≤ L), (f ⟨r, Nat.lt_succ_of_le hr⟩).val < 3 := fun r ↦ by
    induction r with
    | zero => intro _; rw [show (⟨0, by omega⟩ : Fin (L + 1)) = 0 from rfl, hf0]; decide
    | succ r ih =>
      intro hr
      have hstep : (f ⟨r, by omega⟩).val < 3 ↔ (f ⟨r + 1, by omega⟩).val < 3 := by
        cases hd : dirs ⟨r, by omega⟩
        · exact (f.map_adj
            (by rw [orientedPath_adj]; exact Or.inr ⟨by dsimp; omega, rfl, hd⟩)).2.symm
        · exact (f.map_adj
            (by rw [orientedPath_adj]; exact Or.inl ⟨by dsimp; omega, rfl, hd⟩)).2
      exact hstep.mp (ih (by omega))
  have hlast := hinv L le_rfl
  rw [show (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) = Fin.last L from rfl, hfL] at hlast
  exact absurd hlast (by decide)

/-- Negative sharpness witness (failure of expansion): the disjoint union of two complete loopless
digraphs on `Fin 6` admits no pair of disjoint oriented `3`-vertex paths (`m = ![2, 2]`) connecting
`0` to `3` and `1` to `4`. -/
theorem not_exists_disjoint_orientedPaths_disjoint_cliques_fin6
    (dirs : ∀ i : Fin 2, Fin (![2, 2] i) → Bool) :
    let D : Digraph (Fin 6) := { Adj := fun a b ↦ a ≠ b ∧ (a.val < 3 ↔ b.val < 3) };
    ¬ ∃ P : ∀ i : Fin 2, (orientedPath (![2, 2] i) (dirs i)).Copy D,
      (∀ i : Fin 2, P i 0 = ![0, 1] i ∧ P i (Fin.last (![2, 2] i)) = ![3, 4] i) ∧
      (∀ i j : Fin 2, i ≠ j → Disjoint (Set.range (P i)) (Set.range (P j))) := by
  intro D ⟨P, hPend, _⟩
  exact not_containsOrientedPathFromTo_disjoint_cliques_fin6_any (by omega : 1 ≤ 2) (dirs 0)
    ⟨P 0, (hPend 0).1, (hPend 0).2⟩

end Witnesses

end Digraph
