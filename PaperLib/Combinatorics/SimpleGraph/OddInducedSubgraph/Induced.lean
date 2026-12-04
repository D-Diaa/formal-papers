module

public import PaperLib.Combinatorics.SimpleGraph.OddInducedSubgraph.Basic

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Induced Subgraph Monotonicity, Superadditivity, and Canonical Parity Profiles

Extends the foundational theory of odd induced subgraphs and prescribed vertex-degree parities in
`PaperLib.Combinatorics.SimpleGraph.OddInducedSubgraph.Basic` with induced-subgraph transport,
monotonicity, cross-edge-free superadditivity, and exact extremal evaluations on edgeless and
complete graphs:

1. **Edgeless characterization of $f_{\mathrm{o}}(G) = 0$**: a finite simple graph satisfies
   `PaperLib.SimpleGraph.maxOddInducedOrder G = 0` if and only if `G = ⊥` (equivalently,
   `0 < PaperLib.SimpleGraph.maxOddInducedOrder G` iff `G ≠ ⊥`).
2. **Exact parity-admissible order on edgeless graphs $\overline{K_n}$**: characterization of
   `PaperLib.SimpleGraph.IsParityAdmissible (⊥ : SimpleGraph V) ℓ S` via `∀ v ∈ S, ℓ v = 0`,
   yielding $h_\ell(\overline{K_n}) = |\ell^{-1}(0)|$ both via `Set.ncard` and via
   `Finset.filter`.
3. **Induced-subgraph admissibility and monotonicity (`SimpleGraph.induce`)**: subset-degree
   invariance under `Finset.map (Function.Embedding.subtype U)`, equivalence of parity admissibility
   and odd induced sets between `G.induce U` and `G`, exact characterization of
   $\mathcal{A}_{\ell|_U}(G[U]) = \{S \in \mathcal{A}_\ell(G) : S \subseteq U\}$, and monotonicity
   of $h_\ell$, $f_{\mathrm{o}}$, and $f_{\mathrm{oe}}$ on induced subgraphs.
4. **Superadditivity across disjoint cross-edge-free vertex subsets**: for disjoint vertex sets
   `U₁, U₂ : Set V` with no cross-edges in `G`, superadditivity of $h_\ell$, $f_{\mathrm{o}}$, and
   $f_{\mathrm{oe}}$ over `G.induce U₁` and `G.induce U₂`.
5. **Worst-labeling prescribed-parity profile of complete graphs $K_n$**: parity-admissibility
   characterization on `⊤ : SimpleGraph V` into even subsets of $\ell^{-1}(1)$ and odd subsets of
   $\ell^{-1}(0)$, proving $f_{\mathrm{oe}}(K_n) = \lfloor n / 2 \rfloor = \frac{1}{2}
   f_{\mathrm{o}}(K_n)$ on every finite vertex type.

## Main declarations

- **Vanishing of $f_{\mathrm{o}}(G)$**:
  `PaperLib.SimpleGraph.maxOddInducedOrder_eq_zero_iff`,
  `PaperLib.SimpleGraph.maxOddInducedOrder_pos_iff`.
- **Edgeless graph evaluations**:
  `PaperLib.SimpleGraph.isParityAdmissible_bot_iff`,
  `PaperLib.SimpleGraph.maxParityAdmissibleOrder_bot`,
  `PaperLib.SimpleGraph.maxParityAdmissibleOrder_bot_eq_card_filter`.
- **Induced subgraphs & monotonicity**:
  `PaperLib.SimpleGraph.subsetDegree_induce_map`,
  `PaperLib.SimpleGraph.isParityAdmissible_induce_iff`,
  `PaperLib.SimpleGraph.isOddInducedSet_induce_iff`,
  `PaperLib.SimpleGraph.isParityAdmissible_and_subset_iff`,
  `PaperLib.SimpleGraph.mem_parityAdmissibleFinset_and_subset_iff`,
  `PaperLib.SimpleGraph.coe_map_parityAdmissibleFinset_induce`,
  `PaperLib.SimpleGraph.image_map_parityAdmissibleFinset_induce`,
  `PaperLib.SimpleGraph.maxParityAdmissibleOrder_induce_le`,
  `PaperLib.SimpleGraph.maxOddInducedOrder_induce_le`,
  `PaperLib.SimpleGraph.minParityAdmissibleOrder_induce_le`.
- **Cross-edge-free superadditivity**:
  `PaperLib.SimpleGraph.subsetDegree_disjUnion_left`,
  `PaperLib.SimpleGraph.subsetDegree_disjUnion_right`,
  `PaperLib.SimpleGraph.IsParityAdmissible.disjUnion`,
  `PaperLib.SimpleGraph.add_maxParityAdmissibleOrder_induce_le`,
  `PaperLib.SimpleGraph.add_maxOddInducedOrder_induce_le`,
  `PaperLib.SimpleGraph.add_minParityAdmissibleOrder_induce_le`.
- **Complete graph prescribed-parity profile**:
  `PaperLib.SimpleGraph.isParityAdmissible_top_iff`,
  `PaperLib.SimpleGraph.minParityAdmissibleOrder_top`,
  `PaperLib.SimpleGraph.two_mul_minParityAdmissibleOrder_top`.

## References

- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, Springer, 1998.
- L. Lovász, *Combinatorial Problems and Exercises*, 2nd ed., American Mathematical Society, 2007.
- Y. Caro, *On induced subgraphs with odd degrees*, Discrete Mathematics 132 (1994), 23–28.
- A. J. Radcliffe and A. D. Scott, *Every tree contains a large induced subgraph with all degrees
  odd*, Discrete Mathematics 140 (1995), 275–279.
- A. D. Scott, *On induced subgraphs with all degrees odd*, Graphs and Combinatorics 17 (2001),
  539–553.
-/

open SimpleGraph

public section

namespace PaperLib.SimpleGraph

/-! ### 1. Vanishing Characterization of $f_{\mathrm{o}}(G)$ -/

section EdgelessCharacterization

/-- A finite simple graph `G` has `PaperLib.SimpleGraph.maxOddInducedOrder G = 0` if and only if
`G` is edgeless (`G = ⊥`). -/
@[simp, grind =]
theorem maxOddInducedOrder_eq_zero_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    maxOddInducedOrder G = 0 ↔ G = ⊥ := by
  refine ⟨fun h0 ↦ ?_, fun hbot ↦ hbot ▸ maxOddInducedOrder_bot⟩
  ext u v
  simp only [bot_adj, iff_false]
  intro hadj
  have hle : 2 ≤ maxOddInducedOrder G := two_le_maxOddInducedOrder_of_adj hadj
  omega

/-- A finite simple graph `G` has positive maximum odd induced subgraph order
`0 < PaperLib.SimpleGraph.maxOddInducedOrder G` if and only if `G` has at least one edge
(`G ≠ ⊥`). -/
theorem maxOddInducedOrder_pos_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 < maxOddInducedOrder G ↔ G ≠ ⊥ :=
  Nat.pos_iff_ne_zero.trans (not_congr (maxOddInducedOrder_eq_zero_iff G))

end EdgelessCharacterization

/-! ### 2. Exact Parity-Admissible Order on Edgeless Graphs $\overline{K_n}$ -/

section BotEvaluation

/-- In the edgeless graph `⊥`, a finite vertex subset `S` is `ℓ`-admissible if and only if
`ℓ v = 0` for every `v ∈ S`. -/
theorem isParityAdmissible_bot_iff {V : Type*} (ℓ : V → Fin 2) (S : Finset V) :
    IsParityAdmissible (⊥ : SimpleGraph V) ℓ S ↔ ∀ v ∈ S, ℓ v = 0 := by
  rw [isParityAdmissible_iff_mod_two]
  refine forall₂_congr fun v _ ↦ ?_
  rw [subsetDegree_bot, Nat.zero_mod, Fin.ext_iff, Fin.val_zero, eq_comm]

/-- On a finite vertex type `V`, the maximum `ℓ`-admissible subset order of the edgeless graph `⊥`
equals `{v : V | ℓ v = 0}.ncard`. -/
theorem maxParityAdmissibleOrder_bot {V : Type*} [Fintype V] (ℓ : V → Fin 2) :
    maxParityAdmissibleOrder (⊥ : SimpleGraph V) ℓ = {v : V | ℓ v = 0}.ncard := by
  let S₀ : Finset V := Finset.univ.filter fun v ↦ ℓ v = 0
  have hcoe : (S₀ : Set V) = {v : V | ℓ v = 0} := by
    ext v
    simp [S₀]
  have hncard : {v : V | ℓ v = 0}.ncard = S₀.card := by
    rw [← hcoe, Set.ncard_coe_finset]
  rw [hncard]
  refine le_antisymm ?_ ?_
  · refine maxParityAdmissibleOrder_le_iff.mpr fun S hS ↦ Finset.card_le_card fun v hv ↦ ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, (isParityAdmissible_bot_iff ℓ S).mp hS v hv⟩
  · have hS₀ : IsParityAdmissible (⊥ : SimpleGraph V) ℓ S₀ :=
      (isParityAdmissible_bot_iff ℓ S₀).mpr fun v hv ↦ (Finset.mem_filter.mp hv).2
    exact hS₀.card_le_maxParityAdmissibleOrder

/-- On a finite vertex type `V`, the maximum `ℓ`-admissible subset order of the edgeless graph `⊥`
equals `(Finset.univ.filter fun v ↦ ℓ v = 0).card`. -/
theorem maxParityAdmissibleOrder_bot_eq_card_filter {V : Type*} [Fintype V] (ℓ : V → Fin 2) :
    maxParityAdmissibleOrder (⊥ : SimpleGraph V) ℓ =
      (Finset.univ.filter fun v ↦ ℓ v = 0).card := by
  have hcoe : ((Finset.univ.filter fun v ↦ ℓ v = 0 : Finset V) : Set V) = {v : V | ℓ v = 0} := by
    ext v
    simp
  rw [maxParityAdmissibleOrder_bot, ← hcoe, Set.ncard_coe_finset]

end BotEvaluation

/-! ### 3. Induced-Subgraph Admissibility and Monotonicity -/

section InducedSubgraphs

/-- For `U : Set V`, `S : Finset U`, and `v : U`, the subset degree of `v` in `S` inside the
induced subgraph `G.induce U` equals its subset degree in
`S.map (Function.Embedding.subtype (· ∈ U))` inside `G`. -/
theorem subsetDegree_induce_map {V : Type*} (G : SimpleGraph V) (U : Set V) (S : Finset U)
    (v : U) :
    subsetDegree (G.induce U) S v =
      subsetDegree G (S.map (Function.Embedding.subtype (· ∈ U))) v.1 := by
  have himg : Subtype.val '' ((G.induce U).neighborSet v ∩ (S : Set U)) =
      G.neighborSet v.1 ∩
        ((S.map (Function.Embedding.subtype (· ∈ U)) : Finset V) : Set V) := by
    ext u
    simp only [Set.mem_image, Set.mem_inter_iff, mem_neighborSet, induce_adj, Finset.mem_coe,
      Finset.mem_map, Function.Embedding.subtype_apply, Subtype.exists]
    refine ⟨fun ⟨w, hw, ⟨hadj, hwS⟩, hwu⟩ ↦ hwu ▸ ⟨hadj, w, hw, hwS, rfl⟩, ?_⟩
    rintro ⟨hadj, w, hw, hwS, rfl⟩
    exact ⟨w, hw, ⟨hadj, hwS⟩, rfl⟩
  rw [subsetDegree_def, subsetDegree_def, ← himg,
    Set.ncard_image_of_injective _ Subtype.val_injective]

/-- A finite subset `S : Finset U` is `(ℓ ∘ Subtype.val)`-admissible in `G.induce U` if and only if
`S.map (Function.Embedding.subtype (· ∈ U))` is `ℓ`-admissible in `G`. -/
@[simp, grind =]
theorem isParityAdmissible_induce_iff {V : Type*} (G : SimpleGraph V) (U : Set V) (ℓ : V → Fin 2)
    (S : Finset U) :
    IsParityAdmissible (G.induce U) (ℓ ∘ Subtype.val) S ↔
      IsParityAdmissible G ℓ (S.map (Function.Embedding.subtype (· ∈ U))) := by
  simp only [isParityAdmissible_iff, Finset.mem_map, Function.Embedding.subtype_apply,
    Function.comp_apply]
  refine ⟨fun h w ⟨v, hv, hvw⟩ ↦ ?_, fun h v hv ↦ ?_⟩
  · subst hvw
    simpa [subsetDegree_induce_map G U S v] using h v hv
  · simpa [subsetDegree_induce_map G U S v] using h v.1 ⟨v, hv, rfl⟩

/-- A finite subset `S : Finset U` is an odd induced set in `G.induce U` if and only if
`S.map (Function.Embedding.subtype (· ∈ U))` is an odd induced set in `G`. -/
@[simp, grind =]
theorem isOddInducedSet_induce_iff {V : Type*} (G : SimpleGraph V) (U : Set V) (S : Finset U) :
    IsOddInducedSet (G.induce U) S ↔
      IsOddInducedSet G (S.map (Function.Embedding.subtype (· ∈ U))) := by
  rw [← isParityAdmissible_one_iff, ← isParityAdmissible_one_iff]
  exact isParityAdmissible_induce_iff G U 1 S

private lemma exists_finset_map_subtype_eq {V : Type*} {U : Set V} {S : Finset V}
    (hSU : (S : Set V) ⊆ U) :
    ∃ S₀ : Finset U, S₀.map (Function.Embedding.subtype (· ∈ U)) = S := by
  refine ⟨S.attach.map
    ⟨fun x ↦ ⟨x.1, hSU x.2⟩, fun _ _ hab ↦ Subtype.ext (by simpa using hab)⟩, ?_⟩
  ext v
  simp only [Finset.mem_map, Finset.mem_attach, true_and,
    Function.Embedding.subtype_apply, Subtype.exists]
  exact ⟨fun ⟨_, _, ⟨_, ha, rfl⟩, rfl⟩ ↦ ha, fun hv ↦ ⟨v, hSU hv, ⟨v, hv, rfl⟩, rfl⟩⟩

/-- A finite vertex subset `S : Finset V` is `ℓ`-admissible in `G` and contained in `U` if and only
if `S` is the image under `Subtype.val` of an `(ℓ ∘ Subtype.val)`-admissible subset of
`G.induce U`. -/
theorem isParityAdmissible_and_subset_iff {V : Type*} (G : SimpleGraph V) (U : Set V)
    (ℓ : V → Fin 2) (S : Finset V) :
    IsParityAdmissible G ℓ S ∧ (S : Set V) ⊆ U ↔
      ∃ S₀ : Finset U, IsParityAdmissible (G.induce U) (ℓ ∘ Subtype.val) S₀ ∧
        S₀.map (Function.Embedding.subtype (· ∈ U)) = S := by
  refine ⟨fun ⟨hS, hSU⟩ ↦ ?_, ?_⟩
  · obtain ⟨S₀, rfl⟩ := exists_finset_map_subtype_eq hSU
    exact ⟨S₀, (isParityAdmissible_induce_iff G U ℓ S₀).mpr hS, rfl⟩
  · rintro ⟨S₀, hS₀, rfl⟩
    refine ⟨(isParityAdmissible_induce_iff G U ℓ S₀).mp hS₀, fun v hv ↦ ?_⟩
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hv
    exact u.2

/-- Membership characterization of $\mathcal{A}_{\ell|_U}(G[U]) = \{S \in \mathcal{A}_\ell(G) :
S \subseteq U\}$ without decidability assumptions on `U`. -/
theorem mem_parityAdmissibleFinset_and_subset_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (U : Set V) [Fintype U] (ℓ : V → Fin 2) (S : Finset V) :
    S ∈ parityAdmissibleFinset G ℓ ∧ (S : Set V) ⊆ U ↔
      ∃ S₀ ∈ parityAdmissibleFinset (G.induce U) (ℓ ∘ Subtype.val),
        S₀.map (Function.Embedding.subtype (· ∈ U)) = S := by
  simp only [mem_parityAdmissibleFinset]
  exact isParityAdmissible_and_subset_iff G U ℓ S

/-- Set-level identity $\mathcal{A}_{\ell|_U}(G[U]) = \{S \in \mathcal{A}_\ell(G) :
S \subseteq U\}$ under the canonical subtype embedding `Finset U ↪ Finset V`. -/
theorem coe_map_parityAdmissibleFinset_induce {V : Type*} [Fintype V] (G : SimpleGraph V)
    (U : Set V) [Fintype U] (ℓ : V → Fin 2) :
    ((parityAdmissibleFinset (G.induce U) (ℓ ∘ Subtype.val)).map
      (Finset.mapEmbedding (Function.Embedding.subtype (· ∈ U))).toEmbedding : Set (Finset V)) =
      {S : Finset V | S ∈ parityAdmissibleFinset G ℓ ∧ (S : Set V) ⊆ U} := by
  ext S
  simp only [Finset.mem_coe, Finset.mem_map, RelEmbedding.coe_toEmbedding,
    Finset.mapEmbedding_apply, Set.mem_ofPred_eq]
  exact (mem_parityAdmissibleFinset_and_subset_iff G U ℓ S).symm

/-- Finset identity $\mathcal{A}_{\ell|_U}(G[U]) = \{S \in \mathcal{A}_\ell(G) : S \subseteq U\}$
under `Finset.mapEmbedding (Function.Embedding.subtype (· ∈ U))`. -/
theorem image_map_parityAdmissibleFinset_induce {V : Type*} [Fintype V] (G : SimpleGraph V)
    (U : Set V) [Fintype U] [DecidablePred fun S : Finset V ↦ (S : Set V) ⊆ U] (ℓ : V → Fin 2) :
    (parityAdmissibleFinset (G.induce U) (ℓ ∘ Subtype.val)).map
      (Finset.mapEmbedding (Function.Embedding.subtype (· ∈ U))).toEmbedding =
      (parityAdmissibleFinset G ℓ).filter fun S : Finset V ↦ (S : Set V) ⊆ U := by
  ext S
  simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply,
    Finset.mem_filter]
  exact (mem_parityAdmissibleFinset_and_subset_iff G U ℓ S).symm

/-- Induced-subgraph monotonicity of `PaperLib.SimpleGraph.maxParityAdmissibleOrder`:
$h_{\ell|_U}(G[U]) \le h_\ell(G)$. -/
theorem maxParityAdmissibleOrder_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Set V)
    [Fintype U] (ℓ : V → Fin 2) :
    maxParityAdmissibleOrder (G.induce U) (ℓ ∘ Subtype.val) ≤
      maxParityAdmissibleOrder G ℓ := by
  refine maxParityAdmissibleOrder_le_iff.mpr fun S hS ↦ ?_
  rw [← Finset.card_map (Function.Embedding.subtype (· ∈ U))]
  exact ((isParityAdmissible_induce_iff G U ℓ S).mp hS).card_le_maxParityAdmissibleOrder

/-- Induced-subgraph monotonicity of `PaperLib.SimpleGraph.maxOddInducedOrder`:
$f_{\mathrm{o}}(G[U]) \le f_{\mathrm{o}}(G)$. -/
theorem maxOddInducedOrder_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Set V)
    [Fintype U] : maxOddInducedOrder (G.induce U) ≤ maxOddInducedOrder G := by
  rw [← maxParityAdmissibleOrder_one (G.induce U), ← maxParityAdmissibleOrder_one G]
  exact maxParityAdmissibleOrder_induce_le G U 1

/-- Induced-subgraph monotonicity of `PaperLib.SimpleGraph.minParityAdmissibleOrder`:
$f_{\mathrm{oe}}(G[U]) \le f_{\mathrm{oe}}(G)$. -/
theorem minParityAdmissibleOrder_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Set V)
    [Fintype U] : minParityAdmissibleOrder (G.induce U) ≤ minParityAdmissibleOrder G := by
  obtain ⟨ℓ, hℓ⟩ := exists_maxParityAdmissibleOrder_eq_minParityAdmissibleOrder G
  calc minParityAdmissibleOrder (G.induce U)
      ≤ maxParityAdmissibleOrder (G.induce U) (ℓ ∘ Subtype.val) :=
        minParityAdmissibleOrder_le_maxParityAdmissibleOrder (G.induce U) _
    _ ≤ maxParityAdmissibleOrder G ℓ := maxParityAdmissibleOrder_induce_le G U ℓ
    _ = minParityAdmissibleOrder G := hℓ

end InducedSubgraphs

/-! ### 4. Superadditivity on Disjoint Cross-Edge-Free Vertex Subsets -/

section DisjointSubsets

/-- If no edge of `G` joins `T₁` to `T₂`, then every vertex `v ∈ T₁` has the same subset degree in
`T₁.disjUnion T₂ hdisj` as in `T₁`. -/
theorem subsetDegree_disjUnion_left {V : Type*} (G : SimpleGraph V) {T₁ T₂ : Finset V}
    (hdisj : Disjoint T₁ T₂) (hcross : ∀ u ∈ T₁, ∀ w ∈ T₂, ¬ G.Adj u w) {v : V} (hv : v ∈ T₁) :
    subsetDegree G (T₁.disjUnion T₂ hdisj) v = subsetDegree G T₁ v := by
  have hset : G.neighborSet v ∩ ((T₁.disjUnion T₂ hdisj : Finset V) : Set V) =
      G.neighborSet v ∩ (T₁ : Set V) := by
    ext w
    simp only [Set.mem_inter_iff, mem_neighborSet, Finset.mem_coe, Finset.mem_disjUnion]
    refine ⟨fun ⟨hadj, hw⟩ ↦ ⟨hadj, hw.resolve_right fun hw2 ↦ hcross v hv w hw2 hadj⟩,
      fun ⟨hadj, hw1⟩ ↦ ⟨hadj, Or.inl hw1⟩⟩
  rw [subsetDegree_def, subsetDegree_def, hset]

/-- If no edge of `G` joins `T₁` to `T₂`, then every vertex `w ∈ T₂` has the same subset degree in
`T₁.disjUnion T₂ hdisj` as in `T₂`. -/
theorem subsetDegree_disjUnion_right {V : Type*} (G : SimpleGraph V) {T₁ T₂ : Finset V}
    (hdisj : Disjoint T₁ T₂) (hcross : ∀ u ∈ T₁, ∀ w ∈ T₂, ¬ G.Adj u w) {w : V} (hw : w ∈ T₂) :
    subsetDegree G (T₁.disjUnion T₂ hdisj) w = subsetDegree G T₂ w := by
  have hset : G.neighborSet w ∩ ((T₁.disjUnion T₂ hdisj : Finset V) : Set V) =
      G.neighborSet w ∩ (T₂ : Set V) := by
    ext u
    simp only [Set.mem_inter_iff, mem_neighborSet, Finset.mem_coe, Finset.mem_disjUnion]
    refine ⟨fun ⟨hadj, hu⟩ ↦ ⟨hadj, hu.resolve_left fun hu1 ↦ hcross u hu1 w hw hadj.symm⟩,
      fun ⟨hadj, hu2⟩ ↦ ⟨hadj, Or.inr hu2⟩⟩
  rw [subsetDegree_def, subsetDegree_def, hset]

/-- Disjoint `ℓ`-admissible vertex subsets `T₁, T₂` with no cross-edges in `G` have an
`ℓ`-admissible disjoint union `T₁.disjUnion T₂ hdisj`. -/
theorem IsParityAdmissible.disjUnion {V : Type*} {G : SimpleGraph V} {ℓ : V → Fin 2}
    {T₁ T₂ : Finset V} (h₁ : IsParityAdmissible G ℓ T₁) (h₂ : IsParityAdmissible G ℓ T₂)
    (hdisj : Disjoint T₁ T₂) (hcross : ∀ u ∈ T₁, ∀ w ∈ T₂, ¬ G.Adj u w) :
    IsParityAdmissible G ℓ (T₁.disjUnion T₂ hdisj) := by
  rw [isParityAdmissible_iff]
  intro v hv
  rcases Finset.mem_disjUnion.mp hv with hv1 | hv2
  · rw [subsetDegree_disjUnion_left G hdisj hcross hv1]
    exact isParityAdmissible_iff.mp h₁ v hv1
  · rw [subsetDegree_disjUnion_right G hdisj hcross hv2]
    exact isParityAdmissible_iff.mp h₂ v hv2

/-- Superadditivity of `PaperLib.SimpleGraph.maxParityAdmissibleOrder` across disjoint
cross-edge-free vertex subsets `U₁, U₂ : Set V`:
$h_{\ell|_{U_1}}(G[U_1]) + h_{\ell|_{U_2}}(G[U_2]) \le h_\ell(G)$. -/
theorem add_maxParityAdmissibleOrder_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U₁ U₂ : Set V} [Fintype U₁] [Fintype U₂] (hdisj : Disjoint U₁ U₂)
    (hcross : ∀ u ∈ U₁, ∀ w ∈ U₂, ¬ G.Adj u w) (ℓ : V → Fin 2) :
    maxParityAdmissibleOrder (G.induce U₁) (ℓ ∘ Subtype.val) +
      maxParityAdmissibleOrder (G.induce U₂) (ℓ ∘ Subtype.val) ≤
      maxParityAdmissibleOrder G ℓ := by
  obtain ⟨S₁, hS₁, hcard₁⟩ :=
    exists_isParityAdmissible_card_eq_maxParityAdmissibleOrder (G.induce U₁) (ℓ ∘ Subtype.val)
  obtain ⟨S₂, hS₂, hcard₂⟩ :=
    exists_isParityAdmissible_card_eq_maxParityAdmissibleOrder (G.induce U₂) (ℓ ∘ Subtype.val)
  let T₁ : Finset V := S₁.map (Function.Embedding.subtype (· ∈ U₁))
  let T₂ : Finset V := S₂.map (Function.Embedding.subtype (· ∈ U₂))
  have hT₁ : IsParityAdmissible G ℓ T₁ := (isParityAdmissible_induce_iff G U₁ ℓ S₁).mp hS₁
  have hT₂ : IsParityAdmissible G ℓ T₂ := (isParityAdmissible_induce_iff G U₂ ℓ S₂).mp hS₂
  have hTdisj : Disjoint T₁ T₂ := Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
    obtain ⟨u₁, -, rfl⟩ := Finset.mem_map.mp hv₁
    obtain ⟨u₂, -, hu₂⟩ := Finset.mem_map.mp hv₂
    have hval : u₂.1 = u₁.1 := hu₂
    exact Set.disjoint_left.mp hdisj u₁.2 (hval ▸ u₂.2)
  have hTcross : ∀ u ∈ T₁, ∀ w ∈ T₂, ¬ G.Adj u w := fun u hu w hw ↦ by
    obtain ⟨u₁, -, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨u₂, -, rfl⟩ := Finset.mem_map.mp hw
    exact hcross u₁.1 u₁.2 u₂.1 u₂.2
  have hU : IsParityAdmissible G ℓ (T₁.disjUnion T₂ hTdisj) :=
    hT₁.disjUnion hT₂ hTdisj hTcross
  calc maxParityAdmissibleOrder (G.induce U₁) (ℓ ∘ Subtype.val) +
        maxParityAdmissibleOrder (G.induce U₂) (ℓ ∘ Subtype.val)
      = S₁.card + S₂.card := by rw [hcard₁, hcard₂]
    _ = T₁.card + T₂.card := by simp [T₁, T₂]
    _ = (T₁.disjUnion T₂ hTdisj).card := (Finset.card_disjUnion T₁ T₂ hTdisj).symm
    _ ≤ maxParityAdmissibleOrder G ℓ := hU.card_le_maxParityAdmissibleOrder

/-- Superadditivity of `PaperLib.SimpleGraph.maxOddInducedOrder` across disjoint cross-edge-free
vertex subsets `U₁, U₂ : Set V`:
$f_{\mathrm{o}}(G[U_1]) + f_{\mathrm{o}}(G[U_2]) \le f_{\mathrm{o}}(G)$. -/
theorem add_maxOddInducedOrder_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U₁ U₂ : Set V} [Fintype U₁] [Fintype U₂] (hdisj : Disjoint U₁ U₂)
    (hcross : ∀ u ∈ U₁, ∀ w ∈ U₂, ¬ G.Adj u w) :
    maxOddInducedOrder (G.induce U₁) + maxOddInducedOrder (G.induce U₂) ≤
      maxOddInducedOrder G := by
  rw [← maxParityAdmissibleOrder_one (G.induce U₁),
    ← maxParityAdmissibleOrder_one (G.induce U₂), ← maxParityAdmissibleOrder_one G]
  exact add_maxParityAdmissibleOrder_induce_le G hdisj hcross 1

/-- Superadditivity of `PaperLib.SimpleGraph.minParityAdmissibleOrder` across disjoint
cross-edge-free vertex subsets `U₁, U₂ : Set V`:
$f_{\mathrm{oe}}(G[U_1]) + f_{\mathrm{oe}}(G[U_2]) \le f_{\mathrm{oe}}(G)$. -/
theorem add_minParityAdmissibleOrder_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U₁ U₂ : Set V} [Fintype U₁] [Fintype U₂] (hdisj : Disjoint U₁ U₂)
    (hcross : ∀ u ∈ U₁, ∀ w ∈ U₂, ¬ G.Adj u w) :
    minParityAdmissibleOrder (G.induce U₁) + minParityAdmissibleOrder (G.induce U₂) ≤
      minParityAdmissibleOrder G :=
  le_minParityAdmissibleOrder_iff.mpr fun ℓ ↦
    (Nat.add_le_add (minParityAdmissibleOrder_le_maxParityAdmissibleOrder (G.induce U₁) _)
      (minParityAdmissibleOrder_le_maxParityAdmissibleOrder (G.induce U₂) _)).trans
      (add_maxParityAdmissibleOrder_induce_le G hdisj hcross ℓ)

end DisjointSubsets

/-! ### 5. Worst-Labeling Prescribed-Parity Profile of Complete Graphs $K_n$ -/

section CompleteGraphProfile

/-- In the complete graph `⊤`, a finite vertex subset `S` is `ℓ`-admissible if and only if
`ℓ v = 1` for all `v ∈ S` when `S.card` is even and `ℓ v = 0` for all `v ∈ S` when `S.card` is
odd. -/
theorem isParityAdmissible_top_iff {V : Type*} (ℓ : V → Fin 2) (S : Finset V) :
    IsParityAdmissible (⊤ : SimpleGraph V) ℓ S ↔
      (Even S.card → ∀ v ∈ S, ℓ v = 1) ∧ (Odd S.card → ∀ v ∈ S, ℓ v = 0) := by
  rw [isParityAdmissible_iff_mod_two]
  rcases Nat.even_or_odd S.card with hev | hodd
  · have hnot_odd : ¬ Odd S.card := Nat.not_odd_iff_even.mpr hev
    have hmod : S.card % 2 = 0 := Nat.even_iff.mp hev
    refine ⟨fun h ↦ ⟨fun _ v hv ↦ ?_, fun ho ↦ absurd ho hnot_odd⟩, fun ⟨h1, _⟩ v hv ↦ ?_⟩
    · have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨v, hv⟩
      have hv_mod := h v hv
      rw [subsetDegree_top_of_mem hv] at hv_mod
      have hval : (ℓ v).val = 1 := by omega
      exact Fin.ext hval
    · have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨v, hv⟩
      rw [subsetDegree_top_of_mem hv, h1 hev v hv, Fin.val_one]
      omega
  · have hnot_even : ¬ Even S.card := Nat.not_even_iff_odd.mpr hodd
    have hmod : S.card % 2 = 1 := Nat.odd_iff.mp hodd
    refine ⟨fun h ↦ ⟨fun he ↦ absurd he hnot_even, fun _ v hv ↦ ?_⟩, fun ⟨_, h0⟩ v hv ↦ ?_⟩
    · have hv_mod := h v hv
      rw [subsetDegree_top_of_mem hv] at hv_mod
      have hval : (ℓ v).val = 0 := by omega
      exact Fin.ext hval
    · rw [subsetDegree_top_of_mem hv, h0 hodd v hv, Fin.val_zero]
      omega

private lemma fin_two_eq_one_iff_ne_zero (c : Fin 2) : c = 1 ↔ c ≠ 0 := by
  omega

private lemma card_filter_zero_add_card_filter_one {V : Type*} [Fintype V] (ℓ : V → Fin 2) :
    (Finset.univ.filter fun v ↦ ℓ v = 0).card + (Finset.univ.filter fun v ↦ ℓ v = 1).card =
      Fintype.card V := by
  have h1 : (Finset.univ.filter fun v ↦ ℓ v = 1) =
      Finset.univ.filter fun v ↦ ¬ ℓ v = 0 := by
    ext v
    simp [fin_two_eq_one_iff_ne_zero]
  rw [h1, Finset.card_filter_add_card_filter_not, Finset.card_univ]

private lemma card_filter_val_lt {n m : ℕ} (hmn : m ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < m).card = m := by
  let emb : Fin m ↪ Fin n := ⟨Fin.castLE hmn, fun _ _ hab ↦ by simpa using hab⟩
  have heq : (Finset.univ.filter fun i : Fin n ↦ i.val < m) = Finset.univ.map emb := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma le_maxParityAdmissibleOrder_top_fin (n : ℕ) (ℓ : Fin n → Fin 2) :
    n / 2 ≤ maxParityAdmissibleOrder (⊤ : SimpleGraph (Fin n)) ℓ := by
  let V₀ : Finset (Fin n) := Finset.univ.filter fun v ↦ ℓ v = 0
  let V₁ : Finset (Fin n) := Finset.univ.filter fun v ↦ ℓ v = 1
  have hsum : V₀.card + V₁.card = n := by
    simpa [V₀, V₁] using card_filter_zero_add_card_filter_one ℓ
  have ha_le : 2 * (V₁.card / 2) ≤ V₁.card := Nat.mul_div_le V₁.card 2
  obtain ⟨S₁, hS₁_sub, hS₁_card⟩ := Finset.exists_subset_card_eq ha_le
  have hS₁_adm : IsParityAdmissible (⊤ : SimpleGraph (Fin n)) ℓ S₁ := by
    have hev : Even S₁.card := ⟨V₁.card / 2, by omega⟩
    exact (isParityAdmissible_top_iff ℓ S₁).mpr
      ⟨fun _ v hv ↦ (Finset.mem_filter.mp (hS₁_sub hv)).2,
        fun ho ↦ absurd ho (Nat.not_odd_iff_even.mpr hev)⟩
  have ha : 2 * (V₁.card / 2) ≤ maxParityAdmissibleOrder (⊤ : SimpleGraph (Fin n)) ℓ :=
    hS₁_card ▸ hS₁_adm.card_le_maxParityAdmissibleOrder
  by_cases h0 : V₀.card = 0
  · omega
  · have hb_le : 2 * ((V₀.card - 1) / 2) + 1 ≤ V₀.card := by omega
    obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq hb_le
    have hS₀_adm : IsParityAdmissible (⊤ : SimpleGraph (Fin n)) ℓ S₀ := by
      have hodd : Odd S₀.card := ⟨(V₀.card - 1) / 2, hS₀_card⟩
      exact (isParityAdmissible_top_iff ℓ S₀).mpr
        ⟨fun he ↦ absurd he (Nat.not_even_iff_odd.mpr hodd),
          fun _ v hv ↦ (Finset.mem_filter.mp (hS₀_sub hv)).2⟩
    have hb : 2 * ((V₀.card - 1) / 2) + 1 ≤
        maxParityAdmissibleOrder (⊤ : SimpleGraph (Fin n)) ℓ :=
      hS₀_card ▸ hS₀_adm.card_le_maxParityAdmissibleOrder
    omega

private lemma minParityAdmissibleOrder_top_fin_le (n : ℕ) :
    minParityAdmissibleOrder (⊤ : SimpleGraph (Fin n)) ≤ n / 2 := by
  let m := n / 2
  have hmn : m ≤ n := Nat.div_le_self n 2
  by_cases hm : m % 2 = 0
  · let ℓ : Fin n → Fin 2 := fun i ↦ if i.val < m then 0 else 1
    refine (minParityAdmissibleOrder_le_maxParityAdmissibleOrder
      (⊤ : SimpleGraph (Fin n)) ℓ).trans (maxParityAdmissibleOrder_le_iff.mpr fun S hS ↦ ?_)
    have hV₀ : (Finset.univ.filter fun i : Fin n ↦ ℓ i = 0) =
        Finset.univ.filter fun i : Fin n ↦ i.val < m := by
      ext i
      simp [ℓ]
    have hcard₀ : (Finset.univ.filter fun i : Fin n ↦ ℓ i = 0).card = m := by
      rw [hV₀, card_filter_val_lt hmn]
    have hsum := card_filter_zero_add_card_filter_one ℓ
    rw [Fintype.card_fin, hcard₀] at hsum
    obtain ⟨h1, h0⟩ := (isParityAdmissible_top_iff ℓ S).mp hS
    rcases Nat.even_or_odd S.card with hev | hodd
    · have hsub : S ⊆ Finset.univ.filter fun i : Fin n ↦ ℓ i = 1 :=
        fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1 hev v hv⟩
      have hle : S.card ≤ (Finset.univ.filter fun i : Fin n ↦ ℓ i = 1).card :=
        Finset.card_le_card hsub
      have hev' : S.card % 2 = 0 := Nat.even_iff.mp hev
      omega
    · have hsub : S ⊆ Finset.univ.filter fun i : Fin n ↦ ℓ i = 0 :=
        fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, h0 hodd v hv⟩
      exact (Finset.card_le_card hsub).trans hcard₀.le
  · let ℓ : Fin n → Fin 2 := fun i ↦ if i.val < m then 1 else 0
    refine (minParityAdmissibleOrder_le_maxParityAdmissibleOrder
      (⊤ : SimpleGraph (Fin n)) ℓ).trans (maxParityAdmissibleOrder_le_iff.mpr fun S hS ↦ ?_)
    have hV₁ : (Finset.univ.filter fun i : Fin n ↦ ℓ i = 1) =
        Finset.univ.filter fun i : Fin n ↦ i.val < m := by
      ext i
      simp [ℓ]
    have hcard₁ : (Finset.univ.filter fun i : Fin n ↦ ℓ i = 1).card = m := by
      rw [hV₁, card_filter_val_lt hmn]
    have hsum := card_filter_zero_add_card_filter_one ℓ
    rw [Fintype.card_fin, hcard₁] at hsum
    obtain ⟨h1, h0⟩ := (isParityAdmissible_top_iff ℓ S).mp hS
    rcases Nat.even_or_odd S.card with hev | hodd
    · have hsub : S ⊆ Finset.univ.filter fun i : Fin n ↦ ℓ i = 1 :=
        fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1 hev v hv⟩
      exact (Finset.card_le_card hsub).trans hcard₁.le
    · have hsub : S ⊆ Finset.univ.filter fun i : Fin n ↦ ℓ i = 0 :=
        fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, h0 hodd v hv⟩
      have hle : S.card ≤ (Finset.univ.filter fun i : Fin n ↦ ℓ i = 0).card :=
        Finset.card_le_card hsub
      have hodd' : S.card % 2 = 1 := Nat.odd_iff.mp hodd
      omega

/-- On any finite vertex type `V`, the complete graph `⊤` satisfies
$f_{\mathrm{oe}}(K_n) = \lfloor n / 2 \rfloor$, i.e.,
`PaperLib.SimpleGraph.minParityAdmissibleOrder (⊤ : SimpleGraph V) = Fintype.card V / 2`. -/
theorem minParityAdmissibleOrder_top {V : Type*} [Fintype V] :
    minParityAdmissibleOrder (⊤ : SimpleGraph V) = Fintype.card V / 2 := by
  let eqv : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let iso : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))) :=
    { eqv with map_rel_iff' := by simp }
  rw [Iso.minParityAdmissibleOrder_eq iso]
  exact le_antisymm (minParityAdmissibleOrder_top_fin_le (Fintype.card V))
    (le_minParityAdmissibleOrder_iff.mpr (le_maxParityAdmissibleOrder_top_fin (Fintype.card V)))

/-- On any finite vertex type `V`, the complete graph `⊤` achieves equality in the half-ratio
barrier: $2 f_{\mathrm{oe}}(K_n) = f_{\mathrm{o}}(K_n)$. -/
theorem two_mul_minParityAdmissibleOrder_top {V : Type*} [Fintype V] :
    2 * minParityAdmissibleOrder (⊤ : SimpleGraph V) =
      maxOddInducedOrder (⊤ : SimpleGraph V) := by
  rw [minParityAdmissibleOrder_top, maxOddInducedOrder_top]

end CompleteGraphProfile

end PaperLib.SimpleGraph
