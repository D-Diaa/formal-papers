module

public import PaperLib.Combinatorics.SimpleGraph.PerfectDivisibility.Basic
public import PaperLib.Combinatorics.SimpleGraph.PerfectDivisibility.BrittleGraph
public import PaperLib.Combinatorics.SimpleGraph.PerfectDivisibility.ModularSkeleton

/-!
# Weighted Perfect Divisibility, Minimal Obstructions, and the Replication Conjecture

This module unites Gallai's modular skeleton and clique blowups (`ModularSkeleton`), the
Hoàng–Khouzam brittle-graph structure theorem (`BrittleGraph`), and Lovász's substitution theorem
and perfect divisibility (`Basic`) to develop weighted perfect divisibility (Hoàng, 2018) and the
open replication conjecture for perfectly divisible graphs (Hoàng, 2018;
Karthick–Kaufmann–Sivaraman, 2022):

1. **Homogeneous-set and clique-blowup bridges (`thm:pd_hoang_khouzam`,
   `thm:pd_lovasz_substitution`, `thm:pd_mnpd_structure`)**:
   - `IsHHDFree.eq_top_or_exists_isHomogeneousSet_connected_compl_or_exists_two_isSimplicial`
     (in `PaperLib.SimpleGraph`): Hoàng–Khouzam trichotomy phrased directly with
     `PaperLib.SimpleGraph.IsHomogeneousSet`.
   - `PaperLib.SimpleGraph.Colorable.isPerfect_cliqueBlowup_of_two` and
     `PaperLib.SimpleGraph.IsCliqueBlowup.isPerfect_of_colorable_two`: Berge perfection of clique
     blowups of finite `2`-colorable graphs.
   - `PaperLib.SimpleGraph.IsMinNonPerfectlyDivisible.isClique_of_isHomogeneousSet`,
     `PaperLib.SimpleGraph.IsMinNonPerfectlyDivisible.not_isHomogeneousSet_of_not_isClique`, and
     `PaperLib.SimpleGraph.IsMinNonTwoDivisible.not_isHomogeneousSet`.
2. **Weighted perfect divisibility and weighted MNPD primality (`def:pd_perfectly_divisible`,
   `thm:pd_mnpd_structure`)**:
   - `PaperLib.SimpleGraph.IsWeightedPerfectlyDivisible`, specialization to unit weights
     `PaperLib.SimpleGraph.IsWeightedPerfectlyDivisible.isPerfectlyDivisible`, hereditary and
     iterated clique-blowup closure
     (`PaperLib.SimpleGraph.IsWeightedPerfectlyDivisible.of_embedding`,
     `PaperLib.SimpleGraph.IsWeightedPerfectlyDivisible.induce`,
     `PaperLib.SimpleGraph.Iso.isWeightedPerfectlyDivisible_iff`,
     `PaperLib.SimpleGraph.IsWeightedPerfectlyDivisible.cliqueBlowup`), and base classes
     (`PaperLib.SimpleGraph.IsPerfect.isWeightedPerfectlyDivisible`,
     `PaperLib.SimpleGraph.isWeightedPerfectlyDivisible_of_isInducedSubgraphFree_bot_three`).
   - `PaperLib.SimpleGraph.IsMinNonWeightedPerfectlyDivisible`,
     `PaperLib.SimpleGraph.exists_induce_isMinNonWeightedPerfectlyDivisible`,
     `PaperLib.SimpleGraph.IsMinNonWeightedPerfectlyDivisible.not_isInducedSubgraphFree_bot_three`,
     and complete absence of homogeneous sets
     `PaperLib.SimpleGraph.IsMinNonWeightedPerfectlyDivisible.not_isHomogeneousSet`.
3. **Replication conjecture for perfectly divisible graphs (`thm:pd_mnpd_structure`)**:
   - `PaperLib.SimpleGraph.PerfectlyDivisibleReplicationConjecture`, conditional corollary
     `PaperLib.SimpleGraph.IsMinNonPerfectlyDivisible.not_isHomogeneousSet_of_conjecture`, and
     the exact structural equivalence
     `perfectlyDivisibleReplicationConjecture_iff_forall_mnpd_not_isHomogeneousSet`
     (in `PaperLib.SimpleGraph`).

## Main declarations

- `IsHHDFree.eq_top_or_exists_isHomogeneousSet_connected_compl_or_exists_two_isSimplicial`
  (in `PaperLib.SimpleGraph`)
- `PaperLib.SimpleGraph.Colorable.isPerfect_cliqueBlowup_of_two`,
  `PaperLib.SimpleGraph.IsCliqueBlowup.isPerfect_of_colorable_two`
- `PaperLib.SimpleGraph.IsMinNonPerfectlyDivisible.isClique_of_isHomogeneousSet`,
  `PaperLib.SimpleGraph.IsMinNonPerfectlyDivisible.not_isHomogeneousSet_of_not_isClique`,
  `PaperLib.SimpleGraph.IsMinNonTwoDivisible.not_isHomogeneousSet`
- `PaperLib.SimpleGraph.IsWeightedPerfectlyDivisible`,
  `PaperLib.SimpleGraph.IsWeightedPerfectlyDivisible.isPerfectlyDivisible`,
  `PaperLib.SimpleGraph.IsWeightedPerfectlyDivisible.cliqueBlowup`,
  `PaperLib.SimpleGraph.IsPerfect.isWeightedPerfectlyDivisible`,
  `PaperLib.SimpleGraph.isWeightedPerfectlyDivisible_of_isInducedSubgraphFree_bot_three`
- `PaperLib.SimpleGraph.IsMinNonWeightedPerfectlyDivisible`,
  `PaperLib.SimpleGraph.exists_induce_isMinNonWeightedPerfectlyDivisible`,
  `PaperLib.SimpleGraph.IsMinNonWeightedPerfectlyDivisible.not_isInducedSubgraphFree_bot_three`,
  `PaperLib.SimpleGraph.IsMinNonWeightedPerfectlyDivisible.not_isHomogeneousSet`
- `PaperLib.SimpleGraph.PerfectlyDivisibleReplicationConjecture`,
  `PaperLib.SimpleGraph.IsMinNonPerfectlyDivisible.not_isHomogeneousSet_of_conjecture`,
  `perfectlyDivisibleReplicationConjecture_iff_forall_mnpd_not_isHomogeneousSet`
  (in `PaperLib.SimpleGraph`)

## References

- C. T. Hoàng and N. Khouzam, *On brittle graphs*, Journal of Graph Theory **12** (1988),
  391–404.
- C. T. Hoàng, *On the structure of (banner, odd hole)-free graphs*, Journal of Graph Theory
  **89** (2018), 395–412.
- T. Karthick, J. Kaufmann, and V. Sivaraman, *Coloring graph classes with no induced fork via
  perfect divisibility*, The Electronic Journal of Combinatorics **29** (2022), #P3.19.
-/

open SimpleGraph

public section

namespace PaperLib.SimpleGraph

/-! ### 1. Ergonomic Bridges to `IsHomogeneousSet` and `IsCliqueBlowup` -/

section Bridges

/-- **Hoàng–Khouzam Theorem (Homogeneous-Set Form)** (*J. Graph Theory* 12 (1988), 391–404): every
finite house-hole-domino-free (`PaperLib.SimpleGraph.IsHHDFree`) simple graph `G` is either
complete (`G = ⊤`), admits a homogeneous set `H` whose complement induced subgraph `Gᶜ.induce H`
is connected, or possesses two distinct non-adjacent simplicial vertices. -/
theorem IsHHDFree.eq_top_or_exists_isHomogeneousSet_connected_compl_or_exists_two_isSimplicial
    {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsHHDFree G) :
    G = ⊤ ∨ (∃ H : Set V, IsHomogeneousSet G H ∧ (Gᶜ.induce H).Connected) ∨
      (∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ G.IsSimplicial u ∧ G.IsSimplicial v) := by
  rcases hG.eq_top_or_exists_isModule_connected_compl_or_exists_two_isSimplicial with
    htop | ⟨H, hmod, hnt, hne, hconn⟩ | hsimp
  · exact Or.inl htop
  · exact Or.inr (Or.inl ⟨H, isHomogeneousSet_iff.mpr ⟨hmod, hnt, hne⟩, hconn⟩)
  · exact Or.inr (Or.inr hsimp)

/-- Every clique blowup `PaperLib.SimpleGraph.cliqueBlowup G w` of a finite `2`-colorable
(bipartite) simple graph `G` is perfect. -/
theorem Colorable.isPerfect_cliqueBlowup_of_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Colorable 2) (w : V → ℕ) : (cliqueBlowup G w).IsPerfect := by
  rw [cliqueBlowup_def]
  exact Colorable.isPerfect_subst_top_of_two hG w

/-- Every graph `H` that is a clique blowup (`PaperLib.SimpleGraph.IsCliqueBlowup G H`) of a finite
`2`-colorable simple graph `G` is perfect. -/
theorem IsCliqueBlowup.isPerfect_of_colorable_two {V W : Type*} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} (hGH : IsCliqueBlowup G H) (hG : G.Colorable 2) :
    H.IsPerfect := by
  obtain ⟨w, _, ⟨e⟩⟩ := isCliqueBlowup_iff.mp hGH
  exact e.isPerfect_iff.mp (Colorable.isPerfect_cliqueBlowup_of_two hG w)

/-- Every homogeneous set `H` of a finite minimally non-perfectly divisible graph `G` is a clique
in `G` (Hoàng, 2018; Karthick–Kaufmann–Sivaraman, 2022). -/
theorem IsMinNonPerfectlyDivisible.isClique_of_isHomogeneousSet {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsMinNonPerfectlyDivisible G) {H : Set V}
    (hH : IsHomogeneousSet G H) : G.IsClique H := by
  obtain ⟨hmod, hnt, hne⟩ := isHomogeneousSet_iff.mp hH
  exact hG.isClique_of_isModule hmod hnt hne

/-- No non-clique subset `H` of a finite minimally non-perfectly divisible graph `G` is a
homogeneous set of `G`. -/
theorem IsMinNonPerfectlyDivisible.not_isHomogeneousSet_of_not_isClique {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsMinNonPerfectlyDivisible G) {H : Set V}
    (hnc : ¬ G.IsClique H) : ¬ IsHomogeneousSet G H :=
  fun hH ↦ hnc (hG.isClique_of_isHomogeneousSet hH)

/-- No finite minimally non-`2`-divisible graph admits a homogeneous set. -/
theorem IsMinNonTwoDivisible.not_isHomogeneousSet {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsMinNonTwoDivisible G) {H : Set V} : ¬ IsHomogeneousSet G H := fun hH ↦ by
  obtain ⟨hmod, hnt, hne⟩ := isHomogeneousSet_iff.mp hH
  exact hG.not_isModule_nontrivial hmod hnt hne

end Bridges

/-! ### 2. Weighted Perfect Divisibility and Weighted MNPD Structure -/

section WeightedPerfectDivisibility

/-- A simple graph `G : SimpleGraph V` is *weighted perfectly divisible* (Hoàng, 2018) if every
positive-weight clique blowup `PaperLib.SimpleGraph.cliqueBlowup G w` (`∀ v, 1 ≤ w v`) is
perfectly divisible. -/
@[expose] def IsWeightedPerfectlyDivisible {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ w : V → ℕ, (∀ v, 1 ≤ w v) → IsPerfectlyDivisible (cliqueBlowup G w)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsWeightedPerfectlyDivisible`. -/
theorem isWeightedPerfectlyDivisible_def {V : Type*} (G : SimpleGraph V) :
    IsWeightedPerfectlyDivisible G =
      (∀ w : V → ℕ, (∀ v, 1 ≤ w v) → IsPerfectlyDivisible (cliqueBlowup G w)) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsWeightedPerfectlyDivisible`. -/
@[grind =]
theorem isWeightedPerfectlyDivisible_iff {V : Type*} {G : SimpleGraph V} :
    IsWeightedPerfectlyDivisible G ↔
      ∀ w : V → ℕ, (∀ v, 1 ≤ w v) → IsPerfectlyDivisible (cliqueBlowup G w) := Iff.rfl

/-- Every weighted perfectly divisible graph is perfectly divisible (unit weights). -/
theorem IsWeightedPerfectlyDivisible.isPerfectlyDivisible {V : Type*} {G : SimpleGraph V}
    (hG : IsWeightedPerfectlyDivisible G) : IsPerfectlyDivisible G := by
  obtain ⟨w, hw, ⟨e⟩⟩ := isCliqueBlowup_iff.mp (IsCliqueBlowup.refl G)
  exact (Iso.isPerfectlyDivisible_iff e).mp (isWeightedPerfectlyDivisible_iff.mp hG w hw)

/-- Weighted perfect divisibility pulls back along induced graph embeddings `G ↪g H`. -/
theorem IsWeightedPerfectlyDivisible.of_embedding {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (hH : IsWeightedPerfectlyDivisible H) (f : G ↪g H) :
    IsWeightedPerfectlyDivisible G := by
  classical
  rw [isWeightedPerfectlyDivisible_iff]
  intro w hw
  let w' : W → ℕ := fun y ↦ if h : ∃ v : V, f v = y then w h.choose else 1
  have hw' : ∀ y, 1 ≤ w' y := fun y ↦ by
    dsimp only [w']; split_ifs with h
    · exact hw h.choose
    · exact le_rfl
  have hw_le : ∀ v : V, w v ≤ w' (f v) := fun v ↦ by
    have hex : ∃ u : V, f u = f v := ⟨v, rfl⟩
    simp only [w', hex, ↓reduceDIte]
    rw [f.injective hex.choose_spec]
  let g : (Σ v : V, Fin (w v)) → Σ y : W, Fin (w' y) :=
    fun ⟨v, i⟩ ↦ ⟨f v, ⟨i.val, lt_of_lt_of_le i.isLt (hw_le v)⟩⟩
  have hg_inj : Function.Injective g := by
    rintro ⟨u, i⟩ ⟨v, j⟩ heq
    obtain ⟨huv, hij⟩ := Sigma.mk.inj_iff.mp heq
    obtain rfl : u = v := f.injective huv
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (Fin.mk.inj (eq_of_heq hij))))
  let emb : cliqueBlowup G w ↪g cliqueBlowup H w' :=
    { toFun := g
      inj' := hg_inj
      map_rel_iff' := fun {x y} ↦ by
        change (cliqueBlowup H w').Adj (g x) (g y) ↔ (cliqueBlowup G w).Adj x y
        rw [cliqueBlowup_adj, cliqueBlowup_adj, hg_inj.ne_iff]
        rcases x with ⟨u, i⟩; rcases y with ⟨v, j⟩
        simp [g, f.injective.eq_iff, f.map_adj_iff] }
  exact (isWeightedPerfectlyDivisible_iff.mp hH w' hw').of_embedding emb

/-- Weighted perfect divisibility is hereditary: every induced subgraph of a weighted perfectly
divisible graph is weighted perfectly divisible. -/
theorem IsWeightedPerfectlyDivisible.induce {V : Type*} {G : SimpleGraph V}
    (hG : IsWeightedPerfectlyDivisible G) (S : Set V) :
    IsWeightedPerfectlyDivisible (G.induce S) :=
  hG.of_embedding (Embedding.induce S)

/-- Weighted perfect divisibility is invariant under graph isomorphism. -/
theorem Iso.isWeightedPerfectlyDivisible_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsWeightedPerfectlyDivisible G ↔ IsWeightedPerfectlyDivisible H :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- Weighted perfect divisibility is closed under arbitrary clique blowups
`PaperLib.SimpleGraph.cliqueBlowup G w`. -/
theorem IsWeightedPerfectlyDivisible.cliqueBlowup {V : Type*} {G : SimpleGraph V}
    (hG : IsWeightedPerfectlyDivisible G) (w : V → ℕ) :
    IsWeightedPerfectlyDivisible (cliqueBlowup G w) := by
  rw [isWeightedPerfectlyDivisible_iff]
  intro w₂ _
  let c : V → ℕ := fun v ↦ Fintype.card (Σ i : Fin (w v), Fin (w₂ ⟨v, i⟩))
  let W : V → ℕ := fun v ↦ max 1 (c v)
  let e : ∀ v : V, (Σ i : Fin (w v), Fin (w₂ ⟨v, i⟩)) ≃ Fin (c v) := fun _ ↦ Fintype.equivFin _
  let g : (Σ u : (Σ v : V, Fin (w v)), Fin (w₂ u)) → Σ v : V, Fin (W v) :=
    fun ⟨⟨v, i⟩, j⟩ ↦ ⟨v, ⟨(e v ⟨i, j⟩).val, lt_of_lt_of_le (e v ⟨i, j⟩).isLt (le_max_right _ _)⟩⟩
  have hg_inj : Function.Injective g := by
    rintro ⟨⟨u, i₁⟩, j₁⟩ ⟨⟨v, i₂⟩, j₂⟩ heq
    obtain ⟨rfl, hfin⟩ := Sigma.mk.inj_iff.mp heq
    have heq' : ⟨i₁, j₁⟩ = (⟨i₂, j₂⟩ : Σ i : Fin (w u), Fin (w₂ ⟨u, i⟩)) :=
      (e u).injective (Fin.ext (Fin.mk.inj (eq_of_heq hfin)))
    obtain ⟨rfl, hj⟩ := Sigma.mk.inj_iff.mp heq'
    exact Sigma.ext rfl (heq_of_eq (eq_of_heq hj))
  let emb : PaperLib.SimpleGraph.cliqueBlowup (PaperLib.SimpleGraph.cliqueBlowup G w) w₂ ↪g
      PaperLib.SimpleGraph.cliqueBlowup G W :=
    { toFun := g
      inj' := hg_inj
      map_rel_iff' := fun {x y} ↦ by
        change (PaperLib.SimpleGraph.cliqueBlowup G W).Adj (g x) (g y) ↔
          (PaperLib.SimpleGraph.cliqueBlowup (PaperLib.SimpleGraph.cliqueBlowup G w) w₂).Adj x y
        rw [cliqueBlowup_adj, cliqueBlowup_adj, cliqueBlowup_adj, hg_inj.ne_iff]
        rcases x with ⟨⟨u, i₁⟩, j₁⟩; rcases y with ⟨⟨v, i₂⟩, j₂⟩
        dsimp only [g]
        by_cases h1 : (⟨u, i₁⟩ : Σ z, Fin (w z)) = ⟨v, i₂⟩
        · obtain ⟨rfl, _⟩ := Sigma.mk.inj_iff.mp h1
          simp [h1]
        · simp [h1] }
  exact (isWeightedPerfectlyDivisible_iff.mp hG W (fun _ ↦ le_max_left 1 _)).of_embedding emb

/-- Every finite perfect graph is weighted perfectly divisible (by Lovász's theorem). -/
theorem IsPerfect.isWeightedPerfectlyDivisible {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsPerfect) : IsWeightedPerfectlyDivisible G := by
  rw [isWeightedPerfectlyDivisible_iff]
  intro w _
  rw [cliqueBlowup_def]
  exact IsPerfect.isPerfectlyDivisible (IsPerfect.subst_top hG w)

/-- Every finite $3K_1$-free graph is weighted perfectly divisible. -/
theorem isWeightedPerfectlyDivisible_of_isInducedSubgraphFree_bot_three {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin 3))) :
    IsWeightedPerfectlyDivisible G := by
  rw [isWeightedPerfectlyDivisible_iff]
  intro w _
  exact isPerfectlyDivisible_of_isInducedSubgraphFree_bot_three
    (IsInducedSubgraphFree.cliqueBlowup_bot hG w)

/-- A simple graph `G : SimpleGraph V` is *minimally non-weighted perfectly divisible* if `G` is
not weighted perfectly divisible, while every proper induced subgraph `G.induce S` (`S ≠ Set.univ`)
is weighted perfectly divisible. -/
@[expose] def IsMinNonWeightedPerfectlyDivisible {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ IsWeightedPerfectlyDivisible G ∧
    ∀ S : Set V, S ≠ Set.univ → IsWeightedPerfectlyDivisible (G.induce S)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsMinNonWeightedPerfectlyDivisible`. -/
theorem isMinNonWeightedPerfectlyDivisible_def {V : Type*} (G : SimpleGraph V) :
    IsMinNonWeightedPerfectlyDivisible G =
      (¬ IsWeightedPerfectlyDivisible G ∧
        ∀ S : Set V, S ≠ Set.univ → IsWeightedPerfectlyDivisible (G.induce S)) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsMinNonWeightedPerfectlyDivisible`. -/
@[grind =]
theorem isMinNonWeightedPerfectlyDivisible_iff {V : Type*} {G : SimpleGraph V} :
    IsMinNonWeightedPerfectlyDivisible G ↔
      ¬ IsWeightedPerfectlyDivisible G ∧
        ∀ S : Set V, S ≠ Set.univ → IsWeightedPerfectlyDivisible (G.induce S) := Iff.rfl

private noncomputable def induceImageIso' {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (T : Set V) : G.induce T ≃g H.induce (f '' T) where
  toEquiv := Equiv.Set.image f T f.injective
  map_rel_iff' := f.map_rel_iff'

private def induceCongrIso' {W : Type*} (H : SimpleGraph W) {S T : Set W} (h : S = T) :
    H.induce S ≃g H.induce T :=
  ⟨⟨fun x ↦ ⟨x.1, h ▸ x.2⟩, fun y ↦ ⟨y.1, h.symm ▸ y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩

private lemma Iso.isMinNonWeightedPerfectlyDivisible {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (hG : IsMinNonWeightedPerfectlyDivisible G) :
    IsMinNonWeightedPerfectlyDivisible H := by
  refine ⟨(Iso.isWeightedPerfectlyDivisible_iff e).not.mp hG.1, fun S hS ↦ ?_⟩
  have hpre : e ⁻¹' S ≠ Set.univ := fun huniv ↦ hS <| Set.eq_univ_of_forall fun y ↦ by
    have : e.symm y ∈ e ⁻¹' S := huniv ▸ Set.mem_univ _; simpa using this
  let iso : G.induce (e ⁻¹' S) ≃g H.induce S :=
    (induceImageIso' e.toEmbedding (e ⁻¹' S)).trans
      (induceCongrIso' H (e.surjective.image_preimage S))
  exact (Iso.isWeightedPerfectlyDivisible_iff iso).mp (hG.2 _ hpre)

/-- Minimal non-weighted perfect divisibility is invariant under graph isomorphism. -/
theorem Iso.isMinNonWeightedPerfectlyDivisible_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    IsMinNonWeightedPerfectlyDivisible G ↔ IsMinNonWeightedPerfectlyDivisible H :=
  ⟨Iso.isMinNonWeightedPerfectlyDivisible e, Iso.isMinNonWeightedPerfectlyDivisible e.symm⟩

/-- Every finite graph that is not weighted perfectly divisible contains an induced subgraph that
is minimally non-weighted perfectly divisible. -/
theorem exists_induce_isMinNonWeightedPerfectlyDivisible {V : Type*} [Finite V]
    {G : SimpleGraph V} (h : ¬ IsWeightedPerfectlyDivisible G) :
    ∃ S : Set V, IsMinNonWeightedPerfectlyDivisible (G.induce S) := by
  suffices ∀ n : ℕ, ∀ S : Set V, S.ncard = n → ¬ IsWeightedPerfectlyDivisible (G.induce S) →
      ∃ T : Set V, IsMinNonWeightedPerfectlyDivisible (G.induce T) from
    this (Set.univ : Set V).ncard Set.univ rfl
      ((Iso.isWeightedPerfectlyDivisible_iff (induceUnivIso G)).not.mpr h)
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hS
    by_cases hmin : ∀ U : Set S, U ≠ Set.univ → IsWeightedPerfectlyDivisible ((G.induce S).induce U)
    · exact ⟨S, hS, hmin⟩
    · push Not at hmin; obtain ⟨U, hU_ne, hU_not⟩ := hmin
      let T : Set V := Subtype.val '' U
      have hT_not := (Iso.isWeightedPerfectlyDivisible_iff
        (induceImageIso' (Embedding.induce S) U)).not.mp hU_not
      obtain ⟨x, hxU⟩ : ∃ x : S, x ∉ U := by
        by_contra! hall; exact hU_ne (Set.eq_univ_of_forall hall)
      have hssub : T ⊂ S := Set.ssubset_iff_subset_ne.mpr
        ⟨by rintro _ ⟨y, _, rfl⟩; exact y.2, fun hTS ↦ hxU <| by
          have hxT : x.1 ∈ T := by rw [hTS]; exact x.2
          obtain ⟨y, hyU, hyx⟩ := hxT; exact Subtype.ext hyx ▸ hyU⟩
      exact ih T.ncard (hcard ▸ Set.ncard_lt_ncard hssub (Set.toFinite S)) T rfl hT_not

/-- No finite minimally non-weighted perfectly divisible graph is $3K_1$-free. -/
theorem IsMinNonWeightedPerfectlyDivisible.not_isInducedSubgraphFree_bot_three {V : Type*}
    [Finite V] {G : SimpleGraph V} (hG : IsMinNonWeightedPerfectlyDivisible G) :
    ¬ G.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin 3)) :=
  fun hfree ↦ hG.1 (isWeightedPerfectlyDivisible_of_isInducedSubgraphFree_bot_three hfree)

/-- **Hoàng's Weighted MNPD Primality Theorem** (Hoàng, 2018): no finite minimally non-weighted
perfectly divisible graph admits a homogeneous set. -/
theorem IsMinNonWeightedPerfectlyDivisible.not_isHomogeneousSet {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsMinNonWeightedPerfectlyDivisible G) {H : Set V} :
    ¬ IsHomogeneousSet G H := fun hH ↦ by
  classical
  obtain ⟨hmod, hnt, hne⟩ := isHomogeneousSet_iff.mp hH
  have hnot_wpd := hG.1
  rw [isWeightedPerfectlyDivisible_iff] at hnot_wpd
  push Not at hnot_wpd
  obtain ⟨w, hw, hnot_pd⟩ := hnot_wpd
  obtain ⟨T, hK⟩ := exists_induce_isMinNonPerfectlyDivisible hnot_pd
  let K := (cliqueBlowup G w).induce T
  change IsMinNonPerfectlyDivisible K at hK
  let TH : Set T := {x : T | x.1.1 ∈ H}
  have hTH_mod : K.IsModule TH := by
    rw [isModule_iff]
    intro x hx a b ha hb
    have hxa : x.1.1 ≠ a.1.1 := fun h ↦ hx (show x.1.1 ∈ H by rw [h]; exact ha)
    have hxb : x.1.1 ≠ b.1.1 := fun h ↦ hx (show x.1.1 ∈ H by rw [h]; exact hb)
    have hxa' : x.1 ≠ a.1 := fun h ↦ hxa (congrArg Sigma.fst h)
    have hxb' : x.1 ≠ b.1 := fun h ↦ hxb (congrArg Sigma.fst h)
    change (cliqueBlowup G w).Adj x.1 a.1 ↔ (cliqueBlowup G w).Adj x.1 b.1
    rw [cliqueBlowup_adj, cliqueBlowup_adj, and_iff_right hxa', and_iff_right hxb',
      or_iff_right hxa, or_iff_right hxb]
    exact hmod.adj_iff hx ha hb
  have hTH_ne_univ : TH ≠ Set.univ := fun huniv ↦ by
    have hallH : ∀ x : T, x.1.1 ∈ H := fun x ↦ by
      change x ∈ TH; rw [huniv]; exact Set.mem_univ x
    let g : T → Σ u : H, Fin (w u.1) := fun x ↦ ⟨⟨x.1.1, hallH x⟩, x.1.2⟩
    have hg_inj : Function.Injective g := fun a b h ↦ by
      obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
      exact Subtype.ext (Sigma.ext (congrArg Subtype.val h1) h2)
    let emb : K ↪g cliqueBlowup (G.induce H) (fun u : H ↦ w u.1) :=
      { toFun := g
        inj' := hg_inj
        map_rel_iff' := fun {a b} ↦ by
          change (cliqueBlowup (G.induce H) _).Adj (g a) (g b) ↔ (cliqueBlowup G w).Adj a.1 b.1
          rw [cliqueBlowup_adj, cliqueBlowup_adj, hg_inj.ne_iff, Subtype.ext_iff]
          simp [g, Subtype.ext_iff] }
    exact hK.1 ((isWeightedPerfectlyDivisible_iff.mp (hG.2 H hne)
      (fun u : H ↦ w u.1) (fun u ↦ hw u.1)).of_embedding emb)
  have hTH_cl : K.IsClique TH := by
    by_cases hsub : TH.Subsingleton
    · exact fun a ha b hb hab ↦ (hab (hsub ha hb)).elim
    · exact hK.isClique_of_isModule hTH_mod (Set.not_subsingleton_iff.mp hsub) hTH_ne_univ
  obtain ⟨h₀, hh₀, h₁, hh₁, hh₀₁⟩ := hnt
  let S : Set V := Hᶜ ∪ {h₀}
  have hS_ne_univ : S ≠ Set.univ := fun huniv ↦ by
    have hmem : h₁ ∈ Hᶜ ∪ {h₀} := by change h₁ ∈ S; rw [huniv]; exact Set.mem_univ _
    exact hmem.elim (fun hh ↦ hh hh₁) (fun hh ↦ hh₀₁ (Set.mem_singleton_iff.mp hh).symm)
  let _ : Fintype T := Fintype.ofFinite T
  let m : ℕ := Fintype.card TH
  let eTH : TH ≃ Fin m := Fintype.equivFin TH
  let wS : S → ℕ := fun u ↦ if u.1 = h₀ then max 1 m else w u.1
  have hwS : ∀ u : S, 1 ≤ wS u := fun u ↦ by
    dsimp only [wS]
    split_ifs
    · exact le_max_left 1 m
    · exact hw u.1
  let toS : T → Σ u : S, Fin (wS u) := fun x ↦
    if hx : x ∈ TH then
      ⟨⟨h₀, Or.inr rfl⟩, ⟨(eTH ⟨x, hx⟩).val,
        by simp only [wS, ↓reduceIte]; exact lt_of_lt_of_le (eTH ⟨x, hx⟩).isLt (le_max_right 1 m)⟩⟩
    else
      have hxh₀ : x.1.1 ≠ h₀ := fun h ↦ hx (show x.1.1 ∈ H by rw [h]; exact hh₀)
      ⟨⟨x.1.1, Or.inl hx⟩, ⟨x.1.2.val, by simp only [wS, hxh₀, ↓reduceIte]; exact x.1.2.isLt⟩⟩
  have htoS_inj : Function.Injective toS := fun a b heq ↦ by
    by_cases ha : a ∈ TH <;> by_cases hb : b ∈ TH
    · simp only [toS, ha, hb, ↓reduceDIte, Sigma.mk.inj_iff, heq_eq_eq, true_and, Fin.ext_iff]
        at heq
      exact congrArg Subtype.val (eTH.injective (Fin.ext heq))
    · simp only [toS, ha, hb, ↓reduceDIte, Sigma.mk.inj_iff] at heq
      exact (hb (show b.1.1 ∈ H by rw [← Subtype.mk.inj heq.1]; exact hh₀)).elim
    · simp only [toS, ha, hb, ↓reduceDIte, Sigma.mk.inj_iff] at heq
      exact (ha (show a.1.1 ∈ H by rw [Subtype.mk.inj heq.1]; exact hh₀)).elim
    · simp only [toS, ha, hb, ↓reduceDIte, Sigma.mk.inj_iff] at heq
      obtain ⟨h1, h2⟩ := heq
      refine Subtype.ext ?_
      rcases a with ⟨⟨va, ia⟩, haT⟩; rcases b with ⟨⟨vb, ib⟩, hbT⟩
      obtain rfl : va = vb := Subtype.mk.inj h1
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (Fin.mk.inj (eq_of_heq h2))))
  let embS : K ↪g cliqueBlowup (G.induce S) wS :=
    { toFun := toS
      inj' := htoS_inj
      map_rel_iff' := fun {a b} ↦ by
        change (cliqueBlowup (G.induce S) wS).Adj (toS a) (toS b) ↔ K.Adj a b
        rw [cliqueBlowup_adj, htoS_inj.ne_iff]
        by_cases ha : a ∈ TH <;> by_cases hb : b ∈ TH
        · simp only [toS, ha, hb, ↓reduceDIte, true_or, and_true]
          exact ⟨fun hne ↦ hTH_cl ha hb hne, K.ne_of_adj⟩
        · have hbh₀ : b.1.1 ≠ h₀ := fun h ↦ hb (show b.1.1 ∈ H by rw [h]; exact hh₀)
          have hba : b.1.1 ≠ a.1.1 := fun h ↦ hb (show b.1.1 ∈ H by rw [h]; exact ha)
          simp only [toS, ha, hb, ↓reduceDIte]
          rw [Subtype.ext_iff, or_iff_right hbh₀.symm]
          change (a ≠ b ∧ G.Adj h₀ b.1.1) ↔ (cliqueBlowup G w).Adj a.1 b.1
          rw [cliqueBlowup_adj, or_iff_right hba.symm]
          exact ⟨fun ⟨hne, hadj⟩ ↦ ⟨Subtype.coe_ne_coe.mpr hne,
              (hmod.adj_iff_left hb hh₀ ha).mp hadj⟩,
            fun ⟨hne, hadj⟩ ↦ ⟨Subtype.coe_ne_coe.mp hne,
              (hmod.adj_iff_left hb ha hh₀).mp hadj⟩⟩
        · have hah₀ : a.1.1 ≠ h₀ := fun h ↦ ha (show a.1.1 ∈ H by rw [h]; exact hh₀)
          have hab : a.1.1 ≠ b.1.1 := fun h ↦ ha (show a.1.1 ∈ H by rw [h]; exact hb)
          simp only [toS, ha, hb, ↓reduceDIte]
          rw [Subtype.ext_iff, or_iff_right hah₀]
          change (a ≠ b ∧ G.Adj a.1.1 h₀) ↔ (cliqueBlowup G w).Adj a.1 b.1
          rw [cliqueBlowup_adj, or_iff_right hab]
          exact ⟨fun ⟨hne, hadj⟩ ↦ ⟨Subtype.coe_ne_coe.mpr hne,
              (hmod.adj_iff ha hh₀ hb).mp hadj⟩,
            fun ⟨hne, hadj⟩ ↦ ⟨Subtype.coe_ne_coe.mp hne,
              (hmod.adj_iff ha hb hh₀).mp hadj⟩⟩
        · simp only [toS, ha, hb, ↓reduceDIte]
          rw [Subtype.ext_iff]
          change (a ≠ b ∧ (a.1.1 = b.1.1 ∨ G.Adj a.1.1 b.1.1)) ↔ (cliqueBlowup G w).Adj a.1 b.1
          rw [cliqueBlowup_adj, Subtype.coe_ne_coe] }
  exact hK.1 ((isWeightedPerfectlyDivisible_iff.mp (hG.2 S hS_ne_univ) wS hwS).of_embedding embS)

end WeightedPerfectDivisibility

/-! ### 3. Open Replication Conjecture for Perfectly Divisible Graphs -/

section ReplicationConjecture

/-- **Replication Conjecture for Perfectly Divisible Graphs** (Hoàng, 2018;
Karthick–Kaufmann–Sivaraman, 2022): every finite perfectly divisible simple graph is weighted
perfectly divisible (equivalently, perfect divisibility is preserved under vertex replication /
clique blowups). -/
@[expose] def PerfectlyDivisibleReplicationConjecture : Prop :=
  ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)), IsPerfectlyDivisible G → IsWeightedPerfectlyDivisible G

/-- Definitional unfolding of `PaperLib.SimpleGraph.PerfectlyDivisibleReplicationConjecture`. -/
theorem perfectlyDivisibleReplicationConjecture_def :
    PerfectlyDivisibleReplicationConjecture =
      (∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)),
        IsPerfectlyDivisible G → IsWeightedPerfectlyDivisible G) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.PerfectlyDivisibleReplicationConjecture`. -/
@[grind =]
theorem perfectlyDivisibleReplicationConjecture_iff :
    PerfectlyDivisibleReplicationConjecture ↔
      ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)),
        IsPerfectlyDivisible G → IsWeightedPerfectlyDivisible G := Iff.rfl

private lemma isWeightedPerfectlyDivisible_of_conjecture
    (hConj : PerfectlyDivisibleReplicationConjecture) {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsPerfectlyDivisible G) : IsWeightedPerfectlyDivisible G := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  let iso : G.comap e.symm ≃g G := Iso.comap e.symm G
  exact (Iso.isWeightedPerfectlyDivisible_iff iso).mp
    (hConj (G.comap e.symm) ((Iso.isPerfectlyDivisible_iff iso).mpr hG))

/-- Assuming `PaperLib.SimpleGraph.PerfectlyDivisibleReplicationConjecture`, no finite minimally
non-perfectly divisible graph admits a homogeneous set. -/
theorem IsMinNonPerfectlyDivisible.not_isHomogeneousSet_of_conjecture
    (hConj : PerfectlyDivisibleReplicationConjecture) {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsMinNonPerfectlyDivisible G) {H : Set V} : ¬ IsHomogeneousSet G H := by
  have hminW : IsMinNonWeightedPerfectlyDivisible G :=
    ⟨fun hW ↦ hG.1 hW.isPerfectlyDivisible,
      fun S hS ↦ isWeightedPerfectlyDivisible_of_conjecture hConj (hG.2 S hS)⟩
  exact hminW.not_isHomogeneousSet

/-- **Structural Equivalence of the Replication Conjecture** (Hoàng, 2018;
Karthick–Kaufmann–Sivaraman, 2022): `PaperLib.SimpleGraph.PerfectlyDivisibleReplicationConjecture`
holds if and only if no finite minimally non-perfectly divisible graph possesses a homogeneous
set. -/
theorem perfectlyDivisibleReplicationConjecture_iff_forall_mnpd_not_isHomogeneousSet :
    PerfectlyDivisibleReplicationConjecture ↔
      ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) (H : Set (Fin n)),
        IsMinNonPerfectlyDivisible G → ¬ IsHomogeneousSet G H := by
  refine ⟨fun hConj _ _ _ hG ↦ hG.not_isHomogeneousSet_of_conjecture hConj,
    fun hmnpd n G hG ↦ ?_⟩
  have hmnpd_fin : ∀ {U : Type} [Finite U] {K : SimpleGraph U}
      (_hK : IsMinNonPerfectlyDivisible K) {M : Set U}, ¬ IsHomogeneousSet K M :=
    fun {U} _ {K} hK {M} hM ↦ by
      obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin U
      let iso : K ≃g K.comap e.symm := (Iso.comap e.symm K).symm
      exact hmnpd (K.comap e.symm) (iso '' M) ((Iso.isMinNonPerfectlyDivisible_iff iso).mp hK)
        ((Iso.isHomogeneousSet_image_iff iso).mpr hM)
  rw [isWeightedPerfectlyDivisible_iff]
  intro w _
  by_contra hnot_pd
  obtain ⟨T, hK⟩ := exists_induce_isMinNonPerfectlyDivisible hnot_pd
  let K := (cliqueBlowup G w).induce T
  change IsMinNonPerfectlyDivisible K at hK
  have hfiber_sub : ∀ i : Fin n, ({x : T | x.1.1 = i} : Set T).Subsingleton := fun i ↦ by
    let F : Set T := {x : T | x.1.1 = i}
    by_contra hnot_sub
    have hnt : F.Nontrivial := Set.not_subsingleton_iff.mp hnot_sub
    have hmod : K.IsModule F := by
      rw [isModule_iff]
      intro x hx a b ha hb
      have hxi : x.1.1 ≠ i := hx
      have hxa : x.1 ≠ a.1 := fun h ↦ hxi (congrArg Sigma.fst h ▸ ha)
      have hxb : x.1 ≠ b.1 := fun h ↦ hxi (congrArg Sigma.fst h ▸ hb)
      change (cliqueBlowup G w).Adj x.1 a.1 ↔ (cliqueBlowup G w).Adj x.1 b.1
      rw [cliqueBlowup_adj, cliqueBlowup_adj, ha, hb]
      simp [hxa, hxb, hxi]
    have hne_univ : F ≠ Set.univ := fun huniv ↦ by
      have htop : K = ⊤ := by
        ext a b
        change (cliqueBlowup G w).Adj a.1 b.1 ↔ a ≠ b
        rw [cliqueBlowup_adj, Subtype.coe_ne_coe]
        have ha : a.1.1 = i := by change a ∈ F; rw [huniv]; exact Set.mem_univ a
        have hb : b.1.1 = i := by change b ∈ F; rw [huniv]; exact Set.mem_univ b
        simp [ha, hb]
      exact hK.1 (IsPerfect.isPerfectlyDivisible (htop ▸ isChordal_top.isPerfect))
    exact hmnpd_fin hK (isHomogeneousSet_iff.mpr ⟨hmod, hnt, hne_univ⟩)
  let proj : T → Fin n := fun x ↦ x.1.1
  have hproj_inj : Function.Injective proj := fun a b hab ↦ hfiber_sub (b.1.1) hab rfl
  let emb : K ↪g G :=
    { toFun := proj
      inj' := hproj_inj
      map_rel_iff' := fun {a b} ↦ by
        change G.Adj a.1.1 b.1.1 ↔ (cliqueBlowup G w).Adj a.1 b.1
        rw [cliqueBlowup_adj]
        refine ⟨fun hadj ↦ ⟨fun h ↦ G.ne_of_adj hadj (congrArg Sigma.fst h), Or.inr hadj⟩,
          fun ⟨hne, h⟩ ↦ h.resolve_left fun heq ↦ hne (congrArg Subtype.val (hproj_inj heq))⟩ }
  exact hK.1 (hG.of_embedding emb)

end ReplicationConjecture

end PaperLib.SimpleGraph
