/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Digraph.Extremal
public import PaperLib.Combinatorics.Digraph.Hero
public import PaperLib.Combinatorics.Digraph.ShenDigirth

import PaperLib.Combinatorics.Digraph.RobustCriteria

/-!
# Walk-Pair-Free Digraphs and Extremal Blow-Up Families

This module develops general graph-theoretic and extremal foundations for directed graphs
(`_root_.Digraph V`, permitting self-loops unless excluded explicitly) avoiding pairs of distinct
walks of fixed length sharing both endpoints, arbitrary-length terminal-walk uniqueness, Turán-type
extremal sizes and sets, and bipartite and transitive tripartite blow-up constructions. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Walk-pair-free digraphs (`PaperLib.Digraph.IsWalkPairFree`,
   `PaperLib.Digraph.IsWalkPairDigraph`)**:
   the property `IsWalkPairFree D k` that `D` has at most one directed walk of length `k` between
   any two vertices, base cases (`k = 0` and `⊥`), heredity under `Digraph.Copy`, spanning
   subdigraph inclusion, induced subdigraphs, and `Digraph.Iso`, and equivalence with avoiding
   every finite digraph in `IsWalkPairDigraph k`
   (`PaperLib.Digraph.isWalkPairFree_iff_forall_isFree`).
2. **Unique terminal walks (`PaperLib.Digraph.HasUniqueTerminalWalk`)**:
   uniqueness of directed walks of arbitrary length `k : ℕ` sharing a terminal vertex, base cases,
   `IsWalkPairFree` consequence, heredity under `Digraph.Copy`, spanning subdigraphs, induced
   subdigraphs, and `Digraph.Iso`, characterizations at lengths `1` and `2`, and inheritance of
   `HasUniqueTerminalWalk (D.induce (D.outNeighborSet v₀)) k` from `IsWalkPairFree D (k + 1)`.
3. **Extremal function and extremal family (`PaperLib.Digraph.extremalWalkFreeSize`,
   `PaperLib.Digraph.extremalWalkFreeSet`)**:
   maximum arc count over `Fin n` and extremal set over arbitrary finite vertex types `V`, with
   existence, pairwise domination (`PaperLib.Digraph.mem_extremalWalkFreeSet_iff_forall_le`),
   `Digraph.IsExtremal` bridge, and isomorphism invariance.
4. **Directed blow-ups and extremal blow-up-plus-arc families (`PaperLib.Digraph.bipartiteBlowup`,
   `PaperLib.Digraph.transitiveTripartiteBlowup`,
   `PaperLib.Digraph.IsBipartiteBlowupPlusSourceArc`,
   `PaperLib.Digraph.balancedBipartiteBlowupPlusSourceArcSet`,
   `PaperLib.Digraph.balancedTripartiteBlowupPlusMiddleArcSet`)**:
   arc counts, looplessness, canonical `Digraph.Iso` bridges to `Digraph.directedPathFin` and
   `Digraph.transitiveTournament`, length-`2` terminal-walk uniqueness and exact arc counts for
   bipartite blow-ups with one source-part arc, and `IsWalkPairFree · 3`, exact arc counts,
   extremal lower bound `n ^ 2 / 3 + 1 ≤ extremalWalkFreeSize n 3`, and the sharp loopless
   existence threshold `4 ≤ Fintype.card V` for balanced transitive tripartite blow-ups with one
   middle-part arc.

## Main definitions

- `PaperLib.Digraph.IsWalkPairFree`, `PaperLib.Digraph.IsWalkPairDigraph`
- `PaperLib.Digraph.HasUniqueTerminalWalk`
- `PaperLib.Digraph.extremalWalkFreeSize`, `PaperLib.Digraph.extremalWalkFreeSet`
- `PaperLib.Digraph.bipartiteBlowup`, `PaperLib.Digraph.bipartiteBlowupIsoBlowUp`,
  `PaperLib.Digraph.transitiveTripartiteBlowup`,
  `PaperLib.Digraph.transitiveTripartiteBlowupIsoBlowUp`
- `PaperLib.Digraph.IsBipartiteBlowupPlusSourceArc`,
  `PaperLib.Digraph.balancedBipartiteBlowupPlusSourceArcSet`,
  `PaperLib.Digraph.balancedTripartiteBlowupPlusMiddleArcSet`

## Main results

- `PaperLib.Digraph.arcCount_eq_partition_add`,
  `PaperLib.Digraph.arcCount_induce_eq_arcCountBetween`
- `PaperLib.Digraph.isWalkPairFree_iff`, `PaperLib.Digraph.isWalkPairFree_zero`,
  `PaperLib.Digraph.isWalkPairFree_bot`, `PaperLib.Digraph.IsWalkPairFree.of_copy`,
  `PaperLib.Digraph.IsWalkPairFree.anti`, `PaperLib.Digraph.IsWalkPairFree.induce`,
  `PaperLib.Digraph.Iso.isWalkPairFree_iff`, `PaperLib.Digraph.isWalkPairDigraph_iff`,
  `PaperLib.Digraph.isWalkPairFree_iff_forall_isFree`
- `PaperLib.Digraph.hasUniqueTerminalWalk_iff`, `PaperLib.Digraph.hasUniqueTerminalWalk_zero`,
  `PaperLib.Digraph.hasUniqueTerminalWalk_bot`,
  `PaperLib.Digraph.HasUniqueTerminalWalk.isWalkPairFree`,
  `PaperLib.Digraph.HasUniqueTerminalWalk.of_copy`, `PaperLib.Digraph.HasUniqueTerminalWalk.anti`,
  `PaperLib.Digraph.HasUniqueTerminalWalk.induce`,
  `PaperLib.Digraph.Iso.hasUniqueTerminalWalk_iff`,
  `PaperLib.Digraph.hasUniqueTerminalWalk_one_iff`,
  `PaperLib.Digraph.hasUniqueTerminalWalk_two_iff_triple`,
  `PaperLib.Digraph.IsWalkPairFree.induce_outNeighborSet_hasUniqueTerminalWalk`
- `PaperLib.Digraph.arcCount_le_extremalWalkFreeSize`,
  `PaperLib.Digraph.le_extremalWalkFreeSize_of_exists`,
  `PaperLib.Digraph.exists_isWalkPairFree_arcCount_eq_extremalWalkFreeSize`,
  `PaperLib.Digraph.extremalWalkFreeSize_le_iff`,
  `PaperLib.Digraph.mem_extremalWalkFreeSet_iff`,
  `PaperLib.Digraph.mem_extremalWalkFreeSet_iff_forall_le`,
  `PaperLib.Digraph.mem_extremalWalkFreeSet_iff_isExtremal`,
  `PaperLib.Digraph.Iso.mem_extremalWalkFreeSet_iff`,
  `PaperLib.Digraph.exists_mem_extremalWalkFreeSet`
- `PaperLib.Digraph.bipartiteBlowup_adj`, `PaperLib.Digraph.arcCount_bipartiteBlowup`,
  `PaperLib.Digraph.isLoopless_bipartiteBlowup_of_disjoint`,
  `PaperLib.Digraph.transitiveTripartiteBlowup_adj`,
  `PaperLib.Digraph.arcCount_transitiveTripartiteBlowup`,
  `PaperLib.Digraph.isLoopless_transitiveTripartiteBlowup`
- `PaperLib.Digraph.isBipartiteBlowupPlusSourceArc_iff`,
  `PaperLib.Digraph.isBipartiteBlowupPlusSourceArc_iff_union`,
  `PaperLib.Digraph.IsBipartiteBlowupPlusSourceArc.arcCount_eq`,
  `PaperLib.Digraph.IsBipartiteBlowupPlusSourceArc.hasUniqueTerminalWalk_two`,
  `PaperLib.Digraph.Iso.isBipartiteBlowupPlusSourceArc_transport`,
  `PaperLib.Digraph.mem_balancedBipartiteBlowupPlusSourceArcSet_iff`,
  `PaperLib.Digraph.mem_balancedBipartiteBlowupPlusSourceArcSet_iff_exists_iso`,
  `PaperLib.Digraph.Iso.mem_balancedBipartiteBlowupPlusSourceArcSet_iff`,
  `PaperLib.Digraph.hasUniqueTerminalWalk_two_of_mem_balancedBipartiteBlowupPlusSourceArcSet`,
  `PaperLib.Digraph.arcCount_of_mem_balancedBipartiteBlowupPlusSourceArcSet`,
  `PaperLib.Digraph.exists_isLoopless_mem_balancedBipartiteBlowupPlusSourceArcSet_iff`
- `PaperLib.Digraph.mem_balancedTripartiteBlowupPlusMiddleArcSet_iff`,
  `PaperLib.Digraph.mem_balancedTripartiteBlowupPlusMiddleArcSet_iff_union`,
  `PaperLib.Digraph.Iso.mem_balancedTripartiteBlowupPlusMiddleArcSet_iff`,
  `PaperLib.Digraph.IsWalkPairFree.of_mem_balancedTripartiteBlowupPlusMiddleArcSet`,
  `PaperLib.Digraph.arcCount_of_mem_balancedTripartiteBlowupPlusMiddleArcSet`,
  `PaperLib.Digraph.le_extremalWalkFreeSize_three`,
  `PaperLib.Digraph.exists_isLoopless_mem_balancedTripartiteBlowupPlusMiddleArcSet`,
  `PaperLib.Digraph.exists_isLoopless_mem_balancedTripartiteBlowupPlusMiddleArcSet_iff`

## References

* R. A. Brualdi and H. J. Ryser, *Combinatorial Matrix Theory*, Cambridge University Press, 1991,
  doi:10.1017/cbo9781107325708.
* J. Bang-Jensen and G. Gutin, *Classes of Directed Graphs*, Springer, Cham, 2018,
  doi:10.1007/978-3-319-71840-8.
* B. Bollobás, *Modern Graph Theory*, Springer, New York, 1998, doi:10.1007/978-1-4612-0619-4.
* D. E. Knuth, *Notes on central groupoids*, J. Combin. Theory 8 (1970), 376–390,
  doi:10.1016/s0021-9800(70)80032-1.
* J. Shen, *On the girth of digraphs*, Discrete Math. 211 (2000), 167–181,
  doi:10.1016/s0012-365x(99)00323-4.
-/

public section

open Finset Function

namespace PaperLib.Digraph

open _root_.Digraph

section PartitionHelpers
variable {V : Type*}

/-- Partitioning the vertex set of a finite digraph into `V₁` and `V₂` splits `D.arcCount` into
arcs inside `V₁`, arcs from `V₁` to `V₂`, and arcs leaving `V₂`. -/
theorem arcCount_eq_partition_add [Fintype V] [DecidableEq V] (D : _root_.Digraph V)
    {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ) :
    D.arcCount =
      D.arcCountBetween V₁ V₁ + D.arcCountBetween V₁ V₂ + D.arcCountBetween V₂ Finset.univ := by
  have huniv₂ : D.arcCountBetween Finset.univ Finset.univ = D.arcCount := by
    rw [arcCountBetween_univ_right, sum_outDegree_eq_arcCount]
  rw [← huniv₂, ← huniv, D.arcCountBetween_union_left hdisj,
    D.arcCountBetween_union_right V₁ hdisj, huniv]

/-- The arc count of the subdigraph induced on a finite subset `S` equals
`D.arcCountBetween S S`. -/
theorem arcCount_induce_eq_arcCountBetween (D : _root_.Digraph V) (S : Finset V) :
    (D.induce (S : Set V)).arcCount = D.arcCountBetween S S := by
  rw [arcCount_def, arcCountBetween_def,
    ← Set.ncard_image_of_injective _ (Subtype.val_injective.prodMap Subtype.val_injective)]
  congr 1
  ext ⟨x, y⟩
  simp only [Set.mem_image, mem_arcSet_iff, induce_adj, Prod.exists, Prod.map_apply,
    Prod.mk.injEq, Set.mem_inter_iff, Set.mem_prod, Finset.mem_coe]
  exact ⟨fun ⟨a, b, hab, hax, hby⟩ ↦ ⟨⟨hax ▸ a.2, hby ▸ b.2⟩, hax ▸ hby ▸ hab⟩,
    fun ⟨⟨hx, hy⟩, hxy⟩ ↦ ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy, rfl, rfl⟩⟩

end PartitionHelpers

section WalkPairFree
variable {U V W : Type*}

/-- A digraph `D` avoids distinct walks of length `k` with the same endpoints
(`IsWalkPairFree D k`) if for all `u, v : V`, there is at most one directed walk of length `k`
from `u` to `v`. -/
@[expose] def IsWalkPairFree (D : _root_.Digraph V) (k : ℕ) : Prop :=
  ∀ ⦃u v : V⦄ (p₁ p₂ : TauCeti.ArrowWalk D.AdjHom u v), p₁.length = k → p₂.length = k → p₁ = p₂

/-- Characterization of `PaperLib.Digraph.IsWalkPairFree`. -/
@[grind =]
theorem isWalkPairFree_iff {D : _root_.Digraph V} {k : ℕ} :
    IsWalkPairFree D k ↔
      ∀ ⦃u v : V⦄ (p₁ p₂ : TauCeti.ArrowWalk D.AdjHom u v),
        p₁.length = k → p₂.length = k → p₁ = p₂ := .rfl

/-- Every digraph has at most one walk of length `0` between any two vertices. -/
theorem isWalkPairFree_zero (D : _root_.Digraph V) : IsWalkPairFree D 0 := by
  intro u v p₁ p₂ hp₁ hp₂
  cases p₁ with
  | nil =>
    cases p₂ with
    | nil => rfl
    | cons _ _ => cases hp₂
  | cons _ _ => cases hp₁

/-- The empty digraph `⊥` avoids distinct walks of length `k` sharing endpoints for every `k`. -/
theorem isWalkPairFree_bot {k : ℕ} : IsWalkPairFree (⊥ : _root_.Digraph V) k := by
  intro u v p₁ p₂ _ _
  cases p₁ with
  | nil =>
    cases p₂ with
    | nil => rfl
    | cons _ e => exact False.elim e.down
  | cons _ e => exact False.elim e.down

/-- `IsWalkPairFree D k` transfers backward along any digraph copy `D₁.Copy D₂`. -/
theorem IsWalkPairFree.of_copy {D₁ : _root_.Digraph U} {D₂ : _root_.Digraph V} {k : ℕ}
    (h : IsWalkPairFree D₂ k) (f : D₁.Copy D₂) : IsWalkPairFree D₁ k := by
  intro u v p₁ p₂ hp₁ hp₂
  have heq : f.toHom.mapArrowWalk p₁ = f.toHom.mapArrowWalk p₂ :=
    h (f.toHom.mapArrowWalk p₁) (f.toHom.mapArrowWalk p₂) (by simp [hp₁]) (by simp [hp₂])
  have hv := congrArg TauCeti.ArrowWalk.vertices heq
  rw [Hom.vertices_mapArrowWalk, Hom.vertices_mapArrowWalk] at hv
  exact TauCeti.ArrowWalk.vertices_injective ((List.map_injective_iff.mpr f.injective) hv)

/-- `IsWalkPairFree D k` is downward closed under spanning subdigraph inclusion. -/
theorem IsWalkPairFree.anti {D₁ D₂ : _root_.Digraph V} {k : ℕ} (hle : D₁ ≤ D₂)
    (h : IsWalkPairFree D₂ k) : IsWalkPairFree D₁ k := h.of_copy (Copy.ofLE hle)

/-- Induced subdigraphs inherit `IsWalkPairFree D k`. -/
theorem IsWalkPairFree.induce {D : _root_.Digraph V} {k : ℕ} (h : IsWalkPairFree D k) (S : Set V) :
    IsWalkPairFree (D.induce S) k := h.of_copy (Copy.induce D S)

/-- Digraph isomorphisms preserve and reflect `IsWalkPairFree D k`. -/
theorem Iso.isWalkPairFree_iff {D₁ : _root_.Digraph V} {D₂ : _root_.Digraph W} (φ : D₁.Iso D₂)
    (k : ℕ) : IsWalkPairFree D₁ k ↔ IsWalkPairFree D₂ k :=
  ⟨fun h ↦ h.of_copy (Copy.ofIso φ.symm), fun h ↦ h.of_copy (Copy.ofIso φ)⟩

/-- Characterization of the family of minimal walk-pair digraphs: two distinct walks `p₁ ≠ p₂`
of length `k` sharing the same initial and terminal vertices, with every vertex and arc lying on
`p₁` or `p₂`. -/
@[expose] def IsWalkPairDigraph (k : ℕ) (F : _root_.Digraph W) : Prop :=
  ∃ (u v : W) (p₁ p₂ : TauCeti.ArrowWalk F.AdjHom u v),
    p₁.length = k ∧ p₂.length = k ∧ p₁ ≠ p₂ ∧
      (∀ w : W, w ∈ p₁.vertices ∨ w ∈ p₂.vertices) ∧
      (∀ x y : W, F.Adj x y ↔ ∃ e : F.AdjHom x y, ⟨x, y, e⟩ ∈ p₁.arrows ∨ ⟨x, y, e⟩ ∈ p₂.arrows)

/-- Characterization of `PaperLib.Digraph.IsWalkPairDigraph`. -/
theorem isWalkPairDigraph_iff {k : ℕ} {F : _root_.Digraph W} :
    IsWalkPairDigraph k F ↔
      ∃ (u v : W) (p₁ p₂ : TauCeti.ArrowWalk F.AdjHom u v),
        p₁.length = k ∧ p₂.length = k ∧ p₁ ≠ p₂ ∧
          (∀ w : W, w ∈ p₁.vertices ∨ w ∈ p₂.vertices) ∧
          (∀ x y : W,
            F.Adj x y ↔ ∃ e : F.AdjHom x y, ⟨x, y, e⟩ ∈ p₁.arrows ∨ ⟨x, y, e⟩ ∈ p₂.arrows) :=
  .rfl

private lemma sigma_arrow_eq_iff {α : Type*} (Q : α → α → Type*) {x₁ y₁ x₂ y₂ : α}
    {e₁ : Q x₁ y₁} {e₂ : Q x₂ y₂} [∀ a b, Subsingleton (Q a b)] :
    (⟨x₁, y₁, e₁⟩ : Σ a b, Q a b) = ⟨x₂, y₂, e₂⟩ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; simp [Subsingleton.elim e₁ e₂]

private lemma lift_arrowWalk_to_fin {D : _root_.Digraph V} {S : Finset V} {m : ℕ} (e : S ≃ Fin m)
    {u : V} (A : List (Σ x y, D.AdjHom x y))
    (g : V → Fin m) (hg : ∀ x (hx : x ∈ S), g x = e ⟨x, hx⟩)
    (F : _root_.Digraph (Fin m))
    (hF : ∀ i j, F.Adj i j ↔
      ∃ h : D.Adj (e.symm i).1 (e.symm j).1, ⟨(e.symm i).1, (e.symm j).1, ⟨h⟩⟩ ∈ A) :
    ∀ {b : V} (q : TauCeti.ArrowWalk D.AdjHom u b),
      (∀ x ∈ q.vertices, x ∈ S) → (∀ a ∈ q.arrows, a ∈ A) →
      ∃ q' : TauCeti.ArrowWalk F.AdjHom (g u) (g b),
        q'.length = q.length ∧ q'.vertices = q.vertices.map g ∧
        (∀ i j (eij : F.AdjHom i j),
          ⟨i, j, eij⟩ ∈ q'.arrows ↔
            ∃ h : D.Adj (e.symm i).1 (e.symm j).1,
              ⟨(e.symm i).1, (e.symm j).1, ⟨h⟩⟩ ∈ q.arrows) := by
  intro b q hV hA
  induction q with
  | nil =>
    refine ⟨TauCeti.ArrowWalk.nil (g u), rfl, rfl, fun i j eij ↦ ?_⟩
    simp only [TauCeti.ArrowWalk.arrows_nil, List.not_mem_nil, false_iff, not_exists]
    exact fun _ h ↦ h
  | @cons x b q₀ exb ih =>
    have hV₀ : ∀ z ∈ TauCeti.ArrowWalk.vertices (Q := D.AdjHom) q₀, z ∈ S := fun z hz ↦ hV z (by
      rw [TauCeti.ArrowWalk.vertices_cons (p := (q₀ : TauCeti.ArrowWalk D.AdjHom u x)),
        List.concat_eq_append, List.mem_append]
      exact .inl hz)
    have hA₀ : ∀ a ∈ TauCeti.ArrowWalk.arrows (Q := D.AdjHom) q₀, a ∈ A := fun a ha ↦ hA a (by
      rw [TauCeti.ArrowWalk.arrows_cons (p := (q₀ : TauCeti.ArrowWalk D.AdjHom u x)),
        List.mem_append]
      exact .inl ha)
    obtain ⟨q₀', hlen, hverts, harrows⟩ := ih hV₀ hA₀
    have hxS : x ∈ S := hV x (by
      rw [TauCeti.ArrowWalk.vertices_cons (p := (q₀ : TauCeti.ArrowWalk D.AdjHom u x)),
        List.concat_eq_append, List.mem_append]
      exact .inl (@Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ _ _ q₀))
    have hbS : b ∈ S := hV b (by
      rw [TauCeti.ArrowWalk.vertices_cons (p := (q₀ : TauCeti.ArrowWalk D.AdjHom u x)),
        List.concat_eq_append, List.mem_append]
      exact .inr (List.mem_singleton_self b))
    have hex : e.symm (g x) = ⟨x, hxS⟩ := by rw [hg x hxS, e.symm_apply_apply]
    have heb : e.symm (g b) = ⟨b, hbS⟩ := by rw [hg b hbS, e.symm_apply_apply]
    have hmemA : ⟨x, b, exb⟩ ∈ A := hA ⟨x, b, exb⟩ (by
      rw [TauCeti.ArrowWalk.arrows_cons (p := (q₀ : TauCeti.ArrowWalk D.AdjHom u x)),
        List.mem_append]
      exact .inr (List.mem_singleton_self _))
    have hFxb : F.Adj (g x) (g b) := by rw [hF, hex, heb]; exact ⟨exb.down, hmemA⟩
    refine ⟨q₀'.cons ⟨hFxb⟩, by simp [TauCeti.ArrowWalk.length, hlen], ?_, fun i j eij ↦ ?_⟩
    · rw [TauCeti.ArrowWalk.vertices_cons (p := q₀'),
        TauCeti.ArrowWalk.vertices_cons (p := (q₀ : TauCeti.ArrowWalk D.AdjHom u x)),
        List.concat_eq_append, List.concat_eq_append, List.map_append, List.map_singleton, hverts]
    · simp only [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton]
      constructor
      · rintro (h | h)
        · obtain ⟨hD, hq₀⟩ := (harrows i j eij).mp h
          exact ⟨hD, .inl hq₀⟩
        · obtain ⟨rfl, rfl⟩ := (sigma_arrow_eq_iff F.AdjHom).mp h
          exact ⟨by rw [hex, heb]; exact exb.down, .inr ((sigma_arrow_eq_iff D.AdjHom).mpr
            ⟨congrArg Subtype.val hex, congrArg Subtype.val heb⟩)⟩
      · rintro ⟨hD, hq₀ | hq₁⟩
        · exact .inl ((harrows i j eij).mpr ⟨hD, hq₀⟩)
        · obtain ⟨hix, hjb⟩ := (sigma_arrow_eq_iff D.AdjHom).mp hq₁
          refine .inr ((sigma_arrow_eq_iff F.AdjHom).mpr ⟨?_, ?_⟩)
          · rw [← e.apply_symm_apply i, hg x hxS]; exact congrArg e (Subtype.ext hix)
          · rw [← e.apply_symm_apply j, hg b hbS]; exact congrArg e (Subtype.ext hjb)

/-- `IsWalkPairFree D k` holds if and only if `D` contains no copy of any finite digraph
`F : _root_.Digraph (Fin m)` in `IsWalkPairDigraph k`. -/
theorem isWalkPairFree_iff_forall_isFree {D : _root_.Digraph V} {k : ℕ} :
    IsWalkPairFree D k ↔
      ∀ ⦃m : ℕ⦄ (F : _root_.Digraph (Fin m)), IsWalkPairDigraph k F → F.IsFree D := by
  constructor
  · intro hD m F ⟨u, v, p₁, p₂, hp₁, hp₂, hne, _, _⟩ ⟨φ⟩
    have hinj : (φ.toHom.mapArrowWalk p₁).vertices = (φ.toHom.mapArrowWalk p₂).vertices :=
      congrArg TauCeti.ArrowWalk.vertices
        (hD (φ.toHom.mapArrowWalk p₁) (φ.toHom.mapArrowWalk p₂)
          (by simp [hp₁]) (by simp [hp₂]))
    rw [Hom.vertices_mapArrowWalk, Hom.vertices_mapArrowWalk] at hinj
    exact hne (TauCeti.ArrowWalk.vertices_injective ((List.map_injective_iff.mpr φ.injective) hinj))
  · intro hfree u v p₁ p₂ hp₁ hp₂
    classical
    by_contra hne
    let S : Finset V := p₁.vertices.toFinset ∪ p₂.vertices.toFinset
    let m : ℕ := S.card
    let e : S ≃ Fin m := S.equivFin
    have huS : u ∈ S := Finset.mem_union_left _
      (List.mem_toFinset.mpr (@Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ _ _ p₁))
    let g : V → Fin m := fun x ↦ if hx : x ∈ S then e ⟨x, hx⟩ else e ⟨u, huS⟩
    have hg : ∀ x (hx : x ∈ S), g x = e ⟨x, hx⟩ := fun x hx ↦ by simp [g, hx]
    let A : List (Σ x y, D.AdjHom x y) := p₁.arrows ++ p₂.arrows
    let F : _root_.Digraph (Fin m) :=
      ⟨fun i j ↦ ∃ h : D.Adj (e.symm i).1 (e.symm j).1,
        ⟨(e.symm i).1, (e.symm j).1, ⟨h⟩⟩ ∈ A⟩
    have hF : ∀ i j, F.Adj i j ↔
        ∃ h : D.Adj (e.symm i).1 (e.symm j).1, ⟨(e.symm i).1, (e.symm j).1, ⟨h⟩⟩ ∈ A :=
      fun _ _ ↦ .rfl
    have hV₁ : ∀ x ∈ p₁.vertices, x ∈ S := fun x hx ↦
      Finset.mem_union_left _ (List.mem_toFinset.mpr hx)
    have hV₂ : ∀ x ∈ p₂.vertices, x ∈ S := fun x hx ↦
      Finset.mem_union_right _ (List.mem_toFinset.mpr hx)
    have hA₁ : ∀ a ∈ p₁.arrows, a ∈ A := fun a ha ↦ List.mem_append_left _ ha
    have hA₂ : ∀ a ∈ p₂.arrows, a ∈ A := fun a ha ↦ List.mem_append_right _ ha
    obtain ⟨q₁, hlen₁, hverts₁, harr₁⟩ := lift_arrowWalk_to_fin e A g hg F hF p₁ hV₁ hA₁
    obtain ⟨q₂, hlen₂, hverts₂, harr₂⟩ := lift_arrowWalk_to_fin e A g hg F hF p₂ hV₂ hA₂
    have hq_ne : q₁ ≠ q₂ := by
      intro hq
      have hfg : ∀ x ∈ S, (e.symm (g x)).1 = x := fun x hx ↦ by rw [hg x hx, e.symm_apply_apply]
      have hv : p₁.vertices = p₂.vertices := by
        have h1 : (p₁.vertices.map g).map (fun i ↦ (e.symm i).1) = p₁.vertices := by
          rw [List.map_map]
          exact (List.map_congr_left fun x hx ↦ hfg x (hV₁ x hx)).trans (List.map_id' _)
        have h2 : (p₂.vertices.map g).map (fun i ↦ (e.symm i).1) = p₂.vertices := by
          rw [List.map_map]
          exact (List.map_congr_left fun x hx ↦ hfg x (hV₂ x hx)).trans (List.map_id' _)
        rw [← h1, ← h2, ← hverts₁, ← hverts₂, hq]
      exact hne (TauCeti.ArrowWalk.vertices_injective hv)
    have hW : ∀ w : Fin m, w ∈ q₁.vertices ∨ w ∈ q₂.vertices := by
      intro w
      have hwS : (e.symm w).1 ∈ S := (e.symm w).2
      have hgw : g (e.symm w).1 = w := by rw [hg _ hwS, e.apply_symm_apply]
      rcases Finset.mem_union.mp hwS with hw₁ | hw₂
      · left; rw [hverts₁, ← hgw]; exact List.mem_map_of_mem (List.mem_toFinset.mp hw₁)
      · right; rw [hverts₂, ← hgw]; exact List.mem_map_of_mem (List.mem_toFinset.mp hw₂)
    have hF_adj : ∀ x y : Fin m,
        F.Adj x y ↔ ∃ exy : F.AdjHom x y, ⟨x, y, exy⟩ ∈ q₁.arrows ∨ ⟨x, y, exy⟩ ∈ q₂.arrows := by
      intro x y
      constructor
      · intro hxy
        rcases hxy with ⟨hD, hmem⟩
        refine ⟨⟨⟨hD, hmem⟩⟩, ?_⟩
        rcases List.mem_append.mp hmem with hmem₁ | hmem₂
        · exact .inl ((harr₁ x y ⟨⟨hD, hmem⟩⟩).mpr ⟨hD, hmem₁⟩)
        · exact .inr ((harr₂ x y ⟨⟨hD, hmem⟩⟩).mpr ⟨hD, hmem₂⟩)
      · rintro ⟨exy, _⟩
        exact exy.down
    have hFk : IsWalkPairDigraph k F :=
      ⟨g u, g v, q₁, q₂, hlen₁.trans hp₁, hlen₂.trans hp₂, hq_ne, hW, hF_adj⟩
    have hcopy : F.ContainsCopy D :=
      ⟨⟨⟨fun i ↦ (e.symm i).1, fun ⟨hD, _⟩ ↦ hD⟩, Subtype.val_injective.comp e.symm.injective⟩⟩
    exact hfree F hFk hcopy

end WalkPairFree

section UniqueTerminalWalk
variable {U V W : Type*}

/-- A digraph satisfies `HasUniqueTerminalWalk D k` if any two directed walks of length `k` ending
at the same vertex `v` have the same vertex sequence (and hence the same start vertex and underlying
walk). -/
@[expose] def HasUniqueTerminalWalk (D : _root_.Digraph V) (k : ℕ) : Prop :=
  ∀ ⦃u₁ u₂ v : V⦄ (p₁ : TauCeti.ArrowWalk D.AdjHom u₁ v)
    (p₂ : TauCeti.ArrowWalk D.AdjHom u₂ v),
    p₁.length = k → p₂.length = k → p₁.vertices = p₂.vertices

/-- Characterization of `PaperLib.Digraph.HasUniqueTerminalWalk`. -/
@[grind =]
theorem hasUniqueTerminalWalk_iff {D : _root_.Digraph V} {k : ℕ} :
    HasUniqueTerminalWalk D k ↔
      ∀ ⦃u₁ u₂ v : V⦄ (p₁ : TauCeti.ArrowWalk D.AdjHom u₁ v)
        (p₂ : TauCeti.ArrowWalk D.AdjHom u₂ v),
        p₁.length = k → p₂.length = k → p₁.vertices = p₂.vertices := .rfl

/-- Every digraph has unique terminal walks of length `0`. -/
theorem hasUniqueTerminalWalk_zero (D : _root_.Digraph V) : HasUniqueTerminalWalk D 0 := by
  intro u₁ u₂ v p₁ p₂ hp₁ hp₂
  cases p₁ with
  | nil =>
    cases p₂ with
    | nil => rfl
    | cons _ _ => cases hp₂
  | cons _ _ => cases hp₁

/-- The empty digraph `⊥` has unique terminal walks of every length `k`. -/
theorem hasUniqueTerminalWalk_bot {k : ℕ} : HasUniqueTerminalWalk (⊥ : _root_.Digraph V) k := by
  intro u₁ u₂ v p₁ p₂ _ _
  cases p₁ with
  | nil =>
    cases p₂ with
    | nil => rfl
    | cons _ e => exact False.elim e.down
  | cons _ e => exact False.elim e.down

/-- Unique terminal walks of length `k` imply `IsWalkPairFree D k`. -/
theorem HasUniqueTerminalWalk.isWalkPairFree {D : _root_.Digraph V} {k : ℕ}
    (h : HasUniqueTerminalWalk D k) : IsWalkPairFree D k :=
  fun _ _ p₁ p₂ hp₁ hp₂ ↦ TauCeti.ArrowWalk.vertices_injective (h p₁ p₂ hp₁ hp₂)

/-- `HasUniqueTerminalWalk D k` transfers backward along any digraph copy `D₁.Copy D₂`. -/
theorem HasUniqueTerminalWalk.of_copy {D₁ : _root_.Digraph U} {D₂ : _root_.Digraph V} {k : ℕ}
    (h : HasUniqueTerminalWalk D₂ k) (f : D₁.Copy D₂) : HasUniqueTerminalWalk D₁ k := by
  intro u₁ u₂ v p₁ p₂ hp₁ hp₂
  have hv := h (f.toHom.mapArrowWalk p₁) (f.toHom.mapArrowWalk p₂) (by simp [hp₁]) (by simp [hp₂])
  rw [Hom.vertices_mapArrowWalk, Hom.vertices_mapArrowWalk] at hv
  exact (List.map_injective_iff.mpr f.injective) hv

/-- `HasUniqueTerminalWalk D k` is downward closed under spanning subdigraph inclusion. -/
theorem HasUniqueTerminalWalk.anti {D₁ D₂ : _root_.Digraph V} {k : ℕ} (hle : D₁ ≤ D₂)
    (h : HasUniqueTerminalWalk D₂ k) : HasUniqueTerminalWalk D₁ k :=
  h.of_copy (Copy.ofLE hle)

/-- Induced subdigraphs inherit `HasUniqueTerminalWalk D k`. -/
theorem HasUniqueTerminalWalk.induce {D : _root_.Digraph V} {k : ℕ}
    (h : HasUniqueTerminalWalk D k) (S : Set V) : HasUniqueTerminalWalk (D.induce S) k :=
  h.of_copy (Copy.induce D S)

/-- Digraph isomorphisms preserve and reflect `HasUniqueTerminalWalk D k`. -/
theorem Iso.hasUniqueTerminalWalk_iff {D₁ : _root_.Digraph V} {D₂ : _root_.Digraph W}
    (φ : D₁.Iso D₂) (k : ℕ) : HasUniqueTerminalWalk D₁ k ↔ HasUniqueTerminalWalk D₂ k :=
  ⟨fun h ↦ h.of_copy (Copy.ofIso φ.symm), fun h ↦ h.of_copy (Copy.ofIso φ)⟩

private lemma length_one_arrowWalk_eq {D : _root_.Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) (hp : p.length = 1) :
    D.Adj u v ∧ p.vertices = [u, v] := by
  cases p with
  | nil => cases hp
  | @cons x _ q e =>
    have hq : @Quiver.Path.length V ⟨D.AdjHom⟩ _ _ q = 0 := by
      simpa [TauCeti.ArrowWalk.length] using hp
    cases q with
    | nil => exact ⟨e.down, by simp⟩
    | cons _ _ => cases hq

/-- Characterization of `HasUniqueTerminalWalk D 1`: every vertex has at most one in-neighbor. -/
theorem hasUniqueTerminalWalk_one_iff {D : _root_.Digraph V} :
    HasUniqueTerminalWalk D 1 ↔ ∀ ⦃x₁ x₂ z : V⦄, D.Adj x₁ z → D.Adj x₂ z → x₁ = x₂ := by
  constructor
  · intro h x₁ x₂ z hx₁z hx₂z
    let p₁ : TauCeti.ArrowWalk D.AdjHom x₁ z := (TauCeti.ArrowWalk.nil x₁).cons ⟨hx₁z⟩
    let p₂ : TauCeti.ArrowWalk D.AdjHom x₂ z := (TauCeti.ArrowWalk.nil x₂).cons ⟨hx₂z⟩
    have hv := h p₁ p₂ rfl rfl
    simp only [p₁, p₂, TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil,
      List.concat_eq_append, List.cons_append, List.nil_append, List.cons.injEq] at hv
    exact hv.1
  · intro h u₁ u₂ v p₁ p₂ hp₁ hp₂
    obtain ⟨h₁, hv₁⟩ := length_one_arrowWalk_eq p₁ hp₁
    obtain ⟨h₂, hv₂⟩ := length_one_arrowWalk_eq p₂ hp₂
    obtain rfl := h h₁ h₂
    rw [hv₁, hv₂]

private lemma length_two_arrowWalk_eq {D : _root_.Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) (hp : p.length = 2) :
    ∃ y : V, D.Adj u y ∧ D.Adj y v ∧ p.vertices = [u, y, v] := by
  cases p with
  | nil => cases hp
  | @cons y _ q e₂ =>
    have hq : @Quiver.Path.length V ⟨D.AdjHom⟩ _ _ q = 1 := by
      simpa [TauCeti.ArrowWalk.length] using hp
    cases q with
    | nil => cases hq
    | @cons x _ q₀ e₁ =>
      have hq₀ : @Quiver.Path.length V ⟨D.AdjHom⟩ _ _ q₀ = 0 := by simpa using hq
      cases q₀ with
      | nil => exact ⟨y, e₁.down, e₂.down, by simp⟩
      | cons _ _ => cases hq₀

/-- Characterization of `HasUniqueTerminalWalk D 2` in terms of two-arc triples ending at a
common vertex `z`. -/
theorem hasUniqueTerminalWalk_two_iff_triple {D : _root_.Digraph V} :
    HasUniqueTerminalWalk D 2 ↔
      ∀ ⦃x₁ x₂ y₁ y₂ z : V⦄,
        D.Adj x₁ y₁ → D.Adj y₁ z → D.Adj x₂ y₂ → D.Adj y₂ z → x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h x₁ x₂ y₁ y₂ z hxy₁ hyz₁ hxy₂ hyz₂
    let p₁ : TauCeti.ArrowWalk D.AdjHom x₁ z :=
      ((TauCeti.ArrowWalk.nil x₁).cons ⟨hxy₁⟩).cons ⟨hyz₁⟩
    let p₂ : TauCeti.ArrowWalk D.AdjHom x₂ z :=
      ((TauCeti.ArrowWalk.nil x₂).cons ⟨hxy₂⟩).cons ⟨hyz₂⟩
    have hv := h p₁ p₂ rfl rfl
    simp only [p₁, p₂, TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil,
      List.concat_eq_append, List.nil_append, List.cons_append, List.cons.injEq] at hv
    exact ⟨hv.1, hv.2.1⟩
  · intro h u₁ u₂ v p₁ p₂ hp₁ hp₂
    obtain ⟨y₁, h₁₁, h₁₂, hv₁⟩ := length_two_arrowWalk_eq p₁ hp₁
    obtain ⟨y₂, h₂₁, h₂₂, hv₂⟩ := length_two_arrowWalk_eq p₂ hp₂
    obtain ⟨rfl, rfl⟩ := h h₁₁ h₁₂ h₂₁ h₂₂
    rw [hv₁, hv₂]

private def prependArrow {Q : V → V → Type*} {a b : V} (e₀ : Q a b) :
    ∀ {c : V}, TauCeti.ArrowWalk Q b c → TauCeti.ArrowWalk Q a c
  | _, @Quiver.Path.nil V ⟨Q⟩ _ => (TauCeti.ArrowWalk.nil a).cons e₀
  | _, @Quiver.Path.cons V ⟨Q⟩ _ _ _ p e => (prependArrow e₀ p).cons e

private lemma length_prependArrow {Q : V → V → Type*} {a b : V} (e₀ : Q a b) :
    ∀ {c : V} (p : TauCeti.ArrowWalk Q b c), (prependArrow e₀ p).length = p.length + 1
  | _, @Quiver.Path.nil V ⟨Q⟩ _ => rfl
  | _, @Quiver.Path.cons V ⟨Q⟩ _ _ _ p _ => by
    simp [prependArrow, TauCeti.ArrowWalk.length, length_prependArrow e₀ p]

private lemma vertices_prependArrow {Q : V → V → Type*} {a b : V} (e₀ : Q a b) :
    ∀ {c : V} (p : TauCeti.ArrowWalk Q b c), (prependArrow e₀ p).vertices = a :: p.vertices
  | _, @Quiver.Path.nil V ⟨Q⟩ _ => rfl
  | _, @Quiver.Path.cons V ⟨Q⟩ _ _ _ p _ => by
    simp [prependArrow, vertices_prependArrow e₀ p]

/-- In a digraph avoiding distinct length-`(k + 1)` walks with shared endpoints, the subdigraph
induced on `D.outNeighborSet v₀` has unique terminal walks of length `k`. -/
theorem IsWalkPairFree.induce_outNeighborSet_hasUniqueTerminalWalk {D : _root_.Digraph V} {k : ℕ}
    (h : IsWalkPairFree D (k + 1)) (v₀ : V) :
    HasUniqueTerminalWalk (D.induce (D.outNeighborSet v₀)) k := by
  intro u₁ u₂ v p₁ p₂ hp₁ hp₂
  let f := Copy.induce D (D.outNeighborSet v₀)
  have hu₁ : D.Adj v₀ (f.toHom u₁) := mem_outNeighborSet_iff.mp u₁.2
  have hu₂ : D.Adj v₀ (f.toHom u₂) := mem_outNeighborSet_iff.mp u₂.2
  let P₁ : TauCeti.ArrowWalk D.AdjHom v₀ (f.toHom v) :=
    prependArrow ⟨hu₁⟩ (f.toHom.mapArrowWalk p₁)
  let P₂ : TauCeti.ArrowWalk D.AdjHom v₀ (f.toHom v) :=
    prependArrow ⟨hu₂⟩ (f.toHom.mapArrowWalk p₂)
  have hlen₁ : P₁.length = k + 1 := by
    rw [length_prependArrow, Hom.length_mapArrowWalk, hp₁]
  have hlen₂ : P₂.length = k + 1 := by
    rw [length_prependArrow, Hom.length_mapArrowWalk, hp₂]
  have hv := congrArg TauCeti.ArrowWalk.vertices (h P₁ P₂ hlen₁ hlen₂)
  simp only [P₁, P₂, vertices_prependArrow, Hom.vertices_mapArrowWalk, List.cons.injEq,
    true_and] at hv
  exact (List.map_injective_iff.mpr Subtype.val_injective) hv

end UniqueTerminalWalk

section ExtremalWalkFree
variable {V W : Type*}

private def isoPushforwardEquiv {D : _root_.Digraph V} (e : V ≃ W) :
    D.Iso ⟨fun x y ↦ D.Adj (e.symm x) (e.symm y)⟩ where
  toEquiv := e
  map_rel_iff' := by intro a b; simp

private def isoPullbackEquiv {D : _root_.Digraph W} (e : V ≃ W) :
    (⟨fun x y ↦ D.Adj (e x) (e y)⟩ : _root_.Digraph V).Iso D where
  toEquiv := e
  map_rel_iff' := .rfl

/-- The Turán-type extremal arc count for `IsWalkPairFree · k`: the maximum number of arcs in a
digraph on `n` vertices with at most one walk of length `k` between any two vertices. -/
noncomputable def extremalWalkFreeSize (n k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun D : _root_.Digraph (Fin n) ↦ IsWalkPairFree D k).sup
    _root_.Digraph.arcCount

/-- Every digraph on `V` satisfying `IsWalkPairFree · k` has at most
`extremalWalkFreeSize (Fintype.card V) k` arcs. -/
theorem arcCount_le_extremalWalkFreeSize [Fintype V] {D : _root_.Digraph V} {k : ℕ}
    (hD : IsWalkPairFree D k) :
    D.arcCount ≤ extremalWalkFreeSize (Fintype.card V) k := by
  classical
  let φ := isoPushforwardEquiv (D := D) (Fintype.equivFin V)
  let D' : _root_.Digraph (Fin (Fintype.card V)) :=
    ⟨fun x y ↦ D.Adj ((Fintype.equivFin V).symm x) ((Fintype.equivFin V).symm y)⟩
  rw [← φ.arcCount_eq]
  unfold extremalWalkFreeSize
  exact Finset.le_sup (f := _root_.Digraph.arcCount)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ D', (Iso.isWalkPairFree_iff φ k).mp hD⟩)

/-- A witness `D : _root_.Digraph (Fin n)` satisfying `IsWalkPairFree D k` with at least `m` arcs
yields `m ≤ extremalWalkFreeSize n k`. -/
theorem le_extremalWalkFreeSize_of_exists {n k m : ℕ}
    (h : ∃ D : _root_.Digraph (Fin n), IsWalkPairFree D k ∧ m ≤ D.arcCount) :
    m ≤ extremalWalkFreeSize n k := by
  obtain ⟨D, hD, hm⟩ := h
  simpa using hm.trans (arcCount_le_extremalWalkFreeSize hD)

/-- For all `n` and `k`, there exists a digraph on `Fin n` satisfying `IsWalkPairFree · k` and
attaining `extremalWalkFreeSize n k` arcs. -/
theorem exists_isWalkPairFree_arcCount_eq_extremalWalkFreeSize (n k : ℕ) :
    ∃ D : _root_.Digraph (Fin n),
      IsWalkPairFree D k ∧ D.arcCount = extremalWalkFreeSize n k := by
  classical
  let S : Finset (_root_.Digraph (Fin n)) := Finset.univ.filter fun D ↦ IsWalkPairFree D k
  have hne : S.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isWalkPairFree_bot⟩⟩
  obtain ⟨D, hDS, hsup⟩ := S.exists_mem_eq_sup hne _root_.Digraph.arcCount
  exact ⟨D, (Finset.mem_filter.mp hDS).2, by unfold extremalWalkFreeSize; exact hsup.symm⟩

/-- Upper-bound characterization of `extremalWalkFreeSize n k`. -/
theorem extremalWalkFreeSize_le_iff {n k m : ℕ} :
    extremalWalkFreeSize n k ≤ m ↔
      ∀ D : _root_.Digraph (Fin n), IsWalkPairFree D k → D.arcCount ≤ m := by
  classical
  unfold extremalWalkFreeSize
  rw [Finset.sup_le_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The extremal set of digraphs on `V` satisfying `IsWalkPairFree · k` and attaining
`extremalWalkFreeSize (Fintype.card V) k` arcs. -/
@[expose] def extremalWalkFreeSet (V : Type*) [Fintype V] (k : ℕ) : Set (_root_.Digraph V) :=
  {D : _root_.Digraph V |
    IsWalkPairFree D k ∧ D.arcCount = extremalWalkFreeSize (Fintype.card V) k}

/-- Membership characterization for `PaperLib.Digraph.extremalWalkFreeSet`. -/
@[grind =]
theorem mem_extremalWalkFreeSet_iff [Fintype V] {D : _root_.Digraph V} {k : ℕ} :
    D ∈ extremalWalkFreeSet V k ↔
      IsWalkPairFree D k ∧ D.arcCount = extremalWalkFreeSize (Fintype.card V) k := .rfl

/-- Extremality characterization of `extremalWalkFreeSet V k` via pairwise arc-count domination
over all digraphs on `V` satisfying `IsWalkPairFree · k`. -/
theorem mem_extremalWalkFreeSet_iff_forall_le [Fintype V] {D : _root_.Digraph V} {k : ℕ} :
    D ∈ extremalWalkFreeSet V k ↔
      IsWalkPairFree D k ∧
        ∀ E : _root_.Digraph V, IsWalkPairFree E k → E.arcCount ≤ D.arcCount := by
  rw [mem_extremalWalkFreeSet_iff]
  refine and_congr_right fun hD ↦ ⟨fun hc E hE ↦ hc ▸ arcCount_le_extremalWalkFreeSize hE, ?_⟩
  intro hmax
  refine le_antisymm (arcCount_le_extremalWalkFreeSize hD) ?_
  obtain ⟨E₀, hE₀, hc⟩ := exists_isWalkPairFree_arcCount_eq_extremalWalkFreeSize (Fintype.card V) k
  let φ := isoPullbackEquiv (D := E₀) (Fintype.equivFin V)
  let E : _root_.Digraph V := ⟨fun x y ↦ E₀.Adj (Fintype.equivFin V x) (Fintype.equivFin V y)⟩
  have hE : IsWalkPairFree E k := (Iso.isWalkPairFree_iff φ k).mpr hE₀
  have hEc : E.arcCount = extremalWalkFreeSize (Fintype.card V) k := by
    rw [← hc]
    exact φ.arcCount_eq.symm
  exact hEc ▸ hmax E hE

/-- Connection between `PaperLib.Digraph.extremalWalkFreeSet` and `Digraph.IsExtremal`. -/
theorem mem_extremalWalkFreeSet_iff_isExtremal [Fintype V] {D : _root_.Digraph V} {k : ℕ} :
    D ∈ extremalWalkFreeSet V k ↔ D.IsExtremal (fun E ↦ IsWalkPairFree E k) := by
  rw [mem_extremalWalkFreeSet_iff_forall_le, isExtremal_iff]

/-- Digraph isomorphisms preserve and reflect membership in `extremalWalkFreeSet`. -/
theorem Iso.mem_extremalWalkFreeSet_iff [Fintype V] [Fintype W] {D₁ : _root_.Digraph V}
    {D₂ : _root_.Digraph W} (φ : D₁.Iso D₂) (k : ℕ) :
    D₁ ∈ extremalWalkFreeSet V k ↔ D₂ ∈ extremalWalkFreeSet W k := by
  rw [PaperLib.Digraph.mem_extremalWalkFreeSet_iff,
    PaperLib.Digraph.mem_extremalWalkFreeSet_iff,
    Iso.isWalkPairFree_iff φ k, φ.arcCount_eq, Fintype.card_congr φ.toEquiv]

/-- For every finite vertex type `V` and every `k`, `extremalWalkFreeSet V k` is nonempty. -/
theorem exists_mem_extremalWalkFreeSet (V : Type*) [Fintype V] (k : ℕ) :
    ∃ D : _root_.Digraph V, D ∈ extremalWalkFreeSet V k := by
  obtain ⟨D₀, hD₀, hc⟩ := exists_isWalkPairFree_arcCount_eq_extremalWalkFreeSize (Fintype.card V) k
  let φ := isoPullbackEquiv (D := D₀) (Fintype.equivFin V)
  let D : _root_.Digraph V := ⟨fun x y ↦ D₀.Adj (Fintype.equivFin V x) (Fintype.equivFin V y)⟩
  exact ⟨D, (Iso.isWalkPairFree_iff φ k).mpr hD₀, by rw [← hc]; exact φ.arcCount_eq.symm⟩

end ExtremalWalkFree

section Blowups
variable {V : Type*}

/-- The complete directed bipartite blow-up `B(V₁, V₂)` with arcs `x → y` whenever `x ∈ V₁` and
`y ∈ V₂`. -/
@[expose] def bipartiteBlowup (V₁ V₂ : Finset V) : _root_.Digraph V where
  Adj x y := x ∈ V₁ ∧ y ∈ V₂

/-- Adjacency characterization for `PaperLib.Digraph.bipartiteBlowup`. -/
@[simp, grind =]
theorem bipartiteBlowup_adj (V₁ V₂ : Finset V) (x y : V) :
    (bipartiteBlowup V₁ V₂).Adj x y ↔ x ∈ V₁ ∧ y ∈ V₂ := .rfl

/-- The number of arcs in `bipartiteBlowup V₁ V₂` is `V₁.card * V₂.card`. -/
theorem arcCount_bipartiteBlowup [Fintype V] (V₁ V₂ : Finset V) :
    (bipartiteBlowup V₁ V₂).arcCount = V₁.card * V₂.card := by
  classical
  rw [arcCount_eq_card_filter]
  have hset : Finset.univ.filter (fun p : V × V ↦ (bipartiteBlowup V₁ V₂).Adj p.1 p.2) =
      V₁ ×ˢ V₂ := by ext ⟨x, y⟩; simp
  rw [hset, Finset.card_product]

/-- If `V₁` and `V₂` are disjoint, then `bipartiteBlowup V₁ V₂` is loopless. -/
theorem isLoopless_bipartiteBlowup_of_disjoint {V₁ V₂ : Finset V} (h : Disjoint V₁ V₂) :
    (bipartiteBlowup V₁ V₂).IsLoopless :=
  fun _ ⟨hv₁, hv₂⟩ ↦ Finset.disjoint_left.mp h hv₁ hv₂

/-- When `V₁` and `V₂` partition `V`, `bipartiteBlowup V₁ V₂` is isomorphic to the canonical
vertex blow-up `(directedPathFin 2).blowUp s` with multiplicities `V₁.card` and `V₂.card`. -/
noncomputable def bipartiteBlowupIsoBlowUp [DecidableEq V] {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (hcov : ∀ x : V, x ∈ V₁ ∨ x ∈ V₂) :
    (bipartiteBlowup V₁ V₂).Iso
      ((directedPathFin 2).blowUp (fun i : Fin 2 ↦ if i = 0 then V₁.card else V₂.card)) := by
  let e₁ : V₁ ≃ Fin V₁.card := V₁.equivFin
  let e₂ : V₂ ≃ Fin V₂.card := V₂.equivFin
  refine
    { toFun := fun x ↦
        if hx₁ : x ∈ V₁ then ⟨0, e₁ ⟨x, hx₁⟩⟩
        else ⟨1, e₂ ⟨x, (hcov x).resolve_left hx₁⟩⟩
      invFun := fun p ↦ match p with
        | ⟨0, k⟩ => (e₁.symm k).1
        | ⟨1, k⟩ => (e₂.symm k).1
      left_inv := fun x ↦ by
        by_cases hx₁ : x ∈ V₁ <;> simp [hx₁]
      right_inv := fun p ↦ by
        rcases p with ⟨i, k⟩
        fin_cases i
        · dsimp only
          have hk : (e₁.symm k).1 ∈ V₁ := (e₁.symm k).2
          simp [hk]
        · dsimp only
          have hk₂ : (e₂.symm k).1 ∈ V₂ := (e₂.symm k).2
          have hk₁ : (e₂.symm k).1 ∉ V₁ := Finset.disjoint_right.mp hdisj hk₂
          simp [hk₁]
      map_rel_iff' := by
        intro x y
        by_cases hx₁ : x ∈ V₁ <;> by_cases hy₁ : y ∈ V₁
        · have hy₂ : y ∉ V₂ := Finset.disjoint_left.mp hdisj hy₁
          simp [hx₁, hy₁, hy₂, directedPathFin_adj]
        · have hy₂ : y ∈ V₂ := (hcov y).resolve_left hy₁
          simp [hx₁, hy₁, hy₂, directedPathFin_adj]
        · simp [hx₁, hy₁, directedPathFin_adj]
        · simp [hx₁, hy₁, directedPathFin_adj] }

/-- The blow-up `T(V₁, V₂, V₃)` of the transitive tournament on 3 vertices, with arcs from `V₁` to
`V₂`, `V₁` to `V₃`, and `V₂` to `V₃`. -/
@[expose] def transitiveTripartiteBlowup (V₁ V₂ V₃ : Finset V) : _root_.Digraph V where
  Adj x y := (x ∈ V₁ ∧ y ∈ V₂) ∨ (x ∈ V₁ ∧ y ∈ V₃) ∨ (x ∈ V₂ ∧ y ∈ V₃)

/-- Adjacency characterization for `PaperLib.Digraph.transitiveTripartiteBlowup`. -/
@[simp, grind =]
theorem transitiveTripartiteBlowup_adj (V₁ V₂ V₃ : Finset V) (x y : V) :
    (transitiveTripartiteBlowup V₁ V₂ V₃).Adj x y ↔
      (x ∈ V₁ ∧ y ∈ V₂) ∨ (x ∈ V₁ ∧ y ∈ V₃) ∨ (x ∈ V₂ ∧ y ∈ V₃) := .rfl

/-- For disjoint `V₁, V₂` and `V₂, V₃`, the arc count of `transitiveTripartiteBlowup V₁ V₂ V₃`
is `V₁.card * V₂.card + V₁.card * V₃.card + V₂.card * V₃.card`. -/
theorem arcCount_transitiveTripartiteBlowup [Fintype V] {V₁ V₂ V₃ : Finset V}
    (h₁₂ : Disjoint V₁ V₂) (h₂₃ : Disjoint V₂ V₃) :
    (transitiveTripartiteBlowup V₁ V₂ V₃).arcCount =
      V₁.card * V₂.card + V₁.card * V₃.card + V₂.card * V₃.card := by
  have heq : transitiveTripartiteBlowup V₁ V₂ V₃ =
      (bipartiteBlowup V₁ V₂ ⊔ bipartiteBlowup V₁ V₃) ⊔ bipartiteBlowup V₂ V₃ := by
    ext x y
    simp [or_assoc]
  have hd₁ : Disjoint (bipartiteBlowup V₁ V₂) (bipartiteBlowup V₁ V₃) := by
    rw [disjoint_iff]
    ext x y
    simp only [inf_adj, bipartiteBlowup_adj, bot_adj, iff_false]
    rintro ⟨⟨_, hy₂⟩, ⟨_, hy₃⟩⟩
    exact Finset.disjoint_left.mp h₂₃ hy₂ hy₃
  have hd₂ : Disjoint (bipartiteBlowup V₁ V₂ ⊔ bipartiteBlowup V₁ V₃) (bipartiteBlowup V₂ V₃) := by
    rw [disjoint_iff]
    ext x y
    simp only [inf_adj, sup_adj, bipartiteBlowup_adj, bot_adj, iff_false]
    rintro ⟨⟨hx₁, _⟩ | ⟨hx₁, _⟩, ⟨hx₂, _⟩⟩
    exacts [Finset.disjoint_left.mp h₁₂ hx₁ hx₂, Finset.disjoint_left.mp h₁₂ hx₁ hx₂]
  rw [heq, arcCount_sup_of_disjoint hd₂, arcCount_sup_of_disjoint hd₁,
    arcCount_bipartiteBlowup, arcCount_bipartiteBlowup, arcCount_bipartiteBlowup]

/-- If `V₁, V₂, V₃` are pairwise disjoint, then `transitiveTripartiteBlowup V₁ V₂ V₃` is loopless.
-/
theorem isLoopless_transitiveTripartiteBlowup {V₁ V₂ V₃ : Finset V}
    (h₁₂ : Disjoint V₁ V₂) (h₁₃ : Disjoint V₁ V₃) (h₂₃ : Disjoint V₂ V₃) :
    (transitiveTripartiteBlowup V₁ V₂ V₃).IsLoopless := by
  rintro v (⟨hv₁, hv₂⟩ | ⟨hv₁, hv₃⟩ | ⟨hv₂, hv₃⟩)
  exacts [Finset.disjoint_left.mp h₁₂ hv₁ hv₂, Finset.disjoint_left.mp h₁₃ hv₁ hv₃,
    Finset.disjoint_left.mp h₂₃ hv₂ hv₃]

/-- When `V₁, V₂, V₃` partition `V`, `transitiveTripartiteBlowup V₁ V₂ V₃` is isomorphic to the
canonical vertex blow-up `(transitiveTournament 3).blowUp s`. -/
noncomputable def transitiveTripartiteBlowupIsoBlowUp [DecidableEq V] {V₁ V₂ V₃ : Finset V}
    (h₁₂ : Disjoint V₁ V₂) (h₁₃ : Disjoint V₁ V₃) (h₂₃ : Disjoint V₂ V₃)
    (hcov : ∀ x : V, x ∈ V₁ ∨ x ∈ V₂ ∨ x ∈ V₃) :
    (transitiveTripartiteBlowup V₁ V₂ V₃).Iso
      ((transitiveTournament 3).blowUp ![V₁.card, V₂.card, V₃.card]) := by
  let toSig : V → Σ i : Fin 3, Fin (![V₁.card, V₂.card, V₃.card] i) := fun x ↦
    if hx₁ : x ∈ V₁ then ⟨0, V₁.equivFin ⟨x, hx₁⟩⟩
    else if hx₂ : x ∈ V₂ then ⟨1, V₂.equivFin ⟨x, hx₂⟩⟩
    else ⟨2, V₃.equivFin ⟨x, ((hcov x).resolve_left hx₁).resolve_left hx₂⟩⟩
  let ofSig : (Σ i : Fin 3, Fin (![V₁.card, V₂.card, V₃.card] i)) → V
    | ⟨0, k⟩ => (V₁.equivFin.symm k).1
    | ⟨1, k⟩ => (V₂.equivFin.symm k).1
    | ⟨2, k⟩ => (V₃.equivFin.symm k).1
  have hfst : ∀ x : V,
      (x ∈ V₁ ∧ (toSig x).1 = 0) ∨
        (x ∈ V₂ ∧ (toSig x).1 = 1) ∨
        (x ∈ V₃ ∧ (toSig x).1 = 2) := by
    intro x
    by_cases hx₁ : x ∈ V₁
    · exact .inl ⟨hx₁, by simp [toSig, hx₁]⟩
    · by_cases hx₂ : x ∈ V₂
      · exact .inr (.inl ⟨hx₂, by simp [toSig, hx₁, hx₂]⟩)
      · have hx₃ : x ∈ V₃ := ((hcov x).resolve_left hx₁).resolve_left hx₂
        exact .inr (.inr ⟨hx₃, by simp [toSig, hx₁, hx₂]⟩)
  refine
    { toFun := toSig
      invFun := ofSig
      left_inv := fun x ↦ by
        by_cases hx₁ : x ∈ V₁
        · simp [toSig, ofSig, hx₁]
        · by_cases hx₂ : x ∈ V₂
          · simp [toSig, ofSig, hx₁, hx₂]
          · simp [toSig, ofSig, hx₁, hx₂]
      right_inv := fun p ↦ by
        rcases p with ⟨i, k⟩
        rcases i with ⟨i, hi⟩
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · have hk₁ : (V₁.equivFin.symm k).1 ∈ V₁ := (V₁.equivFin.symm k).2
          have hto : toSig (V₁.equivFin.symm k).1 = ⟨0, V₁.equivFin (V₁.equivFin.symm k)⟩ := by
            simp [toSig, hk₁]
          rw [V₁.equivFin.apply_symm_apply k] at hto
          exact hto
        · have hk₂ : (V₂.equivFin.symm k).1 ∈ V₂ := (V₂.equivFin.symm k).2
          have hk₁ : (V₂.equivFin.symm k).1 ∉ V₁ := Finset.disjoint_right.mp h₁₂ hk₂
          have hto : toSig (V₂.equivFin.symm k).1 = ⟨1, V₂.equivFin (V₂.equivFin.symm k)⟩ := by
            simp [toSig, hk₁, hk₂]
          rw [V₂.equivFin.apply_symm_apply k] at hto
          exact hto
        · have hk₃ : (V₃.equivFin.symm k).1 ∈ V₃ := (V₃.equivFin.symm k).2
          have hk₁ : (V₃.equivFin.symm k).1 ∉ V₁ := Finset.disjoint_right.mp h₁₃ hk₃
          have hk₂ : (V₃.equivFin.symm k).1 ∉ V₂ := Finset.disjoint_right.mp h₂₃ hk₃
          have hto : toSig (V₃.equivFin.symm k).1 = ⟨2, V₃.equivFin (V₃.equivFin.symm k)⟩ := by
            simp [toSig, hk₁, hk₂]
          rw [V₃.equivFin.apply_symm_apply k] at hto
          exact hto
      map_rel_iff' := by
        intro x y
        change (toSig x).1 < (toSig y).1 ↔ (transitiveTripartiteBlowup V₁ V₂ V₃).Adj x y
        rw [transitiveTripartiteBlowup_adj]
        rcases hfst x with ⟨hx, hx0⟩ | ⟨hx, hx1⟩ | ⟨hx, hx2⟩ <;>
          rcases hfst y with ⟨hy, hy0⟩ | ⟨hy, hy1⟩ | ⟨hy, hy2⟩
        · rw [hx0, hy0]
          constructor <;> intro h
          · exact absurd h (by decide)
          · rcases h with ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨h2, _⟩
            · exact False.elim (Finset.disjoint_left.mp h₁₂ hy h2)
            · exact False.elim (Finset.disjoint_left.mp h₁₃ hy h3)
            · exact False.elim (Finset.disjoint_left.mp h₁₂ hx h2)
        · rw [hx0, hy1]
          exact ⟨fun _ ↦ .inl ⟨hx, hy⟩, fun _ ↦ by decide⟩
        · rw [hx0, hy2]
          exact ⟨fun _ ↦ .inr (.inl ⟨hx, hy⟩), fun _ ↦ by decide⟩
        · rw [hx1, hy0]
          constructor <;> intro h
          · exact absurd h (by decide)
          · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h3⟩
            · exact False.elim (Finset.disjoint_left.mp h₁₂ h1 hx)
            · exact False.elim (Finset.disjoint_left.mp h₁₂ h1 hx)
            · exact False.elim (Finset.disjoint_left.mp h₁₃ hy h3)
        · rw [hx1, hy1]
          constructor <;> intro h
          · exact absurd h (by decide)
          · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h3⟩
            · exact False.elim (Finset.disjoint_left.mp h₁₂ h1 hx)
            · exact False.elim (Finset.disjoint_left.mp h₁₂ h1 hx)
            · exact False.elim (Finset.disjoint_left.mp h₂₃ hy h3)
        · rw [hx1, hy2]
          exact ⟨fun _ ↦ .inr (.inr ⟨hx, hy⟩), fun _ ↦ by decide⟩
        · rw [hx2, hy0]
          constructor <;> intro h
          · exact absurd h (by decide)
          · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
            · exact False.elim (Finset.disjoint_left.mp h₁₃ h1 hx)
            · exact False.elim (Finset.disjoint_left.mp h₁₃ h1 hx)
            · exact False.elim (Finset.disjoint_left.mp h₂₃ h2 hx)
        · rw [hx2, hy1]
          constructor <;> intro h
          · exact absurd h (by decide)
          · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
            · exact False.elim (Finset.disjoint_left.mp h₁₃ h1 hx)
            · exact False.elim (Finset.disjoint_left.mp h₁₃ h1 hx)
            · exact False.elim (Finset.disjoint_left.mp h₂₃ h2 hx)
        · rw [hx2, hy2]
          constructor <;> intro h
          · exact absurd h (by decide)
          · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
            · exact False.elim (Finset.disjoint_left.mp h₁₃ h1 hx)
            · exact False.elim (Finset.disjoint_left.mp h₁₃ h1 hx)
            · exact False.elim (Finset.disjoint_left.mp h₂₃ h2 hx) }

end Blowups

section ExtremalBlowupFamilies
variable {V W : Type*}

private lemma disjoint_map_of_disjoint {A B : Finset V} (f : V ↪ W) (h : Disjoint A B) :
    Disjoint (A.map f) (B.map f) := Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦ by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hw₁
  obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp hw₂
  exact Finset.disjoint_left.mp h ha (f.injective hba ▸ hb)

private lemma card_filter_Ico_fin {n l r : ℕ} (hlr : l ≤ r) (hrn : r ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ l ≤ i.val ∧ i.val < r).card = r - l := by
  rw [← Finset.card_range (r - l)]
  refine Finset.card_bij (fun i _ ↦ i.val - l)
    (fun i hi ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega))
    (fun i₁ hi₁ i₂ hi₂ h ↦ Fin.ext (by
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      omega))
    (fun k hk ↦ ⟨⟨l + k, by have := Finset.mem_range.mp hk; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only
        have := Finset.mem_range.mp hk
        omega⟩, by simp⟩)

/-- `IsBipartiteBlowupPlusSourceArc V₁ V₂ D` holds when `(V₁, V₂)` partitions `V` and `D` is
obtained from `bipartiteBlowup V₁ V₂` by adding a single arc (possibly a loop) with both endpoints
in the source part `V₁`. -/
@[expose] def IsBipartiteBlowupPlusSourceArc (V₁ V₂ : Finset V) (D : _root_.Digraph V) : Prop :=
  Disjoint V₁ V₂ ∧ (∀ x : V, x ∈ V₁ ∨ x ∈ V₂) ∧
    ∃ u ∈ V₁, ∃ v ∈ V₁, D = (bipartiteBlowup V₁ V₂).insertArc u v

/-- Characterization of `PaperLib.Digraph.IsBipartiteBlowupPlusSourceArc`. -/
theorem isBipartiteBlowupPlusSourceArc_iff {V₁ V₂ : Finset V} {D : _root_.Digraph V} :
    IsBipartiteBlowupPlusSourceArc V₁ V₂ D ↔
      Disjoint V₁ V₂ ∧ (∀ x : V, x ∈ V₁ ∨ x ∈ V₂) ∧
        ∃ u ∈ V₁, ∃ v ∈ V₁, D = (bipartiteBlowup V₁ V₂).insertArc u v := .rfl

/-- Characterization of `PaperLib.Digraph.IsBipartiteBlowupPlusSourceArc` using
`V₁ ∪ V₂ = Finset.univ` on a finite decidable vertex type. -/
theorem isBipartiteBlowupPlusSourceArc_iff_union [Fintype V] [DecidableEq V] {V₁ V₂ : Finset V}
    {D : _root_.Digraph V} :
    IsBipartiteBlowupPlusSourceArc V₁ V₂ D ↔
      Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Finset.univ ∧
        ∃ u ∈ V₁, ∃ v ∈ V₁, D = (bipartiteBlowup V₁ V₂).insertArc u v := by
  rw [isBipartiteBlowupPlusSourceArc_iff]
  have huniv : (∀ x : V, x ∈ V₁ ∨ x ∈ V₂) ↔ V₁ ∪ V₂ = Finset.univ := by simp [Finset.ext_iff]
  simp only [huniv]

/-- Every `IsBipartiteBlowupPlusSourceArc V₁ V₂ D` on a finite vertex type has
`V₁.card * V₂.card + 1` arcs. -/
theorem IsBipartiteBlowupPlusSourceArc.arcCount_eq [Fintype V] {V₁ V₂ : Finset V}
    {D : _root_.Digraph V} (h : IsBipartiteBlowupPlusSourceArc V₁ V₂ D) :
    D.arcCount = V₁.card * V₂.card + 1 := by
  obtain ⟨hdisj, _, u, _, v, hv₁, rfl⟩ := isBipartiteBlowupPlusSourceArc_iff.mp h
  have hnot : ¬ (bipartiteBlowup V₁ V₂).Adj u v := fun ⟨_, hv₂⟩ ↦
    Finset.disjoint_left.mp hdisj hv₁ hv₂
  rw [arcCount_insertArc_of_not_adj hnot, arcCount_bipartiteBlowup]

/-- Every `IsBipartiteBlowupPlusSourceArc V₁ V₂ D` has unique terminal walks of length `2`. -/
theorem IsBipartiteBlowupPlusSourceArc.hasUniqueTerminalWalk_two {V₁ V₂ : Finset V}
    {D : _root_.Digraph V} (h : IsBipartiteBlowupPlusSourceArc V₁ V₂ D) :
    HasUniqueTerminalWalk D 2 := by
  obtain ⟨hdisj, _, u, _, v, _, rfl⟩ := isBipartiteBlowupPlusSourceArc_iff.mp h
  rw [hasUniqueTerminalWalk_two_iff_triple]
  have hstep : ∀ x y z : V,
      ((bipartiteBlowup V₁ V₂).insertArc u v).Adj x y →
      ((bipartiteBlowup V₁ V₂).insertArc u v).Adj y z →
      x = u ∧ y = v := by
    intro x y z hxy hyz
    simp only [insertArc_adj, bipartiteBlowup_adj] at hxy hyz
    have hy₁ : y ∈ V₁ := by
      rcases hyz with ⟨hy, _⟩ | ⟨rfl, _⟩
      · exact hy
      · assumption
    rcases hxy with ⟨_, hy₂⟩ | hxy
    · exact False.elim (Finset.disjoint_left.mp hdisj hy₁ hy₂)
    · exact hxy
  intro x₁ x₂ y₁ y₂ z hx₁y₁ hy₁z hx₂y₂ hy₂z
  obtain ⟨rfl, rfl⟩ := hstep x₁ y₁ z hx₁y₁ hy₁z
  obtain ⟨rfl, rfl⟩ := hstep x₂ y₂ z hx₂y₂ hy₂z
  exact ⟨rfl, rfl⟩

/-- Transporting `IsBipartiteBlowupPlusSourceArc` along a digraph isomorphism `φ : D₁.Iso D₂`. -/
theorem Iso.isBipartiteBlowupPlusSourceArc_transport {D₁ : _root_.Digraph V}
    {D₂ : _root_.Digraph W} (φ : D₁.Iso D₂) {V₁ V₂ : Finset V}
    (h : IsBipartiteBlowupPlusSourceArc V₁ V₂ D₁) :
    IsBipartiteBlowupPlusSourceArc
      (V₁.map φ.toEquiv.toEmbedding) (V₂.map φ.toEquiv.toEmbedding) D₂ := by
  obtain ⟨hdisj, hcov, u, hu, v, hv, rfl⟩ := isBipartiteBlowupPlusSourceArc_iff.mp h
  refine ⟨disjoint_map_of_disjoint _ hdisj, fun w ↦ ?_,
    φ u, Finset.mem_map_of_mem _ hu, φ v, Finset.mem_map_of_mem _ hv, ?_⟩
  · obtain ⟨a, rfl⟩ := φ.surjective w
    exact (hcov a).elim (fun ha ↦ .inl (Finset.mem_map_of_mem _ ha))
      (fun ha ↦ .inr (Finset.mem_map_of_mem _ ha))
  · ext x y
    obtain ⟨a, rfl⟩ := φ.surjective x
    obtain ⟨b, rfl⟩ := φ.surjective y
    simp only [φ.map_rel_iff, insertArc_adj, bipartiteBlowup_adj, Finset.mem_map,
      Function.Embedding.coeFn_mk, RelIso.coe_fn_toEquiv, φ.injective.eq_iff, exists_eq_right]

/-- The family of balanced bipartite blow-ups with one added source-part arc on a finite vertex
type `V`, where `{|V₁|, |V₂|} = {⌊|V|/2⌋, ⌈|V|/2⌉}`. -/
@[expose] def balancedBipartiteBlowupPlusSourceArcSet (V : Type*) [Fintype V] :
    Set (_root_.Digraph V) :=
  {D | ∃ V₁ V₂ : Finset V,
    ({V₁.card, V₂.card} : Set ℕ) = {Fintype.card V / 2, (Fintype.card V + 1) / 2} ∧
      IsBipartiteBlowupPlusSourceArc V₁ V₂ D}

/-- Membership characterization for
`PaperLib.Digraph.balancedBipartiteBlowupPlusSourceArcSet`. -/
@[grind =]
theorem mem_balancedBipartiteBlowupPlusSourceArcSet_iff [Fintype V] {D : _root_.Digraph V} :
    D ∈ balancedBipartiteBlowupPlusSourceArcSet V ↔
      ∃ V₁ V₂ : Finset V,
        ({V₁.card, V₂.card} : Set ℕ) = {Fintype.card V / 2, (Fintype.card V + 1) / 2} ∧
          IsBipartiteBlowupPlusSourceArc V₁ V₂ D := .rfl

/-- A digraph belongs to `balancedBipartiteBlowupPlusSourceArcSet V` if and only if it is
isomorphic to some balanced `IsBipartiteBlowupPlusSourceArc V₁ V₂ H` on `V`. -/
theorem mem_balancedBipartiteBlowupPlusSourceArcSet_iff_exists_iso [Fintype V]
    {D : _root_.Digraph V} :
    D ∈ balancedBipartiteBlowupPlusSourceArcSet V ↔
      ∃ (V₁ V₂ : Finset V) (H : _root_.Digraph V),
        ({V₁.card, V₂.card} : Set ℕ) = {Fintype.card V / 2, (Fintype.card V + 1) / 2} ∧
        IsBipartiteBlowupPlusSourceArc V₁ V₂ H ∧ Nonempty (D.Iso H) := by
  constructor
  · intro h
    obtain ⟨V₁, V₂, hcard, hH⟩ := mem_balancedBipartiteBlowupPlusSourceArcSet_iff.mp h
    exact ⟨V₁, V₂, D, hcard, hH, ⟨RelIso.refl D.Adj⟩⟩
  · rintro ⟨V₁, V₂, H, hcard, hH, ⟨φ⟩⟩
    refine mem_balancedBipartiteBlowupPlusSourceArcSet_iff.mpr
      ⟨V₁.map φ.symm.toEquiv.toEmbedding, V₂.map φ.symm.toEquiv.toEmbedding, ?_,
        Iso.isBipartiteBlowupPlusSourceArc_transport φ.symm hH⟩
    simpa [Finset.card_map] using hcard

/-- Digraph isomorphisms preserve and reflect membership in
`balancedBipartiteBlowupPlusSourceArcSet`. -/
theorem Iso.mem_balancedBipartiteBlowupPlusSourceArcSet_iff [Fintype V] [Fintype W]
    {D₁ : _root_.Digraph V} {D₂ : _root_.Digraph W} (φ : D₁.Iso D₂) :
    D₁ ∈ balancedBipartiteBlowupPlusSourceArcSet V ↔
      D₂ ∈ balancedBipartiteBlowupPlusSourceArcSet W := by
  constructor
  · intro h
    obtain ⟨V₁, V₂, hcard, hH⟩ :=
      PaperLib.Digraph.mem_balancedBipartiteBlowupPlusSourceArcSet_iff.mp h
    refine PaperLib.Digraph.mem_balancedBipartiteBlowupPlusSourceArcSet_iff.mpr
      ⟨V₁.map φ.toEquiv.toEmbedding, V₂.map φ.toEquiv.toEmbedding, ?_,
        Iso.isBipartiteBlowupPlusSourceArc_transport φ hH⟩
    simpa [Finset.card_map, Fintype.card_congr φ.toEquiv] using hcard
  · intro h
    obtain ⟨W₁, W₂, hcard, hH⟩ :=
      PaperLib.Digraph.mem_balancedBipartiteBlowupPlusSourceArcSet_iff.mp h
    refine PaperLib.Digraph.mem_balancedBipartiteBlowupPlusSourceArcSet_iff.mpr
      ⟨W₁.map φ.symm.toEquiv.toEmbedding, W₂.map φ.symm.toEquiv.toEmbedding, ?_,
        Iso.isBipartiteBlowupPlusSourceArc_transport φ.symm hH⟩
    simpa [Finset.card_map, Fintype.card_congr φ.toEquiv] using hcard

/-- Every digraph in `balancedBipartiteBlowupPlusSourceArcSet V` has unique terminal walks of
length `2`. -/
theorem hasUniqueTerminalWalk_two_of_mem_balancedBipartiteBlowupPlusSourceArcSet [Fintype V]
    {D : _root_.Digraph V} (hD : D ∈ balancedBipartiteBlowupPlusSourceArcSet V) :
    HasUniqueTerminalWalk D 2 := by
  obtain ⟨_, _, _, hH⟩ := mem_balancedBipartiteBlowupPlusSourceArcSet_iff.mp hD
  exact hH.hasUniqueTerminalWalk_two

private lemma bipartite_card_sum_eq [Fintype V] {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂)
    (hcov : ∀ x : V, x ∈ V₁ ∨ x ∈ V₂) : V₁.card + V₂.card = Fintype.card V := by
  classical
  have huniv : V₁ ∪ V₂ = Finset.univ := by ext x; simp [Finset.mem_union, hcov x]
  rw [← Finset.card_univ, ← huniv, Finset.card_union_of_disjoint hdisj]

private lemma bipartite_mul_eq {n a b : ℕ} (hsum : a + b = n)
    (hset : ({a, b} : Set ℕ) = {n / 2, (n + 1) / 2}) : a * b = n ^ 2 / 4 := by
  have ha : a = n / 2 ∨ a = (n + 1) / 2 := by
    have hmem : a ∈ ({n / 2, (n + 1) / 2} : Set ℕ) := hset ▸ Set.mem_insert a {b}
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
  have hb : b = n / 2 ∨ b = (n + 1) / 2 := by
    have hmem : b ∈ ({n / 2, (n + 1) / 2} : Set ℕ) :=
      hset ▸ Set.mem_insert_of_mem a (Set.mem_singleton b)
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
  let q := n / 2
  have hqr : n = 2 * q + n % 2 := (Nat.div_add_mod n 2).symm
  rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with hr | hr
  · have haq : a = q := by omega
    have hbq : b = q := by omega
    subst haq hbq
    rw [hqr, hr, add_zero, show (2 * q) ^ 2 = 4 * (q * q) by ring,
      Nat.mul_div_right _ (by decide)]
  · have hq0 : n / 2 = q := rfl
    have hq1 : (n + 1) / 2 = q + 1 := by omega
    have hdiv : n ^ 2 / 4 = q * (q + 1) := by
      rw [hqr, hr, show (2 * q + 1) ^ 2 = 4 * (q * (q + 1)) + 1 by ring]
      omega
    rw [hdiv]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      simp only [hq0, hq1] at ha hb <;> subst ha hb <;> (try omega); ring

/-- Every digraph in `balancedBipartiteBlowupPlusSourceArcSet V` has `(Fintype.card V) ^ 2 / 4 + 1`
arcs. -/
theorem arcCount_of_mem_balancedBipartiteBlowupPlusSourceArcSet [Fintype V] {D : _root_.Digraph V}
    (hD : D ∈ balancedBipartiteBlowupPlusSourceArcSet V) :
    D.arcCount = Fintype.card V ^ 2 / 4 + 1 := by
  obtain ⟨V₁, V₂, hcard, hH⟩ := mem_balancedBipartiteBlowupPlusSourceArcSet_iff.mp hD
  obtain ⟨hdisj, hcov, _⟩ := isBipartiteBlowupPlusSourceArc_iff.mp hH
  rw [hH.arcCount_eq, bipartite_mul_eq (bipartite_card_sum_eq hdisj hcov) hcard]

private lemma exists_balanced_bipartite_finset (V : Type*) [Fintype V] :
    ∃ V₁ V₂ : Finset V,
      Disjoint V₁ V₂ ∧ (∀ x : V, x ∈ V₁ ∨ x ∈ V₂) ∧
      V₁.card = (Fintype.card V + 1) / 2 ∧ V₂.card = Fintype.card V / 2 := by
  let n := Fintype.card V
  let e := Fintype.equivFin V
  let a := (n + 1) / 2
  let S₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < a
  let S₂ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ a ≤ i.val ∧ i.val < n
  have hS₁ : S₁.card = a := by rw [card_filter_Ico_fin (Nat.zero_le a) (by omega), Nat.sub_zero]
  have hS₂ : S₂.card = n / 2 := by
    rw [card_filter_Ico_fin (by omega : a ≤ n) le_rfl]
    omega
  refine ⟨S₁.map e.symm.toEmbedding, S₂.map e.symm.toEmbedding,
    disjoint_map_of_disjoint _ (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega),
    fun x ↦ ?_, by rw [Finset.card_map, hS₁], by rw [Finset.card_map, hS₂]⟩
  rcases (by omega : (0 ≤ (e x).val ∧ (e x).val < a) ∨ (a ≤ (e x).val ∧ (e x).val < n)) with
      h | h
  · exact .inl (Finset.mem_map.mpr ⟨e x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
      e.symm_apply_apply x⟩)
  · exact .inr (Finset.mem_map.mpr ⟨e x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
      e.symm_apply_apply x⟩)

/-- A finite vertex type `V` admits a loopless digraph in
`balancedBipartiteBlowupPlusSourceArcSet V` if and only if `3 ≤ Fintype.card V`. -/
theorem exists_isLoopless_mem_balancedBipartiteBlowupPlusSourceArcSet_iff [Fintype V] :
    (∃ D ∈ balancedBipartiteBlowupPlusSourceArcSet V, D.IsLoopless) ↔ 3 ≤ Fintype.card V := by
  constructor
  · rintro ⟨D, hD, hloop⟩
    obtain ⟨V₁, V₂, hcard, hH⟩ := mem_balancedBipartiteBlowupPlusSourceArcSet_iff.mp hD
    obtain ⟨_, _, u, hu, v, hv, rfl⟩ := isBipartiteBlowupPlusSourceArc_iff.mp hH
    by_contra hlt
    have hle : Fintype.card V ≤ 2 := by omega
    have hmem : V₁.card ∈ ({Fintype.card V / 2, (Fintype.card V + 1) / 2} : Set ℕ) :=
      hcard ▸ Set.mem_insert V₁.card {V₂.card}
    have hcard₁ : V₁.card ≤ 1 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      omega
    obtain rfl := Finset.card_le_one.mp hcard₁ u hu v hv
    exact hloop u ((insertArc_adj _ _ _ _ _).mpr (.inr ⟨rfl, rfl⟩))
  · intro hn
    obtain ⟨V₁, V₂, hdisj, hcov, hc₁, hc₂⟩ := exists_balanced_bipartite_finset V
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by rw [hc₁]; omega : 1 < V₁.card)
    let D : _root_.Digraph V := (bipartiteBlowup V₁ V₂).insertArc u v
    have hH : IsBipartiteBlowupPlusSourceArc V₁ V₂ D := ⟨hdisj, hcov, u, hu, v, hv, rfl⟩
    have hcard : ({V₁.card, V₂.card} : Set ℕ) = {Fintype.card V / 2, (Fintype.card V + 1) / 2} := by
      rw [hc₁, hc₂, Set.pair_comm]
    refine ⟨D, mem_balancedBipartiteBlowupPlusSourceArcSet_iff.mpr ⟨V₁, V₂, hcard, hH⟩,
      fun x hx ↦ ?_⟩
    simp only [D, insertArc_adj] at hx
    rcases hx with hx | ⟨rfl, hxu⟩
    · exact isLoopless_bipartiteBlowup_of_disjoint hdisj x hx
    · exact huv hxu

/-- The extremal family of balanced transitive tripartite blow-ups with one added middle-part arc
on `V`: digraphs obtained from a balanced blow-up `transitiveTripartiteBlowup V₁ V₂ V₃`
(`|Vᵢ| ∈ {⌊|V|/3⌋, ⌈|V|/3⌉}`) by inserting a single arc (possibly a loop) with both endpoints in
the middle part `V₂`. -/
@[expose] def balancedTripartiteBlowupPlusMiddleArcSet (V : Type*) [Fintype V] :
    Set (_root_.Digraph V) :=
  {D | ∃ (V₁ V₂ V₃ : Finset V) (u v : V),
    Disjoint V₁ V₂ ∧ Disjoint V₁ V₃ ∧ Disjoint V₂ V₃ ∧
    (∀ x : V, x ∈ V₁ ∨ x ∈ V₂ ∨ x ∈ V₃) ∧
    (V₁.card = Fintype.card V / 3 ∨ V₁.card = (Fintype.card V + 2) / 3) ∧
    (V₂.card = Fintype.card V / 3 ∨ V₂.card = (Fintype.card V + 2) / 3) ∧
    (V₃.card = Fintype.card V / 3 ∨ V₃.card = (Fintype.card V + 2) / 3) ∧
    u ∈ V₂ ∧ v ∈ V₂ ∧ D = (transitiveTripartiteBlowup V₁ V₂ V₃).insertArc u v}

/-- Membership characterization for `PaperLib.Digraph.balancedTripartiteBlowupPlusMiddleArcSet`
without requiring `[DecidableEq V]`. -/
@[grind =]
theorem mem_balancedTripartiteBlowupPlusMiddleArcSet_iff [Fintype V] {D : _root_.Digraph V} :
    D ∈ balancedTripartiteBlowupPlusMiddleArcSet V ↔
      ∃ (V₁ V₂ V₃ : Finset V) (u v : V),
        Disjoint V₁ V₂ ∧ Disjoint V₁ V₃ ∧ Disjoint V₂ V₃ ∧
        (∀ x : V, x ∈ V₁ ∨ x ∈ V₂ ∨ x ∈ V₃) ∧
        (V₁.card = Fintype.card V / 3 ∨ V₁.card = (Fintype.card V + 2) / 3) ∧
        (V₂.card = Fintype.card V / 3 ∨ V₂.card = (Fintype.card V + 2) / 3) ∧
        (V₃.card = Fintype.card V / 3 ∨ V₃.card = (Fintype.card V + 2) / 3) ∧
        u ∈ V₂ ∧ v ∈ V₂ ∧ D = (transitiveTripartiteBlowup V₁ V₂ V₃).insertArc u v := .rfl

/-- Membership characterization for `PaperLib.Digraph.balancedTripartiteBlowupPlusMiddleArcSet`
using `V₁ ∪ V₂ ∪ V₃ = Finset.univ`. -/
theorem mem_balancedTripartiteBlowupPlusMiddleArcSet_iff_union [Fintype V] [DecidableEq V]
    {D : _root_.Digraph V} :
    D ∈ balancedTripartiteBlowupPlusMiddleArcSet V ↔
      ∃ (V₁ V₂ V₃ : Finset V) (u v : V),
        Disjoint V₁ V₂ ∧ Disjoint V₁ V₃ ∧ Disjoint V₂ V₃ ∧ V₁ ∪ V₂ ∪ V₃ = Finset.univ ∧
        (V₁.card = Fintype.card V / 3 ∨ V₁.card = (Fintype.card V + 2) / 3) ∧
        (V₂.card = Fintype.card V / 3 ∨ V₂.card = (Fintype.card V + 2) / 3) ∧
        (V₃.card = Fintype.card V / 3 ∨ V₃.card = (Fintype.card V + 2) / 3) ∧
        u ∈ V₂ ∧ v ∈ V₂ ∧ D = (transitiveTripartiteBlowup V₁ V₂ V₃).insertArc u v := by
  rw [mem_balancedTripartiteBlowupPlusMiddleArcSet_iff]
  have huniv : ∀ V₁ V₂ V₃ : Finset V,
      (∀ x : V, x ∈ V₁ ∨ x ∈ V₂ ∨ x ∈ V₃) ↔ V₁ ∪ V₂ ∪ V₃ = Finset.univ := fun V₁ V₂ V₃ ↦ by
    simp [Finset.ext_iff]
  simp only [huniv]

private lemma mem_balancedTripartiteBlowupPlusMiddleArcSet_of_iso [Fintype V] [Fintype W]
    {D₁ : _root_.Digraph V} {D₂ : _root_.Digraph W} (φ : D₁.Iso D₂)
    (hD₁ : D₁ ∈ balancedTripartiteBlowupPlusMiddleArcSet V) :
    D₂ ∈ balancedTripartiteBlowupPlusMiddleArcSet W := by
  obtain ⟨V₁, V₂, V₃, u, v, h₁₂, h₁₃, h₂₃, hcov, hc₁, hc₂, hc₃, hu, hv, rfl⟩ :=
    mem_balancedTripartiteBlowupPlusMiddleArcSet_iff.mp hD₁
  refine mem_balancedTripartiteBlowupPlusMiddleArcSet_iff.mpr
    ⟨V₁.map φ.toEquiv.toEmbedding, V₂.map φ.toEquiv.toEmbedding,
    V₃.map φ.toEquiv.toEmbedding, φ u, φ v,
    disjoint_map_of_disjoint _ h₁₂, disjoint_map_of_disjoint _ h₁₃,
    disjoint_map_of_disjoint _ h₂₃, fun w ↦ ?_, ?_, ?_, ?_,
    Finset.mem_map_of_mem _ hu, Finset.mem_map_of_mem _ hv, ?_⟩
  · obtain ⟨a, rfl⟩ := φ.surjective w
    rcases hcov a with ha | ha | ha
    · exact .inl (Finset.mem_map_of_mem _ ha)
    · exact .inr (.inl (Finset.mem_map_of_mem _ ha))
    · exact .inr (.inr (Finset.mem_map_of_mem _ ha))
  · simpa [Finset.card_map, Fintype.card_congr φ.toEquiv] using hc₁
  · simpa [Finset.card_map, Fintype.card_congr φ.toEquiv] using hc₂
  · simpa [Finset.card_map, Fintype.card_congr φ.toEquiv] using hc₃
  · ext x y
    obtain ⟨a, rfl⟩ := φ.surjective x
    obtain ⟨b, rfl⟩ := φ.surjective y
    simp only [φ.map_rel_iff, insertArc_adj, transitiveTripartiteBlowup_adj, Finset.mem_map,
      Function.Embedding.coeFn_mk, RelIso.coe_fn_toEquiv, φ.injective.eq_iff, exists_eq_right]

/-- Digraph isomorphisms preserve and reflect membership in
`balancedTripartiteBlowupPlusMiddleArcSet`. -/
theorem Iso.mem_balancedTripartiteBlowupPlusMiddleArcSet_iff [Fintype V] [Fintype W]
    {D₁ : _root_.Digraph V} {D₂ : _root_.Digraph W} (φ : D₁.Iso D₂) :
    D₁ ∈ balancedTripartiteBlowupPlusMiddleArcSet V ↔
      D₂ ∈ balancedTripartiteBlowupPlusMiddleArcSet W :=
  ⟨mem_balancedTripartiteBlowupPlusMiddleArcSet_of_iso φ,
    mem_balancedTripartiteBlowupPlusMiddleArcSet_of_iso φ.symm⟩

private lemma length_three_arrowWalk_eq {D : _root_.Digraph V} {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) (hp : p.length = 3) :
    ∃ x₁ x₂ : V, D.Adj s x₁ ∧ D.Adj x₁ x₂ ∧ D.Adj x₂ t ∧ p.vertices = [s, x₁, x₂, t] := by
  cases p with
  | nil => cases hp
  | @cons x₂ _ q₂ e₃ =>
    have hq₂ : @Quiver.Path.length V ⟨D.AdjHom⟩ _ _ q₂ = 2 := by
      simpa [TauCeti.ArrowWalk.length] using hp
    cases q₂ with
    | nil => cases hq₂
    | @cons x₁ _ q₁ e₂ =>
      have hq₁ : @Quiver.Path.length V ⟨D.AdjHom⟩ _ _ q₁ = 1 := by simpa using hq₂
      cases q₁ with
      | nil => cases hq₁
      | @cons x₀ _ q₀ e₁ =>
        have hq₀ : @Quiver.Path.length V ⟨D.AdjHom⟩ _ _ q₀ = 0 := by simpa using hq₁
        cases q₀ with
        | nil => exact ⟨x₁, x₂, e₁.down, e₂.down, e₃.down, by simp⟩
        | cons _ _ => cases hq₀

/-- Every digraph in `balancedTripartiteBlowupPlusMiddleArcSet V` satisfies `IsWalkPairFree · 3`.
-/
theorem IsWalkPairFree.of_mem_balancedTripartiteBlowupPlusMiddleArcSet [Fintype V]
    {D : _root_.Digraph V} (hD : D ∈ balancedTripartiteBlowupPlusMiddleArcSet V) :
    IsWalkPairFree D 3 := by
  obtain ⟨V₁, V₂, V₃, u, v, h₁₂, h₁₃, h₂₃, hcov, _, _, _, hu, hv, rfl⟩ :=
    mem_balancedTripartiteBlowupPlusMiddleArcSet_iff.mp hD
  have head_notMem_V₁ : ∀ a b : V,
      ((transitiveTripartiteBlowup V₁ V₂ V₃).insertArc u v).Adj a b → b ∉ V₁ := by
    intro a b hab hb₁
    simp only [insertArc_adj, transitiveTripartiteBlowup_adj] at hab
    rcases hab with (⟨_, hb₂⟩ | ⟨_, hb₃⟩ | ⟨_, hb₃⟩) | ⟨_, rfl⟩
    exacts [Finset.disjoint_left.mp h₁₂ hb₁ hb₂, Finset.disjoint_left.mp h₁₃ hb₁ hb₃,
      Finset.disjoint_left.mp h₁₃ hb₁ hb₃, Finset.disjoint_left.mp h₁₂ hb₁ hv]
  have tail_notMem_V₃ : ∀ a b : V,
      ((transitiveTripartiteBlowup V₁ V₂ V₃).insertArc u v).Adj a b → a ∉ V₃ := by
    intro a b hab ha₃
    simp only [insertArc_adj, transitiveTripartiteBlowup_adj] at hab
    rcases hab with (⟨ha₁, _⟩ | ⟨ha₁, _⟩ | ⟨ha₂, _⟩) | ⟨rfl, _⟩
    exacts [Finset.disjoint_left.mp h₁₃ ha₁ ha₃, Finset.disjoint_left.mp h₁₃ ha₁ ha₃,
      Finset.disjoint_left.mp h₂₃ ha₂ ha₃, Finset.disjoint_left.mp h₂₃ hu ha₃]
  have mid_eq : ∀ {s t : V}
      (p : TauCeti.ArrowWalk ((transitiveTripartiteBlowup V₁ V₂ V₃).insertArc u v).AdjHom s t),
      p.length = 3 → p.vertices = [s, u, v, t] := by
    intro s t p hp
    obtain ⟨x₁, x₂, h₁, h₂, h₃, hverts⟩ := length_three_arrowWalk_eq p hp
    have hx₁_V₂ : x₁ ∈ V₂ := by
      rcases hcov x₁ with h | h | h
      exacts [False.elim (head_notMem_V₁ s x₁ h₁ h), h, False.elim (tail_notMem_V₃ x₁ x₂ h₂ h)]
    have hx₂_V₂ : x₂ ∈ V₂ := by
      rcases hcov x₂ with h | h | h
      exacts [False.elim (head_notMem_V₁ x₁ x₂ h₂ h), h, False.elim (tail_notMem_V₃ x₂ t h₃ h)]
    simp only [insertArc_adj, transitiveTripartiteBlowup_adj] at h₂
    rcases h₂ with (⟨hx₁, _⟩ | ⟨hx₁, _⟩ | ⟨_, hx₂⟩) | ⟨rfl, rfl⟩
    exacts [False.elim (Finset.disjoint_left.mp h₁₂ hx₁ hx₁_V₂),
      False.elim (Finset.disjoint_left.mp h₁₂ hx₁ hx₁_V₂),
      False.elim (Finset.disjoint_left.mp h₂₃ hx₂_V₂ hx₂), hverts]
  intro s t p₁ p₂ hp₁ hp₂
  exact TauCeti.ArrowWalk.vertices_injective ((mid_eq p₁ hp₁).trans (mid_eq p₂ hp₂).symm)

private lemma tripartite_card_sum_eq [Fintype V] {V₁ V₂ V₃ : Finset V}
    (h₁₂ : Disjoint V₁ V₂) (h₁₃ : Disjoint V₁ V₃) (h₂₃ : Disjoint V₂ V₃)
    (hcov : ∀ x : V, x ∈ V₁ ∨ x ∈ V₂ ∨ x ∈ V₃) :
    V₁.card + V₂.card + V₃.card = Fintype.card V := by
  classical
  have huniv : V₁ ∪ V₂ ∪ V₃ = Finset.univ := by ext x; simp [Finset.mem_union, hcov x]
  rw [← Finset.card_univ, ← huniv,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h₁₃, h₂₃⟩),
    Finset.card_union_of_disjoint h₁₂]

private lemma tripartite_mul_sum_eq {n a b c : ℕ} (hsum : a + b + c = n)
    (ha : a = n / 3 ∨ a = (n + 2) / 3) (hb : b = n / 3 ∨ b = (n + 2) / 3)
    (hc : c = n / 3 ∨ c = (n + 2) / 3) : a * b + a * c + b * c = n ^ 2 / 3 := by
  let q := n / 3
  let r := n % 3
  have hqr : n = 3 * q + r := (Nat.div_add_mod n 3).symm
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with hr | hr | hr
  · have haq : a = q := by omega
    have hbq : b = q := by omega
    have hcq : c = q := by omega
    subst haq hbq hcq
    rw [hqr, hr, add_zero, show (3 * q) ^ 2 = 3 * (3 * q * q) by ring,
      Nat.mul_div_right _ (by decide)]
    ring
  · have hq0 : n / 3 = q := rfl
    have hq2 : (n + 2) / 3 = q + 1 := by omega
    have hdiv : n ^ 2 / 3 = 3 * q ^ 2 + 2 * q := by
      rw [hqr, hr, show (3 * q + 1) ^ 2 = 3 * (3 * q ^ 2 + 2 * q) + 1 by ring]
      omega
    rw [hdiv]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
      simp only [hq0, hq2] at ha hb hc <;> subst ha hb hc <;> (try omega) <;> ring
  · have hq0 : n / 3 = q := rfl
    have hq2 : (n + 2) / 3 = q + 1 := by omega
    have hdiv : n ^ 2 / 3 = 3 * q ^ 2 + 4 * q + 1 := by
      rw [hqr, hr, show (3 * q + 2) ^ 2 = 3 * (3 * q ^ 2 + 4 * q + 1) + 1 by ring]
      omega
    rw [hdiv]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
      simp only [hq0, hq2] at ha hb hc <;> subst ha hb hc <;> (try omega) <;> ring

/-- Every digraph in `balancedTripartiteBlowupPlusMiddleArcSet V` has `(Fintype.card V) ^ 2 / 3 + 1`
arcs. -/
theorem arcCount_of_mem_balancedTripartiteBlowupPlusMiddleArcSet [Fintype V]
    {D : _root_.Digraph V} (hD : D ∈ balancedTripartiteBlowupPlusMiddleArcSet V) :
    D.arcCount = Fintype.card V ^ 2 / 3 + 1 := by
  obtain ⟨V₁, V₂, V₃, u, v, h₁₂, h₁₃, h₂₃, hcov, hc₁, hc₂, hc₃, hu, hv, rfl⟩ :=
    mem_balancedTripartiteBlowupPlusMiddleArcSet_iff.mp hD
  have hnot : ¬ (transitiveTripartiteBlowup V₁ V₂ V₃).Adj u v := by
    simp only [transitiveTripartiteBlowup_adj, not_or, not_and]
    exact ⟨fun hu₁ ↦ (Finset.disjoint_left.mp h₁₂ hu₁ hu).elim,
      fun hu₁ ↦ (Finset.disjoint_left.mp h₁₂ hu₁ hu).elim,
      fun _ hv₃ ↦ Finset.disjoint_left.mp h₂₃ hv hv₃⟩
  rw [arcCount_insertArc_of_not_adj hnot, arcCount_transitiveTripartiteBlowup h₁₂ h₂₃,
    tripartite_mul_sum_eq (tripartite_card_sum_eq h₁₂ h₁₃ h₂₃ hcov) hc₁ hc₂ hc₃]

private lemma exists_balanced_tripartite_finset (V : Type*) [Fintype V] :
    ∃ V₁ V₂ V₃ : Finset V,
      Disjoint V₁ V₂ ∧ Disjoint V₁ V₃ ∧ Disjoint V₂ V₃ ∧
      (∀ x : V, x ∈ V₁ ∨ x ∈ V₂ ∨ x ∈ V₃) ∧
      V₁.card = Fintype.card V / 3 ∧ V₂.card = (Fintype.card V + 2) / 3 ∧
      (V₃.card = Fintype.card V / 3 ∨ V₃.card = (Fintype.card V + 2) / 3) := by
  let n := Fintype.card V
  let e := Fintype.equivFin V
  let a := n / 3
  let b := (n + 2) / 3
  let c := (n + 1) / 3
  have habc : a + b + c = n := by omega
  let S₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < a
  let S₂ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ a ≤ i.val ∧ i.val < a + b
  let S₃ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ a + b ≤ i.val ∧ i.val < n
  have hS₁ : S₁.card = a := by rw [card_filter_Ico_fin (Nat.zero_le a) (by omega), Nat.sub_zero]
  have hS₂ : S₂.card = b := by
    rw [card_filter_Ico_fin (by omega : a ≤ a + b) (by omega : a + b ≤ n), Nat.add_sub_cancel_left]
  have hS₃ : S₃.card = c := by
    rw [card_filter_Ico_fin (by omega : a + b ≤ n) le_rfl]
    exact Nat.sub_eq_of_eq_add (by omega)
  refine ⟨S₁.map e.symm.toEmbedding, S₂.map e.symm.toEmbedding, S₃.map e.symm.toEmbedding,
    disjoint_map_of_disjoint _ (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega),
    disjoint_map_of_disjoint _ (Finset.disjoint_filter.mpr fun _ _ h1 h3 ↦ by omega),
    disjoint_map_of_disjoint _ (Finset.disjoint_filter.mpr fun _ _ h2 h3 ↦ by omega),
    fun x ↦ ?_, by rw [Finset.card_map, hS₁], by rw [Finset.card_map, hS₂],
    by rw [Finset.card_map, hS₃]; omega⟩
  have hx : (0 ≤ (e x).val ∧ (e x).val < a) ∨ (a ≤ (e x).val ∧ (e x).val < a + b) ∨
      (a + b ≤ (e x).val ∧ (e x).val < n) := by omega
  rcases hx with h | h | h
  · exact .inl (Finset.mem_map.mpr ⟨e x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
      e.symm_apply_apply x⟩)
  · exact .inr (.inl (Finset.mem_map.mpr ⟨e x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
      e.symm_apply_apply x⟩))
  · exact .inr (.inr (Finset.mem_map.mpr ⟨e x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
      e.symm_apply_apply x⟩))

/-- For `1 ≤ n`, `extremalWalkFreeSize n 3` is at least `n ^ 2 / 3 + 1`. -/
theorem le_extremalWalkFreeSize_three {n : ℕ} (hn : 1 ≤ n) :
    n ^ 2 / 3 + 1 ≤ extremalWalkFreeSize n 3 := by
  obtain ⟨V₁, V₂, V₃, h₁₂, h₁₃, h₂₃, hcov, hc₁, hc₂, hc₃⟩ :=
    exists_balanced_tripartite_finset (Fin n)
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hc₂, Fintype.card_fin]; omega : 0 < V₂.card)
  let D : _root_.Digraph (Fin n) := (transitiveTripartiteBlowup V₁ V₂ V₃).insertArc u u
  have hmem : D ∈ balancedTripartiteBlowupPlusMiddleArcSet (Fin n) :=
    mem_balancedTripartiteBlowupPlusMiddleArcSet_iff.mpr
      ⟨V₁, V₂, V₃, u, u, h₁₂, h₁₃, h₂₃, hcov, .inl hc₁, .inr hc₂, hc₃, hu, hu, rfl⟩
  have harc : D.arcCount = n ^ 2 / 3 + 1 := by
    simpa [Fintype.card_fin] using arcCount_of_mem_balancedTripartiteBlowupPlusMiddleArcSet hmem
  exact le_extremalWalkFreeSize_of_exists
    ⟨D, IsWalkPairFree.of_mem_balancedTripartiteBlowupPlusMiddleArcSet hmem, harc.ge⟩

/-- When `4 ≤ Fintype.card V`, `balancedTripartiteBlowupPlusMiddleArcSet V` contains at least one
loopless digraph (matching the sharp threshold `⌈|V|/3⌉ ≥ 2`). -/
theorem exists_isLoopless_mem_balancedTripartiteBlowupPlusMiddleArcSet [Fintype V]
    (hn : 4 ≤ Fintype.card V) :
    ∃ D ∈ balancedTripartiteBlowupPlusMiddleArcSet V, D.IsLoopless := by
  obtain ⟨V₁, V₂, V₃, h₁₂, h₁₃, h₂₃, hcov, hc₁, hc₂, hc₃⟩ := exists_balanced_tripartite_finset V
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by rw [hc₂]; omega : 1 < V₂.card)
  let D : _root_.Digraph V := (transitiveTripartiteBlowup V₁ V₂ V₃).insertArc u v
  refine ⟨D, mem_balancedTripartiteBlowupPlusMiddleArcSet_iff.mpr ⟨V₁, V₂, V₃, u, v, h₁₂, h₁₃, h₂₃,
    hcov, .inl hc₁, .inr hc₂, hc₃, hu, hv, rfl⟩, fun x hx ↦ ?_⟩
  simp only [D, insertArc_adj] at hx
  rcases hx with hx | ⟨rfl, hxu⟩
  · exact isLoopless_transitiveTripartiteBlowup h₁₂ h₁₃ h₂₃ x hx
  · exact huv hxu

/-- A finite vertex type `V` admits a loopless digraph in
`balancedTripartiteBlowupPlusMiddleArcSet V` if and only if `4 ≤ Fintype.card V`. -/
theorem exists_isLoopless_mem_balancedTripartiteBlowupPlusMiddleArcSet_iff [Fintype V] :
    (∃ D ∈ balancedTripartiteBlowupPlusMiddleArcSet V, D.IsLoopless) ↔ 4 ≤ Fintype.card V := by
  refine ⟨?_, exists_isLoopless_mem_balancedTripartiteBlowupPlusMiddleArcSet⟩
  rintro ⟨D, hD, hloop⟩
  obtain ⟨V₁, V₂, V₃, u, v, _, _, _, _, _, hc₂, _, hu, hv, rfl⟩ :=
    mem_balancedTripartiteBlowupPlusMiddleArcSet_iff.mp hD
  by_contra hlt
  have hle : Fintype.card V ≤ 3 := by omega
  have hcard₂ : V₂.card ≤ 1 := by omega
  obtain rfl := Finset.card_le_one.mp hcard₂ u hu v hv
  exact hloop u ((insertArc_adj _ _ _ _ _).mpr (.inr ⟨rfl, rfl⟩))

end ExtremalBlowupFamilies

end PaperLib.Digraph
