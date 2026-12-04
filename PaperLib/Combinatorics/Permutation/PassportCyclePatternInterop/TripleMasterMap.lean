module

public import PaperLib.Combinatorics.Hall.MasterMap
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.PermutationTriple.Passport.Normalizer
public import TauCeti.Combinatorics.RibbonGraph.OfPermutationTriple

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.Combinatorics.PermutationTriple.CycleData
import TauCeti.Combinatorics.PermutationTriple.EulerCharacteristic
import TauCeti.Combinatorics.PermutationTriple.Examples
import TauCeti.Combinatorics.RibbonGraph.EulerCharacteristic
import TauCeti.Combinatorics.RibbonGraph.Examples
import TauCeti.Combinatorics.RibbonGraph.Genus
import TauCeti.GroupTheory.GroupAction.Closure
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.GroupTheory.Perm.Partition

/-!
# Bipartite Dessin Incidence Graphs, Capacitated Master Maps, and Tree Passports

This module bridges bipartite ribbon graphs and permutation-triple passports
(`TauCeti.BipartiteRibbonGraph`, `TauCeti.PermutationTriple`, `TauCeti.PassportSpec`,
`TauCeti.PassportSpec.GeneratingTriple`) with Hall-type capacitated and $1$-to-$r$ master maps on
simple graphs (`SimpleGraph.neighborsIn`, `SimpleGraph.IsCapacitatedMasterMap`,
`SimpleGraph.IsOneToRMasterMap`) and tree characterizations (`SimpleGraph.IsTree`).

All declarations below live in `PaperLib.Combinatorics.PassportCyclePatternInterop`, and all
results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Combinatorics.PassportCyclePatternInterop.bipartiteDessinGraph`: the underlying
  bipartite simple incidence graph of a finite bipartite ribbon graph.
- `PaperLib.Combinatorics.PassportCyclePatternInterop.blackVertices`,
  `PaperLib.Combinatorics.PassportCyclePatternInterop.whiteVertices`: black and white vertex
  parts in `Γ.B ⊕ Γ.W`.
- `PaperLib.Combinatorics.PassportCyclePatternInterop.blackCapacity`,
  `PaperLib.Combinatorics.PassportCyclePatternInterop.whiteCapacity`: black and white vertex
  degree capacities.
- `PaperLib.Combinatorics.PassportCyclePatternInterop.bipartiteDessinGraphIso`,
  `PaperLib.Combinatorics.PassportCyclePatternInterop.bipartiteDessinGraphSmulIso`: induced
  simple-graph isomorphisms from ribbon-graph isomorphisms and sheet relabeling.

## Main results

- **Bipartite dessin simple graph and basic API**:
  `PaperLib.Combinatorics.PassportCyclePatternInterop.bipartiteDessinGraph_def`,
  `PaperLib.Combinatorics.PassportCyclePatternInterop.bipartiteDessinGraph_adj`,
  `PaperLib.Combinatorics.PassportCyclePatternInterop.bipartiteDessinGraph_adj_inl_inr`,
  `PaperLib.Combinatorics.PassportCyclePatternInterop.bipartiteDessinGraph_adj_inr_inl`,
  `PaperLib.Combinatorics.PassportCyclePatternInterop.not_bipartiteDessinGraph_adj_inl_inl`,
  `PaperLib.Combinatorics.PassportCyclePatternInterop.not_bipartiteDessinGraph_adj_inr_inr`,
  `PaperLib.Combinatorics.PassportCyclePatternInterop.isBipartiteWith_bipartiteDessinGraph`,
  `PaperLib.Combinatorics.PassportCyclePatternInterop.bipartiteDessinGraphSmulIso_def`,
  `PaperLib.Combinatorics.PassportCyclePatternInterop.connected_bipartiteDessinGraph_iff`,
  `connected_bipartiteDessinGraph_ribbonGraph_iff`.
- **Capacitated Hall master maps and degree-sum realization**:
  `PaperLib.Combinatorics.PassportCyclePatternInterop.sum_blackCapacity_blackVertices`,
  `PaperLib.Combinatorics.PassportCyclePatternInterop.sum_whiteCapacity_whiteVertices`,
  `PaperLib.Combinatorics.PassportCyclePatternInterop.val_map_blackCapacity_ribbonGraph`,
  `PaperLib.Combinatorics.PassportCyclePatternInterop.val_map_whiteCapacity_ribbonGraph`,
  `PaperLib.Combinatorics.PassportCyclePatternInterop.card_subset_le_sum_blackCapacity`,
  `sum_blackCapacity_le_sum_whiteCapacity_neighborsIn`,
  `PaperLib.Combinatorics.PassportCyclePatternInterop.card_subset_le_sum_whiteCapacity_neighborsIn`,
  `PaperLib.Combinatorics.PassportCyclePatternInterop.card_subset_le_sum_whiteCapacity`,
  `sum_whiteCapacity_le_sum_blackCapacity_neighborsIn`,
  `PaperLib.Combinatorics.PassportCyclePatternInterop.card_subset_le_sum_blackCapacity_neighborsIn`,
  `PaperLib.Combinatorics.PassportCyclePatternInterop.exists_isCapacitatedMasterMap_blackToWhite`,
  `PaperLib.Combinatorics.PassportCyclePatternInterop.exists_isCapacitatedMasterMap_whiteToBlack`,
  `PaperLib.Combinatorics.PassportCyclePatternInterop.sum_card_filter_eq_of_isCapacitatedMasterMap`,
  `PaperLib.Combinatorics.PassportCyclePatternInterop.capacitatedMasterMap_degreeSum_identity`.
- **Uniform and bounded branch-order $1$-to-$r$ master maps**:
  `PaperLib.Combinatorics.PassportCyclePatternInterop.bipartiteDessin_oneToRMasterMap_of_le`,
  `PaperLib.Combinatorics.PassportCyclePatternInterop.bipartiteDessin_oneToRMasterMap_of_triple`,
  and `bipartiteDessin_oneToRMasterMap_whiteToBlack_of_triple`.
- **Tree-passport Euler and genus-zero characterizations**:
  `PaperLib.Combinatorics.PassportCyclePatternInterop.card_edgeFinset_bipartiteDessinGraph_le`,
  `PaperLib.Combinatorics.PassportCyclePatternInterop.card_edgeFinset_bipartiteDessinGraph_eq_iff`,
  `isTree_and_card_edgeFinset_bipartiteDessinGraph_iff_ribbonGraph` (connected case),
  `PaperLib.Combinatorics.PassportCyclePatternInterop.treePassport_eulerGenusZero_iff`,
  `PaperLib.Combinatorics.PassportCyclePatternInterop.treePassport_eulerGenusZero_of_laminf_iff`,
  `PaperLib.Combinatorics.PassportCyclePatternInterop.treePassport_genusZero_iff`.

## References

- E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins
  d'Enfants*, London Mathematical Society Student Texts 79, Cambridge University Press, 2012.
- P. Hall, *On representatives of subsets*, J. London Math. Soc. 10 (1935), 26–30.
- S. K. Lando and A. K. Zvonkin, *Graphs on Surfaces and Their Applications*, Encyclopaedia of
  Mathematical Sciences 141, Springer, 2004, §1.3 and §1.5.
- M. Musty, S. Schiavone, J. Sijsling, and J. Voight, *A database of Belyi maps*, ANTS XIII,
  The Open Book Series 2 (2019), 375–392, §2.
-/

public section

namespace PaperLib.Combinatorics.PassportCyclePatternInterop

open TauCeti Equiv Equiv.Perm

universe u

/-! ### 1. Bipartite Dessin Incidence Graph and Basic API -/

section BipartiteDessinGraph

variable (Γ : TauCeti.BipartiteRibbonGraph.{u})

/-- The underlying bipartite simple graph of a finite bipartite ribbon graph `Γ`, on vertex type
`Γ.B ⊕ Γ.W`: a black vertex `b` and a white vertex `w` are adjacent if and only if at least one
dart `e : Γ.E` has `Γ.blackEnd e = b` and `Γ.whiteEnd e = w`. Multiple parallel darts between
the same `(b, w)` pair collapse to a single simple edge. -/
def bipartiteDessinGraph : SimpleGraph (Γ.B ⊕ Γ.W) where
  Adj u v := match u, v with
    | .inl b, .inr w => ∃ e : Γ.E, Γ.blackEnd e = b ∧ Γ.whiteEnd e = w
    | .inr w, .inl b => ∃ e : Γ.E, Γ.blackEnd e = b ∧ Γ.whiteEnd e = w
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- Definitional equality for the adjacency relation of `bipartiteDessinGraph`. -/
theorem bipartiteDessinGraph_def :
    (bipartiteDessinGraph Γ).Adj = fun u v ↦ match u, v with
      | .inl b, .inr w => ∃ e : Γ.E, Γ.blackEnd e = b ∧ Γ.whiteEnd e = w
      | .inr w, .inl b => ∃ e : Γ.E, Γ.blackEnd e = b ∧ Γ.whiteEnd e = w
      | .inl _, .inl _ => False
      | .inr _, .inr _ => False := (rfl)

-- `@[simp]` omitted on `bipartiteDessinGraph_adj` so the constructor-specific lemmas stay in
-- `simpNF`.
/-- General adjacency characterization for `bipartiteDessinGraph`. -/
@[grind =]
theorem bipartiteDessinGraph_adj (u v : Γ.B ⊕ Γ.W) :
    (bipartiteDessinGraph Γ).Adj u v ↔
      (∃ b w, u = .inl b ∧ v = .inr w ∧ ∃ e : Γ.E, Γ.blackEnd e = b ∧ Γ.whiteEnd e = w) ∨
      (∃ w b, u = .inr w ∧ v = .inl b ∧ ∃ e : Γ.E, Γ.blackEnd e = b ∧ Γ.whiteEnd e = w) := by
  cases u with
  | inl b =>
    cases v with
    | inl b' => simp [bipartiteDessinGraph_def]
    | inr w =>
      rw [bipartiteDessinGraph_def]
      dsimp only
      constructor
      · rintro ⟨e, rfl, rfl⟩
        exact Or.inl ⟨_, _, rfl, rfl, e, rfl, rfl⟩
      · rintro (⟨_, _, h1, h2, e, rfl, rfl⟩ | ⟨_, _, h1, _⟩)
        · exact ⟨e, (Sum.inl.inj h1).symm, (Sum.inr.inj h2).symm⟩
        · cases h1
  | inr w =>
    cases v with
    | inl b =>
      rw [bipartiteDessinGraph_def]
      dsimp only
      constructor
      · rintro ⟨e, rfl, rfl⟩
        exact Or.inr ⟨_, _, rfl, rfl, e, rfl, rfl⟩
      · rintro (⟨_, _, h1, _⟩ | ⟨_, _, h1, h2, e, rfl, rfl⟩)
        · cases h1
        · exact ⟨e, (Sum.inl.inj h2).symm, (Sum.inr.inj h1).symm⟩
    | inr w' => simp [bipartiteDessinGraph_def]

/-- Adjacency from a black vertex to a white vertex in `bipartiteDessinGraph`. -/
@[simp, grind =]
theorem bipartiteDessinGraph_adj_inl_inr (b : Γ.B) (w : Γ.W) :
    (bipartiteDessinGraph Γ).Adj (.inl b) (.inr w) ↔
      ∃ e : Γ.E, Γ.blackEnd e = b ∧ Γ.whiteEnd e = w :=
  Iff.rfl

/-- Adjacency from a white vertex to a black vertex in `bipartiteDessinGraph`. -/
@[simp, grind =]
theorem bipartiteDessinGraph_adj_inr_inl (w : Γ.W) (b : Γ.B) :
    (bipartiteDessinGraph Γ).Adj (.inr w) (.inl b) ↔
      ∃ e : Γ.E, Γ.blackEnd e = b ∧ Γ.whiteEnd e = w :=
  Iff.rfl

/-- No two black vertices are adjacent in `bipartiteDessinGraph`. -/
@[simp]
theorem not_bipartiteDessinGraph_adj_inl_inl (b₁ b₂ : Γ.B) :
    ¬ (bipartiteDessinGraph Γ).Adj (.inl b₁) (.inl b₂) :=
  id

/-- No two white vertices are adjacent in `bipartiteDessinGraph`. -/
@[simp]
theorem not_bipartiteDessinGraph_adj_inr_inr (w₁ w₂ : Γ.W) :
    ¬ (bipartiteDessinGraph Γ).Adj (.inr w₁) (.inr w₂) :=
  id

/-- Computable decidability of adjacency in `bipartiteDessinGraph`. -/
instance instDecidableRelBipartiteDessinGraphAdj :
    DecidableRel (bipartiteDessinGraph Γ).Adj
  | .inl b, .inr w =>
    decidable_of_iff (∃ e : Γ.E, Γ.blackEnd e = b ∧ Γ.whiteEnd e = w)
      (bipartiteDessinGraph_adj_inl_inr Γ b w).symm
  | .inr w, .inl b =>
    decidable_of_iff (∃ e : Γ.E, Γ.blackEnd e = b ∧ Γ.whiteEnd e = w)
      (bipartiteDessinGraph_adj_inr_inl Γ w b).symm
  | .inl b₁, .inl b₂ =>
    decidable_of_iff False
      ⟨False.elim, fun h ↦ not_bipartiteDessinGraph_adj_inl_inl Γ b₁ b₂ h⟩
  | .inr w₁, .inr w₂ =>
    decidable_of_iff False
      ⟨False.elim, fun h ↦ not_bipartiteDessinGraph_adj_inr_inr Γ w₁ w₂ h⟩

/-- The finset of black vertices in `Γ.B ⊕ Γ.W`. -/
def blackVertices : Finset (Γ.B ⊕ Γ.W) :=
  Finset.univ.map Function.Embedding.inl

/-- Definitional equality for `blackVertices`. -/
theorem blackVertices_def :
    blackVertices Γ = Finset.univ.map Function.Embedding.inl := (rfl)

/-- The finset of white vertices in `Γ.B ⊕ Γ.W`. -/
def whiteVertices : Finset (Γ.B ⊕ Γ.W) :=
  Finset.univ.map Function.Embedding.inr

/-- Definitional equality for `whiteVertices`. -/
theorem whiteVertices_def :
    whiteVertices Γ = Finset.univ.map Function.Embedding.inr := (rfl)

/-- Membership characterization for `blackVertices`. -/
@[simp]
theorem mem_blackVertices (v : Γ.B ⊕ Γ.W) :
    v ∈ blackVertices Γ ↔ ∃ b : Γ.B, v = .inl b := by
  simp [blackVertices_def, eq_comm]

/-- Membership characterization for `whiteVertices`. -/
@[simp]
theorem mem_whiteVertices (v : Γ.B ⊕ Γ.W) :
    v ∈ whiteVertices Γ ↔ ∃ w : Γ.W, v = .inr w := by
  simp [whiteVertices_def, eq_comm]

/-- The black and white vertex parts of `bipartiteDessinGraph` are disjoint. -/
@[simp]
theorem disjoint_blackVertices_whiteVertices :
    Disjoint (blackVertices Γ) (whiteVertices Γ) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨b, rfl⟩ := (mem_blackVertices Γ v).mp hv₁
  obtain ⟨w, hw⟩ := (mem_whiteVertices Γ (.inl b)).mp hv₂
  cases hw

/-- The number of black vertices equals `Fintype.card Γ.B`. -/
@[simp]
theorem card_blackVertices : (blackVertices Γ).card = Fintype.card Γ.B := by
  simp [blackVertices_def]

/-- The number of white vertices equals `Fintype.card Γ.W`. -/
@[simp]
theorem card_whiteVertices : (whiteVertices Γ).card = Fintype.card Γ.W := by
  simp [whiteVertices_def]

/-- The white vertex capacity function on `Γ.B ⊕ Γ.W`, equal to `Γ.whiteDegree w` on white
vertices and `0` on black vertices. -/
def whiteCapacity : (Γ.B ⊕ Γ.W) → ℕ :=
  Sum.elim (fun _ ↦ 0) Γ.whiteDegree

/-- Definitional equality for `whiteCapacity`. -/
theorem whiteCapacity_def :
    whiteCapacity Γ = Sum.elim (fun _ ↦ 0) Γ.whiteDegree := (rfl)

/-- `whiteCapacity` vanishes on black vertices. -/
@[simp, grind =]
theorem whiteCapacity_inl (b : Γ.B) : whiteCapacity Γ (.inl b) = 0 := (rfl)

/-- `whiteCapacity` evaluates to `Γ.whiteDegree` on white vertices. -/
@[simp, grind =]
theorem whiteCapacity_inr (w : Γ.W) : whiteCapacity Γ (.inr w) = Γ.whiteDegree w := (rfl)

/-- The black vertex capacity function on `Γ.B ⊕ Γ.W`, equal to `Γ.blackDegree b` on black
vertices and `0` on white vertices. -/
def blackCapacity : (Γ.B ⊕ Γ.W) → ℕ :=
  Sum.elim Γ.blackDegree (fun _ ↦ 0)

/-- Definitional equality for `blackCapacity`. -/
theorem blackCapacity_def :
    blackCapacity Γ = Sum.elim Γ.blackDegree (fun _ ↦ 0) := (rfl)

/-- `blackCapacity` evaluates to `Γ.blackDegree` on black vertices. -/
@[simp, grind =]
theorem blackCapacity_inl (b : Γ.B) : blackCapacity Γ (.inl b) = Γ.blackDegree b := (rfl)

/-- `blackCapacity` vanishes on white vertices. -/
@[simp, grind =]
theorem blackCapacity_inr (w : Γ.W) : blackCapacity Γ (.inr w) = 0 := (rfl)

/-- `bipartiteDessinGraph Γ` is bipartite with vertex classes `blackVertices Γ` and
`whiteVertices Γ`. -/
theorem isBipartiteWith_bipartiteDessinGraph :
    (bipartiteDessinGraph Γ).IsBipartiteWith
      (blackVertices Γ : Set (Γ.B ⊕ Γ.W)) (whiteVertices Γ : Set (Γ.B ⊕ Γ.W)) where
  disjoint := Finset.disjoint_coe.mpr (disjoint_blackVertices_whiteVertices Γ)
  mem_of_adj v w h := by
    cases v with
    | inl b =>
      cases w with
      | inl b' => exact False.elim (not_bipartiteDessinGraph_adj_inl_inl Γ b b' h)
      | inr w' => exact Or.inl ⟨by simp, by simp⟩
    | inr w₁ =>
      cases w with
      | inl b' => exact Or.inr ⟨by simp, by simp⟩
      | inr w₂ => exact False.elim (not_bipartiteDessinGraph_adj_inr_inr Γ w₁ w₂ h)

/-- An isomorphism `f : Γ.Iso Δ` of bipartite ribbon graphs induces a graph isomorphism
`bipartiteDessinGraph Γ ≃g bipartiteDessinGraph Δ`. -/
def bipartiteDessinGraphIso {Γ Δ : TauCeti.BipartiteRibbonGraph.{u}} (f : Γ.Iso Δ) :
    bipartiteDessinGraph Γ ≃g bipartiteDessinGraph Δ where
  toEquiv := f.black.sumCongr f.white
  map_rel_iff' {u v} := by
    cases u with
    | inl b =>
      cases v with
      | inl b' => simp
      | inr w =>
        simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
          bipartiteDessinGraph_adj_inl_inr]
        constructor
        · rintro ⟨e', hb', hw'⟩
          refine ⟨f.edge.symm e', ?_, ?_⟩
          · apply f.black.injective
            rw [← f.map_blackEnd, f.edge.apply_symm_apply, hb']
          · apply f.white.injective
            rw [← f.map_whiteEnd, f.edge.apply_symm_apply, hw']
        · rintro ⟨e, rfl, rfl⟩
          exact ⟨f.edge e, f.map_blackEnd e, f.map_whiteEnd e⟩
    | inr w =>
      cases v with
      | inl b =>
        simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl,
          bipartiteDessinGraph_adj_inr_inl]
        constructor
        · rintro ⟨e', hb', hw'⟩
          refine ⟨f.edge.symm e', ?_, ?_⟩
          · apply f.black.injective
            rw [← f.map_blackEnd, f.edge.apply_symm_apply, hb']
          · apply f.white.injective
            rw [← f.map_whiteEnd, f.edge.apply_symm_apply, hw']
        · rintro ⟨e, rfl, rfl⟩
          exact ⟨f.edge e, f.map_blackEnd e, f.map_whiteEnd e⟩
      | inr w' => simp

/-- `bipartiteDessinGraphIso` acts on black vertices via `f.black`. -/
@[simp]
theorem bipartiteDessinGraphIso_apply_inl {Γ Δ : TauCeti.BipartiteRibbonGraph.{u}}
    (f : Γ.Iso Δ) (b : Γ.B) :
    bipartiteDessinGraphIso f (.inl b) = .inl (f.black b) := (rfl)

/-- `bipartiteDessinGraphIso` acts on white vertices via `f.white`. -/
@[simp]
theorem bipartiteDessinGraphIso_apply_inr {Γ Δ : TauCeti.BipartiteRibbonGraph.{u}}
    (f : Γ.Iso Δ) (w : Γ.W) :
    bipartiteDessinGraphIso f (.inr w) = .inr (f.white w) := (rfl)

/-- Simultaneous sheet relabeling of a permutation triple induces an isomorphism of bipartite
dessin simple graphs. -/
def bipartiteDessinGraphSmulIso {n : ℕ} (τ : Perm (Fin n)) (t : TauCeti.PermutationTriple n) :
    bipartiteDessinGraph t.ribbonGraph ≃g bipartiteDessinGraph (τ • t).ribbonGraph :=
  bipartiteDessinGraphIso (t.ribbonGraphIsoSmul τ)

/-- Definitional equality for `bipartiteDessinGraphSmulIso`. -/
theorem bipartiteDessinGraphSmulIso_def {n : ℕ} (τ : Perm (Fin n))
    (t : TauCeti.PermutationTriple n) :
    bipartiteDessinGraphSmulIso τ t = bipartiteDessinGraphIso (t.ribbonGraphIsoSmul τ) := (rfl)

/-- Connectedness of the bipartite dessin simple graph `bipartiteDessinGraph Γ` is equivalent to
connectedness of the bipartite ribbon graph `Γ`. -/
theorem connected_bipartiteDessinGraph_iff :
    (bipartiteDessinGraph Γ).Connected ↔ Γ.IsConnected := by
  constructor
  · intro hconn
    have hpre := hconn.preconnected
    obtain ⟨v₀⟩ := hconn.nonempty
    have hE : Nonempty Γ.E := by
      cases v₀ with
      | inl b => obtain ⟨e, _⟩ := Γ.blackEnd_surjective b; exact ⟨e⟩
      | inr w => obtain ⟨e, _⟩ := Γ.whiteEnd_surjective w; exact ⟨e⟩
    rw [Γ.isConnected_def]
    refine ⟨hE, ⟨fun e₁ e₂ ↦ ?_⟩⟩
    let O : Set Γ.E := MulAction.orbit Γ.rotationGroup e₁
    have hO_rotB : ∀ {a b : Γ.E}, Γ.blackEnd a = Γ.blackEnd b → (a ∈ O ↔ b ∈ O) := by
      intro a b hab
      rw [Γ.blackEnd_eq_blackEnd_iff] at hab
      constructor
      · rintro ⟨g, rfl⟩
        obtain ⟨k, rfl⟩ := hab
        refine ⟨⟨Γ.rotB ^ k, zpow_mem Γ.rotB_mem_rotationGroup k⟩ * g, ?_⟩
        simp [mul_smul, Subgroup.smul_def]
      · rintro ⟨g, rfl⟩
        obtain ⟨k, rfl⟩ := hab.symm
        refine ⟨⟨Γ.rotB ^ k, zpow_mem Γ.rotB_mem_rotationGroup k⟩ * g, ?_⟩
        simp [mul_smul, Subgroup.smul_def]
    have hO_rotW : ∀ {a b : Γ.E}, Γ.whiteEnd a = Γ.whiteEnd b → (a ∈ O ↔ b ∈ O) := by
      intro a b hab
      rw [Γ.whiteEnd_eq_whiteEnd_iff] at hab
      constructor
      · rintro ⟨g, rfl⟩
        obtain ⟨k, rfl⟩ := hab
        refine ⟨⟨Γ.rotW ^ k, zpow_mem Γ.rotW_mem_rotationGroup k⟩ * g, ?_⟩
        simp [mul_smul, Subgroup.smul_def]
      · rintro ⟨g, rfl⟩
        obtain ⟨k, rfl⟩ := hab.symm
        refine ⟨⟨Γ.rotW ^ k, zpow_mem Γ.rotW_mem_rotationGroup k⟩ * g, ?_⟩
        simp [mul_smul, Subgroup.smul_def]
    let S : Γ.B ⊕ Γ.W → Prop
      | .inl b => ∃ e ∈ O, Γ.blackEnd e = b
      | .inr w => ∃ e ∈ O, Γ.whiteEnd e = w
    have hS_adj : ∀ {u v : Γ.B ⊕ Γ.W}, (bipartiteDessinGraph Γ).Adj u v → (S u ↔ S v) := by
      intro u v huv
      cases u with
      | inl b =>
        cases v with
        | inl b' => exact False.elim (not_bipartiteDessinGraph_adj_inl_inl Γ b b' huv)
        | inr w =>
          obtain ⟨e, rfl, rfl⟩ := (bipartiteDessinGraph_adj_inl_inr Γ b w).mp huv
          constructor
          · rintro ⟨e', he'O, he'b⟩
            exact ⟨e, (hO_rotB he'b).mp he'O, rfl⟩
          · rintro ⟨e', he'O, he'w⟩
            exact ⟨e, (hO_rotW he'w).mp he'O, rfl⟩
      | inr w =>
        cases v with
        | inl b =>
          obtain ⟨e, rfl, rfl⟩ := (bipartiteDessinGraph_adj_inr_inl Γ w b).mp huv
          constructor
          · rintro ⟨e', he'O, he'w⟩
            exact ⟨e, (hO_rotW he'w).mp he'O, rfl⟩
          · rintro ⟨e', he'O, he'b⟩
            exact ⟨e, (hO_rotB he'b).mp he'O, rfl⟩
        | inr w' => exact False.elim (not_bipartiteDessinGraph_adj_inr_inr Γ w w' huv)
    have hS_walk : ∀ {u v : Γ.B ⊕ Γ.W},
        (bipartiteDessinGraph Γ).Walk u v → (S u ↔ S v) := by
      intro u v p
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact (hS_adj hadj).trans ih
    have hS_e₁ : S (.inl (Γ.blackEnd e₁)) := ⟨e₁, MulAction.mem_orbit_self e₁, rfl⟩
    obtain ⟨p⟩ := hpre (.inl (Γ.blackEnd e₁)) (.inl (Γ.blackEnd e₂))
    obtain ⟨e', he'O, he'b⟩ := (hS_walk p).mp hS_e₁
    exact (hO_rotB he'b).mp he'O
  · intro hΓ
    rw [Γ.isConnected_def] at hΓ
    rcases hΓ with ⟨⟨e₀⟩, htrans⟩
    have : Nonempty (Γ.B ⊕ Γ.W) := ⟨.inl (Γ.blackEnd e₀)⟩
    refine ⟨?_⟩
    let comp : Γ.E → (bipartiteDessinGraph Γ).ConnectedComponent := fun e ↦
      (bipartiteDessinGraph Γ).connectedComponentMk (.inl (Γ.blackEnd e))
    have hcomp_rot : ∀ g ∈ ({Γ.rotB, Γ.rotW} : Set (Perm Γ.E)), ∀ e : Γ.E,
        comp (g • e) = comp e := by
      rintro g (rfl | rfl) e
      · simp only [comp, Perm.smul_def, Γ.blackEnd_rotB]
      · have h1 : (bipartiteDessinGraph Γ).Adj (.inl (Γ.blackEnd (Γ.rotW e)))
            (.inr (Γ.whiteEnd e)) :=
          (bipartiteDessinGraph_adj_inl_inr Γ _ _).mpr ⟨Γ.rotW e, rfl, Γ.whiteEnd_rotW e⟩
        have h2 : (bipartiteDessinGraph Γ).Adj (.inr (Γ.whiteEnd e)) (.inl (Γ.blackEnd e)) :=
          (bipartiteDessinGraph_adj_inr_inl Γ _ _).mpr ⟨e, rfl, rfl⟩
        exact SimpleGraph.ConnectedComponent.sound (h1.reachable.trans h2.reachable)
    have htrans_cl : MulAction.IsPretransitive
        (Subgroup.closure ({Γ.rotB, Γ.rotW} : Set (Perm Γ.E))) Γ.E := by
      rwa [Γ.closure_pair_eq_rotationGroup]
    have hcomp_const : ∀ e₁ e₂ : Γ.E, comp e₁ = comp e₂ :=
      TauCeti.apply_eq_apply_of_isPretransitive_closure hcomp_rot htrans_cl
    have hmk_eq : ∀ v : Γ.B ⊕ Γ.W,
        (bipartiteDessinGraph Γ).connectedComponentMk v = comp e₀ := by
      intro v
      cases v with
      | inl b =>
        obtain ⟨e, rfl⟩ := Γ.blackEnd_surjective b
        exact hcomp_const e e₀
      | inr w =>
        obtain ⟨e, rfl⟩ := Γ.whiteEnd_surjective w
        have hadj : (bipartiteDessinGraph Γ).Adj (.inr (Γ.whiteEnd e))
            (.inl (Γ.blackEnd e)) :=
          (bipartiteDessinGraph_adj_inr_inl Γ _ _).mpr ⟨e, rfl, rfl⟩
        exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).trans
          (hcomp_const e e₀)
    intro u v
    exact SimpleGraph.ConnectedComponent.exact ((hmk_eq u).trans (hmk_eq v).symm)

/-- Connectedness of `bipartiteDessinGraph t.ribbonGraph` is equivalent to connectedness of the
permutation triple `t`. -/
theorem connected_bipartiteDessinGraph_ribbonGraph_iff {n : ℕ}
    (t : TauCeti.PermutationTriple n) :
    (bipartiteDessinGraph t.ribbonGraph).Connected ↔ t.IsConnected := by
  rw [connected_bipartiteDessinGraph_iff, TauCeti.PermutationTriple.isConnected_ribbonGraph]

end BipartiteDessinGraph

/-! ### 2. Capacitated Hall Master Map and Degree-Sum Realization -/

section CapacitatedMasterMap

private lemma sum_blackCapacity_eq_card_filter {Γ : TauCeti.BipartiteRibbonGraph.{u}}
    {S : Finset (Γ.B ⊕ Γ.W)} (hS : S ⊆ blackVertices Γ) :
    ∑ v ∈ S, blackCapacity Γ v =
      (Finset.univ.filter fun e : Γ.E ↦ Sum.inl (Γ.blackEnd e) ∈ S).card := by
  classical
  have hfib : ∀ v ∈ S,
      (Finset.univ.filter fun e : Γ.E ↦ Sum.inl (Γ.blackEnd e) = v).card =
        blackCapacity Γ v := by
    intro v hv
    obtain ⟨b, rfl⟩ := (mem_blackVertices Γ v).mp (hS hv)
    rw [blackCapacity_inl, Γ.blackDegree_def]
    have hfilt : (Finset.univ.filter fun e : Γ.E ↦ Sum.inl (Γ.blackEnd e) =
        (Sum.inl b : Γ.B ⊕ Γ.W)) = Finset.univ.filter fun e : Γ.E ↦ Γ.blackEnd e = b := by
      ext e
      simp
    rw [hfilt, ← Fintype.card_coe]
    exact Fintype.card_congr
      (Equiv.subtypeEquivRight fun e ↦ by simp)
  rw [Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun e : Γ.E ↦ Sum.inl (Γ.blackEnd e) ∈ S)
    (t := S) (f := fun e : Γ.E ↦ Sum.inl (Γ.blackEnd e))
    (fun _ he ↦ (Finset.mem_filter.mp he).2)]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [← hfib v hv]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ ⟨h ▸ hv, h⟩, fun h ↦ h.2⟩

private lemma sum_whiteCapacity_eq_card_filter {Γ : TauCeti.BipartiteRibbonGraph.{u}}
    {T : Finset (Γ.B ⊕ Γ.W)} (hT : T ⊆ whiteVertices Γ) :
    ∑ u ∈ T, whiteCapacity Γ u =
      (Finset.univ.filter fun e : Γ.E ↦ Sum.inr (Γ.whiteEnd e) ∈ T).card := by
  classical
  have hfib : ∀ u ∈ T,
      (Finset.univ.filter fun e : Γ.E ↦ Sum.inr (Γ.whiteEnd e) = u).card =
        whiteCapacity Γ u := by
    intro u hu
    obtain ⟨w, rfl⟩ := (mem_whiteVertices Γ u).mp (hT hu)
    rw [whiteCapacity_inr, Γ.whiteDegree_def]
    have hfilt : (Finset.univ.filter fun e : Γ.E ↦ Sum.inr (Γ.whiteEnd e) =
        (Sum.inr w : Γ.B ⊕ Γ.W)) = Finset.univ.filter fun e : Γ.E ↦ Γ.whiteEnd e = w := by
      ext e
      simp
    rw [hfilt, ← Fintype.card_coe]
    exact Fintype.card_congr
      (Equiv.subtypeEquivRight fun e ↦ by simp)
  rw [Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun e : Γ.E ↦ Sum.inr (Γ.whiteEnd e) ∈ T)
    (t := T) (f := fun e : Γ.E ↦ Sum.inr (Γ.whiteEnd e))
    (fun _ he ↦ (Finset.mem_filter.mp he).2)]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [← hfib u hu]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ ⟨h ▸ hu, h⟩, fun h ↦ h.2⟩

/-- The sum of `blackCapacity Γ` over all black vertices equals `Fintype.card Γ.E`. -/
theorem sum_blackCapacity_blackVertices (Γ : TauCeti.BipartiteRibbonGraph.{u}) :
    ∑ v ∈ blackVertices Γ, blackCapacity Γ v = Fintype.card Γ.E := by
  rw [blackVertices_def, Finset.sum_map]
  simpa [blackCapacity_inl] using Γ.sum_blackDegree

/-- The sum of `whiteCapacity Γ` over all white vertices equals `Fintype.card Γ.E`. -/
theorem sum_whiteCapacity_whiteVertices (Γ : TauCeti.BipartiteRibbonGraph.{u}) :
    ∑ w ∈ whiteVertices Γ, whiteCapacity Γ w = Fintype.card Γ.E := by
  rw [whiteVertices_def, Finset.sum_map]
  simpa [whiteCapacity_inr] using Γ.sum_whiteDegree

/-- The multiset of `blackCapacity` values over `blackVertices t.ribbonGraph` equals the full
cycle partition `t.cycleData.1` of `t.σ0`. -/
theorem val_map_blackCapacity_ribbonGraph {n : ℕ} (t : TauCeti.PermutationTriple n) :
    (blackVertices t.ribbonGraph).val.map (blackCapacity t.ribbonGraph) = t.cycleData.1 := by
  classical
  rw [t.cycleData_σ0, ← Equiv.Perm.fullCycleType_def]
  let e : Quotient (SameCycle.setoid t.σ0) ≃ t.ribbonGraph.B := Equiv.refl _
  have hdeg : ∀ x : Fin n,
      t.ribbonGraph.blackDegree (e (Quotient.mk (SameCycle.setoid t.σ0) x)) =
        Function.minimalPeriod t.σ0 x := by
    intro x
    let x' : t.ribbonGraph.E := x
    have hb : e (Quotient.mk (SameCycle.setoid t.σ0) x) = t.ribbonGraph.blackEnd x' := rfl
    rw [hb, t.ribbonGraph.blackDegree_def]
    have hcard : Fintype.card {y : t.ribbonGraph.E //
          t.ribbonGraph.blackEnd y = t.ribbonGraph.blackEnd x'} =
        {y : Fin n | t.σ0.SameCycle x y}.ncard := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
      refine Fintype.card_congr
        (Equiv.subtypeEquiv (Equiv.refl _ : t.ribbonGraph.E ≃ Fin n) fun y ↦ ?_)
      rw [t.ribbonGraph.blackEnd_eq_blackEnd_iff, t.rotB_ribbonGraph]
      exact Equiv.Perm.sameCycle_comm
    exact hcard.trans (Equiv.Perm.ncard_setOf_sameCycle t.σ0 x)
  have huniv :
      Equiv.Perm.fullCycleType t.σ0 =
        (Finset.univ : Finset t.ribbonGraph.B).val.map t.ribbonGraph.blackDegree := by
    rw [Equiv.Perm.fullCycleType_eq_map_univ t.σ0 e (f := t.ribbonGraph.blackDegree) hdeg]
  rw [huniv, blackVertices_def, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr ?_ fun b _ ↦ (blackCapacity_inl t.ribbonGraph b)
  exact congrArg Finset.val (Finset.ext fun _ ↦ by simp)

/-- The multiset of `whiteCapacity` values over `whiteVertices t.ribbonGraph` equals the full
cycle partition `t.cycleData.2.1` of `t.σ1`. -/
theorem val_map_whiteCapacity_ribbonGraph {n : ℕ} (t : TauCeti.PermutationTriple n) :
    (whiteVertices t.ribbonGraph).val.map (whiteCapacity t.ribbonGraph) = t.cycleData.2.1 := by
  classical
  rw [t.cycleData_σ1, ← Equiv.Perm.fullCycleType_def]
  let e : Quotient (SameCycle.setoid t.σ1) ≃ t.ribbonGraph.W := Equiv.refl _
  have hdeg : ∀ x : Fin n,
      t.ribbonGraph.whiteDegree (e (Quotient.mk (SameCycle.setoid t.σ1) x)) =
        Function.minimalPeriod t.σ1 x := by
    intro x
    let x' : t.ribbonGraph.E := x
    have hw : e (Quotient.mk (SameCycle.setoid t.σ1) x) = t.ribbonGraph.whiteEnd x' := rfl
    rw [hw, t.ribbonGraph.whiteDegree_def]
    have hcard : Fintype.card {y : t.ribbonGraph.E //
          t.ribbonGraph.whiteEnd y = t.ribbonGraph.whiteEnd x'} =
        {y : Fin n | t.σ1.SameCycle x y}.ncard := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
      refine Fintype.card_congr
        (Equiv.subtypeEquiv (Equiv.refl _ : t.ribbonGraph.E ≃ Fin n) fun y ↦ ?_)
      rw [t.ribbonGraph.whiteEnd_eq_whiteEnd_iff, t.rotW_ribbonGraph]
      exact Equiv.Perm.sameCycle_comm
    exact hcard.trans (Equiv.Perm.ncard_setOf_sameCycle t.σ1 x)
  have huniv :
      Equiv.Perm.fullCycleType t.σ1 =
        (Finset.univ : Finset t.ribbonGraph.W).val.map t.ribbonGraph.whiteDegree := by
    rw [Equiv.Perm.fullCycleType_eq_map_univ t.σ1 e (f := t.ribbonGraph.whiteDegree) hdeg]
  rw [huniv, whiteVertices_def, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr ?_ fun w _ ↦ (whiteCapacity_inr t.ribbonGraph w)
  exact congrArg Finset.val (Finset.ext fun _ ↦ by simp)

/-- Every subset of `blackVertices Γ` has cardinality at most the sum of its `blackCapacity`
values, since every black vertex has positive degree. -/
theorem card_subset_le_sum_blackCapacity {Γ : TauCeti.BipartiteRibbonGraph.{u}}
    {S : Finset (Γ.B ⊕ Γ.W)} (hS : S ⊆ blackVertices Γ) :
    S.card ≤ ∑ v ∈ S, blackCapacity Γ v := by
  calc
    S.card = ∑ _ ∈ S, 1 := by simp
    _ ≤ ∑ v ∈ S, blackCapacity Γ v := by
      refine Finset.sum_le_sum fun v hv ↦ ?_
      obtain ⟨b, rfl⟩ := (mem_blackVertices Γ v).mp (hS hv)
      simpa [blackCapacity_inl] using Nat.succ_le_of_lt (Γ.blackDegree_pos b)

/-- Every subset `S ⊆ blackVertices Γ` satisfies the weighted Hall expansion inequality
`∑ v ∈ S, blackCapacity Γ v ≤ ∑ w ∈ neighborsIn (whiteVertices Γ) S, whiteCapacity Γ w`. -/
theorem sum_blackCapacity_le_sum_whiteCapacity_neighborsIn
    {Γ : TauCeti.BipartiteRibbonGraph.{u}} {S : Finset (Γ.B ⊕ Γ.W)}
    (hS : S ⊆ blackVertices Γ) :
    ∑ v ∈ S, blackCapacity Γ v ≤
      ∑ w ∈ (bipartiteDessinGraph Γ).neighborsIn (whiteVertices Γ) S, whiteCapacity Γ w := by
  rw [sum_blackCapacity_eq_card_filter hS,
    sum_whiteCapacity_eq_card_filter (SimpleGraph.neighborsIn_subset _ _ _)]
  refine Finset.card_le_card fun e he ↦ ?_
  have heS : Sum.inl (Γ.blackEnd e) ∈ S := (Finset.mem_filter.mp he).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ e,
    SimpleGraph.mem_neighborsIn.mpr ⟨(mem_whiteVertices Γ _).mpr ⟨Γ.whiteEnd e, rfl⟩,
      Sum.inl (Γ.blackEnd e), heS, ?_⟩⟩
  exact (bipartiteDessinGraph_adj_inl_inr Γ _ _).mpr ⟨e, rfl, rfl⟩

/-- Every subset `S ⊆ blackVertices Γ` satisfies the capacitated Hall condition into
`whiteVertices Γ` with capacity `whiteCapacity Γ`. -/
theorem card_subset_le_sum_whiteCapacity_neighborsIn
    {Γ : TauCeti.BipartiteRibbonGraph.{u}} {S : Finset (Γ.B ⊕ Γ.W)}
    (hS : S ⊆ blackVertices Γ) :
    S.card ≤
      ∑ w ∈ (bipartiteDessinGraph Γ).neighborsIn (whiteVertices Γ) S, whiteCapacity Γ w :=
  (card_subset_le_sum_blackCapacity hS).trans
    (sum_blackCapacity_le_sum_whiteCapacity_neighborsIn hS)

/-- Every subset of `whiteVertices Γ` has cardinality at most the sum of its `whiteCapacity`
values, since every white vertex has positive degree. -/
theorem card_subset_le_sum_whiteCapacity {Γ : TauCeti.BipartiteRibbonGraph.{u}}
    {S : Finset (Γ.B ⊕ Γ.W)} (hS : S ⊆ whiteVertices Γ) :
    S.card ≤ ∑ w ∈ S, whiteCapacity Γ w := by
  calc
    S.card = ∑ _ ∈ S, 1 := by simp
    _ ≤ ∑ w ∈ S, whiteCapacity Γ w := by
      refine Finset.sum_le_sum fun w hw ↦ ?_
      obtain ⟨w₀, rfl⟩ := (mem_whiteVertices Γ w).mp (hS hw)
      simpa [whiteCapacity_inr] using Nat.succ_le_of_lt (Γ.whiteDegree_pos w₀)

/-- Every subset `S ⊆ whiteVertices Γ` satisfies the symmetric weighted Hall expansion inequality
into `blackVertices Γ`. -/
theorem sum_whiteCapacity_le_sum_blackCapacity_neighborsIn
    {Γ : TauCeti.BipartiteRibbonGraph.{u}} {S : Finset (Γ.B ⊕ Γ.W)}
    (hS : S ⊆ whiteVertices Γ) :
    ∑ w ∈ S, whiteCapacity Γ w ≤
      ∑ v ∈ (bipartiteDessinGraph Γ).neighborsIn (blackVertices Γ) S, blackCapacity Γ v := by
  rw [sum_whiteCapacity_eq_card_filter hS,
    sum_blackCapacity_eq_card_filter (SimpleGraph.neighborsIn_subset _ _ _)]
  refine Finset.card_le_card fun e he ↦ ?_
  have heS : Sum.inr (Γ.whiteEnd e) ∈ S := (Finset.mem_filter.mp he).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ e,
    SimpleGraph.mem_neighborsIn.mpr ⟨(mem_blackVertices Γ _).mpr ⟨Γ.blackEnd e, rfl⟩,
      Sum.inr (Γ.whiteEnd e), heS, ?_⟩⟩
  exact (bipartiteDessinGraph_adj_inr_inl Γ _ _).mpr ⟨e, rfl, rfl⟩

/-- Every subset `S ⊆ whiteVertices Γ` satisfies the capacitated Hall condition into
`blackVertices Γ` with capacity `blackCapacity Γ`. -/
theorem card_subset_le_sum_blackCapacity_neighborsIn
    {Γ : TauCeti.BipartiteRibbonGraph.{u}} {S : Finset (Γ.B ⊕ Γ.W)}
    (hS : S ⊆ whiteVertices Γ) :
    S.card ≤
      ∑ v ∈ (bipartiteDessinGraph Γ).neighborsIn (blackVertices Γ) S, blackCapacity Γ v :=
  (card_subset_le_sum_whiteCapacity hS).trans
    (sum_whiteCapacity_le_sum_blackCapacity_neighborsIn hS)

/-- Unconditional existence of a capacitated master map from `blackVertices Γ` to
`whiteVertices Γ` with capacity `whiteCapacity Γ`. -/
theorem exists_isCapacitatedMasterMap_blackToWhite (Γ : TauCeti.BipartiteRibbonGraph.{u}) :
    ∃ m, (bipartiteDessinGraph Γ).IsCapacitatedMasterMap
      (blackVertices Γ) (whiteVertices Γ) (whiteCapacity Γ) m :=
  SimpleGraph.exists_isCapacitatedMasterMap_of_hall fun _ hS ↦
    card_subset_le_sum_whiteCapacity_neighborsIn hS

/-- Unconditional existence of a capacitated master map from `whiteVertices Γ` to
`blackVertices Γ` with capacity `blackCapacity Γ`. -/
theorem exists_isCapacitatedMasterMap_whiteToBlack (Γ : TauCeti.BipartiteRibbonGraph.{u}) :
    ∃ m, (bipartiteDessinGraph Γ).IsCapacitatedMasterMap
      (whiteVertices Γ) (blackVertices Γ) (blackCapacity Γ) m :=
  SimpleGraph.exists_isCapacitatedMasterMap_of_hall fun _ hS ↦
    card_subset_le_sum_blackCapacity_neighborsIn hS

/-- The sum of the fiber cardinalities of a capacitated master map over its target set equals the
cardinality of its source set. -/
theorem sum_card_filter_eq_of_isCapacitatedMasterMap {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {X Y : Finset V} {cap : V → ℕ} {m : V → V}
    (hm : G.IsCapacitatedMasterMap X Y cap m) :
    ∑ y ∈ Y, (X.filter fun x ↦ m x = y).card = X.card :=
  (Finset.card_eq_sum_card_fiberwise (t := Y) fun x hx ↦ (hm.1 x hx).1).symm

/-- **Capacitated master-map degree-sum and partition realization for generating triples.** For any
generating triple `g` of a degree-`n` passport `P`:
1. the multiset of `blackCapacity` values over `blackVertices` equals `P.lam0`;
2. the multiset of `whiteCapacity` values over `whiteVertices` equals `P.lam1`;
3. both capacity sums equal `n`;
4. there exist bidirectional capacitated master maps between `blackVertices` and `whiteVertices`
   whose fiber sums equal `P.lam0.card` and `P.lam1.card`, respectively. -/
theorem capacitatedMasterMap_degreeSum_identity {n : ℕ} {P : TauCeti.PassportSpec n}
    (g : P.GeneratingTriple) :
    let Γ := g.1.ribbonGraph
    let G := bipartiteDessinGraph Γ
    let X := blackVertices Γ
    let Y := whiteVertices Γ
    X.val.map (blackCapacity Γ) = P.lam0 ∧
      Y.val.map (whiteCapacity Γ) = P.lam1 ∧
      ∑ v ∈ X, blackCapacity Γ v = n ∧
      ∑ w ∈ Y, whiteCapacity Γ w = n ∧
      (∃ m, G.IsCapacitatedMasterMap X Y (whiteCapacity Γ) m ∧
        ∑ y ∈ Y, (X.filter fun x ↦ m x = y).card = P.lam0.card) ∧
      (∃ m', G.IsCapacitatedMasterMap Y X (blackCapacity Γ) m' ∧
        ∑ x ∈ X, (Y.filter fun y ↦ m' y = x).card = P.lam1.card) := by
  intro Γ G X Y
  have hgen := (TauCeti.PassportSpec.isGeneratingTriple_iff).mp g.2
  have hmap0 : X.val.map (blackCapacity Γ) = P.lam0 :=
    (val_map_blackCapacity_ribbonGraph g.1).trans hgen.2.1
  have hmap1 : Y.val.map (whiteCapacity Γ) = P.lam1 :=
    (val_map_whiteCapacity_ribbonGraph g.1).trans hgen.2.2.1
  have hsum0 : ∑ v ∈ X, blackCapacity Γ v = n :=
    (sum_blackCapacity_blackVertices Γ).trans g.1.card_E_ribbonGraph
  have hsum1 : ∑ w ∈ Y, whiteCapacity Γ w = n :=
    (sum_whiteCapacity_whiteVertices Γ).trans g.1.card_E_ribbonGraph
  have hcardX : X.card = P.lam0.card := by
    have := congrArg Multiset.card hmap0
    simpa [Multiset.card_map] using this
  have hcardY : Y.card = P.lam1.card := by
    have := congrArg Multiset.card hmap1
    simpa [Multiset.card_map] using this
  obtain ⟨m, hm⟩ := exists_isCapacitatedMasterMap_blackToWhite Γ
  obtain ⟨m', hm'⟩ := exists_isCapacitatedMasterMap_whiteToBlack Γ
  refine ⟨hmap0, hmap1, hsum0, hsum1, ?_, ?_⟩
  · exact ⟨m, hm, (sum_card_filter_eq_of_isCapacitatedMasterMap hm).trans hcardX⟩
  · exact ⟨m', hm', (sum_card_filter_eq_of_isCapacitatedMasterMap hm').trans hcardY⟩

end CapacitatedMasterMap

/-! ### 3. Uniform and Bounded Branch-Order `1`-to-`r` Master Maps -/

section UniformOneToRMasterMap

/-- If every cycle length of `t.σ1` is at most `r`, then `bipartiteDessinGraph t.ribbonGraph`
admits a `1`-to-`r` master map from `blackVertices` to `whiteVertices` and satisfies the uniform
Hall expansion inequality `S.card ≤ r * (neighborsIn ...).card`. -/
theorem bipartiteDessin_oneToRMasterMap_of_le {n r : ℕ} {t : TauCeti.PermutationTriple n}
    (hr : ∀ k ∈ t.cycleData.2.1, k ≤ r) :
    ∃ m,
      (bipartiteDessinGraph t.ribbonGraph).IsOneToRMasterMap
        (blackVertices t.ribbonGraph) (whiteVertices t.ribbonGraph) r m ∧
      ∀ S ⊆ blackVertices t.ribbonGraph,
        S.card ≤
          r * ((bipartiteDessinGraph t.ribbonGraph).neighborsIn
            (whiteVertices t.ribbonGraph) S).card := by
  have hcap : ∀ w ∈ whiteVertices t.ribbonGraph, whiteCapacity t.ribbonGraph w ≤ r := by
    intro w hw
    have hmem : whiteCapacity t.ribbonGraph w ∈
        (whiteVertices t.ribbonGraph).val.map (whiteCapacity t.ribbonGraph) :=
      Multiset.mem_map.mpr ⟨w, Finset.mem_val.mpr hw, rfl⟩
    rw [val_map_whiteCapacity_ribbonGraph] at hmem
    exact hr _ hmem
  obtain ⟨m, hm⟩ := exists_isCapacitatedMasterMap_blackToWhite t.ribbonGraph
  have hm1r : (bipartiteDessinGraph t.ribbonGraph).IsOneToRMasterMap
      (blackVertices t.ribbonGraph) (whiteVertices t.ribbonGraph) r m := by
    rw [SimpleGraph.isOneToRMasterMap_def]
    exact hm.mono_cap hcap
  have hhall : ∀ S ⊆ blackVertices t.ribbonGraph,
      S.card ≤
        r * ((bipartiteDessinGraph t.ribbonGraph).neighborsIn
          (whiteVertices t.ribbonGraph) S).card :=
    (SimpleGraph.exists_isOneToRMasterMap_iff_hall _ _ _ _).mp ⟨m, hm1r⟩
  exact ⟨m, hm1r, hhall⟩

/-- **Uniform branch-order `1`-to-`r` master-map realization for generating triples (black to
white).** If every cycle of `P.lam1` has length `r`, then for every generating triple `g` of `P`,
`bipartiteDessinGraph g.1.ribbonGraph` admits a `1`-to-`r` master map from `blackVertices` to
`whiteVertices`, satisfies the uniform Hall bound, and satisfies `P.lam0.card ≤ r * P.lam1.card`
and `r * P.lam1.card = n`. -/
theorem bipartiteDessin_oneToRMasterMap_of_triple {n r : ℕ} {P : TauCeti.PassportSpec n}
    (g : P.GeneratingTriple) (hr : ∀ k ∈ P.lam1, k = r) :
    (∃ m,
      (bipartiteDessinGraph g.1.ribbonGraph).IsOneToRMasterMap
        (blackVertices g.1.ribbonGraph) (whiteVertices g.1.ribbonGraph) r m) ∧
      (∀ S ⊆ blackVertices g.1.ribbonGraph,
        S.card ≤
          r * ((bipartiteDessinGraph g.1.ribbonGraph).neighborsIn
            (whiteVertices g.1.ribbonGraph) S).card) ∧
      P.lam0.card ≤ r * P.lam1.card ∧
      r * P.lam1.card = n := by
  have hgen := (TauCeti.PassportSpec.isGeneratingTriple_iff).mp g.2
  have hle : ∀ k ∈ g.1.cycleData.2.1, k ≤ r := by
    intro k hk
    rw [hgen.2.2.1] at hk
    exact (hr k hk).le
  obtain ⟨m, hm, hhall⟩ := bipartiteDessin_oneToRMasterMap_of_le hle
  have hmul : r * P.lam1.card = n := by
    have hrep : P.lam1 = Multiset.replicate P.lam1.card r :=
      Multiset.eq_replicate_card.mpr hr
    have hsum : P.lam1.sum = n := by
      rw [← hgen.2.2.1]
      exact congrArg (fun p ↦ p.2.1) (TauCeti.PermutationTriple.sum_cycleData g.1)
    rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_comm] at hsum
    exact hsum
  have hcard : P.lam0.card ≤ r * P.lam1.card := by
    have hX : (blackVertices g.1.ribbonGraph).card = P.lam0.card := by
      have := congrArg Multiset.card
        ((val_map_blackCapacity_ribbonGraph g.1).trans hgen.2.1)
      simpa [Multiset.card_map] using this
    have hY : (whiteVertices g.1.ribbonGraph).card = P.lam1.card := by
      have := congrArg Multiset.card
        ((val_map_whiteCapacity_ribbonGraph g.1).trans hgen.2.2.1)
      simpa [Multiset.card_map] using this
    have hN : ((bipartiteDessinGraph g.1.ribbonGraph).neighborsIn
          (whiteVertices g.1.ribbonGraph) (blackVertices g.1.ribbonGraph)).card ≤
        (whiteVertices g.1.ribbonGraph).card :=
      Finset.card_le_card (SimpleGraph.neighborsIn_subset _ _ _)
    calc
      P.lam0.card = (blackVertices g.1.ribbonGraph).card := hX.symm
      _ ≤ r * ((bipartiteDessinGraph g.1.ribbonGraph).neighborsIn
            (whiteVertices g.1.ribbonGraph) (blackVertices g.1.ribbonGraph)).card :=
        hhall _ Finset.Subset.rfl
      _ ≤ r * (whiteVertices g.1.ribbonGraph).card := Nat.mul_le_mul_left r hN
      _ = r * P.lam1.card := by rw [hY]
  exact ⟨⟨m, hm⟩, hhall, hcard, hmul⟩

/-- **Symmetric uniform branch-order `1`-to-`r` master-map realization (white to black).** If every
cycle of `P.lam0` has length `r`, then for every generating triple `g` of `P`,
`bipartiteDessinGraph g.1.ribbonGraph` admits a `1`-to-`r` master map from `whiteVertices` to
`blackVertices`, satisfies the uniform Hall bound, and satisfies `P.lam1.card ≤ r * P.lam0.card`
and `r * P.lam0.card = n`. -/
theorem bipartiteDessin_oneToRMasterMap_whiteToBlack_of_triple {n r : ℕ}
    {P : TauCeti.PassportSpec n} (g : P.GeneratingTriple) (hr : ∀ k ∈ P.lam0, k = r) :
    (∃ m,
      (bipartiteDessinGraph g.1.ribbonGraph).IsOneToRMasterMap
        (whiteVertices g.1.ribbonGraph) (blackVertices g.1.ribbonGraph) r m) ∧
      (∀ S ⊆ whiteVertices g.1.ribbonGraph,
        S.card ≤
          r * ((bipartiteDessinGraph g.1.ribbonGraph).neighborsIn
            (blackVertices g.1.ribbonGraph) S).card) ∧
      P.lam1.card ≤ r * P.lam0.card ∧
      r * P.lam0.card = n := by
  have hgen := (TauCeti.PassportSpec.isGeneratingTriple_iff).mp g.2
  have hcap : ∀ v ∈ blackVertices g.1.ribbonGraph, blackCapacity g.1.ribbonGraph v ≤ r := by
    intro v hv
    have hmem : blackCapacity g.1.ribbonGraph v ∈
        (blackVertices g.1.ribbonGraph).val.map (blackCapacity g.1.ribbonGraph) :=
      Multiset.mem_map.mpr ⟨v, Finset.mem_val.mpr hv, rfl⟩
    rw [val_map_blackCapacity_ribbonGraph, hgen.2.1] at hmem
    exact (hr _ hmem).le
  obtain ⟨m, hm⟩ := exists_isCapacitatedMasterMap_whiteToBlack g.1.ribbonGraph
  have hm1r : (bipartiteDessinGraph g.1.ribbonGraph).IsOneToRMasterMap
      (whiteVertices g.1.ribbonGraph) (blackVertices g.1.ribbonGraph) r m := by
    rw [SimpleGraph.isOneToRMasterMap_def]
    exact hm.mono_cap hcap
  have hhall : ∀ S ⊆ whiteVertices g.1.ribbonGraph,
      S.card ≤
        r * ((bipartiteDessinGraph g.1.ribbonGraph).neighborsIn
          (blackVertices g.1.ribbonGraph) S).card :=
    (SimpleGraph.exists_isOneToRMasterMap_iff_hall _ _ _ _).mp ⟨m, hm1r⟩
  have hmul : r * P.lam0.card = n := by
    have hrep : P.lam0 = Multiset.replicate P.lam0.card r :=
      Multiset.eq_replicate_card.mpr hr
    have hsum : P.lam0.sum = n := by
      rw [← hgen.2.1]
      exact congrArg (fun p ↦ p.1) (TauCeti.PermutationTriple.sum_cycleData g.1)
    rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_comm] at hsum
    exact hsum
  have hcard : P.lam1.card ≤ r * P.lam0.card := by
    have hX : (blackVertices g.1.ribbonGraph).card = P.lam0.card := by
      have := congrArg Multiset.card
        ((val_map_blackCapacity_ribbonGraph g.1).trans hgen.2.1)
      simpa [Multiset.card_map] using this
    have hY : (whiteVertices g.1.ribbonGraph).card = P.lam1.card := by
      have := congrArg Multiset.card
        ((val_map_whiteCapacity_ribbonGraph g.1).trans hgen.2.2.1)
      simpa [Multiset.card_map] using this
    have hN : ((bipartiteDessinGraph g.1.ribbonGraph).neighborsIn
          (blackVertices g.1.ribbonGraph) (whiteVertices g.1.ribbonGraph)).card ≤
        (blackVertices g.1.ribbonGraph).card :=
      Finset.card_le_card (SimpleGraph.neighborsIn_subset _ _ _)
    calc
      P.lam1.card = (whiteVertices g.1.ribbonGraph).card := hY.symm
      _ ≤ r * ((bipartiteDessinGraph g.1.ribbonGraph).neighborsIn
            (blackVertices g.1.ribbonGraph) (whiteVertices g.1.ribbonGraph)).card :=
        hhall _ Finset.Subset.rfl
      _ ≤ r * (blackVertices g.1.ribbonGraph).card := Nat.mul_le_mul_left r hN
      _ = r * P.lam0.card := by rw [hX]
  exact ⟨⟨m, hm1r⟩, hhall, hcard, hmul⟩

end UniformOneToRMasterMap

/-! ### 4. Tree-Passport Euler and Genus-Zero Characterizations -/

section TreePassport

private def edgeToSym2 (Γ : TauCeti.BipartiteRibbonGraph.{u}) (e : Γ.E) :
    Sym2 (Γ.B ⊕ Γ.W) :=
  s(.inl (Γ.blackEnd e), .inr (Γ.whiteEnd e))

private lemma image_edgeToSym2_eq_edgeFinset (Γ : TauCeti.BipartiteRibbonGraph.{u}) :
    Finset.univ.image (edgeToSym2 Γ) = (bipartiteDessinGraph Γ).edgeFinset := by
  ext x
  induction x using Sym2.ind with | _ u v =>
  simp only [Finset.mem_image, Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset,
    SimpleGraph.mem_edgeSet]
  cases u with
  | inl b =>
    cases v with
    | inl b' =>
      simp only [not_bipartiteDessinGraph_adj_inl_inl, iff_false, not_exists]
      intro e he
      simp [edgeToSym2] at he
    | inr w =>
      rw [bipartiteDessinGraph_adj_inl_inr]
      constructor
      · rintro ⟨e, he⟩
        simp only [edgeToSym2, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
          and_false, or_false] at he
        exact ⟨e, he.1, he.2⟩
      · rintro ⟨e, rfl, rfl⟩
        exact ⟨e, rfl⟩
  | inr w =>
    cases v with
    | inl b =>
      rw [bipartiteDessinGraph_adj_inr_inl]
      constructor
      · rintro ⟨e, he⟩
        simp only [edgeToSym2, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
          false_and, false_or] at he
        exact ⟨e, he.1, he.2⟩
      · rintro ⟨e, rfl, rfl⟩
        exact ⟨e, Sym2.eq_swap⟩
    | inr w' =>
      simp only [not_bipartiteDessinGraph_adj_inr_inr, iff_false, not_exists]
      intro e he
      simp [edgeToSym2] at he

/-- The simple edge count of `bipartiteDessinGraph Γ` is at most the ribbon-graph dart count
`Fintype.card Γ.E`. -/
theorem card_edgeFinset_bipartiteDessinGraph_le (Γ : TauCeti.BipartiteRibbonGraph.{u}) :
    (bipartiteDessinGraph Γ).edgeFinset.card ≤ Fintype.card Γ.E := by
  rw [← image_edgeToSym2_eq_edgeFinset Γ]
  exact (Finset.card_image_le).trans_eq (Finset.card_univ)

/-- The simple edge count of `bipartiteDessinGraph Γ` equals `Fintype.card Γ.E` if and only if
no two distinct darts share both endpoints (i.e., `e ↦ (Γ.blackEnd e, Γ.whiteEnd e)` is
injective). -/
theorem card_edgeFinset_bipartiteDessinGraph_eq_iff (Γ : TauCeti.BipartiteRibbonGraph.{u}) :
    (bipartiteDessinGraph Γ).edgeFinset.card = Fintype.card Γ.E ↔
      Function.Injective (fun e : Γ.E ↦ (Γ.blackEnd e, Γ.whiteEnd e)) := by
  rw [← image_edgeToSym2_eq_edgeFinset Γ, ← Finset.card_univ (α := Γ.E)]
  rw [Finset.card_image_iff]
  constructor
  · intro hinj e₁ e₂ heq
    have h1 : (edgeToSym2 Γ) e₁ = (edgeToSym2 Γ) e₂ :=
      congrArg (fun p : Γ.B × Γ.W ↦ s(Sum.inl p.1, Sum.inr p.2)) heq
    exact hinj (Finset.mem_coe.mpr (Finset.mem_univ e₁))
      (Finset.mem_coe.mpr (Finset.mem_univ e₂)) h1
  · intro hinj e₁ _ e₂ _ heq
    simp only [edgeToSym2, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      and_false, or_false] at heq
    exact hinj (Prod.ext heq.1 heq.2)

/-- For a connected finite bipartite ribbon graph `Γ`, the underlying simple graph
`bipartiteDessinGraph Γ` is a tree with `Fintype.card Γ.E` simple edges if and only if
`Γ.eulerChar = 2` and `Γ.faceCount = 1`. -/
theorem isTree_and_card_edgeFinset_bipartiteDessinGraph_iff_ribbonGraph
    {Γ : TauCeti.BipartiteRibbonGraph.{u}} (hΓ : Γ.IsConnected) :
    ((bipartiteDessinGraph Γ).IsTree ∧
        (bipartiteDessinGraph Γ).edgeFinset.card = Fintype.card Γ.E) ↔
      (Γ.eulerChar = 2 ∧ Γ.faceCount = 1) := by
  have hconn : (bipartiteDessinGraph Γ).Connected :=
    (connected_bipartiteDessinGraph_iff Γ).mpr hΓ
  have hFpos : 1 ≤ Γ.faceCount := by
    have hE : Nonempty Γ.E := ((Γ.isConnected_def).mp hΓ).1
    have : Nonempty Γ.Face := Nonempty.map (Quotient.mk _) hE
    rw [Γ.faceCount_def]
    exact Fintype.card_pos
  have heuler_le : Γ.eulerChar ≤ 2 := hΓ.eulerChar_le_two
  rw [Γ.eulerChar_def] at heuler_le
  have hle_edge : (bipartiteDessinGraph Γ).edgeFinset.card ≤ Fintype.card Γ.E :=
    card_edgeFinset_bipartiteDessinGraph_le Γ
  have hconn_card :
      Fintype.card Γ.B + Fintype.card Γ.W ≤ (bipartiteDessinGraph Γ).edgeFinset.card + 1 := by
    have h := hconn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sum,
      ← SimpleGraph.edgeFinset_card] at h
    exact h
  have htree_iff : (bipartiteDessinGraph Γ).IsTree ↔
      (bipartiteDessinGraph Γ).edgeFinset.card + 1 = Fintype.card Γ.B + Fintype.card Γ.W := by
    rw [SimpleGraph.isTree_iff_connected_and_card, and_iff_right hconn,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sum,
      ← SimpleGraph.edgeFinset_card]
  rw [htree_iff, Γ.eulerChar_def]
  constructor
  · rintro ⟨ht, he⟩
    omega
  · rintro ⟨hchi, hf⟩
    omega

/-- **Tree-passport Euler and unicellular characterization.** For a generating triple `g` of a
passport `P` of nonzero degree `n` with pretransitive reference group `P.G`,
`bipartiteDessinGraph g.1.ribbonGraph` is a tree with `n` simple edges if and only if
`g.1.eulerChar = 2` and `P.laminf = {n}`. -/
theorem treePassport_eulerGenusZero_iff {n : ℕ} {P : TauCeti.PassportSpec n}
    (hn : n ≠ 0) (hG : MulAction.IsPretransitive P.G (Fin n)) (g : P.GeneratingTriple) :
    ((bipartiteDessinGraph g.1.ribbonGraph).IsTree ∧
        (bipartiteDessinGraph g.1.ribbonGraph).edgeFinset.card = n) ↔
      (g.1.eulerChar = 2 ∧ P.laminf = {n}) := by
  have hΓconn : g.1.ribbonGraph.IsConnected :=
    g.1.isConnected_ribbonGraph.mpr (g.2.isConnected hn hG)
  have hcardE : Fintype.card g.1.ribbonGraph.E = n := g.1.card_E_ribbonGraph
  have heuler : g.1.ribbonGraph.eulerChar = g.1.eulerChar := g.1.eulerChar_ribbonGraph
  have hgen := (TauCeti.PassportSpec.isGeneratingTriple_iff).mp g.2
  have hface : g.1.ribbonGraph.faceCount = 1 ↔ P.laminf = {n} := by
    rw [g.1.faceCount_ribbonGraph, Equiv.Perm.orbitCount_eq_card_parts_partition,
      ← g.1.cycleData_σinf, hgen.2.2.2, Multiset.card_eq_one]
    constructor
    · rintro ⟨k, hk⟩
      have hsum : P.laminf.sum = n := by
        rw [← hgen.2.2.2]
        exact congrArg (fun p ↦ p.2.2) (TauCeti.PermutationTriple.sum_cycleData g.1)
      rw [hk, Multiset.sum_singleton] at hsum
      exact hsum ▸ hk
    · intro h
      exact ⟨n, h⟩
  have hlhs : (bipartiteDessinGraph g.1.ribbonGraph).edgeFinset.card = n ↔
      (bipartiteDessinGraph g.1.ribbonGraph).edgeFinset.card =
        Fintype.card g.1.ribbonGraph.E := by
    rw [hcardE]
  rw [and_congr_right' hlhs,
    isTree_and_card_edgeFinset_bipartiteDessinGraph_iff_ribbonGraph hΓconn, heuler, hface]

/-- **Unicellular tree-passport genus-zero equivalence.** Under the unicellular hypothesis
`P.laminf = {n}`, `bipartiteDessinGraph g.1.ribbonGraph` is a tree with `n` simple edges if and
only if `g.1.genus = 0`. -/
theorem treePassport_eulerGenusZero_of_laminf_iff {n : ℕ} {P : TauCeti.PassportSpec n}
    (hn : n ≠ 0) (hG : MulAction.IsPretransitive P.G (Fin n)) (hinf : P.laminf = {n})
    (g : P.GeneratingTriple) :
    ((bipartiteDessinGraph g.1.ribbonGraph).IsTree ∧
        (bipartiteDessinGraph g.1.ribbonGraph).edgeFinset.card = n) ↔
      g.1.genus = 0 := by
  rw [treePassport_eulerGenusZero_iff hn hG g, and_iff_left hinf]
  have hconn : g.1.IsConnected := g.2.isConnected hn hG
  have h2g := hconn.two_sub_two_mul_genus
  omega

/-- **Unconditional tree-passport genus-zero and unicellular equivalence.** For any generating
triple `g` of a passport `P` of nonzero degree `n` with pretransitive `P.G`,
`bipartiteDessinGraph g.1.ribbonGraph` is a tree with `n` simple edges if and only if
`g.1.genus = 0` and `P.laminf = {n}`. -/
theorem treePassport_genusZero_iff {n : ℕ} {P : TauCeti.PassportSpec n}
    (hn : n ≠ 0) (hG : MulAction.IsPretransitive P.G (Fin n)) (g : P.GeneratingTriple) :
    ((bipartiteDessinGraph g.1.ribbonGraph).IsTree ∧
        (bipartiteDessinGraph g.1.ribbonGraph).edgeFinset.card = n) ↔
      (g.1.genus = 0 ∧ P.laminf = {n}) := by
  rw [treePassport_eulerGenusZero_iff hn hG g]
  have hconn : g.1.IsConnected := g.2.isConnected hn hG
  have h2g := hconn.two_sub_two_mul_genus
  exact and_congr_left' (by omega)

end TreePassport

/-! ### 5. Positive and Sharpness Witnesses -/

section Witnesses

/-- Positive and negative sharpness witness for uniform `1`-to-`2` master maps on
`TauCeti.PermutationTriple.chebyshevTriple`:
1. the uniform branch order at `1` is `r = 2`;
2. sending every black vertex to the unique white vertex `w₀ = whiteEnd 0` is an explicit
   `1`-to-`2` master map;
3. no `1`-to-`1` master map exists;
4. `bipartiteDessinGraph chebyshevTriple.ribbonGraph` is a tree with `2` simple edges, and
   `chebyshevTriple.genus = 0`. -/
private theorem chebyshevTriple_uniformOneToTwoMasterMap_witness :
    let t := TauCeti.PermutationTriple.chebyshevTriple
    let Γ := t.ribbonGraph
    let G := bipartiteDessinGraph Γ
    let X := blackVertices Γ
    let Y := whiteVertices Γ
    let m : Γ.B ⊕ Γ.W → Γ.B ⊕ Γ.W := fun _ ↦ .inr (t.ribbonGraph.whiteEnd (0 : Fin 2))
    (∀ k ∈ t.cycleData.2.1, k = 2) ∧
      G.IsOneToRMasterMap X Y 2 m ∧
      (¬ ∃ m', G.IsOneToRMasterMap X Y 1 m') ∧
      G.IsTree ∧
      G.edgeFinset.card = 2 ∧
      t.genus = 0 := by
  intro t Γ G X Y m
  have hunif : ∀ k ∈ t.cycleData.2.1, k = 2 := by
    intro k hk
    rw [TauCeti.PermutationTriple.cycleData_chebyshevTriple] at hk
    exact Multiset.mem_singleton.mp hk
  have hcardB : X.card = 2 := by
    rw [card_blackVertices]
    exact TauCeti.BipartiteRibbonGraph.card_B_segmentDessin
  have hcardW : Y.card = 1 := by
    rw [card_whiteVertices]
    exact TauCeti.BipartiteRibbonGraph.card_W_segmentDessin
  have h12 : G.IsOneToRMasterMap X Y 2 m := by
    rw [SimpleGraph.isOneToRMasterMap_iff_card_filter]
    refine ⟨fun x hx ↦ ?_, fun y _ ↦ ?_⟩
    · obtain ⟨b, rfl⟩ := (mem_blackVertices Γ x).mp hx
      obtain ⟨e, rfl⟩ := Γ.blackEnd_surjective b
      refine ⟨(mem_whiteVertices Γ _).mpr ⟨t.ribbonGraph.whiteEnd (0 : Fin 2), rfl⟩,
        (bipartiteDessinGraph_adj_inl_inr Γ _ _).mpr ⟨e, rfl, ?_⟩⟩
      change Quotient.mk (SameCycle.setoid t.σ1) e =
        Quotient.mk (SameCycle.setoid t.σ1) (0 : Fin 2)
      apply Quotient.sound
      rw [TauCeti.PermutationTriple.chebyshevTriple_σ1]
      have he : ∀ i : Fin 2, (Equiv.swap (0 : Fin 2) 1).SameCycle i 0 := by
        intro i
        fin_cases i
        · exact SameCycle.rfl
        · exact ⟨1, by decide⟩
      exact he e
    · exact (Finset.card_filter_le _ _).trans hcardB.le
  have hno11 : ¬ ∃ m', G.IsOneToRMasterMap X Y 1 m' := by
    rw [SimpleGraph.exists_isOneToRMasterMap_iff_hall]
    intro h
    have hX := h X Finset.Subset.rfl
    have hN : (G.neighborsIn Y X).card ≤ Y.card :=
      Finset.card_le_card (SimpleGraph.neighborsIn_subset _ _ _)
    omega
  have hΓconn : Γ.IsConnected :=
    t.isConnected_ribbonGraph.mpr TauCeti.PermutationTriple.isConnected_chebyshevTriple
  have htree_edge : G.IsTree ∧ G.edgeFinset.card = 2 := by
    rw [← t.card_E_ribbonGraph,
      isTree_and_card_edgeFinset_bipartiteDessinGraph_iff_ribbonGraph hΓconn]
    exact ⟨TauCeti.BipartiteRibbonGraph.eulerChar_segmentDessin,
      TauCeti.BipartiteRibbonGraph.faceCount_segmentDessin⟩
  exact ⟨hunif, h12, hno11, htree_edge.1, htree_edge.2,
    TauCeti.PermutationTriple.genus_chebyshevTriple⟩

/-- Concrete degree-`3` generating-triple tree-passport witness:
`t := ofTwo (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2)` generates `⊤ : Subgroup (Perm (Fin 3))`
with passport `⟨⊤, {2, 1}, {2, 1}, {3}⟩`, `bipartiteDessinGraph t.ribbonGraph` is a tree with `3`
simple edges, `t.genus = 0`, and the explicit map sending `blackEnd 0` to `whiteEnd 0` and
`blackEnd 2` to `whiteEnd 2` is a capacitated master map with capacity `whiteCapacity`. -/
private theorem pathTreePassport_fin3_witness :
    let t : TauCeti.PermutationTriple 3 :=
      TauCeti.PermutationTriple.ofTwo (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2)
    let P : TauCeti.PassportSpec 3 := ⟨⊤, {2, 1}, {2, 1}, {3}⟩
    let Γ := t.ribbonGraph
    let G := bipartiteDessinGraph Γ
    let m : Γ.B ⊕ Γ.W → Γ.B ⊕ Γ.W := fun
      | .inl b => if b = t.ribbonGraph.blackEnd (0 : Fin 3)
          then .inr (t.ribbonGraph.whiteEnd (0 : Fin 3))
          else .inr (t.ribbonGraph.whiteEnd (2 : Fin 3))
      | .inr w => .inr w
    P.IsGeneratingTriple t ∧
      t.IsConnected ∧
      G.IsTree ∧
      G.edgeFinset.card = 3 ∧
      t.genus = 0 ∧
      G.IsCapacitatedMasterMap (blackVertices Γ) (whiteVertices Γ) (whiteCapacity Γ) m := by
  intro t P Γ G m
  have hσinf : t.σinf = finRotate 3 := by
    ext i
    fin_cases i <;> decide
  have hmono : t.monodromyGroup = ⊤ := by
    refine top_le_iff.mp ?_
    have hadj : (1 : Fin 3) = finRotate 3 0 := by decide
    have hcl : Subgroup.closure {finRotate 3, Equiv.swap (0 : Fin 3) (finRotate 3 0)} = ⊤ :=
      Equiv.Perm.closure_cycle_adjacent_swap isCycle_finRotate support_finRotate 0
    rw [← hcl, Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hσinf ▸ t.σinf_mem_monodromyGroup
    · rw [← hadj]
      exact t.σ0_mem_monodromyGroup
  have hpart0 : t.cycleData.1 = {2, 1} := by
    rw [t.cycleData_σ0, TauCeti.PermutationTriple.ofTwo_σ0,
      Equiv.Perm.parts_partition_swap (by decide : (0 : Fin 3) ≠ 1)]
    simp
  have hpart1 : t.cycleData.2.1 = {2, 1} := by
    rw [t.cycleData_σ1, TauCeti.PermutationTriple.ofTwo_σ1,
      Equiv.Perm.parts_partition_swap (by decide : (1 : Fin 3) ≠ 2)]
    simp
  have hpartinf : t.cycleData.2.2 = {3} := by
    rw [t.cycleData_σinf, hσinf]
    exact TauCeti.parts_partition_finRotate (by decide)
  have hgen : P.IsGeneratingTriple t :=
    (TauCeti.PassportSpec.isGeneratingTriple_iff).mpr ⟨hmono, hpart0, hpart1, hpartinf⟩
  have htop : MulAction.IsPretransitive (⊤ : Subgroup (Perm (Fin 3))) (Fin 3) :=
    ⟨fun x y ↦ ⟨⟨Equiv.swap x y, Subgroup.mem_top _⟩, Equiv.swap_apply_left x y⟩⟩
  have hconn : t.IsConnected := hgen.isConnected (by decide) htop
  let g : P.GeneratingTriple := ⟨t, hgen⟩
  have htree_edge : G.IsTree ∧ G.edgeFinset.card = 3 :=
    (treePassport_eulerGenusZero_iff (n := 3) (P := P) (by decide) htop g).mpr
      ⟨by
        rw [t.eulerChar_eq_cycleCounts, t.cycleCounts_eq_card_cycleData, hpart0, hpart1, hpartinf]
        norm_num, rfl⟩
  have hgenus : t.genus = 0 :=
    (treePassport_genusZero_iff (n := 3) (P := P) (by decide) htop g).mp htree_edge |>.1
  have hm_cap : G.IsCapacitatedMasterMap (blackVertices Γ) (whiteVertices Γ)
      (whiteCapacity Γ) m := by
    rw [SimpleGraph.isCapacitatedMasterMap_iff_card_filter]
    have h01 : t.ribbonGraph.blackEnd (1 : Fin 3) = t.ribbonGraph.blackEnd (0 : Fin 3) := by
      change Quotient.mk (SameCycle.setoid t.σ0) 1 = Quotient.mk (SameCycle.setoid t.σ0) 0
      apply Quotient.sound
      rw [TauCeti.PermutationTriple.ofTwo_σ0]
      exact ⟨1, by decide⟩
    have hne_w02 : t.ribbonGraph.whiteEnd (0 : Fin 3) ≠ t.ribbonGraph.whiteEnd (2 : Fin 3) := by
      intro h
      have hs : t.σ1.SameCycle 0 2 := Quotient.exact h
      rw [TauCeti.PermutationTriple.ofTwo_σ1] at hs
      have h02 := hs.apply_eq_of_apply_eq (f := fun i : Fin 3 ↦ decide (i = 0))
        (fun i ↦ by fin_cases i <;> decide)
      exact absurd h02 (by decide)
    have hfin_eq : ∀ i : Fin 3, t.ribbonGraph.blackEnd i ≠
        t.ribbonGraph.blackEnd (0 : Fin 3) →
        t.ribbonGraph.blackEnd i = t.ribbonGraph.blackEnd (2 : Fin 3) := by
      intro i hi
      fin_cases i
      · exact False.elim (hi rfl)
      · exact False.elim (hi h01)
      · rfl
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨b, rfl⟩ := (mem_blackVertices Γ x).mp hx
      by_cases hbe : b = t.ribbonGraph.blackEnd (0 : Fin 3)
      · have hm0 : m (.inl b) = .inr (t.ribbonGraph.whiteEnd (0 : Fin 3)) :=
          ite_eq_left_iff.mpr fun h ↦ False.elim (h hbe)
        rw [hm0]
        exact ⟨(mem_whiteVertices Γ _).mpr ⟨t.ribbonGraph.whiteEnd (0 : Fin 3), rfl⟩,
          (bipartiteDessinGraph_adj_inl_inr Γ _ _).mpr ⟨(0 : Fin 3), hbe.symm, rfl⟩⟩
      · obtain ⟨e, rfl⟩ := Γ.blackEnd_surjective b
        have hbe2 : t.ribbonGraph.blackEnd e = t.ribbonGraph.blackEnd (2 : Fin 3) :=
          hfin_eq e hbe
        have hm2 : m (.inl (t.ribbonGraph.blackEnd e)) =
            .inr (t.ribbonGraph.whiteEnd (2 : Fin 3)) :=
          ite_eq_right_iff.mpr fun h ↦ False.elim (hbe h)
        rw [hm2]
        exact ⟨(mem_whiteVertices Γ _).mpr ⟨t.ribbonGraph.whiteEnd (2 : Fin 3), rfl⟩,
          (bipartiteDessinGraph_adj_inl_inr Γ _ _).mpr ⟨(2 : Fin 3), hbe2.symm, rfl⟩⟩
    · obtain ⟨w, rfl⟩ := (mem_whiteVertices Γ y).mp hy
      have hinj : ∀ x₁ ∈ blackVertices Γ, ∀ x₂ ∈ blackVertices Γ,
          m x₁ = m x₂ → x₁ = x₂ := by
        intro x₁ hx₁ x₂ hx₂ hmEq
        obtain ⟨b₁, rfl⟩ := (mem_blackVertices Γ x₁).mp hx₁
        obtain ⟨b₂, rfl⟩ := (mem_blackVertices Γ x₂).mp hx₂
        by_cases h1 : b₁ = t.ribbonGraph.blackEnd (0 : Fin 3) <;>
          by_cases h2 : b₂ = t.ribbonGraph.blackEnd (0 : Fin 3)
        · rw [h1, h2]
        · have hm1 : m (.inl b₁) = .inr (t.ribbonGraph.whiteEnd (0 : Fin 3)) :=
            ite_eq_left_iff.mpr fun h ↦ False.elim (h h1)
          have hm2 : m (.inl b₂) = .inr (t.ribbonGraph.whiteEnd (2 : Fin 3)) :=
            ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h)
          rw [hm1, hm2] at hmEq
          exact False.elim (hne_w02 (Sum.inr.inj hmEq))
        · have hm1 : m (.inl b₁) = .inr (t.ribbonGraph.whiteEnd (2 : Fin 3)) :=
            ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h)
          have hm2 : m (.inl b₂) = .inr (t.ribbonGraph.whiteEnd (0 : Fin 3)) :=
            ite_eq_left_iff.mpr fun h ↦ False.elim (h h2)
          rw [hm1, hm2] at hmEq
          exact False.elim (hne_w02 (Sum.inr.inj hmEq).symm)
        · obtain ⟨e₁, rfl⟩ := Γ.blackEnd_surjective b₁
          obtain ⟨e₂, rfl⟩ := Γ.blackEnd_surjective b₂
          rw [hfin_eq e₁ h1, hfin_eq e₂ h2]
      have hle1 : ((blackVertices Γ).filter fun x ↦ m x = .inr w).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x₁ hx₁ x₂ hx₂
        have hf₁ := Finset.mem_filter.mp hx₁
        have hf₂ := Finset.mem_filter.mp hx₂
        exact hinj x₁ hf₁.1 x₂ hf₂.1 (hf₁.2.trans hf₂.2.symm)
      rw [whiteCapacity_inr]
      exact hle1.trans (Γ.whiteDegree_pos w)
  exact ⟨hgen, hconn, htree_edge.1, htree_edge.2, hgenus, hm_cap⟩

/-- Negative sharpness witness showing that `edgeFinset.card = n` cannot be dropped from
`treePassport_eulerGenusZero_iff`: for `t := TauCeti.PermutationTriple.torusTriple` (degree `4`,
genus `1`), all four darts collapse onto a single simple edge between its unique black vertex and
unique white vertex, so `bipartiteDessinGraph t.ribbonGraph` is a tree (`K₂`), yet
`edgeFinset.card = 1 ≠ 4` and `t.genus = 1 ≠ 0`. -/
private theorem torusTriple_tree_not_genusZero_witness :
    let t := TauCeti.PermutationTriple.torusTriple
    let G := bipartiteDessinGraph t.ribbonGraph
    G.IsTree ∧
      G.edgeFinset.card = 1 ∧
      G.edgeFinset.card ≠ 4 ∧
      t.genus = 1 ∧
      t.genus ≠ 0 := by
  intro t G
  have hconn : G.Connected :=
    (connected_bipartiteDessinGraph_ribbonGraph_iff t).mpr
      TauCeti.PermutationTriple.isConnected_torusTriple
  have hcardB : Fintype.card t.ribbonGraph.B = 1 :=
    TauCeti.BipartiteRibbonGraph.card_B_torusDessin
  have hcardW : Fintype.card t.ribbonGraph.W = 1 :=
    TauCeti.BipartiteRibbonGraph.card_W_torusDessin
  have hcardV : Fintype.card (t.ribbonGraph.B ⊕ t.ribbonGraph.W) = 2 := by
    rw [Fintype.card_sum, hcardB, hcardW]
  have hacyc : G.IsAcyclic := by
    refine SimpleGraph.IsAcyclic.of_card_le_two ?_
    rw [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, hcardV]
    exact le_rfl
  have htree : G.IsTree := ⟨hconn, hacyc⟩
  have hedge : G.edgeFinset.card = 1 := by
    have h := htree.card_edgeFinset
    rw [hcardV] at h
    omega
  refine ⟨htree, hedge, by omega, TauCeti.PermutationTriple.genus_torusTriple, ?_⟩
  rw [TauCeti.PermutationTriple.genus_torusTriple]
  decide

end Witnesses

end PaperLib.Combinatorics.PassportCyclePatternInterop
