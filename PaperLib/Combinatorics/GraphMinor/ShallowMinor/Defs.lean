module

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.SimpleGraph.Diam

import PaperLib.Combinatorics.GraphMinor.Contraction
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Sort

/-!
# Shallow Graph Minors, Bounded/Polynomial Expansion, and Strong Coloring Numbers

This module develops bounded-depth (shallow) graph minors, bounded and polynomial expansion
classes, and strong $r$-coloring numbers on `SimpleGraph`:

1. **Shallow minors and expansion (`PaperLib.SimpleGraph.IsShallowMinorModel`,
   `PaperLib.SimpleGraph.IsShallowMinor`, `PaperLib.SimpleGraph.HasShallowCliqueMinor`,
   `PaperLib.SimpleGraph.shallowCliqueNum`, `PaperLib.SimpleGraph.shallowEdgeDensity`,
   `PaperLib.SimpleGraph.shallowGridNum`, `PaperLib.SimpleGraph.HasBoundedExpansion`,
   `PaperLib.SimpleGraph.HasPolynomialExpansion`)**: branch-set minor models of induced radius at
   most `r`, monotonicity, isomorphism invariance, endpoints at `r = 0` and `r = ⊤`, and expansion
   classes.
2. **Strong $r$-coloring numbers (`PaperLib.SimpleGraph.strongReachable`,
   `PaperLib.SimpleGraph.orderStrongColoringNum`, `PaperLib.SimpleGraph.strongColoringNum`)**:
   walk/path equivalence, exact endpoints `r = 0` (`= 1`), `r = 1` (`= G.degeneracy + 1`), and
   `r = ⊤` (`= G.treewidth + 1`), and minimum-degree lower bound
   `G.minDegree + 1 ≤ strongColoringNum G r`.
3. **Concrete witnesses**: invariants and separation witnesses on `completeGraph (Fin n)`,
   `pathGraph 4`, `cycleGraph 4`, `Combinatorics.Grid.rectGridGraph 2 2`, forests, and `Set.univ`.

## Main definitions

* `PaperLib.SimpleGraph.IsShallowMinorModel`, `PaperLib.SimpleGraph.IsShallowMinor`,
  `PaperLib.SimpleGraph.HasShallowCliqueMinor`, `PaperLib.SimpleGraph.shallowCliqueNum`,
  `PaperLib.SimpleGraph.shallowEdgeDensity`, `PaperLib.SimpleGraph.shallowGridNum`,
  `PaperLib.SimpleGraph.HasBoundedExpansion`, `PaperLib.SimpleGraph.HasPolynomialExpansion`.
* `PaperLib.SimpleGraph.strongReachable`, `PaperLib.SimpleGraph.orderStrongColoringNum`,
  `PaperLib.SimpleGraph.strongColoringNum`.

## Main results

* `PaperLib.SimpleGraph.isShallowMinorModel_top_iff`, `PaperLib.SimpleGraph.isShallowMinor_top_iff`,
  `PaperLib.SimpleGraph.isShallowMinor_zero_iff_isContained`,
  `PaperLib.SimpleGraph.radius_induce_le_iff`,
  `PaperLib.SimpleGraph.HasPolynomialExpansion.hasBoundedExpansion`.
* `PaperLib.SimpleGraph.mem_strongReachable_iff_exists_walk`,
  `PaperLib.SimpleGraph.strongColoringNum_zero`,
  `PaperLib.SimpleGraph.strongColoringNum_one_eq_degeneracy_add_one`,
  `PaperLib.SimpleGraph.minDegree_add_one_le_strongColoringNum`,
  `PaperLib.SimpleGraph.strongColoringNum_top_eq_treewidth_add_one`.

## References

* Jaroslav Nešetřil and Patrice Ossona de Mendez, *Sparsity: Graphs, Structures, and Algorithms*,
  Springer, 2012, DOI: 10.1007/978-3-642-27875-4.
* Reinhard Diestel, *Graph Theory* (5th ed.), Springer, 2017, DOI: 10.1007/978-3-662-53622-3.
* Xuding Zhu, *Colouring graphs with bounded generalized colouring number*,
  Discrete Mathematics 309 (2008), no. 18, 5562–5568, DOI: 10.1016/j.disc.2008.03.024.
* Zdeněk Dvořák and Sergey Norin, *Strongly Sublinear Separators and Polynomial Expansion*,
  SIAM Journal on Discrete Mathematics 30 (2016), no. 2, 1095–1101, DOI: 10.1137/15M1017569.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Shallow Minor Models, Shallow Minors, and Expansion Classes -/

section ShallowMinors

variable {U W V : Type*}

private lemma iso_radius_eq {G : SimpleGraph U} {H : SimpleGraph W} (e : G ≃g H) :
    G.radius = H.radius := by
  cases isEmpty_or_nonempty U with
  | inl _ =>
    have : IsEmpty W := e.symm.isEmpty
    rw [radius_eq_top_of_isEmpty, radius_eq_top_of_isEmpty]
  | inr _ =>
    have : Nonempty W := ⟨e (Classical.arbitrary U)⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨w, hw⟩ := H.exists_eccent_eq_radius
      refine G.radius_le_eccent.trans ((G.eccent_le_iff (e.symm w) H.radius).mpr fun x ↦ ?_)
      simpa [← hw, ← e.edist_eq (e.symm w) x] using H.edist_le_eccent (u := w) (v := e x)
    · obtain ⟨u, hu⟩ := G.exists_eccent_eq_radius
      refine H.radius_le_eccent.trans ((H.eccent_le_iff (e u) G.radius).mpr fun y ↦ ?_)
      simpa [← hu, ← e.symm.edist_eq (e u) y] using G.edist_le_eccent (u := u) (v := e.symm y)

private lemma radius_anti {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) : G₂.radius ≤ G₁.radius := by
  cases isEmpty_or_nonempty V with
  | inl _ => rw [radius_eq_top_of_isEmpty, radius_eq_top_of_isEmpty]
  | inr _ =>
    obtain ⟨u, hu⟩ := G₁.exists_eccent_eq_radius
    refine G₂.radius_le_eccent.trans ((G₂.eccent_le_iff u G₁.radius).mpr fun v ↦ ?_)
    exact (edist_anti h).trans (G₁.edist_le_eccent.trans hu.le)

/-- A family `B : W → Set V` is an *`r`-shallow minor model* of `H` in `G` if `B` is a minor
model of `H` in `G` and every induced subgraph `G.induce (B u)` has radius at most `r`. -/
@[expose]
def IsShallowMinorModel (H : SimpleGraph W) (G : SimpleGraph V) (r : ℕ∞) (B : W → Set V) :
    Prop :=
  IsMinorModel H G B ∧ ∀ u : W, (G.induce (B u)).radius ≤ r

/-- Definitional expansion of `PaperLib.SimpleGraph.IsShallowMinorModel`. -/
lemma isShallowMinorModel_def (H : SimpleGraph W) (G : SimpleGraph V) (r : ℕ∞) (B : W → Set V) :
    IsShallowMinorModel H G r B =
      (IsMinorModel H G B ∧ ∀ u : W, (G.induce (B u)).radius ≤ r) := rfl

/-- Unfolding characterization of `PaperLib.SimpleGraph.IsShallowMinorModel`. -/
@[grind =]
lemma isShallowMinorModel_iff (H : SimpleGraph W) (G : SimpleGraph V) (r : ℕ∞) (B : W → Set V) :
    IsShallowMinorModel H G r B ↔
      IsMinorModel H G B ∧ ∀ u : W, (G.induce (B u)).radius ≤ r := Iff.rfl

/-- Every `r`-shallow minor model is an ordinary minor model. -/
theorem IsShallowMinorModel.isMinorModel {H : SimpleGraph W} {G : SimpleGraph V} {r : ℕ∞}
    {B : W → Set V} (h : IsShallowMinorModel H G r B) : IsMinorModel H G B := h.1

/-- Every branch set of an `r`-shallow minor model induces a subgraph of radius at most `r`. -/
theorem IsShallowMinorModel.radius_le {H : SimpleGraph W} {G : SimpleGraph V} {r : ℕ∞}
    {B : W → Set V} (h : IsShallowMinorModel H G r B) (u : W) :
    (G.induce (B u)).radius ≤ r := h.2 u

/-- Every branch set in an `r`-shallow minor model is nonempty. -/
theorem IsShallowMinorModel.nonempty {H : SimpleGraph W} {G : SimpleGraph V} {r : ℕ∞}
    {B : W → Set V} (h : IsShallowMinorModel H G r B) (u : W) : (B u).Nonempty :=
  h.isMinorModel.nonempty u

/-- Every branch set in an `r`-shallow minor model induces a connected subgraph of `G`. -/
theorem IsShallowMinorModel.connected {H : SimpleGraph W} {G : SimpleGraph V} {r : ℕ∞}
    {B : W → Set V} (h : IsShallowMinorModel H G r B) (u : W) : (G.induce (B u)).Connected :=
  h.isMinorModel.connected u

/-- Distinct vertices have disjoint branch sets in any `r`-shallow minor model. -/
theorem IsShallowMinorModel.disjoint {H : SimpleGraph W} {G : SimpleGraph V} {r : ℕ∞}
    {B : W → Set V} (h : IsShallowMinorModel H G r B) {u v : W} (hne : u ≠ v) :
    Disjoint (B u) (B v) :=
  h.isMinorModel.disjoint hne

/-- Every edge of `H` is witnessed by an edge between branch sets in `G`. -/
theorem IsShallowMinorModel.exists_adj {H : SimpleGraph W} {G : SimpleGraph V} {r : ℕ∞}
    {B : W → Set V} (h : IsShallowMinorModel H G r B) {u v : W} (hadj : H.Adj u v) :
    ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y :=
  h.isMinorModel.exists_adj hadj

/-- Monotonicity of `PaperLib.SimpleGraph.IsShallowMinorModel` in the radius bound `r`. -/
theorem IsShallowMinorModel.mono_radius {H : SimpleGraph W} {G : SimpleGraph V} {r₁ r₂ : ℕ∞}
    {B : W → Set V} (h : IsShallowMinorModel H G r₁ B) (hr : r₁ ≤ r₂) :
    IsShallowMinorModel H G r₂ B :=
  ⟨h.1, fun u ↦ (h.2 u).trans hr⟩

/-- Monotonicity of `PaperLib.SimpleGraph.IsShallowMinorModel` under spanning supergraphs
`G₁ ≤ G₂`. -/
theorem IsShallowMinorModel.mono_graph {H : SimpleGraph W} {G₁ G₂ : SimpleGraph V} {r : ℕ∞}
    {B : W → Set V} (h : IsShallowMinorModel H G₁ r B) (hle : G₁ ≤ G₂) :
    IsShallowMinorModel H G₂ r B := by
  refine ⟨⟨h.nonempty, fun u ↦ (h.connected u).mono fun _ _ hadj ↦ hle hadj,
    fun _ _ hne ↦ h.disjoint hne, fun _ _ hadj ↦ ?_⟩, fun u ↦ ?_⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := h.exists_adj hadj
    exact ⟨x, hx, y, hy, hle hxy⟩
  · exact (radius_anti (G₁ := G₁.induce (B u)) (G₂ := G₂.induce (B u))
      fun _ _ hadj ↦ hle hadj).trans (h.radius_le u)

/-- A simple graph `H` is an *`r`-shallow minor* of `G` if there exists an `r`-shallow minor model
of `H` in `G`. -/
@[expose]
def IsShallowMinor (H : SimpleGraph W) (G : SimpleGraph V) (r : ℕ∞) : Prop :=
  ∃ B : W → Set V, IsShallowMinorModel H G r B

/-- Definitional expansion of `PaperLib.SimpleGraph.IsShallowMinor`. -/
lemma isShallowMinor_def (H : SimpleGraph W) (G : SimpleGraph V) (r : ℕ∞) :
    IsShallowMinor H G r = ∃ B : W → Set V, IsShallowMinorModel H G r B := rfl

/-- Unfolding characterization of `PaperLib.SimpleGraph.IsShallowMinor`. -/
@[grind =]
lemma isShallowMinor_iff (H : SimpleGraph W) (G : SimpleGraph V) (r : ℕ∞) :
    IsShallowMinor H G r ↔ ∃ B : W → Set V, IsShallowMinorModel H G r B := Iff.rfl

/-- Every `r`-shallow minor is an ordinary graph minor. -/
theorem IsShallowMinor.isMinor {H : SimpleGraph W} {G : SimpleGraph V} {r : ℕ∞}
    (h : IsShallowMinor H G r) : IsMinor H G :=
  let ⟨B, hB⟩ := h; (isMinor_iff H G).mpr ⟨B, hB.isMinorModel⟩

/-- Monotonicity of `PaperLib.SimpleGraph.IsShallowMinor` in the radius bound `r`. -/
theorem IsShallowMinor.mono_radius {H : SimpleGraph W} {G : SimpleGraph V} {r₁ r₂ : ℕ∞}
    (h : IsShallowMinor H G r₁) (hr : r₁ ≤ r₂) : IsShallowMinor H G r₂ :=
  let ⟨B, hB⟩ := h; ⟨B, hB.mono_radius hr⟩

/-- Monotonicity of `PaperLib.SimpleGraph.IsShallowMinor` under spanning supergraphs `G₁ ≤ G₂`. -/
theorem IsShallowMinor.mono_graph {H : SimpleGraph W} {G₁ G₂ : SimpleGraph V} {r : ℕ∞}
    (h : IsShallowMinor H G₁ r) (hle : G₁ ≤ G₂) : IsShallowMinor H G₂ r :=
  let ⟨B, hB⟩ := h; ⟨B, hB.mono_graph hle⟩

/-- At radius `⊤`, an `r`-shallow minor model is equivalent to an ordinary minor model. -/
theorem isShallowMinorModel_top_iff {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V} :
    IsShallowMinorModel H G ⊤ B ↔ IsMinorModel H G B :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ ↦ le_top⟩⟩

/-- At radius `⊤`, `IsShallowMinor H G ⊤` is equivalent to ordinary minor containment. -/
theorem isShallowMinor_top_iff {H : SimpleGraph W} {G : SimpleGraph V} :
    IsShallowMinor H G ⊤ ↔ IsMinor H G :=
  ⟨fun h ↦ h.isMinor, fun h ↦ let ⟨B, hB⟩ := (isMinor_iff H G).mp h; ⟨B, hB, fun _ ↦ le_top⟩⟩

/-- Any graph on an empty vertex type is an `r`-shallow minor of any graph `G`. -/
theorem IsShallowMinor.of_isEmpty [IsEmpty W] (H : SimpleGraph W) (G : SimpleGraph V) (r : ℕ∞) :
    IsShallowMinor H G r :=
  ⟨isEmptyElim, ⟨isEmptyElim, isEmptyElim, fun u ↦ isEmptyElim u, fun u ↦ isEmptyElim u⟩,
    isEmptyElim⟩

/-- An injective adjacency-preserving map exhibits `H` as an `r`-shallow minor of `G` for any
radius `r : ℕ∞` via singleton branch sets. -/
theorem IsShallowMinor.of_injective_of_adj {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
    (hf : Function.Injective f) (hadj : ∀ ⦃u v : W⦄, H.Adj u v → G.Adj (f u) (f v))
    (r : ℕ∞) : IsShallowMinor H G r := by
  refine ⟨fun u ↦ {f u}, (isMinorModel_iff _ _ _).mpr ⟨fun u ↦ Set.singleton_nonempty _,
    fun u ↦ (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨f u, rfl⟩⟩⟩,
    fun u v hne ↦ Set.disjoint_singleton.mpr (hf.ne hne),
    fun u v huv ↦ ⟨f u, rfl, f v, rfl, hadj huv⟩⟩, fun u ↦ ?_⟩
  have hzero : (G.induce {f u}).radius = 0 :=
    radius_eq_zero_iff.mpr ⟨⟨⟨f u, rfl⟩⟩, inferInstance⟩
  exact hzero.symm ▸ zero_le

/-- Every spanning subgraph `G₁ ≤ G₂` is an `r`-shallow minor of `G₂` for all `r : ℕ∞`. -/
theorem IsShallowMinor.of_le {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (r : ℕ∞) :
    IsShallowMinor G₁ G₂ r :=
  IsShallowMinor.of_injective_of_adj Function.injective_id hle r

/-- Every graph `G` is an `r`-shallow minor of itself for every `r : ℕ∞`. -/
theorem IsShallowMinor.refl (G : SimpleGraph V) (r : ℕ∞) : IsShallowMinor G G r :=
  IsShallowMinor.of_le le_rfl r

/-- Pulling back a shallow minor along a subgraph copy `Copy H₁ H₂` preserves `IsShallowMinor`. -/
theorem IsShallowMinor.of_copy {H₁ : SimpleGraph U} {H₂ : SimpleGraph W} {G : SimpleGraph V}
    {r : ℕ∞} (f : Copy H₁ H₂) (h : IsShallowMinor H₂ G r) : IsShallowMinor H₁ G r := by
  rcases h with ⟨B, hB⟩
  exact ⟨fun u ↦ B (f u), (isMinorModel_iff _ _ _).mpr ⟨fun u ↦ hB.nonempty (f u),
    fun u ↦ hB.connected (f u), fun _ _ hne ↦ hB.disjoint (f.injective.ne hne),
    fun _ _ hadj ↦ hB.exists_adj (f.toHom.map_adj hadj)⟩, fun u ↦ hB.radius_le (f u)⟩

/-- Pulling back a shallow minor along `H₁ ⊑ H₂` preserves `IsShallowMinor`. -/
theorem IsShallowMinor.of_isContained {H₁ : SimpleGraph U} {H₂ : SimpleGraph W}
    {G : SimpleGraph V} {r : ℕ∞} (h₁₂ : H₁ ⊑ H₂) (h : IsShallowMinor H₂ G r) :
    IsShallowMinor H₁ G r :=
  let ⟨f⟩ := h₁₂; h.of_copy f

/-- At radius `0`, `IsShallowMinor H G 0` is equivalent to subgraph containment `H ⊑ G`. -/
theorem isShallowMinor_zero_iff_isContained {H : SimpleGraph W} {G : SimpleGraph V} :
    IsShallowMinor H G 0 ↔ H ⊑ G := by
  refine ⟨fun ⟨B, hB⟩ ↦ ?_, fun ⟨f⟩ ↦ IsShallowMinor.of_injective_of_adj f.injective
    (fun _ _ hadj ↦ f.toHom.map_adj hadj) 0⟩
  have hsub : ∀ u : W, Subsingleton (B u) := fun u ↦
    (radius_eq_zero_iff.mp (le_antisymm (hB.radius_le u) zero_le)).2
  let f : W → V := fun u ↦ (hB.nonempty u).some
  have hf_mem : ∀ u : W, f u ∈ B u := fun u ↦ (hB.nonempty u).some_mem
  have hf_inj : Function.Injective f := fun u v huv ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hB.disjoint hne) (hf_mem u) (huv ▸ hf_mem v)
  refine ⟨⟨⟨f, fun {u v} hadj ↦ ?_⟩, hf_inj⟩⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hadj
  have hfx : x = f u := congrArg Subtype.val ((hsub u).elim ⟨x, hx⟩ ⟨f u, hf_mem u⟩)
  have hfy : y = f v := congrArg Subtype.val ((hsub v).elim ⟨y, hy⟩ ⟨f v, hf_mem v⟩)
  rw [← hfx, ← hfy]; exact hxy

/-- Graph isomorphism invariance of `PaperLib.SimpleGraph.IsShallowMinor` in the pattern
argument. -/
theorem Iso.isShallowMinor_congr_left {H₁ : SimpleGraph U} {H₂ : SimpleGraph W}
    {G : SimpleGraph V} {r : ℕ∞} (e : H₁ ≃g H₂) :
    IsShallowMinor H₁ G r ↔ IsShallowMinor H₂ G r :=
  ⟨fun h ↦ h.of_copy e.symm.toCopy, fun h ↦ h.of_copy e.toCopy⟩

private lemma Iso.isShallowMinor_imp_right {H : SimpleGraph U} {G₁ : SimpleGraph W}
    {G₂ : SimpleGraph V} {r : ℕ∞} (e : G₁ ≃g G₂) (h : IsShallowMinor H G₁ r) :
    IsShallowMinor H G₂ r := by
  rcases h with ⟨B, hB⟩
  let φ (u : U) : G₁.induce (B u) ≃g G₂.induce (e '' B u) :=
    { toEquiv := Equiv.Set.image e (B u) e.injective, map_rel_iff' := fun {_ _} ↦ e.map_adj_iff }
  refine ⟨fun u ↦ e '' B u, (isMinorModel_iff _ _ _).mpr ⟨fun u ↦ (hB.nonempty u).image e,
    fun u ↦ (φ u).connected_iff.mp (hB.connected u),
    fun _ _ hne ↦ Set.disjoint_image_of_injective e.injective (hB.disjoint hne),
    fun _ _ hadj ↦ ?_⟩, fun u ↦ ?_⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hadj
    exact ⟨e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩, e.map_adj_iff.mpr hxy⟩
  · rw [← iso_radius_eq (φ u)]; exact hB.radius_le u

/-- Graph isomorphism invariance of `PaperLib.SimpleGraph.IsShallowMinor` in the host argument. -/
theorem Iso.isShallowMinor_congr_right {H : SimpleGraph U} {G₁ : SimpleGraph W}
    {G₂ : SimpleGraph V} {r : ℕ∞} (e : G₁ ≃g G₂) :
    IsShallowMinor H G₁ r ↔ IsShallowMinor H G₂ r :=
  ⟨Iso.isShallowMinor_imp_right e, Iso.isShallowMinor_imp_right e.symm⟩

/-- Characterization of `(G.induce B).radius ≤ r` for nonempty `B : Set V` by existence of a
center vertex `c ∈ B` within induced extended distance `r` of every vertex in `B`. -/
theorem radius_induce_le_iff {G : SimpleGraph V} {B : Set V} (hB : B.Nonempty) {r : ℕ∞} :
    (G.induce B).radius ≤ r ↔
      ∃ c, ∃ hc : c ∈ B, ∀ y, ∀ hy : y ∈ B, (G.induce B).edist ⟨c, hc⟩ ⟨y, hy⟩ ≤ r := by
  have : Nonempty B := hB.to_subtype
  refine ⟨fun hrad ↦ ?_, fun ⟨c, hc, h⟩ ↦ ?_⟩
  · obtain ⟨c, hc_eq⟩ := (G.induce B).exists_eccent_eq_radius
    exact ⟨c.1, c.2, fun y hy ↦ (edist_le_eccent.trans hc_eq.le).trans hrad⟩
  · exact (G.induce B).radius_le_eccent.trans
      (((G.induce B).eccent_le_iff ⟨c, hc⟩ r).mpr fun ⟨y, hy⟩ ↦ h y hy)

/-- Specialization of `PaperLib.SimpleGraph.radius_induce_le_iff` to natural radii `(n : ℕ∞)`. -/
theorem radius_induce_le_nat_iff {G : SimpleGraph V} {B : Set V} (hB : B.Nonempty) {n : ℕ} :
    (G.induce B).radius ≤ (n : ℕ∞) ↔
      ∃ c, ∃ hc : c ∈ B, ∀ y, ∀ hy : y ∈ B, (G.induce B).edist ⟨c, hc⟩ ⟨y, hy⟩ ≤ n :=
  radius_induce_le_iff hB

/-- `G` *has an `r`-shallow $K_k$-minor* if `completeGraph (Fin k)` is an `r`-shallow minor of `G`.
-/
@[expose]
def HasShallowCliqueMinor (G : SimpleGraph V) (r : ℕ∞) (k : ℕ) : Prop :=
  IsShallowMinor (completeGraph (Fin k)) G r

/-- Definitional expansion of `PaperLib.SimpleGraph.HasShallowCliqueMinor`. -/
lemma hasShallowCliqueMinor_def (G : SimpleGraph V) (r : ℕ∞) (k : ℕ) :
    HasShallowCliqueMinor G r k = IsShallowMinor (completeGraph (Fin k)) G r := rfl

/-- Unfolding characterization of `PaperLib.SimpleGraph.HasShallowCliqueMinor`. -/
@[simp, grind =]
lemma hasShallowCliqueMinor_iff (G : SimpleGraph V) (r : ℕ∞) (k : ℕ) :
    HasShallowCliqueMinor G r k ↔ IsShallowMinor (completeGraph (Fin k)) G r := Iff.rfl

/-- Every `r`-shallow $K_k$-minor is an ordinary $K_k$-minor. -/
theorem HasShallowCliqueMinor.hasCliqueMinor {G : SimpleGraph V} {r : ℕ∞} {k : ℕ}
    (h : HasShallowCliqueMinor G r k) : G.HasCliqueMinor k := h.isMinor

/-- If a finite graph `G` has an `r`-shallow $K_k$-minor, then `k ≤ Nat.card V`. -/
theorem HasShallowCliqueMinor.le_card [Finite V] {G : SimpleGraph V} {r : ℕ∞} {k : ℕ}
    (h : HasShallowCliqueMinor G r k) : k ≤ Nat.card V := by
  cases nonempty_fintype V
  simpa [Nat.card_eq_fintype_card] using h.hasCliqueMinor.le_card

/-- Monotonicity of `PaperLib.SimpleGraph.HasShallowCliqueMinor` in the radius bound `r`. -/
theorem HasShallowCliqueMinor.mono_radius {G : SimpleGraph V} {r₁ r₂ : ℕ∞} {k : ℕ}
    (h : HasShallowCliqueMinor G r₁ k) (hr : r₁ ≤ r₂) : HasShallowCliqueMinor G r₂ k :=
  IsShallowMinor.mono_radius h hr

/-- Monotonicity of `PaperLib.SimpleGraph.HasShallowCliqueMinor` under spanning supergraphs
`G₁ ≤ G₂`. -/
theorem HasShallowCliqueMinor.mono_graph {G₁ G₂ : SimpleGraph V} {r : ℕ∞} {k : ℕ}
    (h : HasShallowCliqueMinor G₁ r k) (hle : G₁ ≤ G₂) : HasShallowCliqueMinor G₂ r k :=
  IsShallowMinor.mono_graph h hle

/-- Downward monotonicity of `PaperLib.SimpleGraph.HasShallowCliqueMinor` in the clique order
`k`. -/
theorem HasShallowCliqueMinor.mono_card {G : SimpleGraph V} {r : ℕ∞} {k m : ℕ} (hkm : k ≤ m)
    (h : HasShallowCliqueMinor G r m) : HasShallowCliqueMinor G r k :=
  IsShallowMinor.of_copy ⟨⟨Fin.castLE hkm, fun hne ↦ (Fin.castLE_injective hkm).ne hne⟩,
    Fin.castLE_injective hkm⟩ h

/-- Graph isomorphism invariance of `PaperLib.SimpleGraph.HasShallowCliqueMinor`. -/
theorem Iso.hasShallowCliqueMinor_iff {G₁ : SimpleGraph W} {G₂ : SimpleGraph V}
    (e : G₁ ≃g G₂) (r : ℕ∞) (k : ℕ) :
    HasShallowCliqueMinor G₁ r k ↔ HasShallowCliqueMinor G₂ r k :=
  Iso.isShallowMinor_congr_right e

/-- The *`r`-shallow clique minor number* `shallowCliqueNum G r` of a graph `G`. -/
@[expose]
noncomputable def shallowCliqueNum (G : SimpleGraph V) (r : ℕ∞) : ℕ :=
  sSup {k : ℕ | HasShallowCliqueMinor G r k}

/-- Definitional expansion of `PaperLib.SimpleGraph.shallowCliqueNum`. -/
lemma shallowCliqueNum_def (G : SimpleGraph V) (r : ℕ∞) :
    shallowCliqueNum G r = sSup {k : ℕ | HasShallowCliqueMinor G r k} := rfl

private lemma bddAbove_hasShallowCliqueMinor [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    BddAbove {k : ℕ | HasShallowCliqueMinor G r k} :=
  ⟨Nat.card V, fun _ hk ↦ hk.le_card⟩

/-- On a finite vertex type `V`, `shallowCliqueNum G r ≤ Nat.card V`. -/
theorem shallowCliqueNum_le_natCard [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    shallowCliqueNum G r ≤ Nat.card V :=
  csSup_le ⟨0, IsShallowMinor.of_isEmpty _ G r⟩ fun _ hk ↦ hk.le_card

/-- Every finite graph `G` attains an `r`-shallow clique minor of order `shallowCliqueNum G r`. -/
theorem exists_hasShallowCliqueMinor_shallowCliqueNum [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    HasShallowCliqueMinor G r (shallowCliqueNum G r) :=
  Nat.sSup_mem ⟨0, IsShallowMinor.of_isEmpty _ G r⟩ (bddAbove_hasShallowCliqueMinor G r)

/-- `shallowCliqueNum G r ≤ k` iff every `r`-shallow $K_m$-minor of `G` has `m ≤ k`. -/
theorem shallowCliqueNum_le_iff [Finite V] {G : SimpleGraph V} {r : ℕ∞} {k : ℕ} :
    shallowCliqueNum G r ≤ k ↔ ∀ m : ℕ, HasShallowCliqueMinor G r m → m ≤ k :=
  ⟨fun h _ hm ↦ (le_csSup (bddAbove_hasShallowCliqueMinor G r) hm).trans h,
    fun h ↦ h _ (exists_hasShallowCliqueMinor_shallowCliqueNum G r)⟩

/-- On a finite vertex type, `k ≤ shallowCliqueNum G r` iff `HasShallowCliqueMinor G r k`. -/
theorem le_shallowCliqueNum_iff [Finite V] {G : SimpleGraph V} {r : ℕ∞} {k : ℕ} :
    k ≤ shallowCliqueNum G r ↔ HasShallowCliqueMinor G r k :=
  ⟨fun h ↦ (exists_hasShallowCliqueMinor_shallowCliqueNum G r).mono_card h,
    fun h ↦ le_csSup (bddAbove_hasShallowCliqueMinor G r) h⟩

/-- On a nonempty finite vertex type, `1 ≤ shallowCliqueNum G r`. -/
theorem one_le_shallowCliqueNum [Finite V] [Nonempty V] (G : SimpleGraph V) (r : ℕ∞) :
    1 ≤ shallowCliqueNum G r :=
  le_shallowCliqueNum_iff.mpr <| IsShallowMinor.of_injective_of_adj
    (f := fun _ ↦ Classical.arbitrary V) (fun _ _ _ ↦ Subsingleton.elim _ _)
    (fun _ _ h ↦ (h (Subsingleton.elim _ _)).elim) r

/-- Monotonicity of `PaperLib.SimpleGraph.shallowCliqueNum` in the radius bound `r`. -/
theorem shallowCliqueNum_mono [Finite V] (G : SimpleGraph V) {r₁ r₂ : ℕ∞} (hr : r₁ ≤ r₂) :
    shallowCliqueNum G r₁ ≤ shallowCliqueNum G r₂ :=
  shallowCliqueNum_le_iff.mpr fun _ hm ↦ le_shallowCliqueNum_iff.mpr (hm.mono_radius hr)

/-- Monotonicity of `PaperLib.SimpleGraph.shallowCliqueNum` under spanning supergraphs
`G₁ ≤ G₂`. -/
theorem shallowCliqueNum_mono_graph [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (r : ℕ∞) : shallowCliqueNum G₁ r ≤ shallowCliqueNum G₂ r :=
  shallowCliqueNum_le_iff.mpr fun _ hm ↦ le_shallowCliqueNum_iff.mpr (hm.mono_graph hle)

/-- Graph isomorphism invariance of `PaperLib.SimpleGraph.shallowCliqueNum`. -/
theorem Iso.shallowCliqueNum_eq {G₁ : SimpleGraph W} {G₂ : SimpleGraph V}
    (e : G₁ ≃g G₂) (r : ℕ∞) : shallowCliqueNum G₁ r = shallowCliqueNum G₂ r := by
  simp only [shallowCliqueNum]
  congr 1; ext k; exact Iso.hasShallowCliqueMinor_iff e r k

/-- The *`r`-shallow edge density* $\nabla_r(G)$ of a graph `G`. -/
@[expose]
noncomputable def shallowEdgeDensity (G : SimpleGraph V) (r : ℕ∞) : ℝ :=
  sSup {q : ℝ | ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
    0 < n ∧ IsShallowMinor H G r ∧ q = (H.edgeSet.ncard : ℝ) / (n : ℝ)}

/-- Definitional expansion of `PaperLib.SimpleGraph.shallowEdgeDensity`. -/
lemma shallowEdgeDensity_def (G : SimpleGraph V) (r : ℕ∞) :
    shallowEdgeDensity G r = sSup {q : ℝ | ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      0 < n ∧ IsShallowMinor H G r ∧ q = (H.edgeSet.ncard : ℝ) / (n : ℝ)} := rfl

private lemma bddAbove_shallowEdgeDensity [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    BddAbove {q : ℝ | ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      0 < n ∧ IsShallowMinor H G r ∧ q = (H.edgeSet.ncard : ℝ) / (n : ℝ)} := by
  classical
  cases nonempty_fintype V
  refine ⟨(Nat.card V : ℝ), ?_⟩
  rintro q ⟨n, H, hn, hmin, rfl⟩
  have hle_V : n ≤ Nat.card V := by
    simpa [Nat.card_eq_fintype_card] using hmin.isMinor.card_le
  have hcard_E : H.edgeSet.ncard ≤ n * n := by
    rw [Set.ncard_eq_toFinset_card']
    calc H.edgeSet.toFinset.card
        ≤ Fintype.card (Sym2 (Fin n)) := Finset.card_le_univ _
      _ ≤ Fintype.card (Fin n × Fin n) := Fintype.card_le_of_surjective
            (fun p : Fin n × Fin n ↦ s(p.1, p.2)) (Sym2.ind fun a b ↦ ⟨(a, b), rfl⟩)
      _ = n * n := by simp
  have hle1 : (H.edgeSet.ncard : ℝ) / n ≤ (n : ℝ) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
    exact_mod_cast hcard_E
  exact hle1.trans (Nat.cast_le.mpr hle_V)

/-- The `r`-shallow edge density of any finite graph is nonnegative. -/
theorem shallowEdgeDensity_nonneg [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    0 ≤ shallowEdgeDensity G r := by
  cases isEmpty_or_nonempty V with
  | inl _ =>
    have hempty : {q : ℝ | ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
        0 < n ∧ IsShallowMinor H G r ∧ q = (H.edgeSet.ncard : ℝ) / (n : ℝ)} = ∅ := by
      ext q; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      rintro n H hn hmin _
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have hne := hmin.isMinor.nonempty
      exact IsEmpty.false (Classical.arbitrary V)
    rw [shallowEdgeDensity_def, hempty, Real.sSup_empty]
  | inr _ =>
    refine le_csSup (bddAbove_shallowEdgeDensity G r) ⟨1, ⊥, Nat.one_pos, ?_, by simp⟩
    exact IsShallowMinor.of_injective_of_adj (f := fun _ ↦ Classical.arbitrary V)
      (fun _ _ _ ↦ Subsingleton.elim _ _) (fun _ _ h ↦ False.elim h) r

/-- Monotonicity of `PaperLib.SimpleGraph.shallowEdgeDensity` in the radius bound `r`. -/
theorem shallowEdgeDensity_mono [Finite V] (G : SimpleGraph V) {r₁ r₂ : ℕ∞} (hr : r₁ ≤ r₂) :
    shallowEdgeDensity G r₁ ≤ shallowEdgeDensity G r₂ := by
  let S₁ := {q : ℝ | ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
    0 < n ∧ IsShallowMinor H G r₁ ∧ q = (H.edgeSet.ncard : ℝ) / (n : ℝ)}
  rcases S₁.eq_empty_or_nonempty with h1 | h1
  · change sSup S₁ ≤ shallowEdgeDensity G r₂
    rw [h1, Real.sSup_empty]; exact shallowEdgeDensity_nonneg G r₂
  · refine csSup_le_csSup (bddAbove_shallowEdgeDensity G r₂) h1 ?_
    rintro q ⟨n, H, hn, hmin, rfl⟩; exact ⟨n, H, hn, hmin.mono_radius hr, rfl⟩

/-- Monotonicity of `PaperLib.SimpleGraph.shallowEdgeDensity` under spanning supergraphs
`G₁ ≤ G₂`. -/
theorem shallowEdgeDensity_mono_graph [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (r : ℕ∞) : shallowEdgeDensity G₁ r ≤ shallowEdgeDensity G₂ r := by
  let S₁ := {q : ℝ | ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
    0 < n ∧ IsShallowMinor H G₁ r ∧ q = (H.edgeSet.ncard : ℝ) / (n : ℝ)}
  rcases S₁.eq_empty_or_nonempty with h1 | h1
  · change sSup S₁ ≤ shallowEdgeDensity G₂ r
    rw [h1, Real.sSup_empty]; exact shallowEdgeDensity_nonneg G₂ r
  · refine csSup_le_csSup (bddAbove_shallowEdgeDensity G₂ r) h1 ?_
    rintro q ⟨n, H, hn, hmin, rfl⟩; exact ⟨n, H, hn, hmin.mono_graph hle, rfl⟩

/-- Graph isomorphism invariance of `PaperLib.SimpleGraph.shallowEdgeDensity`. -/
theorem Iso.shallowEdgeDensity_eq {G₁ : SimpleGraph W}
    {G₂ : SimpleGraph V} (e : G₁ ≃g G₂) (r : ℕ∞) :
    shallowEdgeDensity G₁ r = shallowEdgeDensity G₂ r := by
  simp only [shallowEdgeDensity]; congr 1; ext q
  simp only [Set.mem_ofPred_eq, Iso.isShallowMinor_congr_right e]

/-- A class `𝒞` of finite simple graphs has *bounded expansion* if `shallowEdgeDensity G r ≤ f r`
uniformly for all `⟨n, G⟩ ∈ 𝒞` and `r : ℕ`. -/
@[expose]
def HasBoundedExpansion (𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))) : Prop :=
  ∃ f : ℕ → ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ⟨n, G⟩ ∈ 𝒞 → ∀ r : ℕ,
    shallowEdgeDensity G r ≤ f r

/-- Definitional expansion of `PaperLib.SimpleGraph.HasBoundedExpansion`. -/
lemma hasBoundedExpansion_def (𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))) :
    HasBoundedExpansion 𝒞 = (∃ f : ℕ → ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      ⟨n, G⟩ ∈ 𝒞 → ∀ r : ℕ, shallowEdgeDensity G r ≤ f r) := rfl

/-- Unfolding characterization of `PaperLib.SimpleGraph.HasBoundedExpansion`. -/
@[grind =]
lemma hasBoundedExpansion_iff (𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))) :
    HasBoundedExpansion 𝒞 ↔ ∃ f : ℕ → ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      ⟨n, G⟩ ∈ 𝒞 → ∀ r : ℕ, shallowEdgeDensity G r ≤ f r := Iff.rfl

/-- A class `𝒞` of finite simple graphs has *polynomial expansion* if
`shallowEdgeDensity G r ≤ p.eval (r : ℝ)` uniformly for all `⟨n, G⟩ ∈ 𝒞` and `r : ℕ`. -/
@[expose]
def HasPolynomialExpansion (𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))) : Prop :=
  ∃ p : Polynomial ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ⟨n, G⟩ ∈ 𝒞 → ∀ r : ℕ,
    shallowEdgeDensity G r ≤ p.eval (r : ℝ)

/-- Definitional expansion of `PaperLib.SimpleGraph.HasPolynomialExpansion`. -/
lemma hasPolynomialExpansion_def (𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))) :
    HasPolynomialExpansion 𝒞 = (∃ p : Polynomial ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      ⟨n, G⟩ ∈ 𝒞 → ∀ r : ℕ, shallowEdgeDensity G r ≤ p.eval (r : ℝ)) := rfl

/-- Unfolding characterization of `PaperLib.SimpleGraph.HasPolynomialExpansion`. -/
@[grind =]
lemma hasPolynomialExpansion_iff (𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))) :
    HasPolynomialExpansion 𝒞 ↔ ∃ p : Polynomial ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      ⟨n, G⟩ ∈ 𝒞 → ∀ r : ℕ, shallowEdgeDensity G r ≤ p.eval (r : ℝ) := Iff.rfl

/-- Every graph class with polynomial expansion has bounded expansion. -/
theorem HasPolynomialExpansion.hasBoundedExpansion {𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))}
    (h : HasPolynomialExpansion 𝒞) : HasBoundedExpansion 𝒞 :=
  let ⟨p, hp⟩ := h; ⟨fun r ↦ p.eval (r : ℝ), hp⟩

/-- The *`r`-shallow grid minor number* `shallowGridNum G r` of a graph `G`. -/
@[expose]
noncomputable def shallowGridNum (G : SimpleGraph V) (r : ℕ∞) : ℕ :=
  sSup {t : ℕ | IsShallowMinor (Combinatorics.Grid.rectGridGraph t t) G r}

/-- Definitional expansion of `PaperLib.SimpleGraph.shallowGridNum`. -/
lemma shallowGridNum_def (G : SimpleGraph V) (r : ℕ∞) :
    shallowGridNum G r =
      sSup {t : ℕ | IsShallowMinor (Combinatorics.Grid.rectGridGraph t t) G r} := rfl

private lemma rectGridGraph_le_card_of_isShallowMinor [Finite V] {G : SimpleGraph V} {r : ℕ∞}
    {t : ℕ} (h : IsShallowMinor (Combinatorics.Grid.rectGridGraph t t) G r) :
    t ≤ Nat.card V := by
  cases nonempty_fintype V
  have hle : Fintype.card (Fin t × Fin t) ≤ Fintype.card V := h.isMinor.card_le
  simp only [Fintype.card_prod, Fintype.card_fin] at hle
  rw [Nat.card_eq_fintype_card]
  exact le_trans (Nat.le_mul_self t) hle

private lemma bddAbove_shallowGridNum [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    BddAbove {t : ℕ | IsShallowMinor (Combinatorics.Grid.rectGridGraph t t) G r} :=
  ⟨Nat.card V, fun _ ht ↦ rectGridGraph_le_card_of_isShallowMinor ht⟩

/-- On a finite vertex type `V`, `shallowGridNum G r ≤ Nat.card V`. -/
theorem shallowGridNum_le_natCard [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    shallowGridNum G r ≤ Nat.card V :=
  csSup_le ⟨0, IsShallowMinor.of_isEmpty _ G r⟩
    fun _ ht ↦ rectGridGraph_le_card_of_isShallowMinor ht

/-- Every finite graph `G` attains an `r`-shallow minor of the `shallowGridNum G r` grid. -/
theorem exists_isShallowMinor_rectGridGraph_shallowGridNum [Finite V] (G : SimpleGraph V)
    (r : ℕ∞) :
    IsShallowMinor (Combinatorics.Grid.rectGridGraph (shallowGridNum G r) (shallowGridNum G r))
      G r :=
  Nat.sSup_mem ⟨0, IsShallowMinor.of_isEmpty _ G r⟩ (bddAbove_shallowGridNum G r)

/-- Monotonicity of `PaperLib.SimpleGraph.shallowGridNum` in the radius bound `r`. -/
theorem shallowGridNum_mono [Finite V] (G : SimpleGraph V) {r₁ r₂ : ℕ∞} (hr : r₁ ≤ r₂) :
    shallowGridNum G r₁ ≤ shallowGridNum G r₂ :=
  le_csSup (bddAbove_shallowGridNum G r₂)
    ((exists_isShallowMinor_rectGridGraph_shallowGridNum G r₁).mono_radius hr)

/-- Monotonicity of `PaperLib.SimpleGraph.shallowGridNum` under spanning supergraphs `G₁ ≤ G₂`. -/
theorem shallowGridNum_mono_graph [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (r : ℕ∞) : shallowGridNum G₁ r ≤ shallowGridNum G₂ r :=
  le_csSup (bddAbove_shallowGridNum G₂ r)
    ((exists_isShallowMinor_rectGridGraph_shallowGridNum G₁ r).mono_graph hle)

/-- Graph isomorphism invariance of `PaperLib.SimpleGraph.shallowGridNum`. -/
theorem Iso.shallowGridNum_eq {G₁ : SimpleGraph W} {G₂ : SimpleGraph V}
    (e : G₁ ≃g G₂) (r : ℕ∞) : shallowGridNum G₁ r = shallowGridNum G₂ r := by
  simp only [shallowGridNum]; congr 1; ext t; exact Iso.isShallowMinor_congr_right e

end ShallowMinors

/-! ### Strong Reachability and Strong Coloring Numbers -/

section StrongColoring

variable {W V : Type*}

/-- The set of vertices `u` *strongly `r`-reachable* from `v` with respect to `π : LinearOrder V`:
those `u` with `π.le u v` joined from `v` by a path of length at most `r` whose internal vertices
all satisfy `π.lt v w`. -/
@[expose]
def strongReachable (G : SimpleGraph V) (r : ℕ∞) (π : LinearOrder V) (v : V) : Set V :=
  {u : V | π.le u v ∧ ∃ p : G.Walk v u, p.IsPath ∧ (p.length : ℕ∞) ≤ r ∧
    ∀ w ∈ p.support, w ≠ v → w ≠ u → π.lt v w}

/-- Definitional expansion of `PaperLib.SimpleGraph.strongReachable`. -/
lemma strongReachable_def (G : SimpleGraph V) (r : ℕ∞) (π : LinearOrder V) (v : V) :
    strongReachable G r π v = {u : V | π.le u v ∧ ∃ p : G.Walk v u, p.IsPath ∧
      (p.length : ℕ∞) ≤ r ∧ ∀ w ∈ p.support, w ≠ v → w ≠ u → π.lt v w} := rfl

/-- Membership characterization of `PaperLib.SimpleGraph.strongReachable`. -/
@[grind =]
lemma mem_strongReachable_iff {G : SimpleGraph V} {r : ℕ∞} {π : LinearOrder V} {v u : V} :
    u ∈ strongReachable G r π v ↔
      π.le u v ∧ ∃ p : G.Walk v u, p.IsPath ∧ (p.length : ℕ∞) ≤ r ∧
        ∀ w ∈ p.support, w ≠ v → w ≠ u → π.lt v w := Iff.rfl

/-- Walk characterization of `PaperLib.SimpleGraph.strongReachable` via `Walk.bypass`. -/
theorem mem_strongReachable_iff_exists_walk {G : SimpleGraph V} {r : ℕ∞} {π : LinearOrder V}
    {v u : V} :
    u ∈ strongReachable G r π v ↔
      π.le u v ∧ ∃ p : G.Walk v u, (p.length : ℕ∞) ≤ r ∧
        ∀ w ∈ p.support, w ≠ v → w ≠ u → π.lt v w := by
  refine ⟨fun ⟨hle, p, _, hlen, hint⟩ ↦ ⟨hle, p, hlen, hint⟩,
    fun ⟨hle, p, hlen, hint⟩ ↦ ⟨hle, p.bypass, p.bypass_isPath, ?_, ?_⟩⟩
  · exact (Nat.cast_le.mpr p.length_bypass_le_length).trans hlen
  · exact fun w hw hv hu ↦ hint w (p.support_bypass_subset_support hw) hv hu

/-- Every vertex is strongly `r`-reachable from itself. -/
theorem self_mem_strongReachable (G : SimpleGraph V) (r : ℕ∞) (π : LinearOrder V) (v : V) :
    v ∈ strongReachable G r π v :=
  ⟨π.le_refl v, .nil, Walk.IsPath.nil, by simp, fun w hw hv _ ↦ by
    rw [Walk.support_nil, List.mem_singleton] at hw; exact (hv hw).elim⟩

/-- At radius `0`, only `v` itself is strongly `0`-reachable from `v`. -/
@[simp]
theorem strongReachable_zero (G : SimpleGraph V) (π : LinearOrder V) (v : V) :
    strongReachable G 0 π v = {v} := by
  ext u
  refine ⟨fun ⟨_, p, _, hlen, _⟩ ↦ ?_, fun h ↦ h ▸ self_mem_strongReachable G 0 π v⟩
  cases p with
  | nil => exact rfl
  | cons _ _ => simp at hlen

/-- At radius `1`, `strongReachable G 1 π v = insert v {u | π.lt u v ∧ G.Adj v u}`. -/
theorem strongReachable_one (G : SimpleGraph V) (π : LinearOrder V) (v : V) :
    strongReachable G 1 π v = insert v {u | π.lt u v ∧ G.Adj v u} := by
  ext u
  refine ⟨fun ⟨hle, p, _, hlen, _⟩ ↦ ?_, fun hu ↦ ?_⟩
  · by_cases huv : u = v
    · subst huv; exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem v ⟨lt_of_le_of_ne hle huv, ?_⟩
      have hp1 : p.length = 1 := by
        cases p with
        | nil => exact (huv rfl).elim
        | cons _ q =>
          cases q with
          | nil => simp
          | cons _ _ =>
            change ((_ + 1 + 1 : ℕ) : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) at hlen
            rw [Nat.cast_le] at hlen; omega
      exact p.adj_of_length_eq_one hp1
  · by_cases huv : u = v
    · subst huv; exact self_mem_strongReachable G 1 π u
    · rcases Set.mem_insert_iff.mp hu with rfl | ⟨hlt, hadj⟩
      · exact (huv rfl).elim
      · refine ⟨hlt.le, hadj.toWalk, hadj.isPath_toWalk, by simp, fun w hw hv hu' ↦ ?_⟩
        rw [Adj.support_toWalk] at hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        exact hw.elim (fun h ↦ (hv h).elim) (fun h ↦ (hu' h).elim)

/-- Monotonicity of `PaperLib.SimpleGraph.strongReachable` in the radius bound `r`. -/
theorem strongReachable_mono (G : SimpleGraph V) {r₁ r₂ : ℕ∞} (hr : r₁ ≤ r₂)
    (π : LinearOrder V) (v : V) : strongReachable G r₁ π v ⊆ strongReachable G r₂ π v :=
  fun _ ⟨hle, p, hp, hlen, hint⟩ ↦ ⟨hle, p, hp, hlen.trans hr, hint⟩

/-- Monotonicity of `PaperLib.SimpleGraph.strongReachable` under spanning supergraphs
`G₁ ≤ G₂`. -/
theorem strongReachable_mono_graph {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (r : ℕ∞)
    (π : LinearOrder V) (v : V) : strongReachable G₁ r π v ⊆ strongReachable G₂ r π v := by
  intro u hu
  rw [mem_strongReachable_iff_exists_walk] at hu ⊢
  rcases hu with ⟨hπ, p, hlen, hint⟩
  refine ⟨hπ, p.map (Hom.ofLE hle), by simpa using hlen, fun w hw hv hu' ↦ ?_⟩
  rw [Walk.support_map] at hw
  rcases List.mem_map.mp hw with ⟨z, hz, rfl⟩
  exact hint z hz hv hu'

/-- The *strong `r`-coloring number* of `G` with respect to `π : LinearOrder V`. -/
@[expose]
noncomputable def orderStrongColoringNum (G : SimpleGraph V) (r : ℕ∞)
    (π : LinearOrder V) : ℕ :=
  sSup ((fun v : V ↦ (strongReachable G r π v).ncard) '' Set.univ)

/-- Definitional expansion of `PaperLib.SimpleGraph.orderStrongColoringNum`. -/
lemma orderStrongColoringNum_def (G : SimpleGraph V) (r : ℕ∞) (π : LinearOrder V) :
    orderStrongColoringNum G r π =
      sSup ((fun v : V ↦ (strongReachable G r π v).ncard) '' Set.univ) := rfl

private lemma bddAbove_strongReachable_ncard [Finite V] (G : SimpleGraph V) (r : ℕ∞)
    (π : LinearOrder V) :
    BddAbove ((fun v : V ↦ (strongReachable G r π v).ncard) '' Set.univ) :=
  ⟨Nat.card V, by
    rintro _ ⟨v, _, rfl⟩
    exact (Set.ncard_le_ncard (Set.subset_univ _) (Set.finite_univ (α := V))).trans
      (by rw [Set.ncard_univ])⟩

/-- Every vertex's strongly `r`-reachable set has cardinality at most
`orderStrongColoringNum G r π`. -/
theorem ncard_strongReachable_le_orderStrongColoringNum [Finite V] (G : SimpleGraph V) (r : ℕ∞)
    (π : LinearOrder V) (v : V) :
    (strongReachable G r π v).ncard ≤ orderStrongColoringNum G r π :=
  le_csSup (bddAbove_strongReachable_ncard G r π) ⟨v, Set.mem_univ v, rfl⟩

/-- `orderStrongColoringNum G r π ≤ k` iff `(strongReachable G r π v).ncard ≤ k` for all `v`. -/
theorem orderStrongColoringNum_le_iff [Finite V] {G : SimpleGraph V} {r : ℕ∞}
    {π : LinearOrder V} {k : ℕ} :
    orderStrongColoringNum G r π ≤ k ↔ ∀ v : V, (strongReachable G r π v).ncard ≤ k := by
  refine ⟨fun h v ↦ (ncard_strongReachable_le_orderStrongColoringNum G r π v).trans h, fun h ↦ ?_⟩
  cases isEmpty_or_nonempty V with
  | inl _ => simp [orderStrongColoringNum_def, Set.range_eq_empty]
  | inr _ =>
    exact csSup_le ⟨_, ⟨Classical.arbitrary V, Set.mem_univ _, rfl⟩⟩
      (by rintro _ ⟨v, _, rfl⟩; exact h v)

/-- `orderStrongColoringNum G r π ≤ Nat.card V` on any finite vertex type. -/
theorem orderStrongColoringNum_le_natCard [Finite V] (G : SimpleGraph V) (r : ℕ∞)
    (π : LinearOrder V) : orderStrongColoringNum G r π ≤ Nat.card V :=
  orderStrongColoringNum_le_iff.mpr fun _ ↦
    (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans (by rw [Set.ncard_univ])

/-- Monotonicity of `PaperLib.SimpleGraph.orderStrongColoringNum` in the radius bound `r`. -/
theorem orderStrongColoringNum_mono [Finite V] (G : SimpleGraph V) {r₁ r₂ : ℕ∞} (hr : r₁ ≤ r₂)
    (π : LinearOrder V) : orderStrongColoringNum G r₁ π ≤ orderStrongColoringNum G r₂ π :=
  orderStrongColoringNum_le_iff.mpr fun v ↦
    (Set.ncard_le_ncard (strongReachable_mono G hr π v) (Set.toFinite _)).trans
      (ncard_strongReachable_le_orderStrongColoringNum G r₂ π v)

/-- Monotonicity of `PaperLib.SimpleGraph.orderStrongColoringNum` under spanning supergraphs
`G₁ ≤ G₂`. -/
theorem orderStrongColoringNum_mono_graph [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (r : ℕ∞) (π : LinearOrder V) :
    orderStrongColoringNum G₁ r π ≤ orderStrongColoringNum G₂ r π :=
  orderStrongColoringNum_le_iff.mpr fun v ↦
    (Set.ncard_le_ncard (strongReachable_mono_graph hle r π v) (Set.toFinite _)).trans
      (ncard_strongReachable_le_orderStrongColoringNum G₂ r π v)

/-- At radius `0`, `orderStrongColoringNum G 0 π = 1` on any nonempty finite vertex type. -/
@[simp]
theorem orderStrongColoringNum_zero [Finite V] [Nonempty V] (G : SimpleGraph V)
    (π : LinearOrder V) : orderStrongColoringNum G 0 π = 1 :=
  le_antisymm (orderStrongColoringNum_le_iff.mpr fun _ ↦ by simp)
    (by
      simpa using ncard_strongReachable_le_orderStrongColoringNum G 0 π (Classical.arbitrary V))

/-- At radius `0`, `orderStrongColoringNum G 0 π = 0` on any empty vertex type. -/
@[simp]
theorem orderStrongColoringNum_zero_of_isEmpty [Finite V] [IsEmpty V] (G : SimpleGraph V)
    (π : LinearOrder V) : orderStrongColoringNum G 0 π = 0 :=
  Nat.eq_zero_of_le_zero (orderStrongColoringNum_le_iff.mpr isEmptyElim)

/-- The *strong `r`-coloring number* $\mathrm{scol}_r(G)$ of a graph `G`. -/
@[expose]
noncomputable def strongColoringNum (G : SimpleGraph V) (r : ℕ∞) : ℕ :=
  sInf {k : ℕ | ∃ π : LinearOrder V, orderStrongColoringNum G r π = k}

/-- Definitional expansion of `PaperLib.SimpleGraph.strongColoringNum`. -/
lemma strongColoringNum_def (G : SimpleGraph V) (r : ℕ∞) :
    strongColoringNum G r =
      sInf {k : ℕ | ∃ π : LinearOrder V, orderStrongColoringNum G r π = k} := rfl

private lemma exists_linearOrder_finite (V : Type*) [Finite V] : Nonempty (LinearOrder V) :=
  let e := Finite.equivFin V
  ⟨LinearOrder.lift' e e.injective⟩

/-- Every finite graph `G` admits a linear order `π` realizing `strongColoringNum G r`. -/
theorem exists_orderStrongColoringNum_eq [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    ∃ π : LinearOrder V, orderStrongColoringNum G r π = strongColoringNum G r :=
  let ⟨π₀⟩ := exists_linearOrder_finite V
  Nat.sInf_mem (s := {k : ℕ | ∃ π : LinearOrder V, orderStrongColoringNum G r π = k})
    ⟨orderStrongColoringNum G r π₀, π₀, rfl⟩

/-- `strongColoringNum G r ≤ orderStrongColoringNum G r π` for every linear order `π`. -/
theorem strongColoringNum_le_orderStrongColoringNum (G : SimpleGraph V) (r : ℕ∞)
    (π : LinearOrder V) : strongColoringNum G r ≤ orderStrongColoringNum G r π :=
  Nat.sInf_le ⟨π, rfl⟩

/-- `strongColoringNum G r ≤ k` iff some `π` satisfies `orderStrongColoringNum G r π ≤ k`. -/
theorem strongColoringNum_le_iff [Finite V] {G : SimpleGraph V} {r : ℕ∞} {k : ℕ} :
    strongColoringNum G r ≤ k ↔ ∃ π : LinearOrder V, orderStrongColoringNum G r π ≤ k := by
  refine ⟨fun h ↦ ?_, fun ⟨π, hπ⟩ ↦ (strongColoringNum_le_orderStrongColoringNum G r π).trans hπ⟩
  obtain ⟨π, hπ⟩ := exists_orderStrongColoringNum_eq G r
  exact ⟨π, hπ.symm ▸ h⟩

/-- `strongColoringNum G r ≤ k` iff some `π` has `(strongReachable G r π v).ncard ≤ k` for all
`v : V`. -/
theorem strongColoringNum_le_iff_forall [Finite V] {G : SimpleGraph V} {r : ℕ∞} {k : ℕ} :
    strongColoringNum G r ≤ k ↔
      ∃ π : LinearOrder V, ∀ v : V, (strongReachable G r π v).ncard ≤ k := by
  simp only [strongColoringNum_le_iff, orderStrongColoringNum_le_iff]

/-- On a finite vertex type `V`, `strongColoringNum G r ≤ Nat.card V`. -/
theorem strongColoringNum_le_natCard [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    strongColoringNum G r ≤ Nat.card V :=
  let ⟨π₀⟩ := exists_linearOrder_finite V
  (strongColoringNum_le_orderStrongColoringNum G r π₀).trans
    (orderStrongColoringNum_le_natCard G r π₀)

/-- Monotonicity of `PaperLib.SimpleGraph.strongColoringNum` in the radius bound `r`. -/
theorem strongColoringNum_mono [Finite V] (G : SimpleGraph V) {r₁ r₂ : ℕ∞} (hr : r₁ ≤ r₂) :
    strongColoringNum G r₁ ≤ strongColoringNum G r₂ := by
  obtain ⟨π, hπ⟩ := exists_orderStrongColoringNum_eq G r₂
  exact (strongColoringNum_le_orderStrongColoringNum G r₁ π).trans
    ((orderStrongColoringNum_mono G hr π).trans_eq hπ)

/-- Monotonicity of `PaperLib.SimpleGraph.strongColoringNum` under spanning supergraphs
`G₁ ≤ G₂`. -/
theorem strongColoringNum_mono_graph [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (r : ℕ∞) : strongColoringNum G₁ r ≤ strongColoringNum G₂ r := by
  obtain ⟨π, hπ⟩ := exists_orderStrongColoringNum_eq G₂ r
  exact (strongColoringNum_le_orderStrongColoringNum G₁ r π).trans
    ((orderStrongColoringNum_mono_graph hle r π).trans_eq hπ)

private lemma Iso.strongColoringNum_le [Finite W] [Finite V] {G₁ : SimpleGraph W}
    {G₂ : SimpleGraph V} (e : G₁ ≃g G₂) (r : ℕ∞) :
    strongColoringNum G₁ r ≤ strongColoringNum G₂ r := by
  obtain ⟨π, hπ⟩ := exists_orderStrongColoringNum_eq G₂ r
  let π' : LinearOrder W := @LinearOrder.lift' W V π e e.injective
  refine (strongColoringNum_le_orderStrongColoringNum G₁ r π').trans ?_
  rw [← hπ, orderStrongColoringNum_le_iff]
  intro w
  have himg : e '' strongReachable G₁ r π' w = strongReachable G₂ r π (e w) := by
    ext v
    simp only [Set.mem_image, mem_strongReachable_iff]
    refine ⟨fun ⟨u, ⟨hπu, p, hp, hlen, hint⟩, huv⟩ ↦ ?_, fun ⟨hπv, p, hp, hlen, hint⟩ ↦ ?_⟩
    · refine ⟨huv ▸ hπu, (p.map e.toHom).copy rfl huv,
        (Walk.isPath_copy _ _ _).mpr (hp.map e.injective), by simpa using hlen,
        fun z hz hzw hzv ↦ ?_⟩
      rw [Walk.support_copy, Walk.support_map] at hz
      rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
      exact hint x hx (fun h ↦ hzw (congrArg e h)) (fun h ↦ hzv (huv ▸ congrArg e h))
    · refine ⟨e.symm v, ⟨by change π.le (e (e.symm v)) (e w); simpa using hπv,
        (p.map e.symm.toHom).copy (e.symm_apply_apply w) rfl,
        (Walk.isPath_copy _ _ _).mpr (hp.map e.symm.injective), by simpa using hlen,
        fun z hz hzw hzv ↦ ?_⟩, e.apply_symm_apply v⟩
      rw [Walk.support_copy, Walk.support_map] at hz
      rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
      have hx1 : x ≠ e w := fun h ↦ hzw (by simp [h])
      have hx2 : x ≠ v := fun h ↦ hzv (by simp [h])
      change π.lt (e w) (e (e.symm x))
      rw [e.apply_symm_apply]
      exact hint x hx hx1 hx2
  rw [← Set.ncard_image_of_injective _ e.injective, himg]
  exact ncard_strongReachable_le_orderStrongColoringNum G₂ r π (e w)

/-- Graph isomorphism invariance of `PaperLib.SimpleGraph.strongColoringNum`. -/
theorem Iso.strongColoringNum_eq [Finite W] [Finite V] {G₁ : SimpleGraph W} {G₂ : SimpleGraph V}
    (e : G₁ ≃g G₂) (r : ℕ∞) : strongColoringNum G₁ r = strongColoringNum G₂ r :=
  le_antisymm (Iso.strongColoringNum_le e r) (Iso.strongColoringNum_le e.symm r)

/-- At radius `0`, `strongColoringNum G 0 = 1` on any nonempty finite vertex type. -/
@[simp]
theorem strongColoringNum_zero [Finite V] [Nonempty V] (G : SimpleGraph V) :
    strongColoringNum G 0 = 1 := by
  obtain ⟨π, hπ⟩ := exists_orderStrongColoringNum_eq G 0
  rw [← hπ, orderStrongColoringNum_zero G π]

/-- At radius `0`, `strongColoringNum G 0 = 0` on any empty vertex type. -/
@[simp]
theorem strongColoringNum_zero_of_isEmpty [Finite V] [IsEmpty V] (G : SimpleGraph V) :
    strongColoringNum G 0 = 0 := by
  obtain ⟨π, hπ⟩ := exists_orderStrongColoringNum_eq G 0
  rw [← hπ, orderStrongColoringNum_zero_of_isEmpty G π]

/-- On a nonempty finite vertex type, `1 ≤ strongColoringNum G r` for all `r : ℕ∞`. -/
theorem one_le_strongColoringNum [Finite V] [Nonempty V] (G : SimpleGraph V) (r : ℕ∞) :
    1 ≤ strongColoringNum G r :=
  (strongColoringNum_zero G).symm.le.trans (strongColoringNum_mono G zero_le)

private lemma exists_max_mem_of_linearOrder (π : LinearOrder V) (s : Finset V)
    (hs : s.Nonempty) : ∃ m ∈ s, ∀ x ∈ s, π.le x m := by
  induction s using Finset.cons_induction with
  | empty => simp at hs
  | cons a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦ by
        obtain rfl : x = a := by simpa using hx
        exact π.le_refl x⟩
    · obtain ⟨m, hm, hmax⟩ := ih hne
      rcases π.le_total a m with ham | hma
      · exact ⟨m, Finset.mem_cons_of_mem hm, fun x hx ↦
          (Finset.mem_cons.mp hx).elim (fun h ↦ h ▸ ham) (fun hx' ↦ hmax x hx')⟩
      · exact ⟨a, Finset.mem_cons_self a s, fun x hx ↦
          (Finset.mem_cons.mp hx).elim (fun h ↦ h ▸ π.le_refl a) (fun hx' ↦ (hmax x hx').trans hma)⟩

/-- At radius `1`, the strong coloring number of a nonempty finite graph equals `G.degeneracy + 1`.
-/
theorem strongColoringNum_one_eq_degeneracy_add_one [Finite V] [Nonempty V]
    (G : SimpleGraph V) : strongColoringNum G 1 = G.degeneracy + 1 := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨ord, hord⟩ := G.isDegenerate_degeneracy_of_finite
    let π : LinearOrder V := LinearOrder.lift' ord.symm ord.symm.injective
    refine strongColoringNum_le_iff_forall.mpr ⟨π, fun v ↦ ?_⟩
    rw [strongReachable_one]
    have hnot : v ∉ {u : V | π.lt u v ∧ G.Adj v u} := fun h ↦ lt_irrefl _ h.1
    rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _)]
    have himg : ord.symm '' {u : V | π.lt u v ∧ G.Adj v u} =
        {j : Fin (Nat.card V) | j < ord.symm v ∧ G.Adj (ord j) (ord (ord.symm v))} := by
      ext j
      refine ⟨fun ⟨u, ⟨hlt, hadj⟩, hu⟩ ↦ ?_, fun ⟨hj, hadj⟩ ↦ ?_⟩
      · rw [← hu]; exact ⟨hlt, by simpa using hadj.symm⟩
      · exact ⟨ord j, ⟨by change ord.symm (ord j) < ord.symm v; simpa using hj,
          by simpa using hadj.symm⟩, by simp⟩
    have hle : ({u : V | π.lt u v ∧ G.Adj v u} : Set V).ncard ≤ G.degeneracy := by
      rw [← Set.ncard_image_of_injective _ ord.symm.injective, himg]; exact hord (ord.symm v)
    omega
  · obtain ⟨π, hπ⟩ := exists_orderStrongColoringNum_eq G 1
    have hsubdeg : G.IsSubgraphDegenerate (strongColoringNum G 1 - 1) := by
      intro S hSfin hSne
      obtain ⟨v, hvS, hvmax⟩ := exists_max_mem_of_linearOrder π hSfin.toFinset (by simpa using hSne)
      refine ⟨v, hSfin.mem_toFinset.mp hvS, ?_⟩
      have hsub : {w ∈ S | G.Adj v w} ⊆ {u : V | π.lt u v ∧ G.Adj v u} := fun w ⟨hwS, hadj⟩ ↦
        ⟨lt_of_le_of_ne (hvmax w (hSfin.mem_toFinset.mpr hwS)) hadj.ne', hadj⟩
      have hnot : v ∉ {u : V | π.lt u v ∧ G.Adj v u} := fun h ↦ lt_irrefl _ h.1
      have hcard_le : ({u : V | π.lt u v ∧ G.Adj v u} : Set V).ncard + 1 ≤
          strongColoringNum G 1 := by
        rw [← Set.ncard_insert_of_notMem hnot (Set.toFinite _), ← strongReachable_one, ← hπ]
        exact ncard_strongReachable_le_orderStrongColoringNum G 1 π v
      have hnc := Set.ncard_le_ncard hsub (Set.toFinite _)
      omega
    have hpos : 1 ≤ strongColoringNum G 1 := one_le_strongColoringNum G 1
    have := hsubdeg.degeneracy_le
    omega

/-- Lower bound for `PaperLib.SimpleGraph.strongColoringNum` via minimum degree for `1 ≤ r`. -/
theorem minDegree_add_one_le_strongColoringNum [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ∞} (hr : 1 ≤ r) : G.minDegree + 1 ≤ strongColoringNum G r :=
  calc G.minDegree + 1 ≤ G.degeneracy + 1 := Nat.add_le_add_right G.minDegree_le_degeneracy 1
    _ = strongColoringNum G 1 := (strongColoringNum_one_eq_degeneracy_add_one G).symm
    _ ≤ strongColoringNum G r := strongColoringNum_mono G hr

private lemma adj_of_walk_internal_lt {n : ℕ} {H : SimpleGraph V} {σ : Fin n ≃ V}
    (hσ : H.IsPerfectElimination σ) :
    ∀ (k : ℕ) {v u : V} (q : H.Walk v u), q.IsPath → q.length = k → σ.symm v < σ.symm u →
      (∀ w ∈ q.support, w ≠ v → w ≠ u → σ.symm w < σ.symm v) → H.Adj v u := by
  classical
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro v u q hqpath hqlen hvu hint
    rcases k with _ | _ | m
    · cases q with
      | nil => exact (lt_irrefl _ hvu).elim
      | cons _ _ => simp at hqlen
    · exact q.adj_of_length_eq_one hqlen
    · let S : Finset ℕ := Finset.Icc 1 (q.length - 1)
      obtain ⟨j₀, hj₀S, hj₀min⟩ := S.exists_min_image (fun j ↦ σ.symm (q.getVert j))
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      obtain ⟨hj₀1, hj₀len⟩ := Finset.mem_Icc.mp hj₀S
      let a := q.getVert (j₀ - 1)
      let b := q.getVert j₀
      let c := q.getVert (j₀ + 1)
      have hadj_ab : H.Adj a b := by
        simpa [a, b, Nat.sub_add_cancel hj₀1] using q.adj_getVert_succ (i := j₀ - 1) (by omega)
      have hadj_bc : H.Adj b c := q.adj_getVert_succ (i := j₀) (by omega)
      have hbv : b ≠ v := fun h ↦ by
        have := (hqpath.getVert_eq_start_iff (by omega)).mp h; omega
      have hbu : b ≠ u := fun h ↦ by
        have := (hqpath.getVert_eq_end_iff (by omega)).mp h; omega
      have hac : a ≠ c := fun h ↦ by
        have := hqpath.getVert_injOn (by simp; omega) (by simp; omega) h; omega
      have hbv_lt : σ.symm b < σ.symm v := hint b (q.getVert_mem_support j₀) hbv hbu
      have hba_lt : σ.symm b < σ.symm a := by
        by_cases hj1 : j₀ = 1
        · exact (show a = v by simp [a, hj1]) ▸ hbv_lt
        · exact lt_of_le_of_ne (hj₀min (j₀ - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
            (σ.symm.injective.ne hadj_ab.ne')
      have hbc_lt : σ.symm b < σ.symm c := by
        by_cases hjl : j₀ = q.length - 1
        · exact (show c = u by simp [c, show j₀ + 1 = q.length by omega]) ▸ (hbv_lt.trans hvu)
        · exact lt_of_le_of_ne (hj₀min (j₀ + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
            (σ.symm.injective.ne hadj_bc.ne)
      have hadj_ac : H.Adj a c := by
        have hpe := (isPerfectElimination_iff.mp hσ) hba_lt hbc_lt (σ.symm.injective.ne hac)
          (by simpa [a, b] using hadj_ab.symm) (by simpa [b, c] using hadj_bc)
        simpa [a, c] using hpe
      let q' : H.Walk v u := (q.take (j₀ - 1)).append (.cons hadj_ac (q.drop (j₀ + 1)))
      have hlen_lt : q'.bypass.length < m + 2 := by
        have hle := q'.length_bypass_le_length
        have hq'len : q'.length = q.length - 1 := by
          simp only [q', Walk.length_append, Walk.length_cons, Walk.take_length, Walk.drop_length]
          omega
        omega
      refine ih q'.bypass.length hlen_lt q'.bypass q'.bypass_isPath rfl hvu fun w hw hwv hwu ↦ ?_
      have hw' := q'.support_bypass_subset_support hw
      rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hw'
      rcases hw' with h1 | rfl | h2
      · exact hint w ((q.isSubwalk_take (j₀ - 1)).support_subset h1) hwv hwu
      · exact hint a (q.getVert_mem_support (j₀ - 1)) hwv hwu
      · exact hint w ((q.isSubwalk_drop (j₀ + 1)).support_subset h2) hwv hwu

/-- At radius `⊤`, the strong coloring number of a nonempty finite graph equals `G.treewidth + 1`.
-/
theorem strongColoringNum_top_eq_treewidth_add_one [Finite V] [Nonempty V] (G : SimpleGraph V) :
    strongColoringNum G ⊤ = G.treewidth + 1 := by
  classical
  cases nonempty_fintype V
  refine le_antisymm ?_ ?_
  · obtain ⟨H, hGH, hH, hcl⟩ :=
      treewidth_le_iff_exists_isChordal_supergraph.mp (le_refl G.treewidth)
    obtain ⟨σ, hσ⟩ := isChordal_iff_exists_isPerfectElimination.mp hH
    let π : LinearOrder V :=
      LinearOrder.lift' (fun v ↦ Fin.rev (σ.symm v)) (Fin.rev_injective.comp σ.symm.injective)
    refine strongColoringNum_le_iff_forall.mpr ⟨π, fun v ↦ ?_⟩
    have hadj_sr : ∀ u ∈ strongReachable G ⊤ π v, u ≠ v → H.Adj v u := by
      intro u hu hne
      rcases (mem_strongReachable_iff.mp hu) with ⟨hπ, p, hp, _, hint⟩
      have hlt : σ.symm v < σ.symm u :=
        lt_of_le_of_ne (Fin.rev_le_rev.mp hπ) (σ.symm.injective.ne hne.symm)
      refine adj_of_walk_internal_lt hσ _ (p.map (Hom.ofLE hGH)) (hp.map Function.injective_id) rfl
        hlt fun w hw hwv hwu ↦ ?_
      rw [Walk.support_map] at hw
      rcases List.mem_map.mp hw with ⟨z, hz, rfl⟩
      exact Fin.rev_lt_rev.mp (hint z hz hwv hwu)
    let s : Finset V := (Set.toFinite (strongReachable G ⊤ π v)).toFinset
    have hcl_s : H.IsClique (s : Set V) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hx hy
      by_cases hxv : x = v
      · subst hxv; exact hadj_sr y hy hxy.symm
      · by_cases hyv : y = v
        · subst hyv; exact (hadj_sr x hx hxv).symm
        · have hvx : σ.symm v < σ.symm x :=
            lt_of_le_of_ne (Fin.rev_le_rev.mp (mem_strongReachable_iff.mp hx).1)
              (σ.symm.injective.ne fun h ↦ hxv h.symm)
          have hvy : σ.symm v < σ.symm y :=
            lt_of_le_of_ne (Fin.rev_le_rev.mp (mem_strongReachable_iff.mp hy).1)
              (σ.symm.injective.ne fun h ↦ hyv h.symm)
          simpa using (isPerfectElimination_iff.mp hσ) hvx hvy (σ.symm.injective.ne hxy)
            (by simpa using hadj_sr x hx hxv) (by simpa using hadj_sr y hy hyv)
    calc (strongReachable G ⊤ π v).ncard
        = s.card := by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      _ ≤ H.cliqueNum := hcl_s.card_le_cliqueNum
      _ ≤ G.treewidth + 1 := hcl
  · obtain ⟨π, hπ⟩ := exists_orderStrongColoringNum_eq G ⊤
    let H : SimpleGraph V :=
      { Adj := fun x y ↦ x ≠ y ∧ (x ∈ strongReachable G ⊤ π y ∨ y ∈ strongReachable G ⊤ π x)
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
    have hGH : G ≤ H := fun x y hadj ↦ ⟨hadj.ne, (π.le_total x y).imp
      (fun hxy ↦ mem_strongReachable_iff_exists_walk.mpr ⟨hxy, hadj.symm.toWalk, le_top,
        fun w hw _ _ ↦ by rw [Adj.support_toWalk] at hw; simp_all⟩)
      (fun hyx ↦ mem_strongReachable_iff_exists_walk.mpr ⟨hyx, hadj.toWalk, le_top,
        fun w hw _ _ ↦ by rw [Adj.support_toWalk] at hw; simp_all⟩)⟩
    let e : Fin (Fintype.card V) ≃o V := @Fintype.orderIsoFinOfCardEq V π inferInstance _ rfl
    let σ : Fin (Fintype.card V) ≃ V := Fin.revPerm.trans e.toEquiv
    have hσ : H.IsPerfectElimination σ := by
      intro i j k hij hik hjk hadj_j hadj_k
      have hj_lt : π.lt (σ j) (σ i) := e.strictMono (Fin.rev_lt_rev.mpr hij)
      have hk_lt : π.lt (σ k) (σ i) := e.strictMono (Fin.rev_lt_rev.mpr hik)
      have hj_sr : σ j ∈ strongReachable G ⊤ π (σ i) := hadj_j.2.resolve_left fun h ↦
        not_le_of_gt hj_lt (mem_strongReachable_iff.mp h).1
      have hk_sr : σ k ∈ strongReachable G ⊤ π (σ i) := hadj_k.2.resolve_left fun h ↦
        not_le_of_gt hk_lt (mem_strongReachable_iff.mp h).1
      have hne_jk : σ j ≠ σ k := σ.injective.ne hjk
      have combine : ∀ {a b : V}, π.lt a b → π.lt b (σ i) →
          a ∈ strongReachable G ⊤ π (σ i) → b ∈ strongReachable G ⊤ π (σ i) →
          a ∈ strongReachable G ⊤ π b := by
        intro a b hab hbi ha hb
        obtain ⟨_, pa, _, _, hint_a⟩ := mem_strongReachable_iff.mp ha
        obtain ⟨_, pb, _, _, hint_b⟩ := mem_strongReachable_iff.mp hb
        refine mem_strongReachable_iff_exists_walk.mpr ⟨hab.le, pb.reverse.append pa, le_top, ?_⟩
        intro w hw hwb hwa
        rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw
        by_cases hwi : w = σ i
        · exact hwi ▸ hbi
        · exact hw.elim (fun hw' ↦ hbi.trans (hint_b w hw' hwi hwb))
            (fun hw' ↦ hbi.trans (hint_a w hw' hwi hwa))
      refine ⟨hne_jk, ?_⟩
      rcases lt_or_gt_of_ne hne_jk with hlt | hlt
      · exact Or.inl (combine hlt hk_lt hj_sr hk_sr)
      · exact Or.inr (combine hlt hj_lt hk_sr hj_sr)
    have hH : H.IsChordal := isChordal_iff_exists_isPerfectElimination.mpr ⟨σ, hσ⟩
    obtain ⟨s, hs⟩ := H.exists_isNClique_cliqueNum
    have hcl_le : H.cliqueNum ≤ strongColoringNum G ⊤ := by
      rcases s.eq_empty_or_nonempty with rfl | hsne
      · simp [← hs.card_eq]
      · obtain ⟨v, hv, hvmax⟩ := exists_max_mem_of_linearOrder π s hsne
        have hsub : (s : Set V) ⊆ strongReachable G ⊤ π v := fun u hu ↦ by
          by_cases huv : u = v
          · subst huv; exact self_mem_strongReachable G ⊤ π u
          · have hlt : π.lt u v := lt_of_le_of_ne (hvmax u hu) huv
            exact (hs.isClique hv hu fun h ↦ huv h.symm).2.resolve_left fun h ↦
              not_le_of_gt hlt (mem_strongReachable_iff.mp h).1
        calc H.cliqueNum = s.card := hs.card_eq.symm
          _ = (s : Set V).ncard := (Set.ncard_coe_finset s).symm
          _ ≤ (strongReachable G ⊤ π v).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ orderStrongColoringNum G ⊤ π :=
              ncard_strongReachable_le_orderStrongColoringNum G ⊤ π v
          _ = strongColoringNum G ⊤ := hπ
    have hpos : 1 ≤ strongColoringNum G ⊤ := one_le_strongColoringNum G ⊤
    have htw := treewidth_le_iff_exists_isChordal_supergraph.mpr
      ⟨H, hGH, hH, (by omega : H.cliqueNum ≤ (strongColoringNum G ⊤ - 1) + 1)⟩
    omega

end StrongColoring

/-! ### Concrete Witnesses -/

section Witnesses

/-- Exact shallow clique minor number for `completeGraph (Fin k)` at every radius `r : ℕ∞`. -/
theorem shallowCliqueNum_completeGraph_fin (k : ℕ) (r : ℕ∞) :
    shallowCliqueNum (completeGraph (Fin k)) r = k := by
  refine le_antisymm ?_ (le_shallowCliqueNum_iff.mpr (IsShallowMinor.refl _ r))
  simpa using shallowCliqueNum_le_natCard (completeGraph (Fin k)) r

/-- At radius `0`, `cycleGraph 4` has shallow clique minor number `2`. -/
theorem shallowCliqueNum_cycleGraph_four_zero : shallowCliqueNum (cycleGraph 4) 0 = 2 := by
  refine le_antisymm (shallowCliqueNum_le_iff.mpr fun m hm ↦ ?_) ?_
  · by_contra! hgt
    obtain ⟨f⟩ := isShallowMinor_zero_iff_isContained.mp (hm.mono_card (by omega : 3 ≤ m))
    have h01 := f.toHom.map_adj (by decide : (completeGraph (Fin 3)).Adj 0 1)
    have h12 := f.toHom.map_adj (by decide : (completeGraph (Fin 3)).Adj 1 2)
    have h02 := f.toHom.map_adj (by decide : (completeGraph (Fin 3)).Adj 0 2)
    revert h01 h12 h02; decide +revert
  · exact le_shallowCliqueNum_iff.mpr (IsShallowMinor.of_injective_of_adj
      (f := fun | 0 => (0 : Fin 4) | 1 => 1)
      (fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all)
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> revert hab <;> decide) 0)

/-- At radius `1`, `cycleGraph 4` has shallow clique minor number `3`. -/
theorem shallowCliqueNum_cycleGraph_four_one : shallowCliqueNum (cycleGraph 4) 1 = 3 := by
  refine le_antisymm (shallowCliqueNum_le_iff.mpr fun m hm ↦ ?_) ?_
  · by_contra! hgt
    have htw := (hm.mono_card (by omega : 4 ≤ m)).hasCliqueMinor.treewidth_le
    rw [treewidth_completeGraph_fin, treewidth_cycleGraph_four] at htw
    omega
  · refine le_shallowCliqueNum_iff.mpr ?_
    let B : Fin 3 → Set (Fin 4) := fun | 0 => {0, 1} | 1 => {2} | 2 => {3}
    refine ⟨B, (isMinorModel_iff _ _ _).mpr ⟨fun i ↦ by fin_cases i <;> simp [B],
      fun i ↦ ?_, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [B],
      fun i j hij ↦ ?_⟩, fun i ↦ ?_⟩
    · fin_cases i
      · rw [connected_iff]
        refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨0, by simp [B]⟩⟩⟩
        have hadj : ((cycleGraph 4).induce (B 0)).Adj ⟨0, by simp [B]⟩ ⟨1, by simp [B]⟩ := by
          rw [induce_adj, cycleGraph_adj]; decide
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        exacts [.refl _, hadj.reachable, hadj.symm.reachable, .refl _]
      · exact (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨2, by simp [B]⟩⟩⟩
      · exact (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨3, by simp [B]⟩⟩⟩
    · fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact ⟨1, by simp [B], 2, by simp [B], by rw [cycleGraph_adj]; decide⟩
      · exact ⟨0, by simp [B], 3, by simp [B], by rw [cycleGraph_adj]; decide⟩
      · exact ⟨2, by simp [B], 1, by simp [B], by rw [cycleGraph_adj]; decide⟩
      · exact (hij rfl).elim
      · exact ⟨2, by simp [B], 3, by simp [B], by rw [cycleGraph_adj]; decide⟩
      · exact ⟨3, by simp [B], 0, by simp [B], by rw [cycleGraph_adj]; decide⟩
      · exact ⟨3, by simp [B], 2, by simp [B], by rw [cycleGraph_adj]; decide⟩
      · exact (hij rfl).elim
    · fin_cases i
      · refine (radius_induce_le_nat_iff (B := B 0) ⟨0, by simp [B]⟩).mpr ⟨0, by simp [B], ?_⟩
        intro y hy; rcases hy with rfl | rfl
        · simp
        · have hadj : ((cycleGraph 4).induce (B 0)).Adj ⟨0, by simp [B]⟩ ⟨1, by simp [B]⟩ := by
            rw [induce_adj, cycleGraph_adj]; decide
          exact Walk.edist_le (Walk.cons hadj .nil)
      · exact (radius_induce_le_nat_iff (B := B 1) ⟨2, by simp [B]⟩).mpr ⟨2, by simp [B],
          fun y hy ↦ by rw [Set.mem_singleton_iff] at hy; subst hy; simp⟩
      · exact (radius_induce_le_nat_iff (B := B 2) ⟨3, by simp [B]⟩).mpr ⟨3, by simp [B],
          fun y hy ↦ by rw [Set.mem_singleton_iff] at hy; subst hy; simp⟩

/-- The path graph `pathGraph 4` has shallow clique minor number `2` at every radius `r : ℕ∞`. -/
theorem shallowCliqueNum_pathGraph_four (r : ℕ∞) : shallowCliqueNum (pathGraph 4) r = 2 := by
  refine le_antisymm (shallowCliqueNum_le_iff.mpr fun m hm ↦ ?_) ?_
  · by_contra! hgt
    exact isAcyclic_iff_not_isMinor_completeGraph_fin3.mp (isAcyclic_pathGraph 4)
      (hm.mono_card (by omega : 3 ≤ m)).hasCliqueMinor
  · exact le_shallowCliqueNum_iff.mpr (IsShallowMinor.of_injective_of_adj
      (f := fun | 0 => (0 : Fin 4) | 1 => 1)
      (fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all)
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> revert hab <;> simp [pathGraph_adj]) r)

/-- Exact strong coloring number of `completeGraph (Fin (n + 1))` at radius `1`. -/
theorem strongColoringNum_completeGraph_fin_one (n : ℕ) :
    strongColoringNum (completeGraph (Fin (n + 1))) 1 = n + 1 := by
  rw [strongColoringNum_one_eq_degeneracy_add_one]
  have hdeg : (completeGraph (Fin (n + 1))).degeneracy = n := by
    simpa using (degeneracy_top_of_finite (V := Fin (n + 1)))
  omega

/-- Exact strong coloring number of `completeGraph (Fin (n + 1))` at radius `⊤`. -/
theorem strongColoringNum_completeGraph_fin_top (n : ℕ) :
    strongColoringNum (completeGraph (Fin (n + 1))) ⊤ = n + 1 := by
  rw [strongColoringNum_top_eq_treewidth_add_one, treewidth_completeGraph_fin]; omega

/-- Exact strong coloring number of `pathGraph 4` at radius `1`. -/
theorem strongColoringNum_pathGraph_four_one : strongColoringNum (pathGraph 4) 1 = 2 := by
  rw [strongColoringNum_one_eq_degeneracy_add_one, degeneracy_witness_pathGraph_four.2.1]

/-- Exact strong coloring number of `pathGraph 4` at radius `⊤`. -/
theorem strongColoringNum_pathGraph_four_top : strongColoringNum (pathGraph 4) ⊤ = 2 := by
  rw [strongColoringNum_top_eq_treewidth_add_one]
  have htw : (pathGraph 4).treewidth = 1 := treewidth_eq_one_iff.mpr ⟨isAcyclic_pathGraph 4,
    fun hbot ↦ by
      have hadj : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]
      rwa [hbot] at hadj⟩
  omega

/-- Exact strong coloring number of `cycleGraph 4` at radius `1`. -/
theorem strongColoringNum_cycleGraph_four_one : strongColoringNum (cycleGraph 4) 1 = 3 := by
  rw [strongColoringNum_one_eq_degeneracy_add_one, degeneracy_witness_cycleGraph_four.2.1]

/-- Exact strong coloring number of `cycleGraph 4` at radius `⊤`. -/
theorem strongColoringNum_cycleGraph_four_top : strongColoringNum (cycleGraph 4) ⊤ = 3 := by
  rw [strongColoringNum_top_eq_treewidth_add_one, treewidth_cycleGraph_four]

/-- The `2 × 2` square grid has shallow grid minor number `2` at every radius `r : ℕ∞`. -/
theorem shallowGridNum_rectGridGraph_two_two (r : ℕ∞) :
    shallowGridNum (Combinatorics.Grid.rectGridGraph 2 2) r = 2 := by
  refine le_antisymm ?_ (le_csSup (bddAbove_shallowGridNum _ r) (IsShallowMinor.refl _ r))
  have hm :=
    exists_isShallowMinor_rectGridGraph_shallowGridNum (Combinatorics.Grid.rectGridGraph 2 2) r
  have hle : Fintype.card (Fin (shallowGridNum (Combinatorics.Grid.rectGridGraph 2 2) r) ×
      Fin (shallowGridNum (Combinatorics.Grid.rectGridGraph 2 2) r)) ≤
      Fintype.card (Fin 2 × Fin 2) := hm.isMinor.card_le
  simp only [Fintype.card_prod, Fintype.card_fin] at hle
  nlinarith

/-- The path graph `pathGraph 4` has shallow grid minor number `1` at every radius `r : ℕ∞`. -/
theorem shallowGridNum_pathGraph_four (r : ℕ∞) : shallowGridNum (pathGraph 4) r = 1 := by
  refine le_antisymm ?_ ?_
  · have hm := exists_isShallowMinor_rectGridGraph_shallowGridNum (pathGraph 4) r
    by_contra! hgt
    let t := shallowGridNum (pathGraph 4) r
    let g : Fin 4 → Fin t × Fin t := fun
      | 0 => (⟨0, by omega⟩, ⟨0, by omega⟩)
      | 1 => (⟨0, by omega⟩, ⟨1, by omega⟩)
      | 2 => (⟨1, by omega⟩, ⟨1, by omega⟩)
      | 3 => (⟨1, by omega⟩, ⟨0, by omega⟩)
    have hcopy : Copy (cycleGraph 4) (Combinatorics.Grid.rectGridGraph t t) :=
      ⟨⟨g, fun {a b} hab ↦ by
        fin_cases a <;> fin_cases b
        all_goals first
          | (rw [Combinatorics.Grid.rectGridGraph_adj_iff]; simp [g]; done)
          | (exact absurd hab (by dsimp; decide))⟩,
      fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [g, Fin.ext_iff]⟩
    have h3 : IsMinor (completeGraph (Fin 3)) (cycleGraph 4) :=
      (cycleGraph.isCycle_cycle (n := 1)).isMinor_completeGraph_fin3
    exact isAcyclic_iff_not_isMinor_completeGraph_fin3.mp (isAcyclic_pathGraph 4)
      ((h3.trans hcopy.isMinor).trans hm.isMinor)
  · exact le_csSup (bddAbove_shallowGridNum _ r) (IsShallowMinor.of_injective_of_adj
      (f := fun _ ↦ (0 : Fin 4)) (fun a b _ ↦ Subsingleton.elim a b)
      (fun a b hab ↦ False.elim (hab.ne (Subsingleton.elim a b))) r)

/-- The class of finite acyclic simple graphs (forests) has polynomial expansion. -/
theorem hasPolynomialExpansion_isAcyclic :
    HasPolynomialExpansion {G : Σ n : ℕ, SimpleGraph (Fin n) | G.2.IsAcyclic} := by
  classical
  refine ⟨1, fun n G hG r ↦ ?_⟩
  rw [Polynomial.eval_one]
  let S := {q : ℝ | ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
    0 < m ∧ IsShallowMinor H G r ∧ q = (H.edgeSet.ncard : ℝ) / (m : ℝ)}
  rcases S.eq_empty_or_nonempty with hS | hS
  · change sSup S ≤ 1; rw [hS, Real.sSup_empty]; norm_num
  · refine csSup_le hS ?_
    rintro q ⟨m, H, hm, hmin, rfl⟩
    have hH : H.IsAcyclic := isAcyclic_iff_not_isMinor_completeGraph_fin3.mpr fun h3 ↦
      isAcyclic_iff_not_isMinor_completeGraph_fin3.mp hG (h3.trans hmin.isMinor)
    have hcard : H.edgeSet.ncard ≤ m := by
      rw [← coe_edgeFinset, Set.ncard_coe_finset]
      simpa using hH.isDegenerate_one.card_edgeFinset_le
    rw [div_le_one (Nat.cast_pos.mpr hm)]
    exact_mod_cast hcard

/-- The class of finite acyclic simple graphs has bounded expansion. -/
theorem hasBoundedExpansion_isAcyclic :
    HasBoundedExpansion {G : Σ n : ℕ, SimpleGraph (Fin n) | G.2.IsAcyclic} :=
  hasPolynomialExpansion_isAcyclic.hasBoundedExpansion

/-- Negative witness: the universal class of finite simple graphs does not have bounded expansion.
-/
theorem not_hasBoundedExpansion_univ :
    ¬ HasBoundedExpansion (Set.univ : Set (Σ n : ℕ, SimpleGraph (Fin n))) := by
  classical
  rintro ⟨f, hf⟩
  let k : ℕ := Nat.floor (max (f 0) 0) + 2
  let n : ℕ := 2 * k + 1
  have hn : 0 < n := by omega
  have hle : shallowEdgeDensity (completeGraph (Fin n)) 0 ≤ f 0 := by
    simpa using hf n (completeGraph (Fin n)) (Set.mem_univ _) 0
  have hdeg : ∑ v : Fin n, (completeGraph (Fin n)).degree v = n * (n - 1) := by
    have hconst : ∀ v : Fin n, (completeGraph (Fin n)).degree v = n - 1 := fun v ↦ by simp
    simp [hconst]
  have htwice := (completeGraph (Fin n)).sum_degrees_eq_twice_card_edges
  have hcard : (completeGraph (Fin n)).edgeSet.ncard = k * n := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
    have h1 : 2 * (completeGraph (Fin n)).edgeFinset.card = n * (n - 1) := by
      rw [← htwice, hdeg]
    have h2 : n - 1 = 2 * k := by omega
    rw [h2, mul_left_comm, mul_comm n k] at h1
    exact Nat.mul_left_cancel (by omega : 0 < 2) h1
  have hq : (k : ℝ) ≤ shallowEdgeDensity (completeGraph (Fin n)) 0 := by
    refine le_csSup (bddAbove_shallowEdgeDensity _ 0) ⟨n, completeGraph (Fin n), hn,
      IsShallowMinor.refl _ 0, ?_⟩
    rw [hcard, Nat.cast_mul]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn0]
  have hk_gt : f 0 < (k : ℝ) := by
    have hfl : max (f 0) 0 < (Nat.floor (max (f 0) 0) + 1 : ℝ) :=
      Nat.lt_floor_add_one (max (f 0) 0)
    have hle_max : f 0 ≤ max (f 0) 0 := le_max_left _ _
    have hk_eq : (k : ℝ) = (Nat.floor (max (f 0) 0) : ℝ) + 2 := by simp [k, Nat.cast_add]
    linarith
  linarith

/-- Negative witness: the universal class of finite simple graphs does not have polynomial
expansion. -/
theorem not_hasPolynomialExpansion_univ :
    ¬ HasPolynomialExpansion (Set.univ : Set (Σ n : ℕ, SimpleGraph (Fin n))) :=
  fun h ↦ not_hasBoundedExpansion_univ h.hasBoundedExpansion

/-- `[Nontrivial]` separation witness on `Fin 4` for shallow clique minors. -/
theorem exists_nontrivial_isShallowMinor_and_not :
    HasShallowCliqueMinor (cycleGraph 4) 1 3 ∧ ¬ HasShallowCliqueMinor (cycleGraph 4) 0 3 ∧
      ¬ HasShallowCliqueMinor (cycleGraph 4) ⊤ 4 := by
  refine ⟨le_shallowCliqueNum_iff.mp (by rw [shallowCliqueNum_cycleGraph_four_one]), ?_, ?_⟩
  · intro h
    have := le_shallowCliqueNum_iff.mpr h
    rw [shallowCliqueNum_cycleGraph_four_zero] at this
    omega
  · intro h
    have htw := h.hasCliqueMinor.treewidth_le
    rw [treewidth_completeGraph_fin, treewidth_cycleGraph_four] at htw
    omega

/-- `[Nontrivial]` separation witness for strong coloring numbers across radii `0`, `1`, and `⊤`.
-/
theorem exists_nontrivial_strongColoringNum_separation :
    strongColoringNum (pathGraph 4) 0 = 1 ∧ strongColoringNum (pathGraph 4) 1 = 2 ∧
      strongColoringNum (cycleGraph 4) 1 = 3 ∧ strongColoringNum (cycleGraph 4) ⊤ = 3 :=
  ⟨strongColoringNum_zero (pathGraph 4), strongColoringNum_pathGraph_four_one,
    strongColoringNum_cycleGraph_four_one, strongColoringNum_cycleGraph_four_top⟩

end Witnesses

end PaperLib.SimpleGraph
