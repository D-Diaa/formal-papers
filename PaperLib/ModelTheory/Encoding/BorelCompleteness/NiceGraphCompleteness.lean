module

public import PaperLib.GroupTheory.MeklerGroup.NiceGraph
public import PaperLib.ModelTheory.Encoding.BorelCompleteness.GraphCompleteness
import Mathlib.Tactic.FinCases

/-!
# Borel Completeness of Countable Mekler-Nice and Nice Graphs

This module formalizes Mekler's refinement of Friedman–Stanley Borel completeness for countable
Mekler-nice graphs and countable nice graphs (triangle-free, $4$-cycle-free, neighbor-separating).

Starting from `SimpleGraph.IsMeklerNice` (`PaperLib/GroupTheory/MeklerGroup/NiceGraph.lean`), we
define `PaperLib.SimpleGraph.IsNiceGraph` (removing the nontriviality witness and allowing the
witness `z` to coincide with `y`), prove `PaperLib.SimpleGraph.no_four_cycle_iff_eq_of_common_adj`,
`PaperLib.SimpleGraph.IsMeklerNice.isNiceGraph`, `PaperLib.SimpleGraph.Iso.isNiceGraph_iff`, and
the sufficient criterion
`PaperLib.SimpleGraph.isMeklerNice_of_triangleFree_uniqueCommon_two_neighbors`.

We then prove that `PaperLib.SimpleGraph.meklerNiceGraphSet` and
`PaperLib.SimpleGraph.niceGraphSet` inside `PaperLib.SimpleGraph.CountableGraphSpace` (as well as
`PaperLib.FirstOrder.Language.countableMeklerNiceGraphSet` and
`PaperLib.FirstOrder.Language.countableNiceGraphSet` inside
`PaperLib.FirstOrder.Language.StructureCode FirstOrder.Language.graph ℕ`) are $G_\delta$ Polish
subspaces, and construct the continuous three-petal and pair-$5$-cycle subdivision
`PaperLib.SimpleGraph.niceSubdivision` establishing Borel completeness of countable Mekler-nice and
countable nice graphs.

## Main definitions

- `PaperLib.SimpleGraph.IsNiceGraph`,
  `PaperLib.SimpleGraph.meklerNiceGraphSet`, `PaperLib.SimpleGraph.niceGraphSet`,
  `PaperLib.SimpleGraph.meklerNiceGraphIsoSetoid`, `PaperLib.SimpleGraph.niceGraphIsoSetoid`,
  `PaperLib.SimpleGraph.niceSubdivision`.
- `PaperLib.FirstOrder.Language.countableMeklerNiceGraphSet`,
  `PaperLib.FirstOrder.Language.countableNiceGraphSet`.

## Main results

- `PaperLib.SimpleGraph.isNiceGraph_def`, `PaperLib.SimpleGraph.isNiceGraph_iff`,
  `PaperLib.SimpleGraph.no_four_cycle_iff_eq_of_common_adj`,
  `PaperLib.SimpleGraph.IsMeklerNice.isNiceGraph`,
  `PaperLib.SimpleGraph.Iso.isNiceGraph`, `PaperLib.SimpleGraph.Iso.isNiceGraph_iff`,
  `PaperLib.SimpleGraph.isMeklerNice_of_triangleFree_uniqueCommon_two_neighbors`.
- `PaperLib.SimpleGraph.isGδ_meklerNiceGraphSet`, `PaperLib.SimpleGraph.isGδ_niceGraphSet`,
  `PaperLib.SimpleGraph.instPolishSpaceMeklerNiceGraphSet`,
  `PaperLib.SimpleGraph.instPolishSpaceNiceGraphSet`.
- `PaperLib.SimpleGraph.continuous_niceSubdivision`,
  `PaperLib.SimpleGraph.isMeklerNice_niceSubdivision`,
  `PaperLib.SimpleGraph.isNiceGraph_niceSubdivision`,
  `PaperLib.SimpleGraph.niceSubdivision_iso_iff`,
  `PaperLib.SimpleGraph.borelBireducible_meklerNiceGraphIsoSetoid`,
  `PaperLib.SimpleGraph.borelBireducible_niceGraphIsoSetoid`,
  `PaperLib.SimpleGraph.isBorelComplete_meklerNiceGraphIsoSetoid`,
  `PaperLib.SimpleGraph.isBorelCompleteForStructures_meklerNiceGraphIsoSetoid`,
  `PaperLib.SimpleGraph.isBorelComplete_niceGraphIsoSetoid`,
  `PaperLib.SimpleGraph.isBorelCompleteForStructures_niceGraphIsoSetoid`.
- `PaperLib.FirstOrder.Language.isGδ_countableMeklerNiceGraphSet`,
  `PaperLib.FirstOrder.Language.isGδ_countableNiceGraphSet`,
  `PaperLib.FirstOrder.Language.isBorelCompleteClass_countableMeklerNiceGraphSet`,
  `PaperLib.FirstOrder.Language.isBorelCompleteClass_countableNiceGraphSet`.

## References

- Alan H. Mekler, *Stability of nilpotent groups of class 2 and prime exponent*, Journal of
  Symbolic Logic (1981) (DOI: `10.2307/2273227`).
- Harvey Friedman and Lee Stanley, *A Borel reductibility theory for classes of countable
  structures*, Journal of Symbolic Logic 54 (1989), no. 3, 894–914 (DOI: `10.2307/2274750`).
- Wilfrid Hodges, *Model Theory*, Cambridge University Press, 1993
  (DOI: `10.1017/cbo9780511551574`, ISBN `978-0-521-30442-9`).
- Su Gao, *Invariant Descriptive Set Theory*, Chapman & Hall/CRC, 2008
  (DOI: `10.1201/9781584887942`).
-/

public section

open Function MeasureTheory Set TopologicalSpace

namespace PaperLib.SimpleGraph

open _root_.FirstOrder _root_.FirstOrder.Language PaperLib.FirstOrder.Language _root_.SimpleGraph

private theorem continuous_bool_or' {X : Type*} [TopologicalSpace X] {f g : X → Bool}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x ↦ f x || g x :=
  (continuous_of_discreteTopology (f := fun q : Bool × Bool ↦ q.1 || q.2)).comp (hf.prodMk hg)

private theorem continuous_bool_and {X : Type*} [TopologicalSpace X] {f g : X → Bool}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x ↦ f x && g x :=
  (continuous_of_discreteTopology (f := fun q : Bool × Bool ↦ q.1 && q.2)).comp (hf.prodMk hg)

private def HasAtLeastNeighbors' {V : Type*} (k : ℕ) (G : SimpleGraph V) (w : V) : Prop :=
  ∃ f : Fin k → V, Injective f ∧ ∀ i, G.Adj w (f i)

private theorem hasAtLeastNeighbors'_iff_of_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (π : G ≃g H) {k : ℕ} {w : V} :
    HasAtLeastNeighbors' k G w ↔ HasAtLeastNeighbors' k H (π w) :=
  ⟨fun ⟨f, hf, hadj⟩ ↦ ⟨π ∘ f, π.injective.comp hf, fun i ↦ π.map_adj_iff.2 (hadj i)⟩,
    fun ⟨f, hf, hadj⟩ ↦ ⟨π.symm ∘ f, π.symm.injective.comp hf,
      fun i ↦ by simpa using π.symm.map_adj_iff.2 (hadj i)⟩⟩

private theorem not_hasAtLeastNeighbors'_of_cover {V : Type*} {G : SimpleGraph V} {w : V}
    {m k : ℕ} (hmk : m < k) (g : Fin m → V) (hcov : ∀ z, G.Adj w z → ∃ j : Fin m, g j = z) :
    ¬ HasAtLeastNeighbors' k G w := by
  rintro ⟨f, hf, hadj⟩
  choose idx hidx using fun i ↦ hcov (f i) (hadj i)
  have hle := Fintype.card_le_of_injective idx fun i j h ↦ hf (by rw [← hidx i, ← hidx j, h])
  simp only [Fintype.card_fin] at hle; omega

/-! ### Mekler-nice graphs and nice graphs -/

section NiceGraphs

variable {V W : Type*}

/-- A simple graph `G` is **nice** if it is triangle-free, $C_4$-free (unique common neighbors of
distinct vertices), and for every `x ≠ y` some `z` is adjacent to `x` and not adjacent to `y`. -/
@[expose] def IsNiceGraph (G : SimpleGraph V) : Prop :=
  (∀ ⦃u v w : V⦄, G.Adj u v → G.Adj v w → ¬ G.Adj u w) ∧
  (∀ ⦃u v w₁ w₂ : V⦄, u ≠ v → G.Adj u w₁ → G.Adj v w₁ → G.Adj u w₂ → G.Adj v w₂ → w₁ = w₂) ∧
  (∀ ⦃x y : V⦄, x ≠ y → ∃ z : V, G.Adj x z ∧ ¬ G.Adj y z)

theorem isNiceGraph_def (G : SimpleGraph V) :
    IsNiceGraph G =
      ((∀ ⦃u v w : V⦄, G.Adj u v → G.Adj v w → ¬ G.Adj u w) ∧
      (∀ ⦃u v w₁ w₂ : V⦄, u ≠ v → G.Adj u w₁ → G.Adj v w₁ → G.Adj u w₂ → G.Adj v w₂ → w₁ = w₂) ∧
      (∀ ⦃x y : V⦄, x ≠ y → ∃ z : V, G.Adj x z ∧ ¬ G.Adj y z)) := rfl

@[grind =] theorem isNiceGraph_iff {G : SimpleGraph V} :
    IsNiceGraph G ↔
      (∀ ⦃u v w : V⦄, G.Adj u v → G.Adj v w → ¬ G.Adj u w) ∧
      (∀ ⦃u v w₁ w₂ : V⦄, u ≠ v → G.Adj u w₁ → G.Adj v w₁ → G.Adj u w₂ → G.Adj v w₂ → w₁ = w₂) ∧
      (∀ ⦃x y : V⦄, x ≠ y → ∃ z : V, G.Adj x z ∧ ¬ G.Adj y z) := Iff.rfl

/-- Absence of injective $4$-cycles in `G` is equivalent to uniqueness of common neighbors. -/
theorem no_four_cycle_iff_eq_of_common_adj (G : SimpleGraph V) :
    (¬ ∃ u₀ u₁ u₂ u₃ : V, u₀ ≠ u₁ ∧ u₀ ≠ u₂ ∧ u₀ ≠ u₃ ∧ u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
        G.Adj u₀ u₁ ∧ G.Adj u₁ u₂ ∧ G.Adj u₂ u₃ ∧ G.Adj u₃ u₀) ↔
      (∀ ⦃u v w₁ w₂ : V⦄, u ≠ v →
        G.Adj u w₁ → G.Adj v w₁ → G.Adj u w₂ → G.Adj v w₂ → w₁ = w₂) :=
  ⟨fun hno _ _ _ _ huv huw₁ hvw₁ huw₂ hvw₂ ↦ by_contra fun hw₁₂ ↦
      hno ⟨_, _, _, _, G.ne_of_adj huw₁, huv, G.ne_of_adj huw₂, (G.ne_of_adj hvw₁).symm, hw₁₂,
        G.ne_of_adj hvw₂, huw₁, hvw₁.symm, hvw₂, huw₂.symm⟩,
    fun huniq ⟨_, _, _, _, _, h02, _, _, h13, _, h01, h12, h23, h30⟩ ↦
      h13 (huniq h02 h01 h12.symm h30.symm h23)⟩

/-- Every Mekler-nice graph is a nice graph. -/
theorem IsMeklerNice.isNiceGraph {G : SimpleGraph V} (hG : G.IsMeklerNice) :
    IsNiceGraph G :=
  ⟨fun _ _ _ ↦ hG.not_adj_of_adj_of_adj, fun _ _ _ _ ↦ hG.eq_of_common_adj, fun _ _ hxy ↦
    let ⟨z, _, _, hxz, hyz⟩ := hG.exists_adj_not_adj hxy; ⟨z, hxz, hyz⟩⟩

/-- Graph isomorphisms preserve `IsNiceGraph`. -/
theorem Iso.isNiceGraph {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (hG : IsNiceGraph G) : IsNiceGraph H := by
  refine ⟨fun u v w huv hvw huw ↦
      hG.1 (φ.symm.map_adj_iff.2 huv) (φ.symm.map_adj_iff.2 hvw) (φ.symm.map_adj_iff.2 huw),
    fun u v w₁ w₂ huv hu₁ hv₁ hu₂ hv₂ ↦ φ.symm.injective <|
      hG.2.1 (φ.symm.injective.ne huv) (φ.symm.map_adj_iff.2 hu₁) (φ.symm.map_adj_iff.2 hv₁)
        (φ.symm.map_adj_iff.2 hu₂) (φ.symm.map_adj_iff.2 hv₂), fun x y hxy ↦ ?_⟩
  obtain ⟨z, hxz, hyz⟩ := hG.2.2 (φ.symm.injective.ne hxy)
  exact ⟨φ z, by simpa using φ.map_adj_iff.2 hxz, by simpa using φ.map_adj_iff.not.2 hyz⟩

/-- Two isomorphic simple graphs are simultaneously nice or not. -/
theorem Iso.isNiceGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    IsNiceGraph G ↔ IsNiceGraph H := ⟨Iso.isNiceGraph φ, Iso.isNiceGraph φ.symm⟩

/-- Any triangle-free, $C_4$-free simple graph on a nontrivial type with minimum degree at least
$2$ is Mekler-nice. -/
theorem isMeklerNice_of_triangleFree_uniqueCommon_two_neighbors [Nontrivial V] (G : SimpleGraph V)
    (htri : ∀ ⦃u v w : V⦄, G.Adj u v → G.Adj v w → ¬ G.Adj u w)
    (hsq : ∀ ⦃u v w₁ w₂ : V⦄, u ≠ v →
      G.Adj u w₁ → G.Adj v w₁ → G.Adj u w₂ → G.Adj v w₂ → w₁ = w₂)
    (hdeg : ∀ u : V, ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ G.Adj u w₁ ∧ G.Adj u w₂) : G.IsMeklerNice := by
  rw [isMeklerNice_iff]; refine ⟨exists_pair_ne V, fun u v huv ↦ ?_, htri, hsq⟩
  obtain ⟨w₁, w₂, hw₁₂, huw₁, huw₂⟩ := hdeg u
  by_cases hadj : G.Adj u v
  · by_cases hw₁v : w₁ = v
    · exact ⟨w₂, (G.ne_of_adj huw₂).symm, fun h ↦ hw₁₂ (hw₁v.trans h.symm),
        huw₂, htri hadj.symm huw₂⟩
    · exact ⟨w₁, (G.ne_of_adj huw₁).symm, hw₁v, huw₁, htri hadj.symm huw₁⟩
  · have hw₁v : w₁ ≠ v := fun h ↦ hadj (h ▸ huw₁)
    have hw₂v : w₂ ≠ v := fun h ↦ hadj (h ▸ huw₂)
    by_cases hvw₁ : G.Adj v w₁
    · exact ⟨w₂, (G.ne_of_adj huw₂).symm, hw₂v, huw₂,
        fun hvw₂ ↦ hw₁₂ (hsq huv huw₁ hvw₁ huw₂ hvw₂)⟩
    · exact ⟨w₁, (G.ne_of_adj huw₁).symm, hw₁v, huw₁, hvw₁⟩

end NiceGraphs

/-! ### $G_\delta$ Polish loci of countable Mekler-nice and nice graphs -/

/-- Locus of countable Mekler-nice simple graphs inside `CountableGraphSpace`. -/
def meklerNiceGraphSet : Set CountableGraphSpace := {x | x.toSimpleGraph.IsMeklerNice}

/-- Locus of countable nice simple graphs inside `CountableGraphSpace`. -/
def niceGraphSet : Set CountableGraphSpace := {x | IsNiceGraph x.toSimpleGraph}

@[simp, grind =] theorem mem_meklerNiceGraphSet_iff {x : CountableGraphSpace} :
    x ∈ meklerNiceGraphSet ↔ x.toSimpleGraph.IsMeklerNice := Iff.rfl

@[simp, grind =] theorem mem_niceGraphSet_iff {x : CountableGraphSpace} :
    x ∈ niceGraphSet ↔ IsNiceGraph x.toSimpleGraph := Iff.rfl

/-- Inclusion `meklerNiceGraphSet ⊆ niceGraphSet`. -/
theorem meklerNiceGraphSet_subset_niceGraphSet : meklerNiceGraphSet ⊆ niceGraphSet :=
  fun _ hx ↦ IsMeklerNice.isNiceGraph hx

/-- Induced graph isomorphism setoid on `meklerNiceGraphSet`. -/
def meklerNiceGraphIsoSetoid : Setoid meklerNiceGraphSet :=
  countableGraphIsoSetoid.comap Subtype.val

/-- Induced graph isomorphism setoid on `niceGraphSet`. -/
def niceGraphIsoSetoid : Setoid niceGraphSet := countableGraphIsoSetoid.comap Subtype.val

@[simp, grind =] theorem meklerNiceGraphIsoSetoid_rel_iff {x y : meklerNiceGraphSet} :
    meklerNiceGraphIsoSetoid x y ↔ Nonempty (x.1.toSimpleGraph ≃g y.1.toSimpleGraph) := by
  rw [meklerNiceGraphIsoSetoid, _root_.Setoid.comap_rel, countableGraphIsoSetoid_rel_iff]

@[simp, grind =] theorem niceGraphIsoSetoid_rel_iff {x y : niceGraphSet} :
    niceGraphIsoSetoid x y ↔ Nonempty (x.1.toSimpleGraph ≃g y.1.toSimpleGraph) := by
  rw [niceGraphIsoSetoid, _root_.Setoid.comap_rel, countableGraphIsoSetoid_rel_iff]

private theorem isOpen_edge_cond (u v w : ℕ) :
    IsOpen {x : CountableGraphSpace | x.1 (u, w) = true ∧ x.1 (v, w) = false} :=
  ((isOpen_discrete ({true} : Set Bool)).preimage
      (f := fun x : CountableGraphSpace ↦ x.1 (u, w))
      ((continuous_apply (u, w)).comp continuous_subtype_val)).inter
    ((isOpen_discrete ({false} : Set Bool)).preimage
      (f := fun x : CountableGraphSpace ↦ x.1 (v, w))
      ((continuous_apply (v, w)).comp continuous_subtype_val))

private theorem isClosed_triangleFree_locus :
    IsClosed {x : CountableGraphSpace |
      ∀ ⦃u v w : ℕ⦄, x.toSimpleGraph.Adj u v → x.toSimpleGraph.Adj v w →
        ¬ x.toSimpleGraph.Adj u w} := by
  have heq : {x : CountableGraphSpace |
      ∀ ⦃u v w : ℕ⦄, x.toSimpleGraph.Adj u v → x.toSimpleGraph.Adj v w →
        ¬ x.toSimpleGraph.Adj u w} =
      ⋂ p : ℕ × ℕ × ℕ, {x : CountableGraphSpace |
        (x.1 (p.1, p.2.1) && x.1 (p.2.1, p.2.2) && x.1 (p.1, p.2.2)) = false} := by
    ext x; simp only [mem_ofPred_eq, mem_iInter, CountableGraphSpace.toSimpleGraph_adj, Prod.forall]
    refine ⟨fun h u v w ↦ ?_, fun h u v w huv hvw huw ↦ ?_⟩
    · by_cases huv : x.1 (u, v) = true <;> by_cases hvw : x.1 (v, w) = true
      · exact by simp [huv, hvw, Bool.eq_false_iff.2 (h huv hvw)]
      all_goals simp [huv, hvw]
    · have hf := h u v w; simp [huv, hvw, huw] at hf
  rw [heq]; refine isClosed_iInter fun p ↦ isClosed_eq ?_ continuous_const
  exact continuous_bool_and (continuous_bool_and
    ((continuous_apply (p.1, p.2.1)).comp continuous_subtype_val)
    ((continuous_apply (p.2.1, p.2.2)).comp continuous_subtype_val))
    ((continuous_apply (p.1, p.2.2)).comp continuous_subtype_val)

private theorem isClosed_uniqueCommon_locus :
    IsClosed {x : CountableGraphSpace |
      ∀ ⦃u v w₁ w₂ : ℕ⦄, u ≠ v → x.toSimpleGraph.Adj u w₁ → x.toSimpleGraph.Adj v w₁ →
        x.toSimpleGraph.Adj u w₂ → x.toSimpleGraph.Adj v w₂ → w₁ = w₂} := by
  have heq : {x : CountableGraphSpace |
      ∀ ⦃u v w₁ w₂ : ℕ⦄, u ≠ v → x.toSimpleGraph.Adj u w₁ → x.toSimpleGraph.Adj v w₁ →
        x.toSimpleGraph.Adj u w₂ → x.toSimpleGraph.Adj v w₂ → w₁ = w₂} =
      ⋂ q : {p : ℕ × ℕ × ℕ × ℕ // p.1 ≠ p.2.1 ∧ p.2.2.1 ≠ p.2.2.2},
        {x : CountableGraphSpace |
          (x.1 (q.1.1, q.1.2.2.1) && x.1 (q.1.2.1, q.1.2.2.1) &&
            x.1 (q.1.1, q.1.2.2.2) && x.1 (q.1.2.1, q.1.2.2.2)) = false} := by
    ext x; simp only [mem_ofPred_eq, mem_iInter, CountableGraphSpace.toSimpleGraph_adj,
      Subtype.forall, Prod.forall]
    refine ⟨fun h u v w₁ w₂ ⟨huv, hw₁₂⟩ ↦ ?_,
      fun h u v w₁ w₂ huv hu₁ hv₁ hu₂ hv₂ ↦ by_contra fun hw₁₂ ↦ ?_⟩
    · by_cases hu₁ : x.1 (u, w₁) = true <;> by_cases hv₁ : x.1 (v, w₁) = true <;>
        by_cases hu₂ : x.1 (u, w₂) = true
      · simp [hu₁, hv₁, hu₂, Bool.eq_false_iff.2 fun h4 ↦ hw₁₂ (h huv hu₁ hv₁ hu₂ h4)]
      all_goals simp [hu₁, hv₁, hu₂]
    · have hf := h u v w₁ w₂ ⟨huv, hw₁₂⟩; simp [hu₁, hv₁, hu₂, hv₂] at hf
  rw [heq]; refine isClosed_iInter fun q ↦ isClosed_eq ?_ continuous_const
  exact continuous_bool_and (continuous_bool_and (continuous_bool_and
    ((continuous_apply (q.1.1, q.1.2.2.1)).comp continuous_subtype_val)
    ((continuous_apply (q.1.2.1, q.1.2.2.1)).comp continuous_subtype_val))
    ((continuous_apply (q.1.1, q.1.2.2.2)).comp continuous_subtype_val))
    ((continuous_apply (q.1.2.1, q.1.2.2.2)).comp continuous_subtype_val)

/-- `meklerNiceGraphSet` is a $G_\delta$ subset of `CountableGraphSpace`. -/
theorem isGδ_meklerNiceGraphSet : IsGδ meklerNiceGraphSet := by
  have heq : meklerNiceGraphSet =
      {x | ∀ ⦃u v w : ℕ⦄, x.toSimpleGraph.Adj u v → x.toSimpleGraph.Adj v w →
        ¬ x.toSimpleGraph.Adj u w} ∩
      {x | ∀ ⦃u v w₁ w₂ : ℕ⦄, u ≠ v → x.toSimpleGraph.Adj u w₁ → x.toSimpleGraph.Adj v w₁ →
        x.toSimpleGraph.Adj u w₂ → x.toSimpleGraph.Adj v w₂ → w₁ = w₂} ∩
      ⋂ p : {q : ℕ × ℕ // q.1 ≠ q.2}, ⋃ w : {w : ℕ // w ≠ p.1.1 ∧ w ≠ p.1.2},
        {x : CountableGraphSpace | x.1 (p.1.1, w.1) = true ∧ x.1 (p.1.2, w.1) = false} := by
    ext x; simp only [mem_meklerNiceGraphSet_iff, isMeklerNice_iff, mem_inter_iff, mem_ofPred_eq,
      mem_iInter, mem_iUnion, Subtype.exists, Subtype.forall, Prod.forall,
      CountableGraphSpace.toSimpleGraph_adj, Bool.not_eq_true]
    refine ⟨fun ⟨_, hsep, htri, hsq⟩ ↦ ⟨⟨htri, hsq⟩, fun u v huv ↦ ?_⟩,
      fun ⟨⟨htri, hsq⟩, hsep⟩ ↦ ⟨⟨0, 1, by decide⟩, fun ⦃u v⦄ huv ↦ ?_, htri, hsq⟩⟩
    · obtain ⟨w, hwu, hwv, huw, hvw⟩ := @hsep u v huv; exact ⟨w, ⟨hwu, hwv⟩, huw, hvw⟩
    · obtain ⟨w, ⟨hwu, hwv⟩, huw, hvw⟩ := hsep u v huv; exact ⟨w, hwu, hwv, huw, hvw⟩
  rw [heq]
  exact (isClosed_triangleFree_locus.isGδ.inter isClosed_uniqueCommon_locus.isGδ).inter
    (.iInter_of_isOpen fun p ↦ isOpen_iUnion fun w ↦ isOpen_edge_cond p.1.1 p.1.2 w.1)

/-- `niceGraphSet` is a $G_\delta$ subset of `CountableGraphSpace`. -/
theorem isGδ_niceGraphSet : IsGδ niceGraphSet := by
  have heq : niceGraphSet =
      {x | ∀ ⦃u v w : ℕ⦄, x.toSimpleGraph.Adj u v → x.toSimpleGraph.Adj v w →
        ¬ x.toSimpleGraph.Adj u w} ∩
      {x | ∀ ⦃u v w₁ w₂ : ℕ⦄, u ≠ v → x.toSimpleGraph.Adj u w₁ → x.toSimpleGraph.Adj v w₁ →
        x.toSimpleGraph.Adj u w₂ → x.toSimpleGraph.Adj v w₂ → w₁ = w₂} ∩
      ⋂ p : {q : ℕ × ℕ // q.1 ≠ q.2}, ⋃ w : ℕ,
        {x : CountableGraphSpace | x.1 (p.1.1, w) = true ∧ x.1 (p.1.2, w) = false} := by
    ext x; simp only [mem_niceGraphSet_iff, isNiceGraph_iff, mem_inter_iff, mem_ofPred_eq,
      mem_iInter, mem_iUnion, Subtype.forall, Prod.forall, CountableGraphSpace.toSimpleGraph_adj,
      Bool.not_eq_true]
    exact ⟨fun ⟨htri, hsq, hsep⟩ ↦ ⟨⟨htri, hsq⟩, fun u v huv ↦ @hsep u v huv⟩,
      fun ⟨⟨htri, hsq⟩, hsep⟩ ↦ ⟨htri, hsq, hsep⟩⟩
  rw [heq]
  exact (isClosed_triangleFree_locus.isGδ.inter isClosed_uniqueCommon_locus.isGδ).inter
    (.iInter_of_isOpen fun p ↦ isOpen_iUnion fun w ↦ isOpen_edge_cond p.1.1 p.1.2 w)

/-- `meklerNiceGraphSet` is Polish in the subspace topology. -/
instance instPolishSpaceMeklerNiceGraphSet : PolishSpace meklerNiceGraphSet :=
  isGδ_meklerNiceGraphSet.polishSpace

/-- `niceGraphSet` is Polish in the subspace topology. -/
instance instPolishSpaceNiceGraphSet : PolishSpace niceGraphSet := isGδ_niceGraphSet.polishSpace

/-! ### Continuous three-petal and pair-$5$-cycle subdivision -/

section Subdivision

private abbrev OrdPairNat : Type := {p : ℕ × ℕ // p.1 < p.2}

private def mkOrdPair (u v : ℕ) (h : u ≠ v) : OrdPairNat := ⟨(min u v, max u v), by omega⟩

private theorem eq_mkOrdPair_of_mem {e : OrdPairNat} {u v : ℕ} (huv : u ≠ v)
    (hu : u = e.1.1 ∨ u = e.1.2) (hv : v = e.1.1 ∨ v = e.1.2) :
    e = mkOrdPair u v huv := by
  rcases e with ⟨⟨a, b⟩, hab⟩; ext <;> simp [mkOrdPair] at hu hv ⊢ <;> omega

private inductive SubdivVertex : Type
  | core (u : ℕ) | petal (u : ℕ) (r : Fin 3) (k : Fin 4) | pairCycle (e : OrdPairNat) (j : Fin 5)
  deriving DecidableEq

private instance instCountableSubdivVertex : Countable SubdivVertex := by
  refine Function.Injective.countable
    (f := fun (w : SubdivVertex) ↦ match w with
      | .core u => Sum.inl u | .petal u r k => Sum.inr (Sum.inl (u, r, k))
      | .pairCycle e j => Sum.inr (Sum.inr (e, j))) fun w₁ w₂ h ↦ ?_
  cases w₁ <;> cases w₂ <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
    reduceCtorEq] at h
  · exact congrArg SubdivVertex.core h
  · obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · obtain ⟨rfl, rfl⟩ := h; rfl

private instance instInfiniteSubdivVertex : Infinite SubdivVertex :=
  Infinite.of_injective SubdivVertex.core fun _ _ h ↦ by cases h; rfl

private def subdivPreAdj (x : CountableGraphSpace) : SubdivVertex → SubdivVertex → Bool
  | .core u, .petal u' _ k => decide (u = u' ∧ (k.1 = 0 ∨ k.1 = 3))
  | .petal u r k₁, .petal u' r' k₂ => decide (u = u' ∧ r = r' ∧ k₁.1 + 1 = k₂.1)
  | .pairCycle e j₁, .pairCycle e' j₂ =>
      decide (e = e' ∧ (j₁.1 + 1 = j₂.1 ∨ (j₁.1 = 0 ∧ j₂.1 = 4)))
  | .core u, .pairCycle e j =>
      decide (j.1 = 0 ∧ (u = e.1.1 ∨ u = e.1.2)) && x.1 (e.1.1, e.1.2)
  | _, _ => false

private def subdivAdjBool (x : CountableGraphSpace) (w₁ w₂ : SubdivVertex) : Bool :=
  subdivPreAdj x w₁ w₂ || subdivPreAdj x w₂ w₁

private theorem subdivAdjBool_diag (x : CountableGraphSpace) (w : SubdivVertex) :
    subdivAdjBool x w w = false := by cases w <;> simp [subdivAdjBool, subdivPreAdj]; omega

private theorem subdivAdjBool_symm (x : CountableGraphSpace) (w₁ w₂ : SubdivVertex) :
    subdivAdjBool x w₁ w₂ = subdivAdjBool x w₂ w₁ := Bool.or_comm _ _

private theorem continuous_subdivPreAdj (w₁ w₂ : SubdivVertex) :
    Continuous fun x : CountableGraphSpace ↦ subdivPreAdj x w₁ w₂ := by
  cases w₁ <;> cases w₂ <;> try exact continuous_const
  case core.pairCycle u e j =>
    exact continuous_bool_and continuous_const
      ((continuous_apply (e.1.1, e.1.2)).comp continuous_subtype_val)

private def subdivGraph (x : CountableGraphSpace) : SimpleGraph SubdivVertex where
  Adj w₁ w₂ := subdivAdjBool x w₁ w₂ = true
  symm := ⟨fun w₁ w₂ h ↦ by rw [subdivAdjBool_symm] at h; exact h⟩
  loopless := ⟨fun w h ↦ by rw [subdivAdjBool_diag] at h; cases h⟩

private def IsDegTwoSubdiv : SubdivVertex → Prop
  | .petal _ _ _ => True | .pairCycle _ j => j.1 ≠ 0 | .core _ => False

private def degTwoPair : (w : SubdivVertex) → IsDegTwoSubdiv w → SubdivVertex × SubdivVertex
  | .petal u r ⟨0, _⟩, _ => (.core u, .petal u r 1)
  | .petal u r ⟨1, _⟩, _ => (.petal u r 0, .petal u r 2)
  | .petal u r ⟨2, _⟩, _ => (.petal u r 1, .petal u r 3)
  | .petal u r ⟨3, _⟩, _ => (.petal u r 2, .core u)
  | .pairCycle e j, _ => (.pairCycle e ⟨(j.1 + 1) % 5, by omega⟩,
      .pairCycle e ⟨(j.1 + 4) % 5, by omega⟩)
  | .core _, h => False.elim h

private theorem adj_of_isDegTwoSubdiv_iff (x : CountableGraphSpace) {w : SubdivVertex}
    (hw : IsDegTwoSubdiv w) (z : SubdivVertex) :
    (subdivGraph x).Adj w z ↔ z = (degTwoPair w hw).1 ∨ z = (degTwoPair w hw).2 := by
  cases w with
  | core _ => exact False.elim hw
  | petal u r k =>
    cases z with
    | core u' =>
      fin_cases k <;> simp only [degTwoPair, subdivGraph, subdivAdjBool, subdivPreAdj,
        Bool.or_eq_true, decide_eq_true_eq, SubdivVertex.core.injEq, reduceCtorEq]
      all_goals exact ⟨fun h ↦ by simp_all, fun h ↦ by simp_all⟩
    | petal u' r' k' =>
      fin_cases k <;> fin_cases k' <;> simp only [degTwoPair, subdivGraph, subdivAdjBool,
        subdivPreAdj, Bool.or_eq_true, decide_eq_true_eq, SubdivVertex.petal.injEq, reduceCtorEq,
        Nat.reduceAdd, Nat.reduceEqDiff, Fin.isValue, and_false, or_false, false_or, and_true]
      all_goals exact ⟨fun h ↦ by simp_all, fun h ↦ by simp_all⟩
    | pairCycle _ _ => fin_cases k <;> simp [degTwoPair, subdivGraph, subdivAdjBool, subdivPreAdj]
  | pairCycle e j =>
    cases z with
    | core _ =>
      fin_cases j; · exact False.elim (hw rfl)
      all_goals simp [degTwoPair, subdivGraph, subdivAdjBool, subdivPreAdj]
    | petal _ _ _ => simp [degTwoPair, subdivGraph, subdivAdjBool, subdivPreAdj]
    | pairCycle e' j' =>
      fin_cases j; · exact False.elim (hw rfl)
      all_goals fin_cases j' <;> simp only [degTwoPair, subdivGraph, subdivAdjBool, subdivPreAdj,
        Bool.or_eq_true, decide_eq_true_eq, SubdivVertex.pairCycle.injEq, Fin.ext_iff,
        Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, and_true, true_and]
      all_goals exact ⟨fun h ↦ by simp_all, fun h ↦ by simp_all⟩

private theorem no_adj_neighbors_of_isDegTwoSubdiv (x : CountableGraphSpace) {w : SubdivVertex}
    (hw : IsDegTwoSubdiv w) {a b : SubdivVertex} (ha : (subdivGraph x).Adj w a)
    (hb : (subdivGraph x).Adj w b) : ¬ (subdivGraph x).Adj a b := by
  rw [adj_of_isDegTwoSubdiv_iff x hw] at ha hb
  cases w with
  | core _ => exact False.elim hw
  | petal u r k =>
    fin_cases k <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [degTwoPair, subdivGraph, subdivAdjBool, subdivPreAdj]
  | pairCycle e j =>
    fin_cases j; · exact False.elim (hw rfl)
    all_goals rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [degTwoPair, subdivGraph, subdivAdjBool, subdivPreAdj]

private theorem degTwoPair_ne {w : SubdivVertex} (hw : IsDegTwoSubdiv w) :
    (degTwoPair w hw).1 ≠ (degTwoPair w hw).2 := by
  cases w with
  | core _ => exact False.elim hw
  | petal _ _ k => fin_cases k <;> simp [degTwoPair]
  | pairCycle e j =>
    by_cases hj0 : j.1 = 0
    · exact False.elim (hw hj0)
    · intro h
      have hv := congrArg Fin.val (SubdivVertex.pairCycle.inj h).2
      dsimp at hv; omega

private theorem common_unique_of_isDegTwoSubdiv (x : CountableGraphSpace) {w₁ : SubdivVertex}
    (hw₁ : IsDegTwoSubdiv w₁) {u v w₂ : SubdivVertex} (huv : u ≠ v)
    (hu₁ : (subdivGraph x).Adj u w₁) (hv₁ : (subdivGraph x).Adj v w₁)
    (hu₂ : (subdivGraph x).Adj u w₂) (hv₂ : (subdivGraph x).Adj v w₂) : w₁ = w₂ := by
  have hpne := degTwoPair_ne hw₁
  have hpair : (u = (degTwoPair w₁ hw₁).1 ∧ v = (degTwoPair w₁ hw₁).2) ∨
      (u = (degTwoPair w₁ hw₁).2 ∧ v = (degTwoPair w₁ hw₁).1) := by
    rcases (adj_of_isDegTwoSubdiv_iff x hw₁ u).1 hu₁.symm with rfl | rfl <;>
      rcases (adj_of_isDegTwoSubdiv_iff x hw₁ v).1 hv₁.symm with rfl | rfl
    · exact False.elim (huv rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact False.elim (huv rfl)
  suffices key : ∀ z, (subdivGraph x).Adj (degTwoPair w₁ hw₁).1 z →
      (subdivGraph x).Adj (degTwoPair w₁ hw₁).2 z → w₁ = z by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact key w₂ hu₂ hv₂
    · exact key w₂ hv₂ hu₂
  intro z hz1 hz2; cases w₁ with
  | core _ => exact False.elim hw₁
  | petal u₀ r k =>
    cases z with
    | core _ | pairCycle _ _ =>
      fin_cases k <;> simp [degTwoPair, subdivGraph, subdivAdjBool, subdivPreAdj] at hz1 hz2
    | petal u' r' k' =>
      fin_cases k <;> fin_cases k' <;> simp only [degTwoPair, subdivGraph, subdivAdjBool,
        subdivPreAdj, Bool.or_eq_true, decide_eq_true_eq, SubdivVertex.petal.injEq, Nat.reduceAdd,
        Nat.reduceEqDiff, Fin.isValue, and_true] at hz1 hz2 ⊢
      all_goals simp_all
  | pairCycle e j =>
    cases z with
    | petal _ _ _ =>
      fin_cases j; · exact False.elim (hw₁ rfl)
      all_goals simp [degTwoPair, subdivGraph, subdivAdjBool, subdivPreAdj] at hz1
    | core _ =>
      fin_cases j; · exact False.elim (hw₁ rfl)
      all_goals simp [degTwoPair, subdivGraph, subdivAdjBool, subdivPreAdj] at hz1 hz2
    | pairCycle e' j' =>
      fin_cases j; · exact False.elim (hw₁ rfl)
      all_goals fin_cases j' <;> simp only [degTwoPair, subdivGraph, subdivAdjBool, subdivPreAdj,
        Bool.or_eq_true, decide_eq_true_eq, SubdivVertex.pairCycle.injEq, Fin.ext_iff,
        Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, and_true] at hz1 hz2 ⊢
      all_goals simp_all

private theorem core_or_apex_of_not_isDegTwoSubdiv {w : SubdivVertex} (hw : ¬ IsDegTwoSubdiv w) :
    (∃ u, w = .core u) ∨ (∃ e, w = .pairCycle e 0) := by
  cases w with
  | core u => exact Or.inl ⟨u, rfl⟩
  | petal _ _ _ => exact False.elim (hw trivial)
  | pairCycle e j =>
    simp only [IsDegTwoSubdiv, not_not] at hw; exact Or.inr ⟨e, congrArg _ (Fin.ext hw)⟩

private theorem subdivGraph_triangleFree (x : CountableGraphSpace) :
    ∀ ⦃w₀ w₁ w₂ : SubdivVertex⦄, (subdivGraph x).Adj w₀ w₁ → (subdivGraph x).Adj w₁ w₂ →
      ¬ (subdivGraph x).Adj w₀ w₂ := by
  intro w₀ w₁ w₂ h01 h12 h02
  by_cases hw₀ : IsDegTwoSubdiv w₀
  · exact no_adj_neighbors_of_isDegTwoSubdiv x hw₀ h01 h02 h12
  by_cases hw₁ : IsDegTwoSubdiv w₁
  · exact no_adj_neighbors_of_isDegTwoSubdiv x hw₁ h01.symm h12 h02
  by_cases hw₂ : IsDegTwoSubdiv w₂
  · exact no_adj_neighbors_of_isDegTwoSubdiv x hw₂ h02.symm h12.symm h01
  rcases core_or_apex_of_not_isDegTwoSubdiv hw₀ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases core_or_apex_of_not_isDegTwoSubdiv hw₁ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases core_or_apex_of_not_isDegTwoSubdiv hw₂ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    simp [subdivGraph, subdivAdjBool, subdivPreAdj] at h01 h12 h02

private theorem subdivGraph_uniqueCommon (x : CountableGraphSpace) :
    ∀ ⦃u v w₁ w₂ : SubdivVertex⦄, u ≠ v → (subdivGraph x).Adj u w₁ → (subdivGraph x).Adj v w₁ →
      (subdivGraph x).Adj u w₂ → (subdivGraph x).Adj v w₂ → w₁ = w₂ := by
  intro u v w₁ w₂ huv hu₁ hv₁ hu₂ hv₂
  by_cases hw₁ : IsDegTwoSubdiv w₁
  · exact common_unique_of_isDegTwoSubdiv x hw₁ huv hu₁ hv₁ hu₂ hv₂
  by_cases hw₂ : IsDegTwoSubdiv w₂
  · exact (common_unique_of_isDegTwoSubdiv x hw₂ huv hu₂ hv₂ hu₁ hv₁).symm
  by_contra hw12
  by_cases hu : IsDegTwoSubdiv u
  · exact huv (common_unique_of_isDegTwoSubdiv x hu hw12 hu₁.symm hu₂.symm hv₁.symm hv₂.symm)
  by_cases hv : IsDegTwoSubdiv v
  · exact huv (common_unique_of_isDegTwoSubdiv x hv hw12 hv₁.symm hv₂.symm hu₁.symm hu₂.symm).symm
  rcases core_or_apex_of_not_isDegTwoSubdiv hw₁ with ⟨c₁, rfl⟩ | ⟨e₁, rfl⟩ <;>
    rcases core_or_apex_of_not_isDegTwoSubdiv hw₂ with ⟨c₂, rfl⟩ | ⟨e₂, rfl⟩ <;>
    rcases core_or_apex_of_not_isDegTwoSubdiv hu with ⟨cu, rfl⟩ | ⟨eu, rfl⟩ <;>
    rcases core_or_apex_of_not_isDegTwoSubdiv hv with ⟨cv, rfl⟩ | ⟨ev, rfl⟩
  all_goals simp only [subdivGraph, subdivAdjBool, subdivPreAdj, Bool.or_eq_true,
    Bool.and_eq_true, Bool.false_eq_true, decide_eq_true_eq, Fin.val_zero, Nat.reduceAdd,
    Nat.reduceEqDiff, and_false, or_false, false_or, true_and] at hu₁ hv₁ hu₂ hv₂
  · have hc12 : c₁ ≠ c₂ := fun h ↦ hw12 (congrArg SubdivVertex.core h)
    exact huv (congrArg (SubdivVertex.pairCycle · 0)
      ((eq_mkOrdPair_of_mem hc12 hu₁.1 hu₂.1).trans
        (eq_mkOrdPair_of_mem hc12 hv₁.1 hv₂.1).symm))
  · have hcuv : cu ≠ cv := fun h ↦ huv (congrArg SubdivVertex.core h)
    exact hw12 (congrArg (SubdivVertex.pairCycle · 0)
      ((eq_mkOrdPair_of_mem hcuv hu₁.1 hv₁.1).trans
        (eq_mkOrdPair_of_mem hcuv hu₂.1 hv₂.1).symm))

private theorem subdivGraph_isMeklerNice (x : CountableGraphSpace) :
    (subdivGraph x).IsMeklerNice := by
  refine isMeklerNice_of_triangleFree_uniqueCommon_two_neighbors (subdivGraph x)
    (subdivGraph_triangleFree x) (subdivGraph_uniqueCommon x) fun w ↦ ?_
  by_cases hw : IsDegTwoSubdiv w
  · exact ⟨(degTwoPair w hw).1, (degTwoPair w hw).2, degTwoPair_ne hw,
      (adj_of_isDegTwoSubdiv_iff x hw _).2 (Or.inl rfl),
      (adj_of_isDegTwoSubdiv_iff x hw _).2 (Or.inr rfl)⟩
  · rcases core_or_apex_of_not_isDegTwoSubdiv hw with ⟨u, rfl⟩ | ⟨e, rfl⟩
    · exact ⟨.petal u 0 0, .petal u 0 3, by simp,
        by simp [subdivGraph, subdivAdjBool, subdivPreAdj],
        by simp [subdivGraph, subdivAdjBool, subdivPreAdj]⟩
    · exact ⟨.pairCycle e 1, .pairCycle e 4, by simp,
        by simp [subdivGraph, subdivAdjBool, subdivPreAdj],
        by simp [subdivGraph, subdivAdjBool, subdivPreAdj]⟩

private theorem hasAtLeastNeighbors'_six_iff_core (x : CountableGraphSpace) (w : SubdivVertex) :
    HasAtLeastNeighbors' 6 (subdivGraph x) w ↔ ∃ u : ℕ, w = .core u := by
  constructor
  · intro h6
    by_cases hw : IsDegTwoSubdiv w
    · refine False.elim (not_hasAtLeastNeighbors'_of_cover (by omega)
        ![(degTwoPair w hw).1, (degTwoPair w hw).2] (fun z hz ↦ ?_) h6)
      rcases (adj_of_isDegTwoSubdiv_iff x hw z).1 hz with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rcases core_or_apex_of_not_isDegTwoSubdiv hw with ⟨u, rfl⟩ | ⟨e, rfl⟩
      · exact ⟨u, rfl⟩
      · refine False.elim (not_hasAtLeastNeighbors'_of_cover (by omega)
          ![.pairCycle e 1, .pairCycle e 4, .core e.1.1, .core e.1.2] (fun z hz ↦ ?_) h6)
        cases z with
        | core u' =>
          simp only [subdivGraph, subdivAdjBool, subdivPreAdj, Bool.false_or, Bool.and_eq_true,
            decide_eq_true_eq] at hz
          rcases hz.1.2 with rfl | rfl
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
        | pairCycle e' j' =>
          simp only [subdivGraph, subdivAdjBool, subdivPreAdj, Bool.or_eq_true,
            decide_eq_true_eq, Fin.val_zero] at hz
          rcases hz with ⟨rfl, hj1 | ⟨_, hj4⟩⟩ | ⟨rfl, hj1 | ⟨_hj0, _⟩⟩
          · have hj' : j' = 1 := Fin.ext hj1.symm; subst hj'; exact ⟨0, rfl⟩
          · have hj' : j' = 4 := Fin.ext hj4; subst hj'; exact ⟨1, rfl⟩
          · omega
          · omega
        | petal _ _ _ => simp [subdivGraph, subdivAdjBool, subdivPreAdj] at hz
  · rintro ⟨u, rfl⟩
    refine ⟨![.petal u 0 0, .petal u 0 3, .petal u 1 0, .petal u 1 3, .petal u 2 0, .petal u 2 3],
      ?_, ?_⟩
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
    · intro a; fin_cases a <;> simp [subdivGraph, subdivAdjBool, subdivPreAdj]

private theorem subdivGraph_core_common_iff (x : CountableGraphSpace) {u v : ℕ} (huv : u ≠ v) :
    (∃ w : SubdivVertex, (subdivGraph x).Adj (.core u) w ∧ (subdivGraph x).Adj (.core v) w) ↔
      x.toSimpleGraph.Adj u v := by
  constructor
  · rintro ⟨w, huw, hvw⟩; cases w with
    | core _ => simp [subdivGraph, subdivAdjBool, subdivPreAdj] at huw
    | petal _ _ _ =>
      simp only [subdivGraph, subdivAdjBool, subdivPreAdj, Bool.or_false,
        decide_eq_true_eq] at huw hvw
      exact False.elim (huv (huw.1.trans hvw.1.symm))
    | pairCycle e j =>
      simp only [subdivGraph, subdivAdjBool, subdivPreAdj, Bool.or_false, Bool.and_eq_true,
        decide_eq_true_eq] at huw hvw
      have hex := huw.2; rw [eq_mkOrdPair_of_mem huv huw.1.2 hvw.1.2] at hex
      rcases le_total u v with hle | hle
      · simpa [mkOrdPair, min_eq_left hle, max_eq_right hle] using hex
      · rw [CountableGraphSpace.toSimpleGraph_adj, x.val_symm]
        simpa [mkOrdPair, min_eq_right hle, max_eq_left hle] using hex
  · intro hadj; refine ⟨.pairCycle (mkOrdPair u v huv) 0, ?_, ?_⟩
    all_goals
      simp only [subdivGraph, subdivAdjBool, subdivPreAdj, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]; left
      refine ⟨⟨rfl, by simp [mkOrdPair]; omega⟩, ?_⟩
      rcases le_total u v with hle | hle
      · simpa [mkOrdPair, min_eq_left hle, max_eq_right hle] using hadj
      · rw [x.val_symm]; simpa [mkOrdPair, min_eq_right hle, max_eq_left hle] using hadj

private theorem subdivGraph_iso_iff {x y : CountableGraphSpace} :
    Nonempty (x.toSimpleGraph ≃g y.toSimpleGraph) ↔
      Nonempty (subdivGraph x ≃g subdivGraph y) := by
  constructor
  · rintro ⟨φ⟩
    let mapPair (τ : ℕ ≃ ℕ) (e : OrdPairNat) : OrdPairNat :=
      mkOrdPair (τ e.1.1) (τ e.1.2) (τ.injective.ne (ne_of_lt e.2))
    have hpair_inv (τ : ℕ ≃ ℕ) (e : OrdPairNat) : mapPair τ.symm (mapPair τ e) = e := by
      rcases e with ⟨⟨a, b⟩, hab⟩; have hab' : a ≤ b := le_of_lt hab
      ext <;> dsimp [mapPair, mkOrdPair] <;> rcases le_total (τ a) (τ b) with h | h
      · rw [min_eq_left h, max_eq_right h, τ.symm_apply_apply, τ.symm_apply_apply, min_eq_left hab']
      · rw [min_eq_right h, max_eq_left h, τ.symm_apply_apply, τ.symm_apply_apply,
          min_comm, min_eq_left hab']
      · rw [min_eq_left h, max_eq_right h, τ.symm_apply_apply, τ.symm_apply_apply,
          max_eq_right hab']
      · rw [min_eq_right h, max_eq_left h, τ.symm_apply_apply, τ.symm_apply_apply,
          max_comm, max_eq_right hab']
    let fwd (τ : ℕ ≃ ℕ) : SubdivVertex → SubdivVertex
      | .core u => .core (τ u) | .petal u r k => .petal (τ u) r k
      | .pairCycle e j => .pairCycle (mapPair τ e) j
    have hfwd_inv (τ : ℕ ≃ ℕ) (w : SubdivVertex) : fwd τ.symm (fwd τ w) = w := by
      cases w <;> simp [fwd, hpair_inv]
    let eV : SubdivVertex ≃ SubdivVertex :=
      ⟨fwd φ.toEquiv, fwd φ.toEquiv.symm, hfwd_inv φ.toEquiv, hfwd_inv φ.toEquiv.symm⟩
    have hpair_inj : Injective (mapPair φ.toEquiv) :=
      Function.LeftInverse.injective (hpair_inv φ.toEquiv)
    have hpre (w₁ w₂ : SubdivVertex) :
        subdivPreAdj y (eV w₁) (eV w₂) = subdivPreAdj x w₁ w₂ := by
      cases w₁ <;> cases w₂ <;> try rfl
      case core.petal u u' _ k => simp [eV, fwd, subdivPreAdj]
      case petal.petal u r k₁ u' r' k₂ => simp [eV, fwd, subdivPreAdj]
      case pairCycle.pairCycle e j₁ e' j₂ => simp [eV, fwd, subdivPreAdj, hpair_inj.eq_iff]
      case core.pairCycle u e j =>
        rcases e with ⟨⟨ea, eb⟩, heab⟩; dsimp only [eV, fwd, mapPair, subdivPreAdj]
        let p' := mkOrdPair (φ.toEquiv ea) (φ.toEquiv eb)
          (φ.toEquiv.injective.ne (ne_of_lt heab))
        have hmem : decide (j.1 = 0 ∧ (φ.toEquiv u = p'.1.1 ∨ φ.toEquiv u = p'.1.2)) =
            decide (j.1 = 0 ∧ (u = ea ∨ u = eb)) := by
          refine Bool.decide_congr (and_congr Iff.rfl ?_); dsimp only [p', mkOrdPair]
          rcases le_total (φ.toEquiv ea) (φ.toEquiv eb) with h | h
          · rw [min_eq_left h, max_eq_right h]
            exact or_congr φ.toEquiv.injective.eq_iff φ.toEquiv.injective.eq_iff
          · rw [min_eq_right h, max_eq_left h]
            exact (or_congr φ.toEquiv.injective.eq_iff φ.toEquiv.injective.eq_iff).trans or_comm
        have hadj : y.1 (p'.1.1, p'.1.2) = x.1 (ea, eb) := by
          rw [Bool.eq_iff_iff, ← CountableGraphSpace.toSimpleGraph_adj,
            ← CountableGraphSpace.toSimpleGraph_adj]; dsimp only [p', mkOrdPair]
          rcases le_total (φ.toEquiv ea) (φ.toEquiv eb) with h | h
          · rw [min_eq_left h, max_eq_right h]; exact φ.map_adj_iff
          · rw [min_eq_right h, max_eq_left h, adj_comm]; exact φ.map_adj_iff
        exact congrArg₂ Bool.and hmem hadj
    refine ⟨?_⟩
    exact
      { toEquiv := eV
        map_rel_iff' := fun {w₁ w₂} ↦ by
          dsimp [eV] at hpre ⊢; simp only [subdivGraph, subdivAdjBool, hpre] }
  · rintro ⟨π⟩
    have hcore (u : ℕ) : ∃ u' : ℕ, π (.core u) = .core u' :=
      (hasAtLeastNeighbors'_six_iff_core y (π (.core u))).1
        ((hasAtLeastNeighbors'_iff_of_iso π).1
          ((hasAtLeastNeighbors'_six_iff_core x (.core u)).2 ⟨u, rfl⟩))
    have hcore' (u' : ℕ) : ∃ u : ℕ, π.symm (.core u') = .core u :=
      (hasAtLeastNeighbors'_six_iff_core x (π.symm (.core u'))).1
        ((hasAtLeastNeighbors'_iff_of_iso π.symm).1
          ((hasAtLeastNeighbors'_six_iff_core y (.core u')).2 ⟨u', rfl⟩))
    choose σf hσf using hcore; choose σg hσg using hcore'
    let σ : ℕ ≃ ℕ :=
      { toFun := σf, invFun := σg
        left_inv := fun u ↦ by
          have h := congrArg π.symm (hσf u)
          rw [RelIso.symm_apply_apply, hσg] at h; exact (SubdivVertex.core.inj h).symm
        right_inv := fun u' ↦ by
          have h := congrArg π (hσg u')
          rw [RelIso.apply_symm_apply, hσf] at h; exact (SubdivVertex.core.inj h).symm }
    refine ⟨{ toEquiv := σ, map_rel_iff' := fun {u v} ↦ ?_ }⟩
    by_cases huv : u = v
    · subst huv; simp
    · have hσuv : σ u ≠ σ v := σ.injective.ne huv
      rw [← subdivGraph_core_common_iff y hσuv, ← subdivGraph_core_common_iff x huv]
      change (∃ w', (subdivGraph y).Adj (.core (σf u)) w' ∧
        (subdivGraph y).Adj (.core (σf v)) w') ↔ _
      rw [← hσf u, ← hσf v]
      exact ⟨fun ⟨w', h₁, h₂⟩ ↦ ⟨π.symm w', by simpa using π.symm.map_adj_iff.2 h₁,
          by simpa using π.symm.map_adj_iff.2 h₂⟩,
        fun ⟨w, h₁, h₂⟩ ↦ ⟨π w, π.map_adj_iff.2 h₁, π.map_adj_iff.2 h₂⟩⟩

private noncomputable def subdivEquivNat : SubdivVertex ≃ ℕ := Classical.choice inferInstance

/-- Continuous $5$-cycle-decorated subdivision map $\Sigma : \mathcal{P} \to \mathcal{P}$ sending
every countable simple graph into `meklerNiceGraphSet ⊆ niceGraphSet` while preserving and
reflecting graph isomorphism. -/
noncomputable def niceSubdivision (x : CountableGraphSpace) : CountableGraphSpace :=
  ⟨fun p ↦ subdivAdjBool x (subdivEquivNat.symm p.1) (subdivEquivNat.symm p.2),
    mem_countableGraphMatrixSet_iff.2 fun n m ↦
      ⟨subdivAdjBool_diag x (subdivEquivNat.symm n), fun h ↦ by
        dsimp at h ⊢; rwa [subdivAdjBool_symm] at h⟩⟩

/-- `niceSubdivision` is continuous on `CountableGraphSpace`. -/
@[fun_prop] theorem continuous_niceSubdivision : Continuous niceSubdivision :=
  Continuous.subtype_mk (continuous_pi fun p : ℕ × ℕ ↦ continuous_bool_or'
    (continuous_subdivPreAdj (subdivEquivNat.symm p.1) (subdivEquivNat.symm p.2))
    (continuous_subdivPreAdj (subdivEquivNat.symm p.2) (subdivEquivNat.symm p.1))) _

private noncomputable def subdivGraphIsoNiceSubdivision (x : CountableGraphSpace) :
    subdivGraph x ≃g (niceSubdivision x).toSimpleGraph where
  toEquiv := subdivEquivNat
  map_rel_iff' := fun {w₁ w₂} ↦ by
    rw [CountableGraphSpace.toSimpleGraph_adj]
    have hval : (niceSubdivision x).1 (subdivEquivNat w₁, subdivEquivNat w₂) =
        subdivAdjBool x w₁ w₂ := by simp [niceSubdivision]
    rw [hval]; rfl

/-- For every `x : CountableGraphSpace`, `(niceSubdivision x).toSimpleGraph` is Mekler-nice. -/
theorem isMeklerNice_niceSubdivision (x : CountableGraphSpace) :
    (niceSubdivision x).toSimpleGraph.IsMeklerNice :=
  (subdivGraphIsoNiceSubdivision x).isMeklerNice (subdivGraph_isMeklerNice x)

/-- For every `x : CountableGraphSpace`, `(niceSubdivision x).toSimpleGraph` is a nice graph. -/
theorem isNiceGraph_niceSubdivision (x : CountableGraphSpace) :
    IsNiceGraph (niceSubdivision x).toSimpleGraph :=
  IsMeklerNice.isNiceGraph (isMeklerNice_niceSubdivision x)

/-- `niceSubdivision` preserves and reflects graph isomorphism on `CountableGraphSpace`. -/
theorem niceSubdivision_iso_iff {x y : CountableGraphSpace} :
    Nonempty ((niceSubdivision x).toSimpleGraph ≃g (niceSubdivision y).toSimpleGraph) ↔
      Nonempty (x.toSimpleGraph ≃g y.toSimpleGraph) :=
  Iff.trans ⟨fun ⟨π⟩ ↦ ⟨(subdivGraphIsoNiceSubdivision x).trans
      (π.trans (subdivGraphIsoNiceSubdivision y).symm)⟩,
    fun ⟨π⟩ ↦ ⟨(subdivGraphIsoNiceSubdivision x).symm.trans
      (π.trans (subdivGraphIsoNiceSubdivision y))⟩⟩ subdivGraph_iso_iff.symm

/-- Countable graph isomorphism reduces via `niceSubdivision` to `meklerNiceGraphIsoSetoid`. -/
theorem borelReducible_countableGraphIsoSetoid_meklerNice :
    countableGraphIsoSetoid.BorelReducible meklerNiceGraphIsoSetoid :=
  _root_.Setoid.borelReducible_iff.2 ⟨fun x ↦ ⟨niceSubdivision x, isMeklerNice_niceSubdivision x⟩,
    (continuous_niceSubdivision.subtype_mk _).measurable, fun _ _ ↦ by
      rw [countableGraphIsoSetoid_rel_iff, meklerNiceGraphIsoSetoid_rel_iff]
      exact niceSubdivision_iso_iff.symm⟩

/-- Countable graph isomorphism reduces via `niceSubdivision` to `niceGraphIsoSetoid`. -/
theorem borelReducible_countableGraphIsoSetoid_nice :
    countableGraphIsoSetoid.BorelReducible niceGraphIsoSetoid :=
  _root_.Setoid.borelReducible_iff.2 ⟨fun x ↦ ⟨niceSubdivision x, isNiceGraph_niceSubdivision x⟩,
    (continuous_niceSubdivision.subtype_mk _).measurable, fun _ _ ↦ by
      rw [countableGraphIsoSetoid_rel_iff, niceGraphIsoSetoid_rel_iff]
      exact niceSubdivision_iso_iff.symm⟩

/-- `meklerNiceGraphIsoSetoid` is Borel bireducible with `countableGraphIsoSetoid`. -/
theorem borelBireducible_meklerNiceGraphIsoSetoid :
    meklerNiceGraphIsoSetoid.BorelBireducible countableGraphIsoSetoid :=
  _root_.Setoid.borelBireducible_iff.2
    ⟨_root_.Setoid.borelReducible_comap measurable_subtype_coe countableGraphIsoSetoid,
      borelReducible_countableGraphIsoSetoid_meklerNice⟩

/-- `niceGraphIsoSetoid` is Borel bireducible with `countableGraphIsoSetoid`. -/
theorem borelBireducible_niceGraphIsoSetoid :
    niceGraphIsoSetoid.BorelBireducible countableGraphIsoSetoid :=
  _root_.Setoid.borelBireducible_iff.2
    ⟨_root_.Setoid.borelReducible_comap measurable_subtype_coe countableGraphIsoSetoid,
      borelReducible_countableGraphIsoSetoid_nice⟩

/-- **Mekler's theorem**: isomorphism of countable Mekler-nice graphs is Borel complete. -/
theorem isBorelComplete_meklerNiceGraphIsoSetoid :
    PaperLib.Setoid.IsBorelComplete meklerNiceGraphIsoSetoid :=
  isBorelComplete_countableGraphIsoSetoid.of_borelBireducible
    borelBireducible_meklerNiceGraphIsoSetoid.symm

/-- Isomorphism of countable Mekler-nice graphs is Borel complete for countable structures. -/
theorem isBorelCompleteForStructures_meklerNiceGraphIsoSetoid :
    PaperLib.Setoid.IsBorelCompleteForStructures meklerNiceGraphIsoSetoid :=
  isBorelComplete_meklerNiceGraphIsoSetoid.isBorelCompleteForStructures

/-- **Mekler's theorem**: isomorphism of countable nice graphs is Borel complete. -/
theorem isBorelComplete_niceGraphIsoSetoid :
    PaperLib.Setoid.IsBorelComplete niceGraphIsoSetoid :=
  isBorelComplete_countableGraphIsoSetoid.of_borelBireducible
    borelBireducible_niceGraphIsoSetoid.symm

/-- Isomorphism of countable nice graphs is Borel complete for countable structures. -/
theorem isBorelCompleteForStructures_niceGraphIsoSetoid :
    PaperLib.Setoid.IsBorelCompleteForStructures niceGraphIsoSetoid :=
  isBorelComplete_niceGraphIsoSetoid.isBorelCompleteForStructures

end Subdivision
end PaperLib.SimpleGraph

/-! ### `StructureCode` loci for countable Mekler-nice and nice graphs -/

namespace PaperLib.FirstOrder.Language
open _root_.FirstOrder _root_.FirstOrder.Language PaperLib.SimpleGraph

private theorem isGδ_image_subtype_val {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : IsGδ C) {s : Set C} (hs : IsGδ s) : IsGδ ((Subtype.val : C → X) '' s) := by
  rcases hs with ⟨T, hTo, hTc, rfl⟩
  choose V hVo hVU using fun U (hU : U ∈ T) ↦ isOpen_induced_iff.1 (hTo U hU)
  have : Countable T := hTc
  have heq : (Subtype.val : C → X) '' (⋂₀ T) = C ∩ ⋂ u : T, V u.1 u.2 := by
    ext x; simp only [mem_image, mem_sInter, mem_inter_iff, mem_iInter, Subtype.exists,
      Subtype.forall]
    exact ⟨fun ⟨a, ha, hall, hax⟩ ↦ hax ▸ ⟨ha, fun U hU ↦
        (congrArg (fun S : Set C ↦ (⟨a, ha⟩ : C) ∈ S) (hVU U hU)).mpr (hall U hU)⟩,
      fun ⟨hxC, hall⟩ ↦ ⟨x, hxC, ⟨fun U hU ↦
        (congrArg (fun S : Set C ↦ (⟨x, hxC⟩ : C) ∈ S) (hVU U hU)).mp (hall U hU), rfl⟩⟩⟩
  rw [heq]; exact hC.inter (.iInter_of_isOpen fun u ↦ hVo u.1 u.2)

private def graphCodeLocus (S : Set CountableGraphSpace) : Set (StructureCode Language.graph ℕ) :=
  {x | ∃ hx : x ∈ countableGraphSet,
    CountableGraphSpace.homeomorphCountableGraphSet.symm ⟨x, hx⟩ ∈ S}

private theorem isGδ_graphCodeLocus {S : Set CountableGraphSpace} (hS : IsGδ S) :
    IsGδ (graphCodeLocus S) := by
  have heq : graphCodeLocus S = (Subtype.val : countableGraphSet → _) ''
      (CountableGraphSpace.homeomorphCountableGraphSet.symm ⁻¹' S) := by
    ext x; simp [graphCodeLocus]
  rw [heq]
  exact isGδ_image_subtype_val isGδ_countableGraphSet
    (hS.preimage CountableGraphSpace.homeomorphCountableGraphSet.symm.continuous)

private theorem isIsoInvariantSet_graphCodeLocus {S : Set CountableGraphSpace}
    (hinv : ∀ ⦃a b : CountableGraphSpace⦄, countableGraphIsoSetoid a b → a ∈ S → b ∈ S) :
    IsIsoInvariantSet (graphCodeLocus S) := by
  rw [isIsoInvariantSet_iff]; rintro x y ⟨hx, hSx⟩ hxy
  have hy : y ∈ countableGraphSet := (isIsoInvariantSet_iff.1 isIsoInvariantSet_countableGraphSet)
    hx hxy
  refine ⟨hy, hinv ?_ hSx⟩
  rw [← classIsoSetoid_homeomorphCountableGraphSet_iff]; simpa [classIsoSetoid_rel_iff] using hxy

private theorem isBorelCompleteClass_graphCodeLocus {S : Set CountableGraphSpace} (hS : IsGδ S)
    (hinv : ∀ ⦃a b : CountableGraphSpace⦄, countableGraphIsoSetoid a b → a ∈ S → b ∈ S)
    (hred : countableGraphIsoSetoid.BorelReducible (countableGraphIsoSetoid.comap Subtype.val :
      _root_.Setoid S)) : IsBorelCompleteClass (graphCodeLocus S) := by
  refine IsBorelCompleteClass.of_borelReducible isBorelCompleteClass_countableGraphSet
    (isGδ_graphCodeLocus hS).measurableSet (isIsoInvariantSet_graphCodeLocus hinv) ?_
  have h1 := (_root_.Setoid.borelBireducible_iff.1
    borelBireducible_countableGraphIsoSetoid_countableGraphSet).2
  have h2 : (countableGraphIsoSetoid.comap Subtype.val : _root_.Setoid S).BorelReducible
      (classIsoSetoid (graphCodeLocus S)) := by
    refine _root_.Setoid.borelReducible_iff.2
      ⟨fun z ↦ ⟨(CountableGraphSpace.homeomorphCountableGraphSet z.1).1,
          ⟨(CountableGraphSpace.homeomorphCountableGraphSet z.1).2, by simp [z.2]⟩⟩,
        (continuous_subtype_val.comp
          (CountableGraphSpace.homeomorphCountableGraphSet.continuous.comp
            continuous_subtype_val) |>.subtype_mk _).measurable, fun a b ↦ ?_⟩
    rw [_root_.Setoid.comap_rel, classIsoSetoid_rel_iff]
    exact (@classIsoSetoid_homeomorphCountableGraphSet_iff a.1 b.1).symm.trans
      classIsoSetoid_rel_iff
  exact h1.trans (hred.trans h2)

/-- Locus of countable Mekler-nice simple graphs inside `StructureCode Language.graph ℕ`. -/
def countableMeklerNiceGraphSet : Set (StructureCode Language.graph ℕ) :=
  graphCodeLocus meklerNiceGraphSet

/-- Locus of countable nice simple graphs inside `StructureCode Language.graph ℕ`. -/
def countableNiceGraphSet : Set (StructureCode Language.graph ℕ) := graphCodeLocus niceGraphSet

@[grind =] theorem mem_countableMeklerNiceGraphSet_iff
    {x : StructureCode Language.graph ℕ} :
    x ∈ countableMeklerNiceGraphSet ↔ ∃ hx : x ∈ countableGraphSet,
      (CountableGraphSpace.homeomorphCountableGraphSet.symm
        ⟨x, hx⟩).toSimpleGraph.IsMeklerNice :=
  Iff.rfl

@[grind =] theorem mem_countableNiceGraphSet_iff {x : StructureCode Language.graph ℕ} :
    x ∈ countableNiceGraphSet ↔ ∃ hx : x ∈ countableGraphSet,
      IsNiceGraph
        (CountableGraphSpace.homeomorphCountableGraphSet.symm ⟨x, hx⟩).toSimpleGraph :=
  Iff.rfl

/-- `countableMeklerNiceGraphSet` is a $G_\delta$ subset of `StructureCode Language.graph ℕ`. -/
theorem isGδ_countableMeklerNiceGraphSet : IsGδ countableMeklerNiceGraphSet :=
  isGδ_graphCodeLocus isGδ_meklerNiceGraphSet

/-- `countableNiceGraphSet` is a $G_\delta$ subset of `StructureCode Language.graph ℕ`. -/
theorem isGδ_countableNiceGraphSet : IsGδ countableNiceGraphSet :=
  isGδ_graphCodeLocus isGδ_niceGraphSet

/-- `countableMeklerNiceGraphSet` is isomorphism-invariant. -/
theorem isIsoInvariantSet_countableMeklerNiceGraphSet :
    IsIsoInvariantSet countableMeklerNiceGraphSet :=
  isIsoInvariantSet_graphCodeLocus fun _ _ h ↦
    let ⟨φ⟩ := countableGraphIsoSetoid_rel_iff.1 h; φ.isMeklerNice

/-- `countableNiceGraphSet` is isomorphism-invariant. -/
theorem isIsoInvariantSet_countableNiceGraphSet : IsIsoInvariantSet countableNiceGraphSet :=
  isIsoInvariantSet_graphCodeLocus fun _ _ h ↦
    let ⟨φ⟩ := countableGraphIsoSetoid_rel_iff.1 h; Iso.isNiceGraph φ

/-- `countableMeklerNiceGraphSet` is a Borel-complete class in `StructureCode Language.graph ℕ`.
-/
theorem isBorelCompleteClass_countableMeklerNiceGraphSet :
    IsBorelCompleteClass countableMeklerNiceGraphSet :=
  isBorelCompleteClass_graphCodeLocus isGδ_meklerNiceGraphSet
    (fun _ _ h ↦ let ⟨φ⟩ := countableGraphIsoSetoid_rel_iff.1 h; φ.isMeklerNice)
    borelReducible_countableGraphIsoSetoid_meklerNice

/-- `countableNiceGraphSet` is a Borel-complete class in `StructureCode Language.graph ℕ`. -/
theorem isBorelCompleteClass_countableNiceGraphSet :
    IsBorelCompleteClass countableNiceGraphSet :=
  isBorelCompleteClass_graphCodeLocus isGδ_niceGraphSet
    (fun _ _ h ↦ let ⟨φ⟩ := countableGraphIsoSetoid_rel_iff.1 h; Iso.isNiceGraph φ)
    borelReducible_countableGraphIsoSetoid_nice

end PaperLib.FirstOrder.Language
