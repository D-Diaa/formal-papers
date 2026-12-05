module

public import PaperLib.Topology.ContinuousMap.FunctionallyCountable
public import PaperLib.Topology.Order.SorgenfreyLine

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Topology.Order.T5

/-!
# Generalized Ordered Spaces, Cantor Cut Maps, and Tkachuk--Wilson's Theorem

Reusable infrastructure for generalized ordered spaces (GO spaces) and functional countability:
1. Order-topology type synonym `OrderTopology.WithOrderTopology` with canonical order isomorphisms
   `toWithOrderTopology` / `ofWithOrderTopology`, continuity criterion, and homeomorphism witness.
2. Lutzer--Nagata definition `TopologicalSpace.IsGeneralizedOrderedSpace`, basis characterization,
   heredity under simultaneous order and topological embeddings (`subtype`), and the
   universe-preserving Lutzer--Čech embedding theorem into a LOTS `L ⊆ X ×ₗ Fin 3`.
3. Separation consequences (`T5Space` down to `T1Space`), GO-to-LOTS reduction for functional
   countability (including complements of the diagonal `(X × X) \ Δ_X`), DCCC, and countable extent.
4. Guarded Cantor cut map `OrderTopology.cantorCutMap` with `[0, 1]`-range, monotonicity, strict
   separation, and continuity via dense order-valued rays.
5. Condensation lemma in $\mathbb{R}$ and absence of order-embedded copies of uncountable subsets
   of $\mathbb{R}$ in functionally countable GO spaces and LOTS.
6. Tkachuk--Wilson Theorem 3.10 (every countable subset of a functionally countable GO space has
   countable closure; separable functionally countable GO spaces are countable) and `[Nontrivial]`
   witnesses (including `SorgenfreyLine`, showing GO spaces strictly generalize LOTS).

## Main declarations

- `OrderTopology.WithOrderTopology`, `OrderTopology.toWithOrderTopology`,
  `OrderTopology.ofWithOrderTopology`, `OrderTopology.continuous_toWithOrderTopology_iff`,
  `OrderTopology.continuous_toWithOrderTopology_of_isOpen_rays`,
  `OrderTopology.homeomorphWithOrderTopology`
- `TopologicalSpace.IsGeneralizedOrderedSpace`, `isGeneralizedOrderedSpace_def`,
  `isGeneralizedOrderedSpace_iff`, `isGeneralizedOrderedSpace_iff_isTopologicalBasis_ordConnected`,
  `IsGeneralizedOrderedSpace.of_orderTopology`, `.of_orderEmbedding_isEmbedding`, `.subtype`,
  `.exists_orderEmbedding_isEmbedding`,
  `isGeneralizedOrderedSpace_iff_exists_orderEmbedding_isEmbedding`
- `IsGeneralizedOrderedSpace.t5Space` through `.t1Space`, `.continuous_toWithOrderTopology`,
  `.isFunctionallyCountable_withOrderTopology`,
  `.isFunctionallyCountable_compl_diagonal_withOrderTopology`, `.hasDiscreteCCC`,
  `.hasCountableExtent`
- `OrderTopology.cantorCutMap`, `cantorCutMap_def`, `cantorCutMap_eq_zero_of_forall_lt`,
  `cantorCutMap_eq_sSup_of_exists_le`, `cantorCutMap_mem_Icc`, `monotone_cantorCutMap`,
  `le_cantorCutMap_of_le`, `cantorCutMap_le_of_le`, `cantorCutMap_apply_mem`,
  `strictMonoOn_cantorCutMap`, `continuous_cantorCutMap_of_isOpen_rays`, `continuous_cantorCutMap`,
  `continuous_cantorCutMap_of_isGeneralizedOrderedSpace`
- `OrderTopology.exists_dense_countable_subset_of_uncountable_real`,
  `IsFunctionallyCountable.isEmpty_orderEmbedding_real_of_not_countable`,
  `IsFunctionallyCountable.isEmpty_orderEmbedding_from_real_of_not_countable`,
  `OrderTopology.isEmpty_orderEmbedding_real_of_isFunctionallyCountable`,
  `OrderTopology.isEmpty_orderEmbedding_from_real_of_isFunctionallyCountable`
- `IsGeneralizedOrderedSpace.countable_closure_of_countable`,
  `IsGeneralizedOrderedSpace.countable_of_separableSpace_of_isFunctionallyCountable`,
  `OrderTopology.countable_closure_of_countable`,
  `OrderTopology.countable_of_separableSpace_of_isFunctionallyCountable`
- `isGeneralizedOrderedSpace_sorgenfreyLine`, `not_orderTopology_sorgenfreyLine`,
  `isGeneralizedOrderedSpace_real`, `not_isGeneralizedOrderedSpace_indiscrete_bool`,
  `OrderTopology.cantorCutMap_ratIoo_real_eq`, `countable_closure_rat_Ioi_zero`
-/

public section

open Filter Set Topology TopologicalSpace

universe u

/-! ### Order-topology type synonym `OrderTopology.WithOrderTopology` -/

namespace OrderTopology

/-- Type synonym equipping `α` with the same order and the intrinsic order topology
`Preorder.topology α`. -/
@[expose] def WithOrderTopology (α : Type u) : Type u := α

namespace WithOrderTopology

/-- `Preorder` transported along `WithOrderTopology`. -/
instance instPreorder {α : Type u} [Preorder α] : Preorder (WithOrderTopology α) := ‹_›

/-- `PartialOrder` transported along `WithOrderTopology`. -/
instance instPartialOrder {α : Type u} [PartialOrder α] : PartialOrder (WithOrderTopology α) := ‹_›

/-- `LinearOrder` transported along `WithOrderTopology`. -/
instance instLinearOrder {α : Type u} [LinearOrder α] : LinearOrder (WithOrderTopology α) := ‹_›

/-- `DenselyOrdered` transported along `WithOrderTopology`. -/
instance instDenselyOrdered {α : Type u} [Preorder α] [DenselyOrdered α] :
    DenselyOrdered (WithOrderTopology α) := ‹_›

/-- `NoMinOrder` transported along `WithOrderTopology`. -/
instance instNoMinOrder {α : Type u} [Preorder α] [NoMinOrder α] :
    NoMinOrder (WithOrderTopology α) := ‹_›

/-- `NoMaxOrder` transported along `WithOrderTopology`. -/
instance instNoMaxOrder {α : Type u} [Preorder α] [NoMaxOrder α] :
    NoMaxOrder (WithOrderTopology α) := ‹_›

/-- `Inhabited` transported along `WithOrderTopology`. -/
instance instInhabited {α : Type u} [Inhabited α] : Inhabited (WithOrderTopology α) := ‹_›

/-- `Nonempty` transported along `WithOrderTopology`. -/
instance instNonempty {α : Type u} [Nonempty α] : Nonempty (WithOrderTopology α) := ‹_›

/-- `Nontrivial` transported along `WithOrderTopology`. -/
instance instNontrivial {α : Type u} [Nontrivial α] : Nontrivial (WithOrderTopology α) := ‹_›

/-- `Countable` transported along `WithOrderTopology`. -/
instance instCountable {α : Type u} [Countable α] : Countable (WithOrderTopology α) := ‹_›

/-- The intrinsic order topology `Preorder.topology` on `WithOrderTopology α`. -/
instance instTopologicalSpace {α : Type u} [Preorder α] :
    TopologicalSpace (WithOrderTopology α) := Preorder.topology (WithOrderTopology α)

/-- `WithOrderTopology α` carries its intrinsic `OrderTopology`. -/
instance instOrderTopology {α : Type u} [Preorder α] : OrderTopology (WithOrderTopology α) := ⟨rfl⟩

end WithOrderTopology

/-- Canonical order isomorphism from `α` into `OrderTopology.WithOrderTopology α`. -/
@[expose] def toWithOrderTopology {α : Type u} [Preorder α] : α ≃o WithOrderTopology α where
  toFun := id; invFun := id; left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

/-- Canonical order isomorphism from `OrderTopology.WithOrderTopology α` back to `α`. -/
@[expose] def ofWithOrderTopology {α : Type u} [Preorder α] : WithOrderTopology α ≃o α where
  toFun := id; invFun := id; left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

/-- The inverse of `toWithOrderTopology` is `ofWithOrderTopology`. -/
lemma toWithOrderTopology_symm_eq {α : Type u} [Preorder α] :
    (toWithOrderTopology (α := α)).symm = ofWithOrderTopology := rfl

/-- The inverse of `ofWithOrderTopology` is `toWithOrderTopology`. -/
lemma ofWithOrderTopology_symm_eq {α : Type u} [Preorder α] :
    (ofWithOrderTopology (α := α)).symm = toWithOrderTopology := rfl

@[simp, grind =] lemma toWithOrderTopology_ofWithOrderTopology {α : Type u} [Preorder α]
    (x : WithOrderTopology α) : toWithOrderTopology (ofWithOrderTopology x) = x := rfl

@[simp, grind =] lemma ofWithOrderTopology_toWithOrderTopology {α : Type u} [Preorder α] (x : α) :
    ofWithOrderTopology (toWithOrderTopology x) = x := rfl

/-- `OrderTopology.toWithOrderTopology` is bijective. -/
lemma toWithOrderTopology_bijective {α : Type u} [Preorder α] :
    Function.Bijective (toWithOrderTopology (α := α)) := toWithOrderTopology.bijective

/-- `OrderTopology.ofWithOrderTopology` is bijective. -/
lemma ofWithOrderTopology_bijective {α : Type u} [Preorder α] :
    Function.Bijective (ofWithOrderTopology (α := α)) := ofWithOrderTopology.bijective

/-- Preimage of an open lower ray under `OrderTopology.toWithOrderTopology`. -/
lemma preimage_Iio_toWithOrderTopology {α : Type u} [Preorder α] (a : WithOrderTopology α) :
    toWithOrderTopology ⁻¹' Iio a = Iio (ofWithOrderTopology a) := rfl

/-- Preimage of an open upper ray under `OrderTopology.toWithOrderTopology`. -/
lemma preimage_Ioi_toWithOrderTopology {α : Type u} [Preorder α] (a : WithOrderTopology α) :
    toWithOrderTopology ⁻¹' Ioi a = Ioi (ofWithOrderTopology a) := rfl

/-- `OrderTopology.toWithOrderTopology` is continuous iff every open ray `Iio a` and `Ioi a` is
open in `α` (the topology of `α` is finer than the order topology). -/
theorem continuous_toWithOrderTopology_iff {α : Type u} [Preorder α] [TopologicalSpace α] :
    Continuous (toWithOrderTopology (α := α)) ↔
      ∀ a : α, IsOpen (Iio a) ∧ IsOpen (Ioi a) := by
  refine ⟨fun hcont a ↦ ⟨?_, ?_⟩, fun hopen ↦ ?_⟩
  · have ho : IsOpen (Iio (toWithOrderTopology a)) :=
      isOpen_generateFrom_of_mem ⟨toWithOrderTopology a, Or.inr rfl⟩
    exact ho.preimage hcont
  · have ho : IsOpen (Ioi (toWithOrderTopology a)) :=
      isOpen_generateFrom_of_mem ⟨toWithOrderTopology a, Or.inl rfl⟩
    exact ho.preimage hcont
  · rw [continuous_generateFrom_iff]
    rintro s ⟨a, rfl | rfl⟩
    · exact (hopen (ofWithOrderTopology a)).2
    · exact (hopen (ofWithOrderTopology a)).1

/-- If all open rays `Iio a` and `Ioi a` are open in `α`, `toWithOrderTopology` is continuous. -/
theorem continuous_toWithOrderTopology_of_isOpen_rays {α : Type u} [Preorder α]
    [TopologicalSpace α] (hopen : ∀ a : α, IsOpen (Iio a) ∧ IsOpen (Ioi a)) :
    Continuous (toWithOrderTopology (α := α)) :=
  continuous_toWithOrderTopology_iff.mpr hopen

/-- If `α` already carries the order topology, `toWithOrderTopology` is a homeomorphism. -/
@[expose] def homeomorphWithOrderTopology {α : Type u} [Preorder α] [TopologicalSpace α]
    [OrderTopology α] : α ≃ₜ WithOrderTopology α where
  toFun := toWithOrderTopology
  invFun := ofWithOrderTopology
  left_inv := ofWithOrderTopology_toWithOrderTopology
  right_inv := toWithOrderTopology_ofWithOrderTopology
  continuous_toFun := continuous_toWithOrderTopology_of_isOpen_rays fun a ↦
    ⟨by rw [OrderTopology.topology_eq_generate_intervals (α := α)]
        exact isOpen_generateFrom_of_mem ⟨a, Or.inr rfl⟩,
     by rw [OrderTopology.topology_eq_generate_intervals (α := α)]
        exact isOpen_generateFrom_of_mem ⟨a, Or.inl rfl⟩⟩
  continuous_invFun := by
    rw [OrderTopology.topology_eq_generate_intervals (α := α), continuous_generateFrom_iff]
    rintro s ⟨a, rfl | rfl⟩
    · exact isOpen_generateFrom_of_mem ⟨toWithOrderTopology a, Or.inl rfl⟩
    · exact isOpen_generateFrom_of_mem ⟨toWithOrderTopology a, Or.inr rfl⟩

@[simp, grind =] lemma homeomorphWithOrderTopology_apply {α : Type u} [Preorder α]
    [TopologicalSpace α] [OrderTopology α] (x : α) :
    homeomorphWithOrderTopology x = toWithOrderTopology x := rfl

@[simp, grind =] lemma homeomorphWithOrderTopology_symm_apply {α : Type u} [Preorder α]
    [TopologicalSpace α] [OrderTopology α] (x : WithOrderTopology α) :
    homeomorphWithOrderTopology.symm x = ofWithOrderTopology x := rfl

end OrderTopology

/-! ### Generalized ordered spaces and the Lutzer--Čech embedding theorem -/

namespace TopologicalSpace

/-- A linearly ordered space $X$ equipped with a topology is a *generalized ordered space*
(GO space) if every open ray $(-\infty, a)$ and $(a, \infty)$ is open and the topology admits a
basis consisting of order-convex (`Set.OrdConnected`) sets (Lutzer--Nagata characterization). -/
@[expose]
def IsGeneralizedOrderedSpace (X : Type*) [LinearOrder X] [TopologicalSpace X] : Prop :=
  (∀ a : X, IsOpen (Iio a) ∧ IsOpen (Ioi a)) ∧
    ∃ ℬ : Set (Set X), IsTopologicalBasis ℬ ∧ ∀ B ∈ ℬ, B.OrdConnected

/-- Definitional unfolding of `TopologicalSpace.IsGeneralizedOrderedSpace`. -/
lemma isGeneralizedOrderedSpace_def (X : Type*) [LinearOrder X] [TopologicalSpace X] :
    IsGeneralizedOrderedSpace X =
      ((∀ a : X, IsOpen (Iio a) ∧ IsOpen (Ioi a)) ∧
        ∃ ℬ : Set (Set X), IsTopologicalBasis ℬ ∧ ∀ B ∈ ℬ, B.OrdConnected) := rfl

section Basic
variable {X : Type*} [LinearOrder X] [TopologicalSpace X]

/-- Characterization of `TopologicalSpace.IsGeneralizedOrderedSpace`. -/
lemma isGeneralizedOrderedSpace_iff :
    IsGeneralizedOrderedSpace X ↔
      (∀ a : X, IsOpen (Iio a) ∧ IsOpen (Ioi a)) ∧
        ∃ ℬ : Set (Set X), IsTopologicalBasis ℬ ∧ ∀ B ∈ ℬ, B.OrdConnected := Iff.rfl

/-- Every open lower ray $(-\infty, a)$ is open in a generalized ordered space. -/
lemma IsGeneralizedOrderedSpace.isOpen_Iio (hX : IsGeneralizedOrderedSpace X) (a : X) :
    IsOpen (Iio a) := (hX.1 a).1

/-- Every open upper ray $(a, \infty)$ is open in a generalized ordered space. -/
lemma IsGeneralizedOrderedSpace.isOpen_Ioi (hX : IsGeneralizedOrderedSpace X) (a : X) :
    IsOpen (Ioi a) := (hX.1 a).2

/-- Every open interval $(a, b)$ is open in a generalized ordered space. -/
lemma IsGeneralizedOrderedSpace.isOpen_Ioo (hX : IsGeneralizedOrderedSpace X) (a b : X) :
    IsOpen (Ioo a b) := by
  rw [← Ioi_inter_Iio]; exact (hX.isOpen_Ioi a).inter (hX.isOpen_Iio b)

/-- Every open neighborhood of $x$ in a GO space contains an open order-convex neighborhood. -/
theorem IsGeneralizedOrderedSpace.exists_ordConnected_open_mem_subset
    (hX : IsGeneralizedOrderedSpace X) {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ B : Set X, IsOpen B ∧ B.OrdConnected ∧ x ∈ B ∧ B ⊆ U := by
  obtain ⟨ℬ, hℬ, hconv⟩ := hX.2
  obtain ⟨B, hBℬ, hxB, hBU⟩ := hℬ.exists_subset_of_mem_open hx hU
  exact ⟨B, hℬ.isOpen hBℬ, hconv B hBℬ, hxB, hBU⟩

/-- A space is a GO space iff all open rays are open and all open order-convex sets form a basis. -/
theorem isGeneralizedOrderedSpace_iff_isTopologicalBasis_ordConnected :
    IsGeneralizedOrderedSpace X ↔
      (∀ a : X, IsOpen (Iio a) ∧ IsOpen (Ioi a)) ∧
        IsTopologicalBasis {U : Set X | IsOpen U ∧ U.OrdConnected} := by
  refine ⟨fun hX ↦ ⟨hX.1, isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1)
    fun x U hx hU ↦ ?_⟩, fun ⟨hrays, hbasis⟩ ↦ ⟨hrays, _, hbasis, fun _ h ↦ h.2⟩⟩
  obtain ⟨B, hBo, hBc, hxB, hBU⟩ := hX.exists_ordConnected_open_mem_subset hU hx
  exact ⟨B, ⟨hBo, hBc⟩, hxB, hBU⟩

/-- Generalized ordered spaces are hereditary under simultaneous order and topological
embeddings. -/
theorem IsGeneralizedOrderedSpace.of_orderEmbedding_isEmbedding {Y : Type*}
    [LinearOrder Y] [TopologicalSpace Y] (hY : IsGeneralizedOrderedSpace Y)
    (e : X ↪o Y) (he : IsEmbedding e) : IsGeneralizedOrderedSpace X := by
  rw [isGeneralizedOrderedSpace_iff_isTopologicalBasis_ordConnected]
  refine ⟨fun a ↦ ⟨?_, ?_⟩,
    isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) fun x U hx hU ↦ ?_⟩
  · exact (show e ⁻¹' Iio (e a) = Iio a by ext z; exact e.lt_iff_lt) ▸
      (hY.isOpen_Iio (e a)).preimage he.continuous
  · exact (show e ⁻¹' Ioi (e a) = Ioi a by ext z; exact e.lt_iff_lt) ▸
      (hY.isOpen_Ioi (e a)).preimage he.continuous
  · obtain ⟨V, hVo, rfl⟩ := he.isOpen_iff.mp hU
    obtain ⟨B, hBo, hBc, hxB, hBV⟩ := hY.exists_ordConnected_open_mem_subset hVo hx
    refine ⟨e ⁻¹' B, ⟨hBo.preimage he.continuous, ?_⟩, hxB, preimage_mono hBV⟩
    rw [ordConnected_iff]
    exact fun a ha b hb _ c ⟨hac, hcb⟩ ↦ hBc.out ha hb ⟨e.monotone hac, e.monotone hcb⟩

/-- Every subspace of a generalized ordered space is a generalized ordered space. -/
theorem IsGeneralizedOrderedSpace.subtype (hX : IsGeneralizedOrderedSpace X) (S : Set X) :
    IsGeneralizedOrderedSpace ↥S :=
  hX.of_orderEmbedding_isEmbedding (X := ↥S) (OrderEmbedding.subtype (· ∈ S))
    IsEmbedding.subtypeVal

end Basic

/-- Every linearly ordered topological space (`OrderTopology`) is a generalized ordered space. -/
theorem IsGeneralizedOrderedSpace.of_orderTopology (X : Type*) [LinearOrder X]
    [TopologicalSpace X] [OrderTopology X] : IsGeneralizedOrderedSpace X := by
  rw [isGeneralizedOrderedSpace_iff_isTopologicalBasis_ordConnected]
  refine ⟨fun _ ↦ ⟨_root_.isOpen_Iio, _root_.isOpen_Ioi⟩,
    isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) fun x U hx hU ↦ ?_⟩
  have hgen := isTopologicalBasis_of_subbasis
    (s := {s : Set X | ∃ a : X, s = Ioi a ∨ s = Iio a})
    (OrderTopology.topology_eq_generate_intervals (α := X))
  obtain ⟨_, ⟨F, ⟨hFfin, hFsub⟩, rfl⟩, hxW, hWU⟩ := hgen.exists_subset_of_mem_open hx hU
  refine ⟨⋂₀ F, ⟨hFfin.isOpen_sInter fun s hs ↦ ?_, ordConnected_sInter fun s hs ↦ ?_⟩, hxW, hWU⟩
  · rcases hFsub hs with ⟨a, rfl | rfl⟩ <;> [exact _root_.isOpen_Ioi; exact _root_.isOpen_Iio]
  · rcases hFsub hs with ⟨a, rfl | rfl⟩ <;> [exact ordConnected_Ioi; exact ordConnected_Iio]

section LutzerCech

private def lutzerSet (X : Type u) [LinearOrder X] [TopologicalSpace X] : Set (X ×ₗ Fin 3) :=
  {p | (ofLex p).2 = 1 ∨
    ((ofLex p).2 = 0 ∧ IsOpen (Ici (ofLex p).1)) ∨
    ((ofLex p).2 = 2 ∧ IsOpen (Iic (ofLex p).1))}

private def lutzerEmbed (X : Type u) [LinearOrder X] [TopologicalSpace X] :
    X ↪o ↥(lutzerSet X) where
  toFun x := ⟨toLex (x, (1 : Fin 3)), Or.inl rfl⟩
  inj' _ _ h := congrArg (fun p : X ×ₗ Fin 3 ↦ (ofLex p).1) (congrArg Subtype.val h)
  map_rel_iff' {x y} := by
    change toLex (x, (1 : Fin 3)) ≤ toLex (y, (1 : Fin 3)) ↔ x ≤ y
    rw [Prod.Lex.le_iff]; simp [le_iff_lt_or_eq]

private lemma lutzerEmbed_continuous {X : Type u} [LinearOrder X] [TopologicalSpace X]
    (hX : IsGeneralizedOrderedSpace X) :
    @Continuous X ↥(lutzerSet X) _ (Preorder.topology _) (lutzerEmbed X) := by
  let : TopologicalSpace ↥(lutzerSet X) := Preorder.topology _
  rw [continuous_generateFrom_iff]
  rintro s ⟨⟨p, hp⟩, rfl | rfl⟩
  · obtain ⟨a, ⟨val, hval⟩, rfl⟩ : ∃ (a : X) (k : Fin 3), p = toLex (a, k) :=
      ⟨(ofLex p).1, (ofLex p).2, rfl⟩
    match val, hval, hp with
    | 0, _, hp =>
      have hpre : lutzerEmbed X ⁻¹' Ioi ⟨toLex (a, (0 : Fin 3)), hp⟩ = Ici a := by
        ext x; change toLex (a, (0 : Fin 3)) < toLex (x, (1 : Fin 3)) ↔ a ≤ x
        rw [Prod.Lex.lt_iff]; simp [show (0 : Fin 3) < 1 by decide, le_iff_lt_or_eq]
      change IsOpen (lutzerEmbed X ⁻¹' Ioi ⟨toLex (a, (0 : Fin 3)), hp⟩); rw [hpre]
      rcases hp with h | ⟨-, ho⟩ | ⟨h, -⟩
      · exact absurd (show (0 : Fin 3) = 1 from h) (by decide)
      · exact ho
      · exact absurd (show (0 : Fin 3) = 2 from h) (by decide)
    | 1, _, hp =>
      exact (show lutzerEmbed X ⁻¹' Ioi ⟨toLex (a, (1 : Fin 3)), hp⟩ = Ioi a by
        ext x; change toLex (a, (1 : Fin 3)) < toLex (x, (1 : Fin 3)) ↔ a < x
        rw [Prod.Lex.lt_iff]; simp) ▸ hX.isOpen_Ioi a
    | 2, _, hp =>
      exact (show lutzerEmbed X ⁻¹' Ioi ⟨toLex (a, (2 : Fin 3)), hp⟩ = Ioi a by
        ext x; change toLex (a, (2 : Fin 3)) < toLex (x, (1 : Fin 3)) ↔ a < x
        rw [Prod.Lex.lt_iff]; simp [show ¬ ((2 : Fin 3) < 1) by decide]) ▸ hX.isOpen_Ioi a
  · obtain ⟨a, ⟨val, hval⟩, rfl⟩ : ∃ (a : X) (k : Fin 3), p = toLex (a, k) :=
      ⟨(ofLex p).1, (ofLex p).2, rfl⟩
    match val, hval, hp with
    | 0, _, hp =>
      exact (show lutzerEmbed X ⁻¹' Iio ⟨toLex (a, (0 : Fin 3)), hp⟩ = Iio a by
        ext x; change toLex (x, (1 : Fin 3)) < toLex (a, (0 : Fin 3)) ↔ x < a
        rw [Prod.Lex.lt_iff]; simp [show ¬ ((1 : Fin 3) < 0) by decide]) ▸ hX.isOpen_Iio a
    | 1, _, hp =>
      exact (show lutzerEmbed X ⁻¹' Iio ⟨toLex (a, (1 : Fin 3)), hp⟩ = Iio a by
        ext x; change toLex (x, (1 : Fin 3)) < toLex (a, (1 : Fin 3)) ↔ x < a
        rw [Prod.Lex.lt_iff]; simp) ▸ hX.isOpen_Iio a
    | 2, _, hp =>
      have hpre : lutzerEmbed X ⁻¹' Iio ⟨toLex (a, (2 : Fin 3)), hp⟩ = Iic a := by
        ext x; change toLex (x, (1 : Fin 3)) < toLex (a, (2 : Fin 3)) ↔ x ≤ a
        rw [Prod.Lex.lt_iff]; simp [show (1 : Fin 3) < 2 by decide, le_iff_lt_or_eq]
      change IsOpen (lutzerEmbed X ⁻¹' Iio ⟨toLex (a, (2 : Fin 3)), hp⟩); rw [hpre]
      rcases hp with h | ⟨h, -⟩ | ⟨-, ho⟩
      · exact absurd (show (2 : Fin 3) = 1 from h) (by decide)
      · exact absurd (show (2 : Fin 3) = 0 from h) (by decide)
      · exact ho

/-- **Lutzer--Čech Embedding Theorem (forward direction):** every generalized ordered space `X`
embeds simultaneously as an order subobject and topological subspace of a LOTS `L` in the same
universe (`L ⊆ X ×ₗ Fin 3`). -/
theorem IsGeneralizedOrderedSpace.exists_orderEmbedding_isEmbedding {X : Type u}
    [LinearOrder X] [TopologicalSpace X] (hX : IsGeneralizedOrderedSpace X) :
    ∃ (L : Type u) (_ : LinearOrder L) (_ : TopologicalSpace L) (_ : OrderTopology L)
      (e : X ↪o L), IsEmbedding e := by
  let L := ↥(lutzerSet X); let tL : TopologicalSpace L := Preorder.topology L
  have hOT : @OrderTopology L tL _ := ⟨rfl⟩; let e : X ↪o L := lutzerEmbed X
  refine ⟨L, inferInstance, tL, hOT, e, ⟨⟨le_antisymm
    (continuous_iff_le_induced.mp (lutzerEmbed_continuous hX)) ?_⟩, e.injective⟩⟩
  intro U hU; rw [isOpen_induced_iff]; classical
  have hpt : ∀ x : ↥U, ∃ W : Set L, IsOpen W ∧ e x.1 ∈ W ∧ e ⁻¹' W ⊆ U := fun ⟨x, hxU⟩ ↦ by
    obtain ⟨B, hBo, hBc, hxB, hBU⟩ := hX.exists_ordConnected_open_mem_subset hU hxU
    have hL : ∃ WL : Set L, IsOpen WL ∧ e x ∈ WL ∧ ∃ a ∈ B, ∀ y, e y ∈ WL → a ≤ y := by
      by_cases hlt : ∃ a ∈ B, a < x
      · obtain ⟨a, haB, hax⟩ := hlt
        exact ⟨Ioi (e a), _root_.isOpen_Ioi, e.lt_iff_lt.mpr hax, a, haB,
          fun _ hy ↦ (e.lt_iff_lt.mp hy).le⟩
      · have hIci : Ici x = B ∪ Ioi x := Set.ext fun y ↦
          ⟨fun hxy ↦ (eq_or_lt_of_le hxy).elim (fun h ↦ Or.inl (h ▸ hxB)) Or.inr,
            fun hy ↦ hy.elim (fun hyB ↦ le_of_not_gt fun h ↦ hlt ⟨y, hyB, h⟩) le_of_lt⟩
        let pL : L := ⟨toLex (x, (0 : Fin 3)),
          Or.inr (Or.inl ⟨rfl, hIci ▸ hBo.union (hX.isOpen_Ioi x)⟩)⟩
        refine ⟨Ioi pL, _root_.isOpen_Ioi, ?_, x, hxB, fun y hy ↦ ?_⟩
        · change toLex (x, (0 : Fin 3)) < toLex (x, (1 : Fin 3))
          rw [Prod.Lex.lt_iff]; exact Or.inr ⟨rfl, show (0 : Fin 3) < 1 by decide⟩
        · change toLex (x, (0 : Fin 3)) < toLex (y, (1 : Fin 3)) at hy
          rw [Prod.Lex.lt_iff] at hy; exact hy.elim le_of_lt fun h ↦ h.1.le
    have hR : ∃ WR : Set L, IsOpen WR ∧ e x ∈ WR ∧ ∃ b ∈ B, ∀ y, e y ∈ WR → y ≤ b := by
      by_cases hgt : ∃ b ∈ B, x < b
      · obtain ⟨b, hbB, hxb⟩ := hgt
        exact ⟨Iio (e b), _root_.isOpen_Iio, e.lt_iff_lt.mpr hxb, b, hbB,
          fun _ hy ↦ (e.lt_iff_lt.mp hy).le⟩
      · have hIic : Iic x = B ∪ Iio x := Set.ext fun y ↦
          ⟨fun hyx ↦ (eq_or_lt_of_le hyx).elim (fun h ↦ Or.inl (h.symm ▸ hxB)) Or.inr,
            fun hy ↦ hy.elim (fun hyB ↦ le_of_not_gt fun h ↦ hgt ⟨y, hyB, h⟩) le_of_lt⟩
        let pR : L := ⟨toLex (x, (2 : Fin 3)),
          Or.inr (Or.inr ⟨rfl, hIic ▸ hBo.union (hX.isOpen_Iio x)⟩)⟩
        refine ⟨Iio pR, _root_.isOpen_Iio, ?_, x, hxB, fun y hy ↦ ?_⟩
        · change toLex (x, (1 : Fin 3)) < toLex (x, (2 : Fin 3))
          rw [Prod.Lex.lt_iff]; exact Or.inr ⟨rfl, show (1 : Fin 3) < 2 by decide⟩
        · change toLex (y, (1 : Fin 3)) < toLex (x, (2 : Fin 3)) at hy
          rw [Prod.Lex.lt_iff] at hy; exact hy.elim le_of_lt fun h ↦ h.1.le
    obtain ⟨WL, hWLo, hxWL, a, haB, hWLa⟩ := hL
    obtain ⟨WR, hWRo, hxWR, b, hbB, hWRb⟩ := hR
    exact ⟨WL ∩ WR, hWLo.inter hWRo, ⟨hxWL, hxWR⟩,
      fun y ⟨hyL, hyR⟩ ↦ hBU (hBc.out haB hbB ⟨hWLa y hyL, hWRb y hyR⟩)⟩
  choose W hWo hxe hWsub using hpt
  refine ⟨⋃ x : ↥U, W x, isOpen_iUnion hWo, Set.ext fun y ↦ ?_⟩
  simp only [mem_preimage, mem_iUnion]
  exact ⟨fun ⟨x, hy⟩ ↦ hWsub x hy, fun hyU ↦ ⟨⟨y, hyU⟩, hxe ⟨y, hyU⟩⟩⟩

/-- **Lutzer--Čech Characterization of GO Spaces:** a linearly ordered space `X` with a topology
is a GO space iff it embeds simultaneously as an order subobject and topological subspace of a
LOTS `L` in the same universe. -/
theorem isGeneralizedOrderedSpace_iff_exists_orderEmbedding_isEmbedding {X : Type u}
    [LinearOrder X] [TopologicalSpace X] :
    IsGeneralizedOrderedSpace X ↔
      ∃ (L : Type u) (_ : LinearOrder L) (_ : TopologicalSpace L) (_ : OrderTopology L)
        (e : X ↪o L), IsEmbedding e :=
  ⟨fun hX ↦ hX.exists_orderEmbedding_isEmbedding,
    fun ⟨L, _, _, _, e, he⟩ ↦
      (IsGeneralizedOrderedSpace.of_orderTopology L).of_orderEmbedding_isEmbedding e he⟩

end LutzerCech

/-! ### Separation axioms and GO-to-LOTS reduction for functional countability -/

section SeparationAndReduction
variable {X : Type u} [LinearOrder X] [TopologicalSpace X]

/-- Every generalized ordered space is `T5Space`. -/
theorem IsGeneralizedOrderedSpace.t5Space (hX : IsGeneralizedOrderedSpace X) : T5Space X :=
  let ⟨_, _, _, _, _, he⟩ := hX.exists_orderEmbedding_isEmbedding; he.t5Space

/-- Every generalized ordered space is `CompletelyNormalSpace`. -/
theorem IsGeneralizedOrderedSpace.completelyNormalSpace (hX : IsGeneralizedOrderedSpace X) :
    CompletelyNormalSpace X := by have := hX.t5Space; exact inferInstance

/-- Every generalized ordered space is `T4Space`. -/
theorem IsGeneralizedOrderedSpace.t4Space (hX : IsGeneralizedOrderedSpace X) : T4Space X := by
  have := hX.t5Space; exact inferInstance

/-- Every generalized ordered space is `NormalSpace`. -/
theorem IsGeneralizedOrderedSpace.normalSpace (hX : IsGeneralizedOrderedSpace X) :
    NormalSpace X := by have := hX.t5Space; exact inferInstance

/-- Every generalized ordered space is `CompletelyRegularSpace`. -/
theorem IsGeneralizedOrderedSpace.completelyRegularSpace (hX : IsGeneralizedOrderedSpace X) :
    CompletelyRegularSpace X := by have := hX.t5Space; exact inferInstance

/-- Every generalized ordered space is `RegularSpace`. -/
theorem IsGeneralizedOrderedSpace.regularSpace (hX : IsGeneralizedOrderedSpace X) :
    RegularSpace X := by have := hX.t5Space; exact inferInstance

/-- Every generalized ordered space is `T3Space`. -/
theorem IsGeneralizedOrderedSpace.t3Space (hX : IsGeneralizedOrderedSpace X) : T3Space X := by
  have := hX.t5Space; exact inferInstance

/-- Every generalized ordered space is `T2Space`. -/
theorem IsGeneralizedOrderedSpace.t2Space (hX : IsGeneralizedOrderedSpace X) : T2Space X := by
  have := hX.t5Space; exact inferInstance

/-- Every generalized ordered space is `T1Space`. -/
theorem IsGeneralizedOrderedSpace.t1Space (hX : IsGeneralizedOrderedSpace X) : T1Space X := by
  have := hX.t5Space; exact inferInstance

/-- In a GO space `X`, `OrderTopology.toWithOrderTopology` is continuous. -/
theorem IsGeneralizedOrderedSpace.continuous_toWithOrderTopology
    (hX : IsGeneralizedOrderedSpace X) : Continuous (OrderTopology.toWithOrderTopology (α := X)) :=
  OrderTopology.continuous_toWithOrderTopology_of_isOpen_rays hX.1

/-- Functional countability passes from a GO space `X` to `OrderTopology.WithOrderTopology X`. -/
theorem IsGeneralizedOrderedSpace.isFunctionallyCountable_withOrderTopology
    (hX : IsGeneralizedOrderedSpace X) (hfc : IsFunctionallyCountable X) :
    IsFunctionallyCountable (OrderTopology.WithOrderTopology X) :=
  hfc.of_continuous_surjective hX.continuous_toWithOrderTopology
    OrderTopology.toWithOrderTopology.surjective

/-- Functional countability of `(X × X) \ Δ_X` passes from a GO space `X` to the complement of
the diagonal of its underlying LOTS `OrderTopology.WithOrderTopology X`. -/
theorem IsGeneralizedOrderedSpace.isFunctionallyCountable_compl_diagonal_withOrderTopology
    (hX : IsGeneralizedOrderedSpace X) (hfc : IsFunctionallyCountable ↥(diagonal X)ᶜ) :
    IsFunctionallyCountable ↥(diagonal (OrderTopology.WithOrderTopology X))ᶜ := by
  let φ : ↥(diagonal X)ᶜ → ↥(diagonal (OrderTopology.WithOrderTopology X))ᶜ :=
    fun p ↦ ⟨(OrderTopology.toWithOrderTopology p.1.1, OrderTopology.toWithOrderTopology p.1.2),
      fun heq ↦ p.2 (OrderTopology.toWithOrderTopology.injective heq)⟩
  have hcont : Continuous φ := Continuous.subtype_mk
    ((hX.continuous_toWithOrderTopology.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (hX.continuous_toWithOrderTopology.comp (continuous_snd.comp continuous_subtype_val))) _
  have hsurj : Function.Surjective φ := fun ⟨⟨a, b⟩, hab⟩ ↦
    ⟨⟨(OrderTopology.ofWithOrderTopology a, OrderTopology.ofWithOrderTopology b),
      fun h ↦ hab (OrderTopology.ofWithOrderTopology.injective h)⟩, by ext <;> rfl⟩
  exact hfc.of_continuous_surjective hcont hsurj

/-- Every functionally countable GO space satisfies DCCC (`TopologicalSpace.HasDiscreteCCC`). -/
theorem IsGeneralizedOrderedSpace.hasDiscreteCCC (hX : IsGeneralizedOrderedSpace X)
    (hfc : IsFunctionallyCountable X) : HasDiscreteCCC X := by
  have := hX.completelyRegularSpace; exact hfc.hasDiscreteCCC

/-- Every functionally countable GO space has countable extent (`HasCountableExtent`). -/
theorem IsGeneralizedOrderedSpace.hasCountableExtent (hX : IsGeneralizedOrderedSpace X)
    (hfc : IsFunctionallyCountable X) : HasCountableExtent X := by
  have := hX.normalSpace; exact hfc.hasCountableExtent

end SeparationAndReduction
end TopologicalSpace

/-! ### Cantor cut map and condensation obstruction -/

namespace OrderTopology

section CantorCutMap
variable {X : Type*} [LinearOrder X]

/-- Given `Q : Set X` and `i : ↥Q → ℝ`, the *Cantor cut map* sends `x : X` to `0` if `x < q` for
all `q ∈ Q`, and otherwise to `sSup {i q | q ∈ Q ∧ q ≤ x}` (guarded against `sSup ∅`). -/
@[expose] noncomputable def cantorCutMap (Q : Set X) (i : ↥Q → ℝ) (x : X) : ℝ := by
  classical
  exact if ∃ q ∈ Q, q ≤ x then sSup {r : ℝ | ∃ q : ↥Q, q.1 ≤ x ∧ i q = r} else 0

/-- Definitional unfolding of `OrderTopology.cantorCutMap`. -/
lemma cantorCutMap_def (Q : Set X) (i : ↥Q → ℝ) (x : X) :
    cantorCutMap Q i x =
      @ite ℝ (∃ q ∈ Q, q ≤ x) (Classical.propDecidable _)
        (sSup {r : ℝ | ∃ q : ↥Q, q.1 ≤ x ∧ i q = r}) 0 := rfl

/-- Evaluation of `OrderTopology.cantorCutMap` strictly below all elements of `Q`. -/
lemma cantorCutMap_eq_zero_of_forall_lt {Q : Set X} {i : ↥Q → ℝ} {x : X}
    (hx : ∀ q ∈ Q, x < q) : cantorCutMap Q i x = 0 := by
  classical
  have h : ¬ ∃ q ∈ Q, q ≤ x := fun ⟨q, hq, hqx⟩ ↦ (hx q hq).not_ge hqx
  simp [cantorCutMap, h]

/-- Evaluation of `OrderTopology.cantorCutMap` when some element of `Q` lies at or below `x`. -/
lemma cantorCutMap_eq_sSup_of_exists_le {Q : Set X} {i : ↥Q → ℝ} {x : X}
    (hx : ∃ q ∈ Q, q ≤ x) :
    cantorCutMap Q i x = sSup {r : ℝ | ∃ q : ↥Q, q.1 ≤ x ∧ i q = r} := by
  classical
  simp [cantorCutMap, hx]

private lemma bddAbove_cutSet {Q : Set X} {i : ↥Q → ℝ}
    (hi : ∀ q : ↥Q, i q ∈ Icc (0 : ℝ) 1) (x : X) :
    BddAbove {r : ℝ | ∃ q : ↥Q, q.1 ≤ x ∧ i q = r} :=
  ⟨1, by rintro _ ⟨q, -, rfl⟩; exact (hi q).2⟩

/-- When `i` takes values in `[0, 1]`, `cantorCutMap Q i` takes values in `[0, 1]`. -/
theorem cantorCutMap_mem_Icc {Q : Set X} {i : ↥Q → ℝ}
    (hi : ∀ q : ↥Q, i q ∈ Icc (0 : ℝ) 1) (x : X) : cantorCutMap Q i x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : ∃ q ∈ Q, q ≤ x
  · rw [cantorCutMap_eq_sSup_of_exists_le hx]; obtain ⟨q₀, hq₀, hq₀x⟩ := hx
    refine ⟨(hi ⟨q₀, hq₀⟩).1.trans (le_csSup (bddAbove_cutSet hi x) ⟨⟨q₀, hq₀⟩, hq₀x, rfl⟩),
      csSup_le ⟨i ⟨q₀, hq₀⟩, ⟨q₀, hq₀⟩, hq₀x, rfl⟩ ?_⟩
    rintro _ ⟨q, -, rfl⟩; exact (hi q).2
  · rw [cantorCutMap_eq_zero_of_forall_lt fun q hq ↦ lt_of_not_ge fun hqx ↦ hx ⟨q, hq, hqx⟩]
    exact ⟨le_rfl, zero_le_one⟩

/-- When `i` takes values in `[0, 1]`, `cantorCutMap Q i` is monotone. -/
theorem monotone_cantorCutMap {Q : Set X} {i : ↥Q → ℝ}
    (hi : ∀ q : ↥Q, i q ∈ Icc (0 : ℝ) 1) : Monotone (cantorCutMap Q i) := fun x y hxy ↦ by
  by_cases hx : ∃ q ∈ Q, q ≤ x
  · obtain ⟨q₀, hq₀, hq₀x⟩ := hx
    rw [cantorCutMap_eq_sSup_of_exists_le ⟨q₀, hq₀, hq₀x⟩,
      cantorCutMap_eq_sSup_of_exists_le ⟨q₀, hq₀, hq₀x.trans hxy⟩]
    refine csSup_le_csSup (bddAbove_cutSet hi y) ⟨i ⟨q₀, hq₀⟩, ⟨q₀, hq₀⟩, hq₀x, rfl⟩ ?_
    rintro _ ⟨q, hqx, rfl⟩; exact ⟨q, hqx.trans hxy, rfl⟩
  · rw [cantorCutMap_eq_zero_of_forall_lt fun q hq ↦ lt_of_not_ge fun hqx ↦ hx ⟨q, hq, hqx⟩]
    exact (cantorCutMap_mem_Icc hi y).1

/-- Lower bound `i q ≤ cantorCutMap Q i x` whenever `q ∈ Q` satisfies `q ≤ x`. -/
theorem le_cantorCutMap_of_le {Q : Set X} {i : ↥Q → ℝ}
    (hi : ∀ q : ↥Q, i q ∈ Icc (0 : ℝ) 1) {x : X} {q : ↥Q} (hqx : q.1 ≤ x) :
    i q ≤ cantorCutMap Q i x := by
  rw [cantorCutMap_eq_sSup_of_exists_le ⟨q.1, q.2, hqx⟩]
  exact le_csSup (bddAbove_cutSet hi x) ⟨q, hqx, rfl⟩

/-- Upper bound `cantorCutMap Q i x ≤ i q` whenever `i` is monotone and `x ≤ q`. -/
theorem cantorCutMap_le_of_le {Q : Set X} {i : ↥Q → ℝ}
    (himono : Monotone i) (hi : ∀ q : ↥Q, i q ∈ Icc (0 : ℝ) 1)
    {x : X} {q : ↥Q} (hxq : x ≤ q.1) : cantorCutMap Q i x ≤ i q := by
  by_cases hx : ∃ r ∈ Q, r ≤ x
  · rw [cantorCutMap_eq_sSup_of_exists_le hx]; obtain ⟨r₀, hr₀, hr₀x⟩ := hx
    refine csSup_le ⟨i ⟨r₀, hr₀⟩, ⟨r₀, hr₀⟩, hr₀x, rfl⟩ ?_
    rintro _ ⟨r, hrx, rfl⟩; exact himono (hrx.trans hxq)
  · rw [cantorCutMap_eq_zero_of_forall_lt fun r hr ↦ lt_of_not_ge fun hrx ↦ hx ⟨r, hr, hrx⟩]
    exact (hi q).1

/-- On points of `Q`, a monotone `i` taking values in `[0, 1]` agrees with `cantorCutMap Q i`. -/
theorem cantorCutMap_apply_mem {Q : Set X} {i : ↥Q → ℝ}
    (himono : Monotone i) (hi : ∀ q : ↥Q, i q ∈ Icc (0 : ℝ) 1) (q : ↥Q) :
    cantorCutMap Q i q.1 = i q :=
  le_antisymm (cantorCutMap_le_of_le himono hi le_rfl) (le_cantorCutMap_of_le hi le_rfl)

/-- `cantorCutMap Q i` is strictly increasing on any `A ⊆ X` whose distinct points are separated by
pairs `p < q` in `Q`. -/
theorem strictMonoOn_cantorCutMap {Q : Set X} {i : ↥Q → ℝ}
    (hist : StrictMono i) (hi : ∀ q : ↥Q, i q ∈ Icc (0 : ℝ) 1) {A : Set X}
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a < b → ∃ p q : ↥Q, a ≤ p.1 ∧ p < q ∧ q.1 ≤ b) :
    StrictMonoOn (cantorCutMap Q i) A := fun _ ha _ hb hab ↦
  let ⟨_, _, hap, hpq, hqb⟩ := hsep _ ha _ hb hab
  (cantorCutMap_le_of_le hist.monotone hi hap).trans_lt
    ((hist hpq).trans_le (le_cantorCutMap_of_le hi hqb))

/-- Continuity of `cantorCutMap Q i` on any topology making all open rays open, provided `i` is
monotone with values in `[0, 1]` and its range meets every nonempty open subinterval of `(0, 1)`. -/
theorem continuous_cantorCutMap_of_isOpen_rays [TopologicalSpace X]
    (hopen : ∀ a : X, IsOpen (Iio a) ∧ IsOpen (Ioi a))
    {Q : Set X} {i : ↥Q → ℝ} (himono : Monotone i) (hi : ∀ q : ↥Q, i q ∈ Icc (0 : ℝ) 1)
    (hdense : ∀ a b : ℝ, 0 < a → a < b → b < 1 → ∃ q : ↥Q, a < i q ∧ i q < b) :
    Continuous (cantorCutMap Q i) := by
  rw [OrderTopology.topology_eq_generate_intervals (α := ℝ), continuous_generateFrom_iff]
  rintro s ⟨t, rfl | rfl⟩
  · by_cases ht0 : t < 0
    · exact (show cantorCutMap Q i ⁻¹' Ioi t = univ from eq_univ_of_forall fun x ↦
        ht0.trans_le (cantorCutMap_mem_Icc hi x).1) ▸ isOpen_univ
    by_cases ht1 : 1 ≤ t
    · exact (show cantorCutMap Q i ⁻¹' Ioi t = ∅ from eq_empty_of_forall_notMem fun x hx ↦
        (show t < cantorCutMap Q i x from hx).not_ge ((cantorCutMap_mem_Icc hi x).2.trans ht1)) ▸
        isOpen_empty
    have ht_ge : 0 ≤ t := le_of_not_gt ht0
    have heq : cantorCutMap Q i ⁻¹' Ioi t = ⋃ (r : ↥Q) (_ : t < i r), Ioi r.1 := by
      ext x; simp only [mem_preimage, mem_Ioi, mem_iUnion, exists_prop]
      refine ⟨fun htx ↦ ?_, fun ⟨r, htr, hrx⟩ ↦ htr.trans_le (le_cantorCutMap_of_le hi hrx.le)⟩
      have hx : ∃ q ∈ Q, q ≤ x := by_contra fun hnone ↦ by
        have := cantorCutMap_eq_zero_of_forall_lt (i := i)
          fun q hq ↦ lt_of_not_ge fun hqx ↦ hnone ⟨q, hq, hqx⟩
        linarith
      rw [cantorCutMap_eq_sSup_of_exists_le hx] at htx; obtain ⟨q₀, hq₀, hq₀x⟩ := hx
      obtain ⟨_, ⟨q, hqx, rfl⟩, htq⟩ :=
        (lt_csSup_iff (bddAbove_cutSet hi x) ⟨i ⟨q₀, hq₀⟩, ⟨q₀, hq₀⟩, hq₀x, rfl⟩).mp htx
      have hq1 : i q ≤ 1 := (hi q).2
      obtain ⟨r, hlr, hru⟩ := hdense ((2 * t + i q) / 3) ((t + 2 * i q) / 3)
        (by linarith) (by linarith) (by linarith)
      exact ⟨r, by linarith, lt_of_lt_of_le
        (show r.1 < q.1 from lt_of_not_ge fun hqr ↦ by linarith [himono hqr]) hqx⟩
    rw [heq]; exact isOpen_iUnion fun r ↦ isOpen_iUnion fun _ ↦ (hopen r.1).2
  · by_cases ht0 : t ≤ 0
    · exact (show cantorCutMap Q i ⁻¹' Iio t = ∅ from eq_empty_of_forall_notMem fun x hx ↦
        (show cantorCutMap Q i x < t from hx).not_ge (ht0.trans (cantorCutMap_mem_Icc hi x).1)) ▸
        isOpen_empty
    by_cases ht1 : 1 < t
    · exact (show cantorCutMap Q i ⁻¹' Iio t = univ from eq_univ_of_forall fun x ↦
        (cantorCutMap_mem_Icc hi x).2.trans_lt ht1) ▸ isOpen_univ
    have ht_le : t ≤ 1 := le_of_not_gt ht1
    have heq : cantorCutMap Q i ⁻¹' Iio t = ⋃ (r : ↥Q) (_ : i r < t), Iio r.1 := by
      ext x; simp only [mem_preimage, mem_Iio, mem_iUnion, exists_prop]
      refine ⟨fun hxt ↦ ?_,
        fun ⟨r, hrt, hxr⟩ ↦ (cantorCutMap_le_of_le himono hi hxr.le).trans_lt hrt⟩
      have hf0 : 0 ≤ cantorCutMap Q i x := (cantorCutMap_mem_Icc hi x).1
      obtain ⟨r, hlr, hru⟩ := hdense ((2 * cantorCutMap Q i x + t) / 3)
        ((cantorCutMap Q i x + 2 * t) / 3) (by linarith) (by linarith) (by linarith)
      exact ⟨r, by linarith, lt_of_not_ge fun hrx ↦ by linarith [le_cantorCutMap_of_le hi hrx]⟩
    rw [heq]; exact isOpen_iUnion fun r ↦ isOpen_iUnion fun _ ↦ (hopen r.1).1

/-- Continuity of `OrderTopology.cantorCutMap Q i` on a LOTS (`OrderTopology`). -/
theorem continuous_cantorCutMap [TopologicalSpace X] [OrderTopology X]
    {Q : Set X} {i : ↥Q → ℝ} (himono : Monotone i) (hi : ∀ q : ↥Q, i q ∈ Icc (0 : ℝ) 1)
    (hdense : ∀ a b : ℝ, 0 < a → a < b → b < 1 → ∃ q : ↥Q, a < i q ∧ i q < b) :
    Continuous (cantorCutMap Q i) :=
  continuous_cantorCutMap_of_isOpen_rays (fun _ ↦ ⟨isOpen_Iio, isOpen_Ioi⟩) himono hi hdense

/-- Continuity of `OrderTopology.cantorCutMap Q i` on a generalized ordered space. -/
theorem continuous_cantorCutMap_of_isGeneralizedOrderedSpace [TopologicalSpace X]
    (hX : IsGeneralizedOrderedSpace X) {Q : Set X} {i : ↥Q → ℝ} (himono : Monotone i)
    (hi : ∀ q : ↥Q, i q ∈ Icc (0 : ℝ) 1)
    (hdense : ∀ a b : ℝ, 0 < a → a < b → b < 1 → ∃ q : ↥Q, a < i q ∧ i q < b) :
    Continuous (cantorCutMap Q i) :=
  continuous_cantorCutMap_of_isOpen_rays hX.1 himono hi hdense

end CantorCutMap

section Condensation

private lemma countable_left_gaps (S : Set ℝ) :
    {a ∈ S | ∃ b ∈ S, a < b ∧ S ∩ Ioo a b = ∅}.Countable := by
  classical
  let G := {a ∈ S | ∃ b ∈ S, a < b ∧ S ∩ Ioo a b = ∅}
  have hrat : ∀ a : ↥G, ∃ q : ℚ, a.1 < (q : ℝ) ∧
      ∃ b ∈ S, (q : ℝ) < b ∧ S ∩ Ioo a.1 b = ∅ := by
    rintro ⟨a, -, b, hbS, hab, hemp⟩; obtain ⟨q, haq, hqb⟩ := exists_rat_btwn hab
    exact ⟨q, haq, b, hbS, hqb, hemp⟩
  choose q hq_gt b _ hq_lt hemp using hrat
  have hinj : Function.Injective q := fun a₁ a₂ heq ↦ by_contra fun hne ↦ by
    have hlt : ∀ x y : ↥G, x.1 < y.1 → (q x : ℝ) < (q y : ℝ) := fun x y hxy ↦
      ((hq_lt x).trans_le (le_of_not_gt fun h ↦
        eq_empty_iff_forall_notMem.mp (hemp x) y.1 ⟨y.2.1, hxy, h⟩)).trans (hq_gt y)
    rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with h | h
    · exact lt_irrefl _ (by have := hlt a₁ a₂ h; rwa [heq] at this)
    · exact lt_irrefl _ (by have := hlt a₂ a₁ h; rwa [heq] at this)
  exact countable_coe_iff.mp hinj.countable

private lemma countable_right_gaps (S : Set ℝ) :
    {b ∈ S | ∃ a ∈ S, a < b ∧ S ∩ Ioo a b = ∅}.Countable := by
  have himg : {b ∈ S | ∃ a ∈ S, a < b ∧ S ∩ Ioo a b = ∅} =
      Neg.neg '' {a ∈ Neg.neg '' S | ∃ b ∈ Neg.neg '' S, a < b ∧
        (Neg.neg '' S) ∩ Ioo a b = ∅} := by
    ext b; constructor
    · rintro ⟨hbS, a, haS, hab, hemp⟩
      refine ⟨-b, ⟨⟨b, hbS, rfl⟩, -a, ⟨a, haS, rfl⟩, neg_lt_neg hab,
        eq_empty_of_forall_notMem ?_⟩, neg_neg b⟩
      rintro _ ⟨⟨y, hyS, rfl⟩, h1, h2⟩
      exact eq_empty_iff_forall_notMem.mp hemp y ⟨hyS, neg_lt_neg_iff.mp h2, neg_lt_neg_iff.mp h1⟩
    · rintro ⟨_, ⟨⟨b', hb'S, rfl⟩, _, ⟨a', ha'S, rfl⟩, hab, hemp⟩, rfl⟩; rw [neg_neg]
      refine ⟨hb'S, a', ha'S, neg_lt_neg_iff.mp hab, eq_empty_of_forall_notMem ?_⟩
      rintro y ⟨hyS, h1, h2⟩
      exact eq_empty_iff_forall_notMem.mp hemp (-y) ⟨⟨y, hyS, rfl⟩, neg_lt_neg h2, neg_lt_neg h1⟩
  rw [himg]; exact (countable_left_gaps (Neg.neg '' S)).image _

private lemma uncountable_diff_of_countable {α : Type*} {A B : Set α}
    (hA : ¬ A.Countable) (hB : B.Countable) : ¬ (A \ B).Countable := fun hcnt ↦
  hA ((hcnt.union hB).mono fun x hx ↦ by
    by_cases hxB : x ∈ B <;> [exact Or.inr hxB; exact Or.inl ⟨hx, hxB⟩])

/-- **Condensation lemma in $\mathbb{R}$:** every uncountable $Z \subseteq \mathbb{R}$ contains an
uncountable $Z_2 \subseteq Z$ and a nonempty countable $D \subseteq Z_2$ without endpoints such
that between any $a < b$ in $Z_2$ there exist $p, q \in D$ with $a < p < q < b$. -/
theorem exists_dense_countable_subset_of_uncountable_real {Z : Set ℝ} (hZ : ¬ Z.Countable) :
    ∃ Z₂ D : Set ℝ, Z₂ ⊆ Z ∧ ¬ Z₂.Countable ∧ D ⊆ Z₂ ∧ D.Countable ∧ D.Nonempty ∧
      (∀ d ∈ D, ∃ d' ∈ D, d' < d) ∧ (∀ d ∈ D, ∃ d' ∈ D, d < d') ∧
      ∀ a ∈ Z₂, ∀ b ∈ Z₂, a < b → ∃ p ∈ D, ∃ q ∈ D, a < p ∧ p < q ∧ q < b := by
  classical
  let Irat : Set (ℚ × ℚ) := {p | p.1 < p.2 ∧ (Z ∩ Ioo (p.1 : ℝ) (p.2 : ℝ)).Countable}
  let Z₀ : Set ℝ := ⋃ p ∈ Irat, Z ∩ Ioo (p.1 : ℝ) (p.2 : ℝ)
  have hZ₀_cnt : Z₀.Countable := (to_countable Irat).biUnion fun _ hp ↦ hp.2
  let Z' : Set ℝ := Z \ Z₀
  have hZ'_unc : ¬ Z'.Countable := uncountable_diff_of_countable hZ hZ₀_cnt
  have hZ'_cond : ∀ a b : ℝ, (Z' ∩ Ioo a b).Nonempty → ¬ (Z' ∩ Ioo a b).Countable := by
    rintro a b ⟨z, ⟨hzZ, hz0⟩, haz, hzb⟩ hcnt
    obtain ⟨q₁, hq₁a, hq₁z⟩ := exists_rat_btwn haz; obtain ⟨q₂, hq₂z, hq₂b⟩ := exists_rat_btwn hzb
    have hp : (q₁, q₂) ∈ Irat := ⟨by exact_mod_cast hq₁z.trans hq₂z,
      (hcnt.union hZ₀_cnt).mono fun w ⟨hwZ, h1, h2⟩ ↦ by
        by_cases h0 : w ∈ Z₀ <;>
          [exact Or.inr h0; exact Or.inl ⟨⟨hwZ, h0⟩, hq₁a.trans h1, h2.trans hq₂b⟩]⟩
    exact hz0 (mem_biUnion hp ⟨hzZ, hq₁z, hq₂z⟩)
  let Lgap := {a ∈ Z' | ∃ b ∈ Z', a < b ∧ Z' ∩ Ioo a b = ∅}
  let Rgap := {b ∈ Z' | ∃ a ∈ Z', a < b ∧ Z' ∩ Ioo a b = ∅}
  let Emin : Set ℝ := {z ∈ Z' | ∀ w ∈ Z', z ≤ w}
  let Emax : Set ℝ := {z ∈ Z' | ∀ w ∈ Z', w ≤ z}
  let B := (Lgap ∪ Rgap) ∪ (Emin ∪ Emax)
  have hB_cnt : B.Countable :=
    ((countable_left_gaps Z').union (countable_right_gaps Z')).union
      ((show Emin.Subsingleton from fun _ hx _ hy ↦
          le_antisymm (hx.2 _ hy.1) (hy.2 _ hx.1)).countable.union
        (show Emax.Subsingleton from fun _ hx _ hy ↦
          le_antisymm (hy.2 _ hx.1) (hx.2 _ hy.1)).countable)
  let Z₂ : Set ℝ := Z' \ B
  have hZ₂_unc : ¬ Z₂.Countable := uncountable_diff_of_countable hZ'_unc hB_cnt
  have hZ₂_gap : ∀ a b : ℝ, (Z' ∩ Ioo a b).Nonempty → (Z₂ ∩ Ioo a b).Nonempty := fun a b hne ↦ by
    have hunc := uncountable_diff_of_countable (hZ'_cond a b hne) hB_cnt
    obtain ⟨u, ⟨huZ', huI⟩, huB⟩ : ((Z' ∩ Ioo a b) \ B).Nonempty :=
      nonempty_iff_ne_empty.mpr fun h ↦ hunc (h ▸ countable_empty)
    exact ⟨u, ⟨huZ', huB⟩, huI⟩
  have hZ₂_between : ∀ a ∈ Z₂, ∀ b ∈ Z₂, a < b → (Z₂ ∩ Ioo a b).Nonempty := fun a ha b hb hab ↦
    hZ₂_gap a b <| nonempty_iff_ne_empty.mpr fun h ↦ ha.2 (Or.inl (Or.inl ⟨ha.1, b, hb.1, hab, h⟩))
  have hZ₂_nomin : ∀ z ∈ Z₂, ∃ u ∈ Z₂, u < z := fun z hz ↦ by
    have hnot : ¬ ∀ w ∈ Z', z ≤ w := fun h ↦ hz.2 (Or.inr (Or.inl ⟨hz.1, h⟩))
    push Not at hnot; obtain ⟨w, hwZ', hwz⟩ := hnot
    obtain ⟨u, huZ₂, -, huz⟩ := hZ₂_gap w z <| nonempty_iff_ne_empty.mpr fun h ↦
      hz.2 (Or.inl (Or.inr ⟨hz.1, w, hwZ', hwz, h⟩))
    exact ⟨u, huZ₂, huz⟩
  have hZ₂_nomax : ∀ z ∈ Z₂, ∃ v ∈ Z₂, z < v := fun z hz ↦ by
    have hnot : ¬ ∀ w ∈ Z', w ≤ z := fun h ↦ hz.2 (Or.inr (Or.inr ⟨hz.1, h⟩))
    push Not at hnot; obtain ⟨w, hwZ', hzw⟩ := hnot
    obtain ⟨v, hvZ₂, hzv, -⟩ := hZ₂_gap z w <| nonempty_iff_ne_empty.mpr fun h ↦
      hz.2 (Or.inl (Or.inl ⟨hz.1, w, hwZ', hzw, h⟩))
    exact ⟨v, hvZ₂, hzv⟩
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense ↥Z₂
  let D : Set ℝ := Subtype.val '' D₀
  have hD_sub : D ⊆ Z₂ := by rintro _ ⟨d, -, rfl⟩; exact d.2
  have hD_btwn : ∀ a ∈ Z₂, ∀ b ∈ Z₂, a < b → ∃ d ∈ D, a < d ∧ d < b := fun a ha b hb hab ↦ by
    obtain ⟨c, hcZ₂, hac, hcb⟩ := hZ₂_between a ha b hb hab
    obtain ⟨d, hdI, hdD⟩ := hD₀_dense.inter_open_nonempty
      (Subtype.val ⁻¹' Ioo a b) (isOpen_Ioo.preimage continuous_subtype_val) ⟨⟨c, hcZ₂⟩, hac, hcb⟩
    exact ⟨d.1, ⟨d, hdD, rfl⟩, hdI.1, hdI.2⟩
  obtain ⟨z₀, hz₀⟩ : Z₂.Nonempty := nonempty_iff_ne_empty.mpr fun h ↦ hZ₂_unc (h ▸ countable_empty)
  obtain ⟨z₁, hz₁, hz₀₁⟩ := hZ₂_nomax z₀ hz₀; obtain ⟨d₀, hd₀, -, -⟩ := hD_btwn z₀ hz₀ z₁ hz₁ hz₀₁
  refine ⟨Z₂, D, fun _ hz ↦ hz.1.1, hZ₂_unc, hD_sub, hD₀_cnt.image _, ⟨d₀, hd₀⟩, ?_, ?_, ?_⟩
  · intro d hd; obtain ⟨u, hu, hud⟩ := hZ₂_nomin d (hD_sub hd)
    obtain ⟨d', hd', -, hdd⟩ := hD_btwn u hu d (hD_sub hd) hud; exact ⟨d', hd', hdd⟩
  · intro d hd; obtain ⟨v, hv, hdv⟩ := hZ₂_nomax d (hD_sub hd)
    obtain ⟨d', hd', hdd, -⟩ := hD_btwn d (hD_sub hd) v hv hdv; exact ⟨d', hd', hdd⟩
  · intro a ha b hb hab; obtain ⟨p, hpD, hap, hpb⟩ := hD_btwn a ha b hb hab
    obtain ⟨q, hqD, hpq, hqb⟩ := hD_btwn p (hD_sub hpD) b hb hpb
    exact ⟨p, hpD, q, hqD, hap, hpq, hqb⟩

private lemma exists_iso_ratIoo {α : Type*} [LinearOrder α] [Countable α] [Nonempty α]
    [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] :
    Nonempty (α ≃o ↥(Ioo (0 : ℚ) 1)) := by
  have : Nonempty ↥(Ioo (0 : ℚ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have : DenselyOrdered ↥(Ioo (0 : ℚ) 1) := ⟨fun a b hab ↦
    ⟨⟨(a.1 + b.1) / 2, by linarith [a.2.1, b.2.1], by linarith [a.2.2, b.2.2]⟩,
      by change a.1 < _; linarith [show a.1 < b.1 from hab],
      by change _ < b.1; linarith [show a.1 < b.1 from hab]⟩⟩
  have : NoMinOrder ↥(Ioo (0 : ℚ) 1) := ⟨fun a ↦
    ⟨⟨a.1 / 2, by linarith [a.2.1], by linarith [a.2.1, a.2.2]⟩,
      by change _ < a.1; linarith [a.2.1]⟩⟩
  have : NoMaxOrder ↥(Ioo (0 : ℚ) 1) := ⟨fun a ↦
    ⟨⟨(a.1 + 1) / 2, by linarith [a.2.1], by linarith [a.2.2]⟩,
      by change a.1 < _; linarith [a.2.2]⟩⟩
  exact Order.iso_of_countable_dense α ↥(Ioo (0 : ℚ) 1)

private lemma isEmpty_orderEmbedding_real_of_isOpen_rays {X : Type*} [LinearOrder X]
    [TopologicalSpace X] (hopen : ∀ a : X, IsOpen (Iio a) ∧ IsOpen (Ioi a))
    (hfc : IsFunctionallyCountable X) {Y : Set X} (hY : ¬ Y.Countable) :
    IsEmpty (↥Y ↪o ℝ) := ⟨fun e ↦ by
  classical
  have hZ_unc : ¬ (range e).Countable := fun hcnt ↦ by
    have : Countable ↥(range e) := hcnt.to_subtype
    exact hY (countable_coe_iff.mp (Function.Injective.countable
      (f := fun y : ↥Y ↦ (⟨e y, mem_range_self y⟩ : ↥(range e)))
      fun _ _ h ↦ e.injective (congrArg Subtype.val h)))
  obtain ⟨Z₂, D, hZ₂_sub, hZ₂_unc, hD_sub, hD_cnt, hD_ne, hD_nomin, hD_nomax, hD_sep⟩ :=
    exists_dense_countable_subset_of_uncountable_real hZ_unc
  let A : Set X := Subtype.val '' (e ⁻¹' Z₂); let Q : Set X := Subtype.val '' (e ⁻¹' D)
  have hA_unc : ¬ A.Countable := fun hcnt ↦ hZ₂_unc <| by
    have : Countable ↥A := hcnt.to_subtype
    have hpre_cnt : (e ⁻¹' Z₂ : Set ↥Y).Countable := countable_coe_iff.mp <|
      Function.Injective.countable (f := fun y : ↥(e ⁻¹' Z₂) ↦ (⟨y.1.1, y.1, y.2, rfl⟩ : ↥A))
        fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↥A → X) h))
    exact (image_preimage_eq_iff.mpr hZ₂_sub) ▸ hpre_cnt.image e
  have hmem_e : ∀ q : ↥Q, ∃ y : ↥Y, y.1 = q.1 ∧ e y ∈ D := fun ⟨_, y, hyD, rfl⟩ ↦ ⟨y, rfl, hyD⟩
  have hinv_e : ∀ d : ↥D, ∃ y : ↥Y, e y = d.1 := fun d ↦ (hD_sub.trans hZ₂_sub) d.2
  let hQ_iso : ↥Q ≃o ↥D :=
    { toFun := fun q ↦ ⟨e (Classical.choose (hmem_e q)), (Classical.choose_spec (hmem_e q)).2⟩
      invFun := fun d ↦ ⟨(Classical.choose (hinv_e d)).1, Classical.choose (hinv_e d),
        show e (Classical.choose (hinv_e d)) ∈ D by
          rw [Classical.choose_spec (hinv_e d)]; exact d.2, rfl⟩
      left_inv := fun q ↦ Subtype.ext <|
        congrArg Subtype.val (e.injective (Classical.choose_spec (hinv_e _))) |>.trans
          (Classical.choose_spec (hmem_e q)).1
      right_inv := fun d ↦ Subtype.ext <| by
        have h1 := Classical.choose_spec (hinv_e d)
        let q0 : ↥Q := ⟨(Classical.choose (hinv_e d)).1, Classical.choose (hinv_e d),
          show e (Classical.choose (hinv_e d)) ∈ D by rw [h1]; exact d.2, rfl⟩
        exact (congrArg e (Subtype.ext (Classical.choose_spec (hmem_e q0)).1)).trans h1
      map_rel_iff' := fun {q₁ q₂} ↦ by
        change e (Classical.choose (hmem_e q₁)) ≤ e (Classical.choose (hmem_e q₂)) ↔ q₁.1 ≤ q₂.1
        rw [e.le_iff_le]
        change (Classical.choose (hmem_e q₁)).1 ≤ (Classical.choose (hmem_e q₂)).1 ↔ q₁.1 ≤ q₂.1
        rw [(Classical.choose_spec (hmem_e q₁)).1, (Classical.choose_spec (hmem_e q₂)).1] }
  have : Countable ↥Q := by have := hD_cnt.to_subtype; exact hQ_iso.injective.countable
  have : Nonempty ↥Q := let ⟨d, hd⟩ := hD_ne; ⟨hQ_iso.symm ⟨d, hd⟩⟩
  have : DenselyOrdered ↥Q := ⟨fun q₁ q₂ hq ↦ by
    obtain ⟨p, hpD, _, _, hap, hpq, hqb⟩ := hD_sep (hQ_iso q₁).1 (hD_sub (hQ_iso q₁).2)
      (hQ_iso q₂).1 (hD_sub (hQ_iso q₂).2) (hQ_iso.strictMono hq)
    exact ⟨hQ_iso.symm ⟨p, hpD⟩, by rw [← hQ_iso.lt_iff_lt, hQ_iso.apply_symm_apply]; exact hap,
      by rw [← hQ_iso.lt_iff_lt, hQ_iso.apply_symm_apply]; exact hpq.trans hqb⟩⟩
  have : NoMinOrder ↥Q := ⟨fun q ↦ let ⟨d', hd', hlt⟩ := hD_nomin _ (hQ_iso q).2
    ⟨hQ_iso.symm ⟨d', hd'⟩, by rw [← hQ_iso.lt_iff_lt, hQ_iso.apply_symm_apply]; exact hlt⟩⟩
  have : NoMaxOrder ↥Q := ⟨fun q ↦ let ⟨d', hd', hlt⟩ := hD_nomax _ (hQ_iso q).2
    ⟨hQ_iso.symm ⟨d', hd'⟩, by rw [← hQ_iso.lt_iff_lt, hQ_iso.apply_symm_apply]; exact hlt⟩⟩
  obtain ⟨φ⟩ := exists_iso_ratIoo (α := ↥Q)
  let i : ↥Q → ℝ := fun q ↦ ((φ q).1 : ℝ)
  have hi_strict : StrictMono i := fun _ _ hq ↦ by
    dsimp only [i]; exact_mod_cast (φ.strictMono hq : (φ _).1 < (φ _).1)
  have hi_mem : ∀ q : ↥Q, i q ∈ Icc (0 : ℝ) 1 := fun q ↦ by
    dsimp only [i]; exact ⟨by exact_mod_cast (φ q).2.1.le, by exact_mod_cast (φ q).2.2.le⟩
  have hi_dense : ∀ a b : ℝ, 0 < a → a < b → b < 1 → ∃ q : ↥Q, a < i q ∧ i q < b :=
    fun a b ha hab hb ↦ let ⟨r, har, hrb⟩ := exists_rat_btwn hab
      ⟨φ.symm ⟨r, by exact_mod_cast ha.trans har, by exact_mod_cast hrb.trans hb⟩,
        by simpa [i] using har, by simpa [i] using hrb⟩
  have hf_cont : Continuous (cantorCutMap Q i) :=
    continuous_cantorCutMap_of_isOpen_rays hopen hi_strict.monotone hi_mem hi_dense
  have hf_strict : StrictMonoOn (cantorCutMap Q i) A := by
    refine strictMonoOn_cantorCutMap hi_strict hi_mem ?_
    rintro _ ⟨ya, hyaZ₂, rfl⟩ _ ⟨yb, hybZ₂, rfl⟩ hab
    obtain ⟨p, hpD, q, hqD, hap, hpq, hqb⟩ := hD_sep (e ya) hyaZ₂ (e yb) hybZ₂ (e.strictMono hab)
    obtain ⟨yp, hyp⟩ := (hD_sub.trans hZ₂_sub) hpD; obtain ⟨yq, hyq⟩ := (hD_sub.trans hZ₂_sub) hqD
    refine ⟨⟨yp.1, yp, show e yp ∈ D by rw [hyp]; exact hpD, rfl⟩,
      ⟨yq.1, yq, show e yq ∈ D by rw [hyq]; exact hqD, rfl⟩,
      (e.lt_iff_lt.mp (hyp ▸ hap)).le, ?_, (e.lt_iff_lt.mp (hyq ▸ hqb)).le⟩
    change yp.1 < yq.1; exact e.lt_iff_lt.mp (hyp ▸ hyq ▸ hpq)
  have : Countable ↥(cantorCutMap Q i '' A) := (hfc.countable_image hf_cont A).to_subtype
  exact hA_unc (countable_coe_iff.mp <| Function.Injective.countable
    (f := fun a : ↥A ↦ (⟨cantorCutMap Q i a.1, a.1, a.2, rfl⟩ : ↥(cantorCutMap Q i '' A)))
    fun a₁ a₂ h ↦ Subtype.ext (hf_strict.injOn a₁.2 a₂.2 (congrArg Subtype.val h)))⟩

end Condensation
end OrderTopology

/-! ### Absence of uncountable real order embeddings and Tkachuk--Wilson theorem -/

namespace TopologicalSpace

section NoRealEmbeddings
variable {X : Type*} [LinearOrder X] [TopologicalSpace X]

/-- No uncountable subset `Y ⊆ X` of a functionally countable GO space embeds into $\mathbb{R}$. -/
theorem IsFunctionallyCountable.isEmpty_orderEmbedding_real_of_not_countable
    (hgo : IsGeneralizedOrderedSpace X) (hfc : IsFunctionallyCountable X)
    {Y : Set X} (hY : ¬ Y.Countable) : IsEmpty (↥Y ↪o ℝ) :=
  OrderTopology.isEmpty_orderEmbedding_real_of_isOpen_rays hgo.1 hfc hY

/-- Equivalently, no uncountable subset `Z ⊆ ℝ` order-embeds into a functionally countable GO
space `X`. -/
theorem IsFunctionallyCountable.isEmpty_orderEmbedding_from_real_of_not_countable
    (hgo : IsGeneralizedOrderedSpace X) (hfc : IsFunctionallyCountable X)
    {Z : Set ℝ} (hZ : ¬ Z.Countable) : IsEmpty (↥Z ↪o X) := ⟨fun f ↦ by
  classical
  let Y : Set X := range f
  have hY_unc : ¬ Y.Countable := fun hcnt ↦ by
    have : Countable ↥Y := hcnt.to_subtype
    exact hZ (countable_coe_iff.mp <| Function.Injective.countable
      (f := fun z : ↥Z ↦ (⟨f z, mem_range_self z⟩ : ↥Y))
      fun _ _ h ↦ f.injective (congrArg Subtype.val h))
  let g : ↥Y → ℝ := fun y ↦ (Classical.choose y.2).1
  have hg_strict : StrictMono g := fun y₁ y₂ hlt ↦
    f.lt_iff_lt.mp (by rw [Classical.choose_spec y₁.2, Classical.choose_spec y₂.2]; exact hlt)
  exact (hfc.isEmpty_orderEmbedding_real_of_not_countable hgo hY_unc).false
    (OrderEmbedding.ofStrictMono g hg_strict)⟩

end NoRealEmbeddings

private lemma countable_of_no_strict_triple {α : Type*} [LinearOrder α] {F : Set α}
    (h : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, a < b → b < c → False) : F.Countable := by
  have htri : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, x = y ∨ x = z ∨ y = z := fun x hx y hy z hz ↦ by
    by_contra hne; push Not at hne; rcases hne with ⟨hxy, hxz, hyz⟩
    rcases lt_or_gt_of_ne hxy with hxy' | hyx'
    · rcases lt_or_gt_of_ne hyz with hyz' | hzy'
      · exact h x hx y hy z hz hxy' hyz'
      · rcases lt_or_gt_of_ne hxz with hxz' | hzx' <;>
          [exact h x hx z hz y hy hxz' hzy'; exact h z hz x hx y hy hzx' hxy']
    · rcases lt_or_gt_of_ne hxz with hxz' | hzx'
      · exact h y hy x hx z hz hyx' hxz'
      · rcases lt_or_gt_of_ne hyz with hyz' | hzy' <;>
          [exact h y hy z hz x hx hyz' hzx'; exact h z hz y hy x hx hzy' hyx']
  rcases F.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact countable_empty
  rcases (F \ {x₀}).eq_empty_or_nonempty with h2 | ⟨x₁, hx₁F, hx₁ne⟩
  · exact (countable_singleton x₀).mono fun z hz ↦ by_contra fun hne' ↦
      eq_empty_iff_forall_notMem.mp h2 z ⟨hz, hne'⟩
  · exact ((finite_singleton x₀).union (finite_singleton x₁)).countable.mono fun z hz ↦ by
      rcases htri x₀ hx₀ x₁ hx₁F z hz with h01 | h0z | h1z
      · exact absurd h01.symm hx₁ne
      · exact Or.inl h0z.symm
      · exact Or.inr h1z.symm

/-- **Tkachuk--Wilson Theorem:** in a functionally countable generalized ordered space `X`, the
closure of every countable subset `D ⊆ X` is countable. -/
theorem IsGeneralizedOrderedSpace.countable_closure_of_countable {X : Type*} [LinearOrder X]
    [TopologicalSpace X] (hgo : IsGeneralizedOrderedSpace X) (hfc : IsFunctionallyCountable X)
    {D : Set X} (hD : D.Countable) : (closure D).Countable := by
  classical
  rcases D.eq_empty_or_nonempty with rfl | hDne
  · simp
  obtain ⟨d, hd⟩ := hD.exists_eq_range hDne
  let term : X → ℕ → ℝ := fun x n ↦ if d n < x then (2 : ℝ)⁻¹ ^ n else 0
  have hgeom : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hsum : ∀ x : X, Summable (term x) := fun x ↦ hgeom.of_nonneg_of_le
    (fun n ↦ by dsimp only [term]; split_ifs <;> positivity)
    (fun n ↦ by dsimp only [term]; split_ifs <;> [exact le_rfl; positivity])
  let ψ : X → ℝ := fun x ↦ ∑' n : ℕ, term x n
  have hψ_mono : Monotone ψ := fun x y hxy ↦ (hsum x).tsum_le_tsum (fun n ↦ by
    dsimp only [term]; split_ifs with hx hy
    · exact le_rfl
    · exact absurd (hx.trans_le hxy) hy
    · positivity
    · exact le_rfl) (hsum y)
  have hψ_lt_of_triple : ∀ {x y z : X}, x < y → y < z → y ∈ closure D → ψ x < ψ z :=
    fun {x y z} hxy hyz hycl ↦ by
      obtain ⟨_, ⟨hwx, hwz⟩, hwD⟩ :=
        mem_closure_iff.mp hycl (Ioo x z) (hgo.isOpen_Ioo x z) ⟨hxy, hyz⟩
      rw [hd] at hwD; obtain ⟨k, rfl⟩ := hwD
      refine (hsum x).tsum_lt_tsum (i := k) (fun n ↦ by
        dsimp only [term]; split_ifs with hx hz
        · exact le_rfl
        · exact absurd (hx.trans (hxy.trans hyz)) hz
        · positivity
        · exact le_rfl) ?_ (hsum z)
      dsimp only [term]; rw [ite_eq_right hwx.not_gt, ite_eq_left hwz]; positivity
  have hfiber_cnt : ∀ r : ℝ, {x ∈ closure D | ψ x = r}.Countable := fun r ↦
    countable_of_no_strict_triple fun _ ha _ hb _ hc hab hbc ↦
      (hψ_lt_of_triple hab hbc hb.1).ne (ha.2.trans hc.2.symm)
  by_contra hunc
  let R : Set ℝ := ψ '' closure D
  have hR_unc : ¬ R.Countable := fun hRcnt ↦ hunc <|
    (hRcnt.biUnion fun r _ ↦ hfiber_cnt r).mono fun x hx ↦
      mem_biUnion (show ψ x ∈ R from ⟨x, hx, rfl⟩)
        (show x ∈ {y ∈ closure D | ψ y = ψ x} from ⟨hx, rfl⟩)
  choose g hg_mem hg_eq using fun r : ↥R ↦ r.2
  let Y : Set X := range g
  have hY_unc : ¬ Y.Countable := fun hYcnt ↦ hR_unc <| by
    have hEq : R = ψ '' Y := by
      ext r
      refine ⟨fun hr ↦ ⟨g ⟨r, hr⟩, mem_range_self _, hg_eq ⟨r, hr⟩⟩, ?_⟩
      rintro ⟨_, ⟨s, rfl⟩, rfl⟩; rw [hg_eq s]; exact s.2
    rw [hEq]; exact hYcnt.image ψ
  have hψ_strict : StrictMono (fun y : ↥Y ↦ ψ y.1) := by
    rintro ⟨_, r₁, rfl⟩ ⟨_, r₂, rfl⟩ hlt
    change ψ (g r₁) < ψ (g r₂)
    have hne : r₁ ≠ r₂ := fun heq ↦ lt_irrefl (g r₁) (by subst heq; exact hlt)
    refine lt_of_le_of_ne (hψ_mono hlt.le) fun heq ↦ hne (Subtype.ext ?_)
    rw [← hg_eq r₁, ← hg_eq r₂, heq]
  exact (hfc.isEmpty_orderEmbedding_real_of_not_countable hgo hY_unc).false
    (OrderEmbedding.ofStrictMono (fun y : ↥Y ↦ ψ y.1) hψ_strict)

/-- Every separable functionally countable generalized ordered space is countable. -/
theorem IsGeneralizedOrderedSpace.countable_of_separableSpace_of_isFunctionallyCountable
    {X : Type*} [LinearOrder X] [TopologicalSpace X] [SeparableSpace X]
    (hgo : IsGeneralizedOrderedSpace X) (hfc : IsFunctionallyCountable X) : Countable X := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense X
  exact countable_univ_iff.mp (hDd.closure_eq ▸ hgo.countable_closure_of_countable hfc hDc)

end TopologicalSpace

namespace OrderTopology

/-- Specialization to LOTS: no uncountable subset of a functionally countable LOTS embeds into
$\mathbb{R}$. -/
theorem isEmpty_orderEmbedding_real_of_isFunctionallyCountable {X : Type*} [LinearOrder X]
    [TopologicalSpace X] [OrderTopology X] (hfc : IsFunctionallyCountable X)
    {Y : Set X} (hY : ¬ Y.Countable) : IsEmpty (↥Y ↪o ℝ) :=
  hfc.isEmpty_orderEmbedding_real_of_not_countable
    (IsGeneralizedOrderedSpace.of_orderTopology X) hY

/-- Specialization to LOTS: no uncountable subset of $\mathbb{R}$ order-embeds into a functionally
countable LOTS. -/
theorem isEmpty_orderEmbedding_from_real_of_isFunctionallyCountable {X : Type*} [LinearOrder X]
    [TopologicalSpace X] [OrderTopology X] (hfc : IsFunctionallyCountable X)
    {Z : Set ℝ} (hZ : ¬ Z.Countable) : IsEmpty (↥Z ↪o X) :=
  hfc.isEmpty_orderEmbedding_from_real_of_not_countable
    (IsGeneralizedOrderedSpace.of_orderTopology X) hZ

/-- Specialization of Tkachuk--Wilson's theorem to LOTS: closures of countable subsets are
countable. -/
theorem countable_closure_of_countable {X : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] (hfc : IsFunctionallyCountable X) {D : Set X} (hD : D.Countable) :
    (closure D).Countable :=
  (IsGeneralizedOrderedSpace.of_orderTopology X).countable_closure_of_countable hfc hD

/-- Every separable functionally countable LOTS is countable. -/
theorem countable_of_separableSpace_of_isFunctionallyCountable {X : Type*} [LinearOrder X]
    [TopologicalSpace X] [OrderTopology X] [SeparableSpace X] (hfc : IsFunctionallyCountable X) :
    Countable X :=
  have hgo := IsGeneralizedOrderedSpace.of_orderTopology X
  hgo.countable_of_separableSpace_of_isFunctionallyCountable hfc

end OrderTopology

/-! ### `[Nontrivial]` witnesses -/

namespace TopologicalSpace

/-- Non-vacuity witness: the Sorgenfrey line $\mathbb{R}_{\ell}$ is a generalized ordered space. -/
theorem isGeneralizedOrderedSpace_sorgenfreyLine : IsGeneralizedOrderedSpace SorgenfreyLine := by
  refine ⟨fun a ↦ ⟨SorgenfreyLine.isOpen_Iio a, ?_⟩,
    SorgenfreyLine.sorgenfreyBasis, SorgenfreyLine.isTopologicalBasis_sorgenfreyBasis, ?_⟩
  · exact (show SorgenfreyLine.toReal ⁻¹' Ioi a.toReal = Ioi a from rfl) ▸
      isOpen_Ioi.preimage SorgenfreyLine.continuous_toReal
  · rintro _ ⟨_, _, -, rfl⟩; exact ordConnected_Ico

/-- Separation witness: the Sorgenfrey line $\mathbb{R}_{\ell}$ does not carry the order topology,
so `TopologicalSpace.IsGeneralizedOrderedSpace` strictly generalizes `OrderTopology`. -/
theorem not_orderTopology_sorgenfreyLine : ¬ OrderTopology SorgenfreyLine := fun _ ↦ by
  apply SorgenfreyLine.not_continuous_ofReal
  rw [OrderTopology.topology_eq_generate_intervals (α := SorgenfreyLine),
    continuous_generateFrom_iff]
  rintro s ⟨a, rfl | rfl⟩
  · exact (show SorgenfreyLine.ofReal ⁻¹' Ioi a = Ioi a.toReal from rfl) ▸ isOpen_Ioi
  · exact (show SorgenfreyLine.ofReal ⁻¹' Iio a = Iio a.toReal from rfl) ▸ isOpen_Iio

/-- Non-vacuity witness: $\mathbb{R}$ with its Euclidean topology is a generalized ordered space. -/
theorem isGeneralizedOrderedSpace_real : IsGeneralizedOrderedSpace ℝ :=
  IsGeneralizedOrderedSpace.of_orderTopology ℝ

/-- Non-tautology witness: `Bool` equipped with the indiscrete topology `⊤` is not a GO space. -/
theorem not_isGeneralizedOrderedSpace_indiscrete_bool :
    ¬ @IsGeneralizedOrderedSpace Bool _ ⊤ := by
  let : TopologicalSpace Bool := ⊤
  intro hgo
  have hopen : IsOpen (Iio true) := hgo.isOpen_Iio true
  rw [isOpen_top_iff] at hopen
  rcases hopen with hemp | huniv
  · exact (hemp ▸ (show false < true by decide) : false ∈ (∅ : Set Bool))
  · exact lt_irrefl true (huniv.symm ▸ mem_univ true : true ∈ Iio true)

/-- Non-vacuity witness for `OrderTopology.countable_closure_of_countable` on $\mathbb{Q}$. -/
theorem countable_closure_rat_Ioi_zero : (closure (Ioi (0 : ℚ))).Countable :=
  OrderTopology.countable_closure_of_countable isFunctionallyCountable_rat (to_countable _)

end TopologicalSpace

namespace OrderTopology

/-- Concrete witness for `OrderTopology.cantorCutMap`: on $\mathbb{R}$ with
$Q = \mathbb{Q} \cap (0, 1)$ and $i(q) = q$, the Cantor cut map is continuous, equals the identity
on $[0, 1]$, vanishes on $(-\infty, 0]$, and equals $1$ on $[1, \infty)$. -/
theorem cantorCutMap_ratIoo_real_eq :
    let Q : Set ℝ := (↑) '' Ioo (0 : ℚ) 1
    let i : ↥Q → ℝ := Subtype.val
    Continuous (cantorCutMap Q i) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, cantorCutMap Q i x = x) ∧
      (∀ x : ℝ, x ≤ 0 → cantorCutMap Q i x = 0) ∧
      (∀ x : ℝ, 1 ≤ x → cantorCutMap Q i x = 1) := by
  intro Q i
  have hi_mem : ∀ q : ↥Q, i q ∈ Icc (0 : ℝ) 1 := by
    rintro ⟨_, r, ⟨hr0, hr1⟩, rfl⟩; dsimp only [i]
    exact ⟨by exact_mod_cast hr0.le, by exact_mod_cast hr1.le⟩
  have hi_dense : ∀ a b : ℝ, 0 < a → a < b → b < 1 → ∃ q : ↥Q, a < i q ∧ i q < b :=
    fun a b ha hab hb ↦ let ⟨r, har, hrb⟩ := exists_rat_btwn hab
      ⟨⟨(r : ℝ), r, ⟨by exact_mod_cast ha.trans har, by exact_mod_cast hrb.trans hb⟩, rfl⟩,
        har, hrb⟩
  refine ⟨continuous_cantorCutMap (fun _ _ h ↦ h) hi_mem hi_dense, ?_, ?_, ?_⟩
  · intro x ⟨hx0, hx1⟩
    by_cases h0 : x = 0
    · subst h0; refine cantorCutMap_eq_zero_of_forall_lt ?_
      rintro _ ⟨r, ⟨hr0, -⟩, rfl⟩; exact_mod_cast hr0
    obtain ⟨r₀, hr₀0, hr₀x⟩ := exists_rat_btwn (lt_of_le_of_ne hx0 (Ne.symm h0))
    let q₀ : ↥Q := ⟨(r₀ : ℝ), r₀,
      ⟨by exact_mod_cast hr₀0, by exact_mod_cast hr₀x.trans_le hx1⟩, rfl⟩
    rw [cantorCutMap_eq_sSup_of_exists_le ⟨q₀.1, q₀.2, hr₀x.le⟩]
    refine le_antisymm (csSup_le ⟨q₀.1, q₀, hr₀x.le, rfl⟩ (by rintro _ ⟨_, hqx, rfl⟩; exact hqx)) ?_
    refine le_of_forall_lt fun y hyx ↦ ?_
    by_cases hy0 : y < 0
    · exact (hy0.trans hr₀0).trans_le (le_csSup (bddAbove_cutSet hi_mem x) ⟨q₀, hr₀x.le, rfl⟩)
    obtain ⟨r, hyr, hrx⟩ := exists_rat_btwn hyx
    let qr : ↥Q := ⟨(r : ℝ), r,
      ⟨by exact_mod_cast (le_of_not_gt hy0).trans_lt hyr, by exact_mod_cast hrx.trans_le hx1⟩, rfl⟩
    exact hyr.trans_le (le_csSup (bddAbove_cutSet hi_mem x) ⟨qr, hrx.le, rfl⟩)
  · intro x hx0; refine cantorCutMap_eq_zero_of_forall_lt ?_
    rintro _ ⟨r, ⟨hr0, -⟩, rfl⟩; exact hx0.trans_lt (by exact_mod_cast hr0)
  · intro x hx1
    refine le_antisymm (cantorCutMap_mem_Icc hi_mem x).2 (le_of_forall_lt fun y hy1 ↦ ?_)
    by_cases hy0 : y < 0
    · exact hy0.trans_le (cantorCutMap_mem_Icc hi_mem x).1
    obtain ⟨r, hyr, hr1⟩ := exists_rat_btwn hy1
    let qr : ↥Q := ⟨(r : ℝ), r,
      ⟨by exact_mod_cast (le_of_not_gt hy0).trans_lt hyr, by exact_mod_cast hr1⟩, rfl⟩
    exact hyr.trans_le (le_cantorCutMap_of_le hi_mem (q := qr) (hr1.le.trans hx1))

end OrderTopology
