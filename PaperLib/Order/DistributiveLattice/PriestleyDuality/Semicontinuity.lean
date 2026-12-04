module

public import PaperLib.Topology.Order.Nachbin

/-!
# Ordered-Space Semicontinuity, Nachbin Order-Equalizer Closure, and Open Down-Set Topologies

This module develops order-topological semicontinuity, Nachbin's order-equalizer closure theorem,
and the open down-set topology `PaperLib.Order.OpenDownSet X` ($X^{\downarrow}$) whose open sets
are `{U : Set X | IsOpen U ∧ IsLowerSet U}`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Order.IsOrderLowerSemicontinuous`, `PaperLib.Order.IsOrderUpperSemicontinuous`:
  preimages of open lower (resp. upper) sets are open.
- `PaperLib.Order.OpenDownSet`, `PaperLib.Order.OpenDownSet.toOpenDownSet`,
  `PaperLib.Order.OpenDownSet.ofOpenDownSet`,
  `PaperLib.Order.OpenDownSet.instTopologicalSpace`: type synonym equipping an ordered
  topological space with its open down-set topology $X^{\downarrow}$.
- `PaperLib.Order.OpenDownSet.map`, `PaperLib.Order.OpenDownSet.mapContinuousOrderHom`: induced
  continuous maps between open down-set spaces.

## Main results

- `PaperLib.Continuous.isOrderLowerSemicontinuous`,
  `PaperLib.Continuous.isOrderUpperSemicontinuous`,
  `PaperLib.Order.IsOrderLowerSemicontinuous.const`,
  `PaperLib.Order.IsOrderUpperSemicontinuous.const`,
  `PaperLib.Order.IsOrderLowerSemicontinuous.comp_continuous`,
  `PaperLib.Order.IsOrderUpperSemicontinuous.comp_continuous`,
  `PaperLib.Order.IsOrderLowerSemicontinuous.comp`,
  `PaperLib.Order.IsOrderUpperSemicontinuous.comp`,
  `PaperLib.Order.isOrderLowerSemicontinuous_orderDual_iff`,
  `PaperLib.Order.isOrderUpperSemicontinuous_orderDual_iff`: continuity implications, composition
  laws, and `OrderDual` equivalences.
- `PaperLib.Order.isClosed_setOf_le_of_upper_lower_semicontinuous`,
  `PaperLib.Order.isClosed_sep_le_of_upper_lower_semicontinuous`,
  `PaperLib.Order.isClosed_sep_le_of_upper_lower_semicontinuous_on`,
  `PaperLib.Order.isClosed_setOf_eq_of_orderSemicontinuous`: Nachbin's order-equalizer closure
  theorem asserting that `{x : X | g x ≤ f x}` is closed whenever `f` is order-lower
  semicontinuous and `g` is order-upper semicontinuous into a compact order-closed space.
- `PaperLib.Order.OpenDownSet.isOpen_openDownSet_iff`,
  `PaperLib.Order.OpenDownSet.continuous_openDownSet_iff`,
  `PaperLib.Order.OpenDownSet.specializes_iff_le`,
  `PaperLib.Order.OpenDownSet.instT0Space`: open-set characterization, universal continuity
  equivalence with order-lower semicontinuity, topological specialization recovering the order on
  Priestley spaces, and $T_0$ separation.
- `PaperLib.Order.OpenDownSet.not_discreteTopology_fin2`,
  `PaperLib.Order.OpenDownSet.ofOpenDownSet_isOrderLowerSemicontinuous_not_upper_fin2`,
  `PaperLib.Order.OpenDownSet.isClosed_setOf_le_witness_fin2`,
  `PaperLib.Order.OpenDownSet.not_isClosed_setOf_le_without_upper_fin2`: nontrivial separation and
  hypothesis-sharpness witnesses on `Fin 2`.

## References

* [L. Nachbin, *Topology and order*][nachbin1965] (1965), D. Van Nostrand.
* [G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. W. Mislove, and D. S. Scott,
  *A compendium of continuous lattices*][gierz_et_al_1980] (1980), Springer-Verlag, Berlin-New
  York, doi:10.1007/978-3-642-67678-9, ISBN 3-540-10111-X, MR614752.

## Tags

order semicontinuity, Nachbin separation, open down-set topology, Priestley space, T0 space
-/

public section

namespace PaperLib

/-! ### Ordered-space semicontinuity, Nachbin order-equalizer closure, and $X^{\downarrow}$ -/

namespace Order

section OrderedSemicontinuity

/-- A map `f : X → Y` is order-lower semicontinuous if preimages of open lower subsets of `Y` are
open in `X`. -/
@[expose] def IsOrderLowerSemicontinuous {X Y : Type*} [TopologicalSpace X] [Preorder Y]
    [TopologicalSpace Y] (f : X → Y) : Prop :=
  ∀ U : Set Y, IsOpen U → IsLowerSet U → IsOpen (f ⁻¹' U)

/-- A map `f : X → Y` is order-upper semicontinuous if preimages of open upper subsets of `Y` are
open in `X`. -/
@[expose] def IsOrderUpperSemicontinuous {X Y : Type*} [TopologicalSpace X] [Preorder Y]
    [TopologicalSpace Y] (f : X → Y) : Prop :=
  ∀ U : Set Y, IsOpen U → IsUpperSet U → IsOpen (f ⁻¹' U)

/-- Definitional unfolding of `PaperLib.Order.IsOrderLowerSemicontinuous`. -/
lemma isOrderLowerSemicontinuous_def {X Y : Type*} [TopologicalSpace X] [Preorder Y]
    [TopologicalSpace Y] (f : X → Y) :
    IsOrderLowerSemicontinuous f =
      ∀ U : Set Y, IsOpen U → IsLowerSet U → IsOpen (f ⁻¹' U) := rfl

/-- Characterization of `PaperLib.Order.IsOrderLowerSemicontinuous`. -/
@[grind =] lemma isOrderLowerSemicontinuous_iff {X Y : Type*} [TopologicalSpace X] [Preorder Y]
    [TopologicalSpace Y] {f : X → Y} :
    IsOrderLowerSemicontinuous f ↔
      ∀ U : Set Y, IsOpen U → IsLowerSet U → IsOpen (f ⁻¹' U) := Iff.rfl

/-- Definitional unfolding of `PaperLib.Order.IsOrderUpperSemicontinuous`. -/
lemma isOrderUpperSemicontinuous_def {X Y : Type*} [TopologicalSpace X] [Preorder Y]
    [TopologicalSpace Y] (f : X → Y) :
    IsOrderUpperSemicontinuous f =
      ∀ U : Set Y, IsOpen U → IsUpperSet U → IsOpen (f ⁻¹' U) := rfl

/-- Characterization of `PaperLib.Order.IsOrderUpperSemicontinuous`. -/
@[grind =] lemma isOrderUpperSemicontinuous_iff {X Y : Type*} [TopologicalSpace X] [Preorder Y]
    [TopologicalSpace Y] {f : X → Y} :
    IsOrderUpperSemicontinuous f ↔
      ∀ U : Set Y, IsOpen U → IsUpperSet U → IsOpen (f ⁻¹' U) := Iff.rfl

end OrderedSemicontinuity

end Order

section ContinuousSemicontinuity

/-- Every continuous map is order-lower semicontinuous. -/
theorem Continuous.isOrderLowerSemicontinuous {X Y : Type*} [TopologicalSpace X] [Preorder Y]
    [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) :
    Order.IsOrderLowerSemicontinuous f :=
  fun _ hU _ ↦ hU.preimage hf

/-- Every continuous map is order-upper semicontinuous. -/
theorem Continuous.isOrderUpperSemicontinuous {X Y : Type*} [TopologicalSpace X] [Preorder Y]
    [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) :
    Order.IsOrderUpperSemicontinuous f :=
  fun _ hU _ ↦ hU.preimage hf

end ContinuousSemicontinuity

namespace Order

section OrderedSemicontinuityCont

/-- Every constant map is order-lower semicontinuous. -/
theorem IsOrderLowerSemicontinuous.const {X Y : Type*} [TopologicalSpace X] [Preorder Y]
    [TopologicalSpace Y] (y : Y) : IsOrderLowerSemicontinuous (fun _ : X ↦ y) :=
  Continuous.isOrderLowerSemicontinuous continuous_const

/-- Every constant map is order-upper semicontinuous. -/
theorem IsOrderUpperSemicontinuous.const {X Y : Type*} [TopologicalSpace X] [Preorder Y]
    [TopologicalSpace Y] (y : Y) : IsOrderUpperSemicontinuous (fun _ : X ↦ y) :=
  Continuous.isOrderUpperSemicontinuous continuous_const

/-- Precomposing an order-lower semicontinuous map with a continuous map preserves order-lower
semicontinuity. -/
theorem IsOrderLowerSemicontinuous.comp_continuous {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Preorder Z] [TopologicalSpace Z] {f : Y → Z} {g : X → Y}
    (hf : IsOrderLowerSemicontinuous f) (hg : Continuous g) :
    IsOrderLowerSemicontinuous (f ∘ g) :=
  fun U hU hlow ↦ (hf U hU hlow).preimage hg

/-- Precomposing an order-upper semicontinuous map with a continuous map preserves order-upper
semicontinuity. -/
theorem IsOrderUpperSemicontinuous.comp_continuous {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Preorder Z] [TopologicalSpace Z] {f : Y → Z} {g : X → Y}
    (hf : IsOrderUpperSemicontinuous f) (hg : Continuous g) :
    IsOrderUpperSemicontinuous (f ∘ g) :=
  fun U hU hup ↦ (hf U hU hup).preimage hg

/-- Composition of a monotone order-lower semicontinuous map with an order-lower semicontinuous
map is order-lower semicontinuous. -/
theorem IsOrderLowerSemicontinuous.comp {X Y Z : Type*} [TopologicalSpace X] [Preorder Y]
    [TopologicalSpace Y] [Preorder Z] [TopologicalSpace Z] {f : Y → Z} {g : X → Y}
    (hf : IsOrderLowerSemicontinuous f) (hf_mono : Monotone f)
    (hg : IsOrderLowerSemicontinuous g) :
    IsOrderLowerSemicontinuous (f ∘ g) :=
  fun U hU hlow ↦ hg (f ⁻¹' U) (hf U hU hlow) (hlow.preimage hf_mono)

/-- Composition of a monotone order-upper semicontinuous map with an order-upper semicontinuous
map is order-upper semicontinuous. -/
theorem IsOrderUpperSemicontinuous.comp {X Y Z : Type*} [TopologicalSpace X] [Preorder Y]
    [TopologicalSpace Y] [Preorder Z] [TopologicalSpace Z] {f : Y → Z} {g : X → Y}
    (hf : IsOrderUpperSemicontinuous f) (hf_mono : Monotone f)
    (hg : IsOrderUpperSemicontinuous g) :
    IsOrderUpperSemicontinuous (f ∘ g) :=
  fun U hU hup ↦ hg (f ⁻¹' U) (hf U hU hup) (hup.preimage hf_mono)

/-- Preimages of closed upper sets under an order-lower semicontinuous map are closed. -/
theorem IsOrderLowerSemicontinuous.isClosed_preimage_upperSet {X Y : Type*} [TopologicalSpace X]
    [Preorder Y] [TopologicalSpace Y] {f : X → Y} (hf : IsOrderLowerSemicontinuous f)
    {F : Set Y} (hF : IsClosed F) (hup : IsUpperSet F) : IsClosed (f ⁻¹' F) := by
  rw [← isOpen_compl_iff]
  exact hf Fᶜ hF.isOpen_compl hup.compl

/-- Preimages of closed lower sets under an order-upper semicontinuous map are closed. -/
theorem IsOrderUpperSemicontinuous.isClosed_preimage_lowerSet {X Y : Type*} [TopologicalSpace X]
    [Preorder Y] [TopologicalSpace Y] {f : X → Y} (hf : IsOrderUpperSemicontinuous f)
    {F : Set Y} (hF : IsClosed F) (hlow : IsLowerSet F) : IsClosed (f ⁻¹' F) := by
  rw [← isOpen_compl_iff]
  exact hf Fᶜ hF.isOpen_compl hlow.compl

/-- Order-lower semicontinuity into `Y` is equivalent to order-upper semicontinuity into `Yᵒᵈ`. -/
theorem isOrderLowerSemicontinuous_orderDual_iff {X Y : Type*} [TopologicalSpace X] [Preorder Y]
    [TopologicalSpace Y] {f : X → Y} :
    IsOrderLowerSemicontinuous f ↔ IsOrderUpperSemicontinuous (OrderDual.toDual ∘ f) :=
  ⟨fun h U hU hup ↦ h (OrderDual.toDual ⁻¹' U) hU hup,
    fun h U hU hlow ↦ h (OrderDual.ofDual ⁻¹' U) hU hlow⟩

/-- Order-upper semicontinuity into `Y` is equivalent to order-lower semicontinuity into `Yᵒᵈ`. -/
theorem isOrderUpperSemicontinuous_orderDual_iff {X Y : Type*} [TopologicalSpace X] [Preorder Y]
    [TopologicalSpace Y] {f : X → Y} :
    IsOrderUpperSemicontinuous f ↔ IsOrderLowerSemicontinuous (OrderDual.toDual ∘ f) :=
  ⟨fun h U hU hlow ↦ h (OrderDual.toDual ⁻¹' U) hU hlow,
    fun h U hU hup ↦ h (OrderDual.ofDual ⁻¹' U) hU hup⟩

/-- **Nachbin's Order-Equalizer Closure Lemma**: for maps `f, g : X → Y` into a compact
order-closed preordered space `Y`, if `f` is order-lower semicontinuous and `g` is order-upper
semicontinuous, then `{x : X | g x ≤ f x}` is closed in `X`. -/
theorem isClosed_setOf_le_of_upper_lower_semicontinuous {X Y : Type*} [TopologicalSpace X]
    [Preorder Y] [TopologicalSpace Y] [CompactSpace Y] [OrderClosedTopology Y] {f g : X → Y}
    (hf : IsOrderLowerSemicontinuous f) (hg : IsOrderUpperSemicontinuous g) :
    IsClosed {x : X | g x ≤ f x} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  have hnotle : ¬ g x ≤ f x := hx
  have hdisj : Disjoint (lowerClosure ({f x} : Set Y) : Set Y)
      (upperClosure ({g x} : Set Y) : Set Y) :=
    Set.disjoint_left.mpr fun z hzf hgz ↦ by
      obtain ⟨_, rfl : _ = f x, hzf'⟩ := mem_lowerClosure.mp hzf
      obtain ⟨_, rfl : _ = g x, hgz'⟩ := mem_upperClosure.mp hgz
      exact hnotle (hgz'.trans hzf')
  obtain ⟨U₀, U₁, ho₀, hl₀, ho₁, hu₁, hsub₀, hsub₁, hdisjU⟩ :=
    _root_.Order.IsNormallyOrderedSpace.exists_disjoint_isOpen
      (isCompact_singleton.isClosed_lowerClosure) (LowerSet.lower _)
      (isCompact_singleton.isClosed_upperClosure) (UpperSet.upper _) hdisj
  refine ⟨(f ⁻¹' U₀) ∩ (g ⁻¹' U₁), fun x' ⟨hx'₀, hx'₁⟩ hle ↦ ?_,
    (hf U₀ ho₀ hl₀).inter (hg U₁ ho₁ hu₁),
    ⟨hsub₀ (subset_lowerClosure rfl), hsub₁ (subset_upperClosure rfl)⟩⟩
  exact Set.disjoint_left.mp hdisjU hx'₀ (hu₁ hle hx'₁)

/-- For any closed subset `X' ⊆ X`, if `f : X → Y` is order-lower semicontinuous and `g : X → Y`
is order-upper semicontinuous into a compact order-closed space `Y`, then `{x ∈ X' | g x ≤ f x}`
is closed in `X`. -/
theorem isClosed_sep_le_of_upper_lower_semicontinuous {X Y : Type*} [TopologicalSpace X]
    [Preorder Y] [TopologicalSpace Y] [CompactSpace Y] [OrderClosedTopology Y] {X' : Set X}
    (hX' : IsClosed X') {f g : X → Y} (hf : IsOrderLowerSemicontinuous f)
    (hg : IsOrderUpperSemicontinuous g) :
    IsClosed {x ∈ X' | g x ≤ f x} :=
  hX'.inter (isClosed_setOf_le_of_upper_lower_semicontinuous hf hg)

/-- Subspace-restricted version of Nachbin's order-equalizer closure lemma: for closed `X' ⊆ X`, if
`fun x : X' ↦ f x` is order-lower semicontinuous and `fun x : X' ↦ g x` is order-upper
semicontinuous into a compact order-closed space `Y`, then `{x ∈ X' | g x ≤ f x}` is closed in
`X`. -/
theorem isClosed_sep_le_of_upper_lower_semicontinuous_on {X Y : Type*} [TopologicalSpace X]
    [Preorder Y] [TopologicalSpace Y] [CompactSpace Y] [OrderClosedTopology Y] {X' : Set X}
    (hX' : IsClosed X') {f g : X → Y} (hf : IsOrderLowerSemicontinuous fun x : X' ↦ f x)
    (hg : IsOrderUpperSemicontinuous fun x : X' ↦ g x) :
    IsClosed {x ∈ X' | g x ≤ f x} := by
  have hcl : IsClosed {x : X' | g x ≤ f x} :=
    isClosed_setOf_le_of_upper_lower_semicontinuous hf hg
  have himg : Subtype.val '' {x : X' | g x ≤ f x} = {x ∈ X' | g x ≤ f x} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right,
      exists_prop]
  rw [← himg]
  exact hX'.isClosedEmbedding_subtypeVal.isClosedMap _ hcl

/-- Equalizer closure: if `f, g : X → Y` into a compact order-closed partial order `Y` are both
order-lower and order-upper semicontinuous, then `{x : X | f x = g x}` is closed in `X`. -/
theorem isClosed_setOf_eq_of_orderSemicontinuous {X Y : Type*} [TopologicalSpace X]
    [PartialOrder Y] [TopologicalSpace Y] [CompactSpace Y] [OrderClosedTopology Y] {f g : X → Y}
    (hf_low : IsOrderLowerSemicontinuous f) (hf_upp : IsOrderUpperSemicontinuous f)
    (hg_low : IsOrderLowerSemicontinuous g) (hg_upp : IsOrderUpperSemicontinuous g) :
    IsClosed {x : X | f x = g x} := by
  have heq : {x : X | f x = g x} = {x : X | f x ≤ g x} ∩ {x : X | g x ≤ f x} := by
    ext x; simp [le_antisymm_iff]
  rw [heq]
  exact (isClosed_setOf_le_of_upper_lower_semicontinuous hg_low hf_upp).inter
    (isClosed_setOf_le_of_upper_lower_semicontinuous hf_low hg_upp)

end OrderedSemicontinuityCont

/-- Type synonym equipping an ordered topological space `X` with its open down-set topology
$X^{\downarrow}$, whose open sets are `{U : Set X | IsOpen U ∧ IsLowerSet U}`. -/
@[expose] def OpenDownSet (X : Type*) := X

namespace OpenDownSet

section Carrier

variable {X : Type*}

/-- Canonical identity equivalence from `X` to `PaperLib.Order.OpenDownSet X`. -/
@[expose, match_pattern] def toOpenDownSet : X ≃ OpenDownSet X := Equiv.refl _

/-- Canonical identity equivalence from `PaperLib.Order.OpenDownSet X` to `X`. -/
@[expose, match_pattern] def ofOpenDownSet : OpenDownSet X ≃ X := Equiv.refl _

/-- The inverse of `toOpenDownSet` is `ofOpenDownSet`. -/
@[simp] lemma toOpenDownSet_symm : (@toOpenDownSet X).symm = ofOpenDownSet := rfl

/-- The inverse of `ofOpenDownSet` is `toOpenDownSet`. -/
@[simp] lemma ofOpenDownSet_symm : (@ofOpenDownSet X).symm = toOpenDownSet := rfl

/-- Applying `toOpenDownSet` after `ofOpenDownSet` is the identity on `OpenDownSet X`. -/
@[simp] lemma toOpenDownSet_ofOpenDownSet (x : OpenDownSet X) :
    toOpenDownSet (ofOpenDownSet x) = x := rfl

/-- Applying `ofOpenDownSet` after `toOpenDownSet` is the identity on `X`. -/
@[simp] lemma ofOpenDownSet_toOpenDownSet (x : X) :
    ofOpenDownSet (toOpenDownSet x) = x := rfl

/-- `toOpenDownSet` is injective. -/
lemma toOpenDownSet_inj {x y : X} : toOpenDownSet x = toOpenDownSet y ↔ x = y := Iff.rfl

/-- `ofOpenDownSet` is injective. -/
lemma ofOpenDownSet_inj {x y : OpenDownSet X} :
    ofOpenDownSet x = ofOpenDownSet y ↔ x = y := Iff.rfl

/-- `OpenDownSet X` inherits `Nonempty` from `X`. -/
instance instNonempty [Nonempty X] : Nonempty (OpenDownSet X) := ‹Nonempty X›

/-- `OpenDownSet X` inherits `Inhabited` from `X`. -/
instance instInhabited [Inhabited X] : Inhabited (OpenDownSet X) := ‹Inhabited X›

/-- `OpenDownSet X` inherits `Nontrivial` from `X`. -/
instance instNontrivial [Nontrivial X] : Nontrivial (OpenDownSet X) := ‹Nontrivial X›

/-- `OpenDownSet X` inherits `Subsingleton` from `X`. -/
instance instSubsingleton [Subsingleton X] : Subsingleton (OpenDownSet X) := ‹Subsingleton X›

/-- `OpenDownSet X` inherits `Finite` from `X`. -/
instance instFinite [Finite X] : Finite (OpenDownSet X) := ‹Finite X›

/-- `OpenDownSet X` inherits `LE` from `X`. -/
instance instLE [LE X] : LE (OpenDownSet X) := ‹LE X›

/-- `OpenDownSet X` inherits `Preorder` from `X`. -/
instance instPreorder [Preorder X] : Preorder (OpenDownSet X) := ‹Preorder X›

/-- `OpenDownSet X` inherits `PartialOrder` from `X`. -/
instance instPartialOrder [PartialOrder X] : PartialOrder (OpenDownSet X) :=
  ‹PartialOrder X›

/-- `toOpenDownSet` preserves and reflects `≤`. -/
@[simp] lemma toOpenDownSet_le_iff [LE X] {x y : X} :
    toOpenDownSet x ≤ toOpenDownSet y ↔ x ≤ y := Iff.rfl

/-- `ofOpenDownSet` preserves and reflects `≤`. -/
@[simp] lemma ofOpenDownSet_le_iff [LE X] {x y : OpenDownSet X} :
    ofOpenDownSet x ≤ ofOpenDownSet y ↔ x ≤ y := Iff.rfl

end Carrier

section Topology

variable {X : Type*} [LE X] [TopologicalSpace X]

/-- The open down-set topology $X^{\downarrow}$ on `PaperLib.Order.OpenDownSet X`, whose open sets
are the open lower subsets of `X`. -/
instance instTopologicalSpace : TopologicalSpace (OpenDownSet X) where
  IsOpen s := IsOpen (toOpenDownSet ⁻¹' s) ∧ IsLowerSet (toOpenDownSet ⁻¹' s)
  isOpen_univ := ⟨isOpen_univ, isLowerSet_univ⟩
  isOpen_inter _ _ hs ht := ⟨hs.1.inter ht.1, hs.2.inter ht.2⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, ?_⟩
    · rw [Set.preimage_sUnion]
      exact isOpen_biUnion fun s hs ↦ (hS s hs).1
    · rw [Set.preimage_sUnion]
      exact isLowerSet_iUnion₂ fun s hs ↦ (hS s hs).2

/-- Characterization of open sets in `PaperLib.Order.OpenDownSet X`: `U` is open iff its preimage
under `toOpenDownSet` is open and downward closed in `X`. -/
@[grind =] lemma isOpen_openDownSet_iff {U : Set (OpenDownSet X)} :
    IsOpen U ↔ IsOpen (toOpenDownSet ⁻¹' U) ∧ IsLowerSet (toOpenDownSet ⁻¹' U) := Iff.rfl

/-- A preimage under `ofOpenDownSet` is open in `PaperLib.Order.OpenDownSet X` iff the set is open
and downward closed in `X`. -/
@[grind =] lemma isOpen_ofOpenDownSet_preimage {U : Set X} :
    IsOpen (ofOpenDownSet ⁻¹' U) ↔ IsOpen U ∧ IsLowerSet U := Iff.rfl

/-- A subset of `PaperLib.Order.OpenDownSet X` is closed iff its preimage under `toOpenDownSet` is
closed and upward closed in `X`. -/
@[grind =] lemma isClosed_openDownSet_iff {F : Set (OpenDownSet X)} :
    IsClosed F ↔ IsClosed (toOpenDownSet ⁻¹' F) ∧ IsUpperSet (toOpenDownSet ⁻¹' F) := by
  rw [← isOpen_compl_iff, isOpen_openDownSet_iff, Set.preimage_compl, isOpen_compl_iff,
    isLowerSet_compl]

/-- `toOpenDownSet : X → OpenDownSet X` is continuous. -/
theorem continuous_toOpenDownSet : Continuous (toOpenDownSet : X → OpenDownSet X) :=
  continuous_def.mpr fun _ hU ↦ (isOpen_openDownSet_iff.mp hU).1

/-- `PaperLib.Order.OpenDownSet X` is compact whenever `X` is compact. -/
instance instCompactSpace [CompactSpace X] : CompactSpace (OpenDownSet X) :=
  ⟨by
    have himg : (Set.range (toOpenDownSet : X → OpenDownSet X)) = Set.univ :=
      toOpenDownSet.surjective.range_eq
    rw [← himg]
    exact isCompact_range continuous_toOpenDownSet⟩

end Topology

section Maps

variable {A X Y : Type*} [TopologicalSpace A] [Preorder X] [TopologicalSpace X]
  [Preorder Y] [TopologicalSpace Y]

/-- Continuity into `PaperLib.Order.OpenDownSet X` is equivalent to order-lower semicontinuity into
`X`. -/
@[simp, grind =] theorem continuous_openDownSet_iff {f : A → OpenDownSet X} :
    Continuous f ↔ IsOrderLowerSemicontinuous (ofOpenDownSet ∘ f) := by
  refine ⟨fun hf U hUo hUlow ↦ ?_, fun hf ↦ continuous_def.mpr fun U hU ↦ ?_⟩
  · have hpre : (ofOpenDownSet ∘ f) ⁻¹' U = f ⁻¹' (ofOpenDownSet ⁻¹' U) := rfl
    rw [hpre]
    exact (isOpen_ofOpenDownSet_preimage.mpr ⟨hUo, hUlow⟩).preimage hf
  · obtain ⟨hUo, hUlow⟩ := isOpen_openDownSet_iff.mp hU
    have hpre : f ⁻¹' U = (ofOpenDownSet ∘ f) ⁻¹' (toOpenDownSet ⁻¹' U) := rfl
    rw [hpre]
    exact hf (toOpenDownSet ⁻¹' U) hUo hUlow

/-- A map `f : A → X` yields a continuous map `toOpenDownSet ∘ f : A → OpenDownSet X` iff `f`
is order-lower semicontinuous. -/
@[grind =] theorem continuous_comp_toOpenDownSet_iff {f : A → X} :
    Continuous (toOpenDownSet ∘ f) ↔ IsOrderLowerSemicontinuous f :=
  continuous_openDownSet_iff

/-- Characterization of continuity of `toOpenDownSet ∘ f ∘ ofOpenDownSet` between open down-set
spaces. -/
theorem continuous_map_iff {f : X → Y} :
    Continuous (toOpenDownSet ∘ f ∘ ofOpenDownSet) ↔
      ∀ U : Set Y, IsOpen U → IsLowerSet U → IsOpen (f ⁻¹' U) ∧ IsLowerSet (f ⁻¹' U) := by
  rw [continuous_def]
  refine ⟨fun h U hUo hUlow ↦ ?_, fun h U hU ↦ ?_⟩
  · have hpre := h (ofOpenDownSet ⁻¹' U) (isOpen_ofOpenDownSet_preimage.mpr ⟨hUo, hUlow⟩)
    exact isOpen_openDownSet_iff.mp hpre
  · obtain ⟨hUo, hUlow⟩ := isOpen_openDownSet_iff.mp hU
    exact isOpen_openDownSet_iff.mpr (h (toOpenDownSet ⁻¹' U) hUo hUlow)

/-- Any monotone order-lower semicontinuous map `f : X → Y` induces a continuous map
`PaperLib.Order.OpenDownSet X → PaperLib.Order.OpenDownSet Y`. -/
theorem continuous_map_of_monotone_isOrderLowerSemicontinuous {f : X → Y} (hf_mono : Monotone f)
    (hf_lsc : IsOrderLowerSemicontinuous f) :
    Continuous (toOpenDownSet ∘ f ∘ ofOpenDownSet) :=
  continuous_map_iff.mpr fun U hUo hUlow ↦ ⟨hf_lsc U hUo hUlow, hUlow.preimage hf_mono⟩

/-- Any continuous monotone map `f : X → Y` induces a continuous map
`PaperLib.Order.OpenDownSet X → PaperLib.Order.OpenDownSet Y`. -/
theorem continuous_map_of_continuous_monotone {f : X → Y} (hf_cont : Continuous f)
    (hf_mono : Monotone f) :
    Continuous (toOpenDownSet ∘ f ∘ ofOpenDownSet) :=
  continuous_map_of_monotone_isOrderLowerSemicontinuous hf_mono
    (Continuous.isOrderLowerSemicontinuous hf_cont)

/-- Bundled continuous map `C(OpenDownSet X, OpenDownSet Y)` induced by a monotone order-lower
semicontinuous map `f : X → Y`. -/
@[expose] def map (f : X → Y) (hf_mono : Monotone f) (hf_lsc : IsOrderLowerSemicontinuous f) :
    C(OpenDownSet X, OpenDownSet Y) where
  toFun := toOpenDownSet ∘ f ∘ ofOpenDownSet
  continuous_toFun := continuous_map_of_monotone_isOrderLowerSemicontinuous hf_mono hf_lsc

/-- Pointwise evaluation of `PaperLib.Order.OpenDownSet.map`. -/
@[simp, grind =] lemma map_apply (f : X → Y) (hf_mono : Monotone f)
    (hf_lsc : IsOrderLowerSemicontinuous f) (x : OpenDownSet X) :
    map f hf_mono hf_lsc x = toOpenDownSet (f (ofOpenDownSet x)) := rfl

/-- Bundled continuous map `C(OpenDownSet X, OpenDownSet Y)` induced by a `ContinuousOrderHom`. -/
@[expose] def mapContinuousOrderHom (f : X →Co Y) : C(OpenDownSet X, OpenDownSet Y) :=
  map f f.monotone' (Continuous.isOrderLowerSemicontinuous f.continuous_toFun)

/-- Pointwise evaluation of `PaperLib.Order.OpenDownSet.mapContinuousOrderHom`. -/
@[simp, grind =] lemma mapContinuousOrderHom_apply (f : X →Co Y) (x : OpenDownSet X) :
    mapContinuousOrderHom f x = toOpenDownSet (f (ofOpenDownSet x)) := rfl

/-- In `PaperLib.Order.OpenDownSet X` for a Priestley space `X`, topological specialization recovers
the order: `toOpenDownSet x ⤳ toOpenDownSet y ↔ x ≤ y`. -/
@[simp, grind =] theorem specializes_iff_le [PriestleySpace X] {x y : X} :
    toOpenDownSet x ⤳ toOpenDownSet y ↔ x ≤ y := by
  rw [specializes_iff_forall_open]
  refine ⟨fun h ↦ ?_, fun hxy U hU hyU ↦ (isOpen_openDownSet_iff.mp hU).2 hxy hyU⟩
  by_contra hnot
  obtain ⟨U, hUcl, hUlow, hxU, hyU⟩ := exists_isClopen_lower_of_not_le hnot
  exact hxU (h (ofOpenDownSet ⁻¹' U) (isOpen_ofOpenDownSet_preimage.mpr ⟨hUcl.isOpen, hUlow⟩) hyU)

end Maps

section Separation

variable {X : Type*} [PartialOrder X] [TopologicalSpace X] [PriestleySpace X]

/-- For any partially ordered Priestley space `X`, `PaperLib.Order.OpenDownSet X` is $T_0$. -/
instance instT0Space : T0Space (OpenDownSet X) :=
  (t0Space_iff_inseparable (OpenDownSet X)).mpr fun x y h ↦
    ofOpenDownSet.injective <| le_antisymm
      (specializes_iff_le.mp (show toOpenDownSet (ofOpenDownSet x) ⤳
        toOpenDownSet (ofOpenDownSet y) from h.specializes))
      (specializes_iff_le.mp (show toOpenDownSet (ofOpenDownSet y) ⤳
        toOpenDownSet (ofOpenDownSet x) from h.symm.specializes))

end Separation

end OpenDownSet

end Order


/-! ### Nontrivial concrete witnesses and separation examples -/

section Witnesses

namespace Order.OpenDownSet

/-- The open down-set space `PaperLib.Order.OpenDownSet (Fin 2)` is nontrivial and non-discrete. -/
theorem not_discreteTopology_fin2 :
    Nontrivial (OpenDownSet (Fin 2)) ∧ ¬ DiscreteTopology (OpenDownSet (Fin 2)) := by
  refine ⟨inferInstance, fun hd ↦ ?_⟩
  let _ := hd
  have ho : IsOpen ({toOpenDownSet (1 : Fin 2)} : Set (OpenDownSet (Fin 2))) :=
    isOpen_discrete _
  have hlow := (isOpen_openDownSet_iff.mp ho).2
  have h0mem : toOpenDownSet (0 : Fin 2) ∈
      ({toOpenDownSet (1 : Fin 2)} : Set (OpenDownSet (Fin 2))) :=
    hlow (show (0 : Fin 2) ≤ 1 by decide) rfl
  exact absurd (toOpenDownSet.injective (Set.mem_singleton_iff.mp h0mem)) (by decide)

/-- Separation witness: `ofOpenDownSet : OpenDownSet (Fin 2) → Fin 2` is order-lower
semicontinuous yet neither order-upper semicontinuous nor continuous. -/
theorem ofOpenDownSet_isOrderLowerSemicontinuous_not_upper_fin2 :
    IsOrderLowerSemicontinuous (ofOpenDownSet : OpenDownSet (Fin 2) → Fin 2) ∧
      ¬ IsOrderUpperSemicontinuous (ofOpenDownSet : OpenDownSet (Fin 2) → Fin 2) ∧
      ¬ Continuous (ofOpenDownSet : OpenDownSet (Fin 2) → Fin 2) := by
  refine ⟨continuous_openDownSet_iff.mp continuous_id, fun hupp ↦ ?_, fun hcont ↦ ?_⟩
  · have h1open : IsOpen ({(1 : Fin 2)} : Set (Fin 2)) := isOpen_discrete _
    have h1up : IsUpperSet ({(1 : Fin 2)} : Set (Fin 2)) := fun a b hab ha ↦ by
      rw [Set.mem_singleton_iff] at ha ⊢
      exact Fin.le_antisymm (Fin.le_last _) (ha ▸ hab)
    have hpre := (isOpen_openDownSet_iff.mp (hupp {(1 : Fin 2)} h1open h1up)).2
    have h0mem : (0 : Fin 2) ∈
        toOpenDownSet ⁻¹' (ofOpenDownSet ⁻¹' ({(1 : Fin 2)} : Set (Fin 2))) :=
      hpre (show (0 : Fin 2) ≤ 1 by decide) rfl
    exact absurd (Set.mem_singleton_iff.mp h0mem) (by decide)
  · have h1open : IsOpen ({(1 : Fin 2)} : Set (Fin 2)) := isOpen_discrete _
    have hpre := (isOpen_openDownSet_iff.mp (h1open.preimage hcont)).2
    have h0mem : (0 : Fin 2) ∈
        toOpenDownSet ⁻¹' (ofOpenDownSet ⁻¹' ({(1 : Fin 2)} : Set (Fin 2))) :=
      hpre (show (0 : Fin 2) ≤ 1 by decide) rfl
    exact absurd (Set.mem_singleton_iff.mp h0mem) (by decide)

/-- Positive Nachbin order-equalizer closure witness on `PaperLib.Order.OpenDownSet (Fin 2)`:
`{x | (1 : Fin 2) ≤ ofOpenDownSet x} = {toOpenDownSet 1}` is closed. -/
theorem isClosed_setOf_le_witness_fin2 :
    IsClosed {x : OpenDownSet (Fin 2) | (1 : Fin 2) ≤ ofOpenDownSet x} :=
  isClosed_setOf_le_of_upper_lower_semicontinuous
    (continuous_openDownSet_iff.mp continuous_id)
    (IsOrderUpperSemicontinuous.const (1 : Fin 2))

/-- Hypothesis-sharpness witness for
`PaperLib.Order.isClosed_setOf_le_of_upper_lower_semicontinuous`: dropping order-upper
semicontinuity on `g` allows `{x | g x ≤ f x}` to fail closedness, as witnessed by
`g = ofOpenDownSet` and `f = fun _ ↦ 0` on `PaperLib.Order.OpenDownSet (Fin 2)`. -/
theorem not_isClosed_setOf_le_without_upper_fin2 :
    IsOrderLowerSemicontinuous (fun _ : OpenDownSet (Fin 2) ↦ (0 : Fin 2)) ∧
      IsOrderLowerSemicontinuous (ofOpenDownSet : OpenDownSet (Fin 2) → Fin 2) ∧
      ¬ IsClosed {x : OpenDownSet (Fin 2) | ofOpenDownSet x ≤ (0 : Fin 2)} := by
  refine ⟨IsOrderLowerSemicontinuous.const 0, continuous_openDownSet_iff.mp continuous_id,
    fun hcl ↦ ?_⟩
  have hup := (isClosed_openDownSet_iff.mp hcl).2
  have h1mem : (1 : Fin 2) ∈ toOpenDownSet ⁻¹'
      {x : OpenDownSet (Fin 2) | ofOpenDownSet x ≤ (0 : Fin 2)} :=
    hup (show (0 : Fin 2) ≤ 1 by decide) (by decide : (0 : Fin 2) ≤ 0)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, ofOpenDownSet_toOpenDownSet] at h1mem
  exact absurd h1mem (by decide)

end Order.OpenDownSet

end Witnesses

end PaperLib
