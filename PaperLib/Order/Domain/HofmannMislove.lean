module

public import PaperLib.Topology.DomainTopology.CSpace
public import PaperLib.Topology.Order.ScottExponential
public import Mathlib.Order.PFilter
public import Mathlib.Topology.Order.Lattice

import PaperLib.Order.CompleteLattice.MeetContinuous
import PaperLib.Order.Domain.RoundedIdealCompletion
import PaperLib.Order.Frame.Regular
import PaperLib.Order.Heyting.Brouwerian
import PaperLib.Topology.Algebra.CompactSemilattice
import PaperLib.Topology.Order.ScottLawson
import PaperLib.Topology.Sets.SpecializationClosure.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.Order.DirSupClosed
import Mathlib.Order.Directed
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Ideal
import Mathlib.Order.ScottContinuity
import Mathlib.Order.UpperLower.Closure
import Mathlib.Order.Zorn
import Mathlib.Topology.Closure
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Inseparable
import Mathlib.Topology.Irreducible
import Mathlib.Topology.NhdsKer
import Mathlib.Topology.Order
import Mathlib.Topology.Order.LawsonTopology
import Mathlib.Topology.Order.LowerUpperTopology
import Mathlib.Topology.Order.ScottTopology
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Sober

/-!
# Continuous Lattices, Lawson Compactness, and the Hofmann–Mislove Theorem

Develops four central results of continuous lattice and domain theory under standard Lean axioms:
round and Scott-open filters, strong way-below interpolation and complete distributivity of Scott
opens, Lawson compactness and joint continuity of meets on continuous lattices, and the
Hofmann–Mislove duality between Scott-open filters and compact saturated subsets in quasi-sober
spaces.

## Main definitions

- `PaperLib.Order.HofmannMislove.IsRoundFilter`,
  `PaperLib.Order.HofmannMislove.IsScottOpenFilter`,
  `PaperLib.Order.HofmannMislove.ScottOpenFilter`: round filters, Scott-open filters, and bundled
  Scott-open filters on a preorder.
- `PaperLib.Order.HofmannMislove.completelyDistribLatticeScottOpens`: compatible
  `CompletelyDistribLattice` structure on Scott opens of a continuous complete lattice.
- `PaperLib.Order.HofmannMislove.scottOpenFilterOfCompactSaturated`,
  `PaperLib.Order.HofmannMislove.compactSaturatedKernel`: open-neighborhood filters of compact
  saturated subsets and kernels of Scott-open filters on `TopologicalSpace.Opens X`.
- `PaperLib.Order.HofmannMislove.hofmannMisloveOrderIso`,
  `PaperLib.Order.HofmannMislove.hofmannMisloveProperOrderIso`: order isomorphisms between
  (proper) Scott-open filters on `Opens X` and (nonempty) compact saturated subsets of a
  quasi-sober space `X`.

## Main results

- `PaperLib.Order.HofmannMislove.isRoundFilter_iff_isScottOpenFilter`,
  `PaperLib.Order.HofmannMislove.exists_scottOpenFilter_mem_subset_of_isOpen`,
  `PaperLib.Order.HofmannMislove.isCSpace_withScott_of_isContinuousPreorder`,
  `PaperLib.Order.HofmannMislove.wayBelow_interpolation_completelyDist_scottOpen`: equivalence of
  round and Scott-open filters, descending way-below filter local bases, the $c$-space property,
  and complete distributivity of Scott opens on continuous preorders and lattices.
- `PaperLib.Order.HofmannMislove.continuousInf_of_isLawson_isContinuousPreorder`,
  `PaperLib.Order.HofmannMislove.lawsonTopology_continuousLattice_compactHausd`: meet-continuity
  and joint Lawson continuity of meets on continuous complete lattices.
- `PaperLib.Order.HofmannMislove.mem_filter_iff_compactSaturatedKernel_subset`,
  `PaperLib.Order.HofmannMislove.hofmannMislove_scottOpenFilter_soberCompactBij`,
  `PaperLib.Order.HofmannMislove.hofmannMislove_withScott_of_isContinuousDcpo`: the
  Hofmann–Mislove theorem for quasi-sober spaces and continuous dcpos.
- `PaperLib.Order.HofmannMislove.exists_nontrivial_completeLattice_not_continuousInf_withLawson`,
  `PaperLib.Order.HofmannMislove.not_hofmannMislove_withScott_nat`: concrete nontrivial sharpness
  witnesses refuting Lawson meet continuity without continuity and Hofmann–Mislove without sobriety.

## References

- G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. Mislove, D. S. Scott,
  *Continuous Lattices and Domains*, Cambridge University Press, 2003, ISBN 0-521-80338-1.
- G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. W. Mislove, D. S. Scott,
  *A Compendium of Continuous Lattices*, Springer-Verlag, 1980, DOI 10.1007/978-3-642-67678-9.
- K. H. Hofmann, J. D. Lawson, *The spectral theory of distributive continuous lattices*,
  Trans. Amer. Math. Soc. 246 (1978), 285–310, DOI 10.1090/s0002-9947-1978-0515540-7.
- K. H. Hofmann, M. W. Mislove, *Local compactness and continuous lattices*, in: Continuous
  Lattices, Lecture Notes in Math. 871, Springer, 1981, DOI 10.1007/BFb0089908.
- K. Keimel, J. Paseka, *A direct proof of the Hofmann–Mislove theorem*, Proc. Amer. Math. Soc.
  120 (1994), 301–303, DOI 10.1090/s0002-9939-1994-1195723-0.
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

namespace PaperLib.Order.HofmannMislove

open _root_.Order _root_.Topology

universe u

/-! ### 1. Round Filters, Scott-Open Filters, Interpolation, and Complete Distributivity -/

section RoundAndScottOpenFilters

/-- A subset `F` of a preorder `L` is a *round filter* if it is an order filter (`Order.IsPFilter`)
and every `y ∈ F` admits `x ∈ F` with `Order.WayBelow x y`. -/
@[expose]
def IsRoundFilter {L : Type*} [Preorder L] (F : Set L) : Prop :=
  Order.IsPFilter F ∧ ∀ y ∈ F, ∃ x ∈ F, Order.WayBelow x y

/-- Definitional unfolding for `IsRoundFilter`. -/
theorem isRoundFilter_def {L : Type*} [Preorder L] (F : Set L) :
    IsRoundFilter F = (Order.IsPFilter F ∧ ∀ y ∈ F, ∃ x ∈ F, Order.WayBelow x y) := rfl

/-- Membership characterization for `IsRoundFilter`. -/
@[grind =] theorem isRoundFilter_iff {L : Type*} [Preorder L] {F : Set L} :
    IsRoundFilter F ↔ Order.IsPFilter F ∧ ∀ y ∈ F, ∃ x ∈ F, Order.WayBelow x y := Iff.rfl

/-- Every round filter is an order filter (`Order.IsPFilter`). -/
theorem IsRoundFilter.isPFilter {L : Type*} [Preorder L] {F : Set L} (hF : IsRoundFilter F) :
    Order.IsPFilter F := hF.1

/-- Every round filter is nonempty. -/
theorem IsRoundFilter.nonempty {L : Type*} [Preorder L] {F : Set L} (hF : IsRoundFilter F) :
    F.Nonempty := hF.1.toPFilter.nonempty

/-- Every round filter is downward-directed. -/
theorem IsRoundFilter.directed {L : Type*} [Preorder L] {F : Set L} (hF : IsRoundFilter F) :
    DirectedOn (· ≥ ·) F := hF.1.toPFilter.directed

/-- Every round filter is upward-closed. -/
theorem IsRoundFilter.mem_of_le {L : Type*} [Preorder L] {F : Set L} (hF : IsRoundFilter F)
    {x y : L} (hxy : x ≤ y) (hx : x ∈ F) : y ∈ F := hF.1.toPFilter.mem_of_le hxy hx

/-- Every round filter is an upper set. -/
theorem IsRoundFilter.isUpperSet {L : Type*} [Preorder L] {F : Set L} (hF : IsRoundFilter F) :
    IsUpperSet F := fun _ _ hxy hx ↦ hF.mem_of_le hxy hx

/-- Every element of a round filter admits an element of the filter way below it. -/
theorem IsRoundFilter.exists_wayBelow {L : Type*} [Preorder L] {F : Set L} (hF : IsRoundFilter F)
    {y : L} (hy : y ∈ F) : ∃ x ∈ F, Order.WayBelow x y := hF.2 y hy

/-- A subset `F` of a preorder `L` is a *Scott-open filter* if it is an order filter
(`Order.IsPFilter F`) and open in the Scott topology `Topology.scott L Set.univ`. -/
@[expose]
def IsScottOpenFilter {L : Type*} [Preorder L] (F : Set L) : Prop :=
  Order.IsPFilter F ∧ IsOpen[Topology.scott L Set.univ] F

/-- Definitional unfolding for `IsScottOpenFilter`. -/
theorem isScottOpenFilter_def {L : Type*} [Preorder L] (F : Set L) :
    IsScottOpenFilter F = (Order.IsPFilter F ∧ IsOpen[Topology.scott L Set.univ] F) := rfl

/-- Characterization of `IsScottOpenFilter`. -/
@[simp, grind =] theorem isScottOpenFilter_iff {L : Type*} [Preorder L] {F : Set L} :
    IsScottOpenFilter F ↔ Order.IsPFilter F ∧ IsOpen[Topology.scott L Set.univ] F := Iff.rfl

/-- Characterization of `IsScottOpenFilter` via openness in `Topology.WithScott L`. -/
theorem isScottOpenFilter_iff_isOpen_withScott {L : Type*} [Preorder L] {F : Set L} :
    IsScottOpenFilter F ↔ Order.IsPFilter F ∧ IsOpen (Topology.WithScott.ofScott ⁻¹' F) := Iff.rfl

/-- Characterization of `IsScottOpenFilter` via directed-supremum inaccessibility. -/
theorem isScottOpenFilter_iff_dirSupInacc {L : Type*} [Preorder L] {F : Set L} :
    IsScottOpenFilter F ↔ Order.IsPFilter F ∧ DirSupInacc F := by
  let _ : TopologicalSpace L := Topology.scott L Set.univ
  have _ : Topology.IsScott L Set.univ := ⟨rfl⟩
  rw [isScottOpenFilter_iff, Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ),
    dirSupInaccOn_univ]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂.2⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ _ hxy hx ↦ h₁.toPFilter.mem_of_le hxy hx, h₂⟩⟩

/-- Extraction of `Order.IsPFilter` from `IsScottOpenFilter`. -/
theorem IsScottOpenFilter.isPFilter {L : Type*} [Preorder L] {F : Set L}
    (hF : IsScottOpenFilter F) : Order.IsPFilter F := hF.1

/-- Extraction of Scott-openness from `IsScottOpenFilter`. -/
theorem IsScottOpenFilter.isOpen_scott {L : Type*} [Preorder L] {F : Set L}
    (hF : IsScottOpenFilter F) : IsOpen[Topology.scott L Set.univ] F := hF.2

/-- Extraction of `WithScott` openness from `IsScottOpenFilter`. -/
theorem IsScottOpenFilter.isOpen_withScott {L : Type*} [Preorder L] {F : Set L}
    (hF : IsScottOpenFilter F) : IsOpen (Topology.WithScott.ofScott ⁻¹' F) := hF.2

/-- Every Scott-open filter is nonempty. -/
theorem IsScottOpenFilter.nonempty {L : Type*} [Preorder L] {F : Set L}
    (hF : IsScottOpenFilter F) : F.Nonempty := hF.1.toPFilter.nonempty

/-- Every Scott-open filter is downward-directed. -/
theorem IsScottOpenFilter.directed {L : Type*} [Preorder L] {F : Set L}
    (hF : IsScottOpenFilter F) : DirectedOn (· ≥ ·) F := hF.1.toPFilter.directed

/-- Every Scott-open filter is upward-closed. -/
theorem IsScottOpenFilter.mem_of_le {L : Type*} [Preorder L] {F : Set L}
    (hF : IsScottOpenFilter F) {x y : L} (hxy : x ≤ y) (hx : x ∈ F) : y ∈ F :=
  hF.1.toPFilter.mem_of_le hxy hx

/-- Every Scott-open filter is an upper set. -/
theorem IsScottOpenFilter.isUpperSet {L : Type*} [Preorder L] {F : Set L}
    (hF : IsScottOpenFilter F) : IsUpperSet F := fun _ _ hxy hx ↦ hF.mem_of_le hxy hx

/-- Every Scott-open filter is inaccessible by directed suprema. -/
theorem IsScottOpenFilter.dirSupInacc {L : Type*} [Preorder L] {F : Set L}
    (hF : IsScottOpenFilter F) : DirSupInacc F := (isScottOpenFilter_iff_dirSupInacc.mp hF).2

/-- In any meet-semilattice with top, `F` is a Scott-open filter iff it is Scott-open, contains
`⊤`, and is closed under binary meets. -/
theorem isScottOpenFilter_iff_of_semilatticeInf {L : Type*} [SemilatticeInf L] [OrderTop L]
    {F : Set L} :
    IsScottOpenFilter F ↔
      IsOpen[Topology.scott L Set.univ] F ∧ (⊤ : L) ∈ F ∧ ∀ x y : L, x ∈ F → y ∈ F → x ⊓ y ∈ F := by
  let _ : TopologicalSpace L := Topology.scott L Set.univ
  have _ : Topology.IsScott L Set.univ := ⟨rfl⟩
  constructor
  · intro hF
    refine ⟨hF.isOpen_scott, hF.1.toPFilter.top_mem, fun x y hx hy ↦ ?_⟩
    obtain ⟨z, hz, hzx, hzy⟩ := hF.directed x hx y hy
    exact hF.mem_of_le (le_inf hzx hzy) hz
  · rintro ⟨hopen, htop, hinf⟩
    refine ⟨Order.IsPFilter.of_def ⟨⊤, htop⟩ (fun x hx y hy ↦ ⟨x ⊓ y, hinf x y hx hy,
      inf_le_left, inf_le_right⟩) (fun hle hx ↦ ?_), hopen⟩
    exact Topology.IsScott.isUpperSet_of_isOpen (D := univ) hopen hle hx

/-- In any preorder `L`, every round filter is a Scott-open filter. -/
theorem IsRoundFilter.isScottOpenFilter {L : Type*} [Preorder L] {F : Set L}
    (hF : IsRoundFilter F) : IsScottOpenFilter F := by
  refine isScottOpenFilter_iff_dirSupInacc.mpr ⟨hF.isPFilter, fun D hDne hDdir u hDlub huF ↦ ?_⟩
  obtain ⟨x, hxF, hxu⟩ := hF.exists_wayBelow huF
  obtain ⟨d, hdD, hxd⟩ := (Order.wayBelow_iff.mp hxu) u hDne hDdir hDlub le_rfl
  exact ⟨d, hdD, hF.mem_of_le hxd hxF⟩

/-- On any continuous preorder (and in particular any continuous dcpo or continuous lattice), a
subset is a round filter if and only if it is a Scott-open filter. -/
theorem isRoundFilter_iff_isScottOpenFilter {L : Type*} [Preorder L] [Order.IsContinuousPreorder L]
    {F : Set L} : IsRoundFilter F ↔ IsScottOpenFilter F := by
  refine ⟨IsRoundFilter.isScottOpenFilter, fun hF ↦ ⟨hF.isPFilter, fun y hyF ↦ ?_⟩⟩
  let _ : TopologicalSpace L := Topology.scott L Set.univ
  have _ : Topology.IsScott L Set.univ := ⟨rfl⟩
  exact ((Topology.IsScott.isOpen_iff_wayBelow (P := L)).mp hF.isOpen_scott).2 y hyF

/-- Bundled Scott-open filters on a preorder `L`. -/
@[ext]
structure ScottOpenFilter (L : Type*) [Preorder L] where
  /-- The underlying set of elements in the filter. -/
  carrier : Set L
  /-- Witness that `carrier` is a Scott-open order filter. -/
  isScottOpenFilter' : IsScottOpenFilter carrier

namespace ScottOpenFilter

section Basic

variable {L : Type*} [Preorder L]

/-- The carrier projection of `ScottOpenFilter L` is injective. -/
theorem carrier_injective : Function.Injective (carrier : ScottOpenFilter L → Set L) :=
  fun _ _ h ↦ ScottOpenFilter.ext h

instance : SetLike (ScottOpenFilter L) L where
  coe := ScottOpenFilter.carrier
  coe_injective := carrier_injective

instance : PartialOrder (ScottOpenFilter L) := fast_instance% .ofSetLike (ScottOpenFilter L)

instance : CanLift (Set L) (ScottOpenFilter L) (↑) IsScottOpenFilter where
  prf s hs := ⟨⟨s, hs⟩, rfl⟩

/-- Construct a `ScottOpenFilter L` from a set and a proof of `IsScottOpenFilter`. -/
@[expose] def ofSet (s : Set L) (hs : IsScottOpenFilter s) : ScottOpenFilter L := ⟨s, hs⟩

/-- Definitional unfolding for `ScottOpenFilter.ofSet`. -/
theorem ofSet_def (s : Set L) (hs : IsScottOpenFilter s) : ofSet s hs = ⟨s, hs⟩ := rfl

/-- Coercion from `ScottOpenFilter.ofSet s hs` to `Set L` equals `s`. -/
@[simp, grind =] theorem coe_ofSet (s : Set L) (hs : IsScottOpenFilter s) :
    ((ofSet s hs : ScottOpenFilter L) : Set L) = s := rfl

/-- Membership characterization for `ScottOpenFilter.ofSet`. -/
@[simp, grind =] theorem mem_ofSet_iff {s : Set L} {hs : IsScottOpenFilter s} {x : L} :
    x ∈ ofSet s hs ↔ x ∈ s := Iff.rfl

/-- Coercion from `ScottOpenFilter.mk s hs` to `Set L` equals `s`. -/
@[simp, grind =] theorem coe_mk (s : Set L) (hs : IsScottOpenFilter s) :
    ((⟨s, hs⟩ : ScottOpenFilter L) : Set L) = s := rfl

/-- Membership characterization for `ScottOpenFilter.mk`. -/
@[simp, grind =] theorem mem_mk {s : Set L} {hs : IsScottOpenFilter s} {x : L} :
    x ∈ (⟨s, hs⟩ : ScottOpenFilter L) ↔ x ∈ s := Iff.rfl

/-- `ℱ.carrier` coincides with the coercion `(ℱ : Set L)`. -/
@[simp] theorem carrier_eq_coe (ℱ : ScottOpenFilter L) : ℱ.carrier = (ℱ : Set L) := rfl

/-- Reconstructing `ScottOpenFilter` from its coercion yields the original filter. -/
@[simp] theorem mk_coe (ℱ : ScottOpenFilter L) :
    (⟨(ℱ : Set L), ℱ.isScottOpenFilter'⟩ : ScottOpenFilter L) = ℱ := rfl

/-- The coercion `(↑) : ScottOpenFilter L → Set L` is injective. -/
theorem coe_injective : Function.Injective ((↑) : ScottOpenFilter L → Set L) := carrier_injective

/-- Extensionality for `ScottOpenFilter L` in terms of set coercions. -/
theorem ext_coe {ℱ₁ ℱ₂ : ScottOpenFilter L} (h : (ℱ₁ : Set L) = ℱ₂) : ℱ₁ = ℱ₂ := SetLike.ext' h

/-- Order on `ScottOpenFilter L` is inclusion of underlying sets. -/
@[grind =] theorem le_iff_subset {ℱ₁ ℱ₂ : ScottOpenFilter L} : ℱ₁ ≤ ℱ₂ ↔ (ℱ₁ : Set L) ⊆ ℱ₂ :=
  Iff.rfl

/-- Every bundled `ScottOpenFilter` satisfies `IsScottOpenFilter`. -/
protected theorem isScottOpenFilter (ℱ : ScottOpenFilter L) : IsScottOpenFilter (ℱ : Set L) :=
  ℱ.isScottOpenFilter'

/-- Every bundled `ScottOpenFilter` is an order filter. -/
protected theorem isPFilter (ℱ : ScottOpenFilter L) : Order.IsPFilter (ℱ : Set L) :=
  ℱ.isScottOpenFilter'.isPFilter

/-- Every bundled `ScottOpenFilter` is nonempty. -/
protected theorem nonempty (ℱ : ScottOpenFilter L) : (ℱ : Set L).Nonempty :=
  ℱ.isScottOpenFilter'.nonempty

/-- Every bundled `ScottOpenFilter` is downward-directed. -/
protected theorem directed (ℱ : ScottOpenFilter L) : DirectedOn (· ≥ ·) (ℱ : Set L) :=
  ℱ.isScottOpenFilter'.directed

/-- Every bundled `ScottOpenFilter` is upward-closed. -/
theorem mem_of_le (ℱ : ScottOpenFilter L) {x y : L} (hxy : x ≤ y) (hx : x ∈ ℱ) : y ∈ ℱ :=
  ℱ.isScottOpenFilter'.mem_of_le hxy hx

/-- Every bundled `ScottOpenFilter` is an upper set. -/
theorem isUpperSet (ℱ : ScottOpenFilter L) : IsUpperSet (ℱ : Set L) :=
  ℱ.isScottOpenFilter'.isUpperSet

/-- Every bundled `ScottOpenFilter` is open in `Topology.scott L Set.univ`. -/
theorem isOpen_scott (ℱ : ScottOpenFilter L) : IsOpen[Topology.scott L Set.univ] (ℱ : Set L) :=
  ℱ.isScottOpenFilter'.isOpen_scott

/-- Every bundled `ScottOpenFilter` is open in `Topology.WithScott L`. -/
theorem isOpen_withScott (ℱ : ScottOpenFilter L) :
    IsOpen (Topology.WithScott.ofScott ⁻¹' (ℱ : Set L)) := ℱ.isScottOpenFilter'.isOpen_withScott

/-- Every bundled `ScottOpenFilter` is directed-supremum inaccessible. -/
theorem dirSupInacc (ℱ : ScottOpenFilter L) : DirSupInacc (ℱ : Set L) :=
  ℱ.isScottOpenFilter'.dirSupInacc

/-- In a continuous preorder, every `ScottOpenFilter` is a round filter. -/
theorem isRoundFilter [Order.IsContinuousPreorder L] (ℱ : ScottOpenFilter L) :
    IsRoundFilter (ℱ : Set L) := isRoundFilter_iff_isScottOpenFilter.mpr ℱ.isScottOpenFilter

/-- Construct a `ScottOpenFilter L` from any round filter. -/
@[expose] def ofRoundFilter (s : Set L) (hs : IsRoundFilter s) : ScottOpenFilter L :=
  ofSet s hs.isScottOpenFilter

/-- Unfolding formula for `ScottOpenFilter.ofRoundFilter`. -/
theorem ofRoundFilter_def (s : Set L) (hs : IsRoundFilter s) :
    ofRoundFilter s hs = ofSet s hs.isScottOpenFilter := rfl

/-- Coercion from `ScottOpenFilter.ofRoundFilter s hs` to `Set L` equals `s`. -/
@[simp, grind =] theorem coe_ofRoundFilter (s : Set L) (hs : IsRoundFilter s) :
    ((ofRoundFilter s hs : ScottOpenFilter L) : Set L) = s := rfl

/-- Membership characterization for `ScottOpenFilter.ofRoundFilter`. -/
@[simp, grind =] theorem mem_ofRoundFilter_iff {s : Set L} {hs : IsRoundFilter s} {x : L} :
    x ∈ ofRoundFilter s hs ↔ x ∈ s := Iff.rfl

/-- Convert a `ScottOpenFilter L` to an `Order.PFilter L`. -/
@[expose] def toPFilter (ℱ : ScottOpenFilter L) : Order.PFilter L := ℱ.isPFilter.toPFilter

/-- Definitional unfolding for `ScottOpenFilter.toPFilter`. -/
theorem toPFilter_def (ℱ : ScottOpenFilter L) : ℱ.toPFilter = ℱ.isPFilter.toPFilter := rfl

/-- Membership in `ℱ.toPFilter` coincides with membership in `ℱ`. -/
@[simp, grind =] theorem mem_toPFilter_iff {ℱ : ScottOpenFilter L} {x : L} :
    x ∈ ℱ.toPFilter ↔ x ∈ ℱ := Iff.rfl

/-- View a `ScottOpenFilter L` as an open set in `Topology.WithScott L`. -/
@[expose] def toOpens (ℱ : ScottOpenFilter L) : TopologicalSpace.Opens (Topology.WithScott L) :=
  ⟨Topology.WithScott.ofScott ⁻¹' (ℱ : Set L), ℱ.isOpen_withScott⟩

/-- Definitional unfolding for `ScottOpenFilter.toOpens`. -/
theorem toOpens_def (ℱ : ScottOpenFilter L) :
    ℱ.toOpens = ⟨Topology.WithScott.ofScott ⁻¹' (ℱ : Set L), ℱ.isOpen_withScott⟩ := rfl

/-- Membership characterization for `ScottOpenFilter.toOpens`. -/
@[simp, grind =] theorem mem_toOpens_iff {ℱ : ScottOpenFilter L} {x : Topology.WithScott L} :
    x ∈ ℱ.toOpens ↔ Topology.WithScott.ofScott x ∈ ℱ := Iff.rfl

/-- A `ScottOpenFilter L` is *proper* if its underlying set is not all of `L`. -/
@[expose] def IsProper (ℱ : ScottOpenFilter L) : Prop := (ℱ : Set L) ≠ Set.univ

/-- Definitional unfolding for `ScottOpenFilter.IsProper`. -/
theorem isProper_def (ℱ : ScottOpenFilter L) : ℱ.IsProper = ((ℱ : Set L) ≠ Set.univ) := rfl

/-- Characterization of `ScottOpenFilter.IsProper`. -/
@[simp, grind =] theorem isProper_iff (ℱ : ScottOpenFilter L) :
    ℱ.IsProper ↔ (ℱ : Set L) ≠ Set.univ := Iff.rfl

end Basic

/-- Canonical order isomorphism identifying `ScottOpenFilter L` with
`ScottOpenFilter (Topology.WithScott L)`. -/
def withScottOrderIso (L : Type*) [Preorder L] :
    ScottOpenFilter L ≃o ScottOpenFilter (Topology.WithScott L) where
  toFun ℱ := ⟨Topology.WithScott.ofScott ⁻¹' (ℱ : Set L),
    ⟨Order.IsPFilter.of_def ℱ.nonempty ℱ.directed (fun hxy hx ↦ ℱ.mem_of_le hxy hx),
     ℱ.isOpen_scott⟩⟩
  invFun 𝒢 := ⟨Topology.WithScott.toScott ⁻¹' (𝒢 : Set (Topology.WithScott L)),
    ⟨Order.IsPFilter.of_def 𝒢.nonempty 𝒢.directed (fun hxy hx ↦ 𝒢.mem_of_le hxy hx),
     𝒢.isOpen_scott⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Evaluation of `ScottOpenFilter.withScottOrderIso`. -/
@[simp, grind =] theorem mem_withScottOrderIso_iff {L : Type*} [Preorder L]
    {ℱ : ScottOpenFilter L} {x : Topology.WithScott L} :
    x ∈ withScottOrderIso L ℱ ↔ Topology.WithScott.ofScott x ∈ ℱ := Iff.rfl

/-- Evaluation of `(ScottOpenFilter.withScottOrderIso L).symm`. -/
@[simp, grind =] theorem mem_withScottOrderIso_symm_iff {L : Type*} [Preorder L]
    {𝒢 : ScottOpenFilter (Topology.WithScott L)} {x : L} :
    x ∈ (withScottOrderIso L).symm 𝒢 ↔ Topology.WithScott.toScott x ∈ 𝒢 := Iff.rfl

section LatticeOps
variable {L : Type*}

/-- Every `ScottOpenFilter` on a meet-semilattice is closed under binary meets. -/
theorem inf_mem [SemilatticeInf L] {ℱ : ScottOpenFilter L} {x y : L} (hx : x ∈ ℱ) (hy : y ∈ ℱ) :
    x ⊓ y ∈ ℱ := ℱ.toPFilter.inf_mem hx hy

/-- Membership of `x ⊓ y` in a `ScottOpenFilter` on a meet-semilattice. -/
@[simp, grind =] theorem inf_mem_iff [SemilatticeInf L] {ℱ : ScottOpenFilter L} {x y : L} :
    x ⊓ y ∈ ℱ ↔ x ∈ ℱ ∧ y ∈ ℱ := ℱ.toPFilter.inf_mem_iff

/-- Every `ScottOpenFilter` on a preorder with `⊤` contains `⊤`. -/
@[simp] theorem top_mem [Preorder L] [OrderTop L] (ℱ : ScottOpenFilter L) : (⊤ : L) ∈ ℱ :=
  ℱ.toPFilter.top_mem

/-- The improper Scott-open filter `Set.univ` when `L` has a bottom element `⊥`. -/
@[expose] def topFilter [Preorder L] [OrderBot L] : ScottOpenFilter L :=
  ofSet Set.univ
    ⟨Order.IsPFilter.of_def ⟨⊥, Set.mem_univ _⟩
      (fun _ _ _ _ ↦ ⟨⊥, Set.mem_univ _, bot_le, bot_le⟩) (fun _ _ ↦ Set.mem_univ _),
     @isOpen_univ L (Topology.scott L Set.univ)⟩

instance [Preorder L] [OrderBot L] : OrderTop (ScottOpenFilter L) where
  top := topFilter
  le_top _ _ _ := Set.mem_univ _

instance [Preorder L] [OrderBot L] : Inhabited (ScottOpenFilter L) := ⟨⊤⟩

/-- The underlying set of `⊤ : ScottOpenFilter L` is `Set.univ`. -/
@[simp, grind =] theorem coe_top [Preorder L] [OrderBot L] :
    ((⊤ : ScottOpenFilter L) : Set L) = Set.univ := rfl

/-- Every element belongs to `⊤ : ScottOpenFilter L`. -/
@[simp] theorem mem_top [Preorder L] [OrderBot L] (x : L) : x ∈ (⊤ : ScottOpenFilter L) :=
  Set.mem_univ x

/-- On a preorder with `⊥`, a `ScottOpenFilter` is proper iff `⊥ ∉ ℱ`. -/
theorem isProper_iff_bot_notMem [Preorder L] [OrderBot L] {ℱ : ScottOpenFilter L} :
    ℱ.IsProper ↔ (⊥ : L) ∉ ℱ := by
  rw [isProper_iff]
  exact ⟨fun hne hbot ↦ hne (Set.eq_univ_iff_forall.mpr fun x ↦ ℱ.mem_of_le bot_le hbot),
    fun hbot heq ↦ hbot (by rw [← SetLike.mem_coe, heq]; exact Set.mem_univ _)⟩

/-- On a preorder with `⊥`, a `ScottOpenFilter` is proper iff `ℱ ≠ ⊤`. -/
theorem isProper_iff_ne_top [Preorder L] [OrderBot L] {ℱ : ScottOpenFilter L} :
    ℱ.IsProper ↔ ℱ ≠ ⊤ := by
  rw [isProper_iff, ← coe_top (L := L)]
  exact not_congr SetLike.coe_set_eq

end LatticeOps
end ScottOpenFilter

section InterpolationAndLocalBasis

private noncomputable def descendingWayBelowSeq {L : Type*} [Preorder L]
    [Order.IsContinuousPreorder L] {x y : L} (hxy : Order.WayBelow x y) :
    ℕ → {z : L // Order.WayBelow x z} :=
  let step (a : {z : L // Order.WayBelow x z}) : {z : L // Order.WayBelow x z} :=
    ⟨(Order.WayBelow.exists_between a.2).choose, (Order.WayBelow.exists_between a.2).choose_spec.1⟩
  Nat.rec (step ⟨y, hxy⟩) fun _ a ↦ step a

private lemma descendingWayBelowSeq_step {L : Type*} [Preorder L]
    [Order.IsContinuousPreorder L] {x y : L} (hxy : Order.WayBelow x y) (n : ℕ) :
    Order.WayBelow (descendingWayBelowSeq hxy (n + 1)).1 (descendingWayBelowSeq hxy n).1 :=
  (Order.WayBelow.exists_between (descendingWayBelowSeq hxy n).2).choose_spec.2

private lemma descendingWayBelowSeq_zero {L : Type*} [Preorder L]
    [Order.IsContinuousPreorder L] {x y : L} (hxy : Order.WayBelow x y) :
    Order.WayBelow (descendingWayBelowSeq hxy 0).1 y :=
  (Order.WayBelow.exists_between hxy).choose_spec.2

private lemma descendingWayBelowSeq_antitone {L : Type*} [Preorder L]
    [Order.IsContinuousPreorder L] {x y : L} (hxy : Order.WayBelow x y) :
    Antitone (fun n ↦ (descendingWayBelowSeq hxy n).1) :=
  antitone_nat_of_succ_le fun n ↦ (descendingWayBelowSeq_step hxy n).le_of_preorder

/-- **Descending Way-Below Chain Filter Construction**: in any continuous preorder `L`, if
`Order.WayBelow x y`, there exists a `ScottOpenFilter L` (in fact a round filter) `ℱ` with
`y ∈ ℱ` and `(ℱ : Set L) ⊆ Order.wayBelowIoi x`. -/
theorem exists_scottOpenFilter_mem_subset_wayBelowIoi {L : Type*} [Preorder L]
    [Order.IsContinuousPreorder L] {x y : L} (hxy : Order.WayBelow x y) :
    ∃ ℱ : ScottOpenFilter L, y ∈ ℱ ∧ (ℱ : Set L) ⊆ Order.wayBelowIoi x := by
  let s : ℕ → {z : L // Order.WayBelow x z} := descendingWayBelowSeq hxy
  let F : Set L := {z : L | ∃ n : ℕ, (s n).1 ≤ z}
  have hyF : y ∈ F := ⟨0, (descendingWayBelowSeq_zero hxy).le_of_preorder⟩
  have hFround : IsRoundFilter F := by
    refine ⟨Order.IsPFilter.of_def ⟨y, hyF⟩ (fun z₁ ⟨n₁, hz₁⟩ z₂ ⟨n₂, hz₂⟩ ↦ ?_) ?_, ?_⟩
    · refine ⟨(s (max n₁ n₂)).1, ⟨max n₁ n₂, le_rfl⟩, ?_, ?_⟩
      · exact (descendingWayBelowSeq_antitone hxy (le_max_left n₁ n₂)).trans hz₁
      · exact (descendingWayBelowSeq_antitone hxy (le_max_right n₁ n₂)).trans hz₂
    · intro a b hab ⟨n, hna⟩
      exact ⟨n, hna.trans hab⟩
    · intro z ⟨n, hnz⟩
      exact ⟨(s (n + 1)).1, ⟨n + 1, le_rfl⟩, (descendingWayBelowSeq_step hxy n).mono le_rfl hnz⟩
  refine ⟨ScottOpenFilter.ofRoundFilter F hFround, hyF, fun z ⟨n, hnz⟩ ↦ ?_⟩
  exact Order.mem_wayBelowIoi_iff.mpr ((s n).2.mono le_rfl hnz)

/-- **Scott-Open Filter Local Basis**: in any continuous preorder `L`, every Scott-open
neighborhood `U` of `y : L` contains a Scott-open filter `ℱ` containing `y`. -/
theorem exists_scottOpenFilter_mem_subset_of_isOpen {L : Type*} [Preorder L]
    [Order.IsContinuousPreorder L] {y : L} {U : Set L}
    (hU : IsOpen[Topology.scott L Set.univ] U) (hyU : y ∈ U) :
    ∃ ℱ : ScottOpenFilter L, y ∈ ℱ ∧ (ℱ : Set L) ⊆ U := by
  let _ : TopologicalSpace L := Topology.scott L Set.univ
  have _ : Topology.IsScott L Set.univ := ⟨rfl⟩
  have hUboth := (Topology.IsScott.isOpen_iff_wayBelow (P := L)).mp hU
  obtain ⟨x, hxU, hxy⟩ := hUboth.2 y hyU
  obtain ⟨ℱ, hyℱ, hℱsub⟩ := exists_scottOpenFilter_mem_subset_wayBelowIoi hxy
  exact ⟨ℱ, hyℱ, hℱsub.trans ((Order.wayBelowIoi_subset_Ici x).trans (hUboth.1.Ici_subset hxU))⟩

/-- In `Topology.WithScott L` for a continuous preorder `L`, every open neighborhood `U` of `y`
contains a `ScottOpenFilter (Topology.WithScott L)` containing `y`. -/
theorem exists_scottOpenFilter_mem_subset_of_isOpen_withScott {L : Type*} [Preorder L]
    [Order.IsContinuousPreorder L] {y : Topology.WithScott L} {U : Set (Topology.WithScott L)}
    (hU : IsOpen U) (hyU : y ∈ U) :
    ∃ ℱ : ScottOpenFilter (Topology.WithScott L), y ∈ ℱ ∧ (ℱ : Set (Topology.WithScott L)) ⊆ U :=
  exists_scottOpenFilter_mem_subset_of_isOpen hU hyU

/-- The neighborhood filter `𝓝 y` in `Topology.WithScott L` for a continuous preorder `L` admits
a basis of Scott-open filters containing `y`. -/
theorem nhds_hasBasis_scottOpenFilter_withScott {L : Type*} [Preorder L]
    [Order.IsContinuousPreorder L] (y : Topology.WithScott L) :
    (𝓝 y).HasBasis (fun ℱ : ScottOpenFilter (Topology.WithScott L) ↦ y ∈ ℱ)
      (fun ℱ ↦ (ℱ : Set (Topology.WithScott L))) := by
  refine ⟨fun s ↦ ?_⟩
  rw [mem_nhds_iff]
  constructor
  · rintro ⟨U, hUs, hUopen, hyU⟩
    obtain ⟨ℱ, hyℱ, hℱU⟩ := exists_scottOpenFilter_mem_subset_of_isOpen_withScott hUopen hyU
    exact ⟨ℱ, hyℱ, hℱU.trans hUs⟩
  · rintro ⟨ℱ, hyℱ, hℱs⟩
    exact ⟨(ℱ : Set (Topology.WithScott L)), hℱs, ℱ.isOpen_withScott, hyℱ⟩

/-- The neighborhood filter `𝓝 y` in any continuous preorder equipped with the Scott topology
admits a basis of Scott-open filters containing `y`. -/
theorem nhds_hasBasis_scottOpenFilter {L : Type*} [Preorder L] [TopologicalSpace L]
    [Topology.IsScott L Set.univ] [Order.IsContinuousPreorder L] (y : L) :
    (𝓝 y).HasBasis (fun ℱ : ScottOpenFilter L ↦ y ∈ ℱ) (fun ℱ ↦ (ℱ : Set L)) := by
  refine ⟨fun s ↦ ?_⟩
  rw [mem_nhds_iff]
  constructor
  · rintro ⟨U, hUs, hUopen, hyU⟩
    have hU' : IsOpen[Topology.scott L Set.univ] U :=
      Topology.IsScott.topology_eq L Set.univ ▸ hUopen
    obtain ⟨ℱ, hyℱ, hℱU⟩ := exists_scottOpenFilter_mem_subset_of_isOpen hU' hyU
    exact ⟨ℱ, hyℱ, hℱU.trans hUs⟩
  · rintro ⟨ℱ, hyℱ, hℱs⟩
    have hℱopen : IsOpen (ℱ : Set L) :=
      (Topology.IsScott.topology_eq L Set.univ).symm ▸ ℱ.isOpen_scott
    exact ⟨(ℱ : Set L), hℱs, hℱopen, hyℱ⟩

/-- For any continuous preorder `P`, the Scott space `Topology.WithScott P` is a $c$-space
(`TopologicalSpace.IsCSpace`). -/
theorem isCSpace_withScott_of_isContinuousPreorder (P : Type*) [Preorder P]
    [Order.IsContinuousPreorder P] : TopologicalSpace.IsCSpace (Topology.WithScott P) := by
  refine TopologicalSpace.isCSpace_iff.mpr fun x U hU hxU ↦ ?_
  obtain ⟨y, hyU, hyx⟩ :=
    ((Topology.IsScott.isOpen_iff_wayBelow (P := Topology.WithScott P)).mp hU).2 x hxU
  refine ⟨y, hyU, mem_interior.mpr ⟨Order.wayBelowIoi y, fun z hz ↦ ?_,
    Topology.IsScott.isOpen_wayBelowIoi y, hyx⟩⟩
  rw [mem_ofPred_eq, specializes_iff_mem_closure, Topology.IsScott.closure_singleton]
  exact Order.wayBelowIoi_subset_Ici y hz

/-- Explicit `CompletelyDistribLattice` structure on `TopologicalSpace.Opens (Topology.WithScott L)`
for every continuous complete lattice `L`, extending the canonical `CompleteLattice` structure. -/
@[expose, instance_reducible]
noncomputable def completelyDistribLatticeScottOpens (L : Type u) [CompleteLattice L]
    [Order.IsContinuousPreorder L] :
    CompletelyDistribLattice (TopologicalSpace.Opens (Topology.WithScott L)) :=
  let _ : TopologicalSpace.IsCSpace (Topology.WithScott L) :=
    isCSpace_withScott_of_isContinuousPreorder L
  TopologicalSpace.IsCSpace.completelyDistribLatticeOpens

/-- The `CompleteLattice` underlying `completelyDistribLatticeScottOpens L` coincides with the
canonical `CompleteLattice` on `TopologicalSpace.Opens (Topology.WithScott L)`. -/
theorem completelyDistribLatticeScottOpens_toCompleteLattice (L : Type u) [CompleteLattice L]
    [Order.IsContinuousPreorder L] :
    (completelyDistribLatticeScottOpens L).toCompleteLattice =
      (inferInstance : CompleteLattice (TopologicalSpace.Opens (Topology.WithScott L))) := rfl

/-- **Interpolation, Scott-Open Filter Local Basis, and Complete Distributivity**: for every
continuous complete lattice `L`, proves strong way-below interpolation, Scott-openness and
topological basis of `Order.wayBelowIoi`, the Scott-open filter local basis,
`Order.IsCompletelyDistributive`, and a compatible `CompletelyDistribLattice` on Scott opens. -/
theorem wayBelow_interpolation_completelyDist_scottOpen (L : Type u)
    [CompleteLattice L] [Order.IsContinuousPreorder L] :
    (∀ ⦃x z : L⦄, Order.WayBelow x z → ∃ y : L, Order.WayBelow x y ∧ Order.WayBelow y z) ∧
      (∀ x : Topology.WithScott L, IsOpen (Order.wayBelowIoi x)) ∧
      TopologicalSpace.IsTopologicalBasis
        (Set.range (Order.wayBelowIoi : Topology.WithScott L → Set (Topology.WithScott L))) ∧
      (∀ y : Topology.WithScott L,
        (𝓝 y).HasBasis (fun ℱ : ScottOpenFilter (Topology.WithScott L) ↦ y ∈ ℱ)
          (fun ℱ ↦ (ℱ : Set (Topology.WithScott L)))) ∧
      Order.IsCompletelyDistributive (TopologicalSpace.Opens (Topology.WithScott L)) ∧
      (∃ inst : CompletelyDistribLattice (TopologicalSpace.Opens (Topology.WithScott L)),
        inst.toCompleteLattice =
          (inferInstance : CompleteLattice (TopologicalSpace.Opens (Topology.WithScott L)))) :=
  ⟨fun _ _ hxz ↦ Order.WayBelow.exists_between hxz,
   fun x ↦ Topology.IsScott.isOpen_wayBelowIoi x,
   Topology.IsScott.isTopologicalBasis_wayBelowIoi,
   fun y ↦ nhds_hasBasis_scottOpenFilter_withScott y,
   Order.IsContinuousPreorder.isCompletelyDistributive_scottOpens L,
   ⟨completelyDistribLatticeScottOpens L, completelyDistribLatticeScottOpens_toCompleteLattice L⟩⟩

end InterpolationAndLocalBasis
end RoundAndScottOpenFilters

/-! ### 2. Lawson Compactness and Meet Continuity on Continuous Lattices -/

section LawsonMeetContinuity

private theorem isMeetContinuous_of_isContinuousPreorder (L : Type*) [CompleteLattice L]
    [Order.IsContinuousPreorder L] : CompleteLattice.IsMeetContinuous L where
  inf_sSup_eq x D hDne hDdir := by
    refine le_antisymm ?_ (iSup₂_le fun d hd ↦ inf_le_inf_left x (le_sSup hd))
    rw [← Order.sSup_wayBelow_eq (x ⊓ sSup D)]
    refine sSup_le fun w hw ↦ ?_
    have hwD : Order.WayBelow w (sSup D) := hw.mono le_rfl inf_le_right
    obtain ⟨d, hdD, hwd⟩ := (Order.wayBelow_iff_sSup.mp hwD) hDne hDdir le_rfl
    exact (le_inf (hw.le.trans inf_le_left) hwd).trans (le_iSup₂ (f := fun d' _ ↦ x ⊓ d') d hdD)

/-- In any continuous complete lattice, right-meeting `a ↦ a ⊓ b` is Scott-continuous. -/
theorem scottContinuous_inf_right {L : Type*} [CompleteLattice L] [Order.IsContinuousPreorder L]
    (b : L) : ScottContinuous (fun a : L ↦ a ⊓ b) := by
  have _ : CompleteLattice.IsMeetContinuous L := isMeetContinuous_of_isContinuousPreorder L
  intro D hDne hDdir u hDlub
  dsimp only
  rw [← hDlub.sSup_eq, CompleteLattice.IsMeetContinuous.sSup_inf_eq hDne hDdir b]
  have himg : (⨆ d ∈ D, d ⊓ b) = sSup ((fun d : L ↦ d ⊓ b) '' D) := by rw [sSup_image]
  rw [himg]
  exact isLUB_sSup ((fun d : L ↦ d ⊓ b) '' D)

/-- In any continuous complete lattice, left-meeting `b ↦ a ⊓ b` is Scott-continuous. -/
theorem scottContinuous_inf_left {L : Type*} [CompleteLattice L] [Order.IsContinuousPreorder L]
    (a : L) : ScottContinuous (fun b : L ↦ a ⊓ b) := by
  simpa only [inf_comm] using scottContinuous_inf_right a

/-- In any continuous complete lattice equipped with the Lawson topology, right-meeting
`a ↦ a ⊓ b` is continuous. -/
theorem continuous_inf_right_of_isLawson {L : Type*} [CompleteLattice L]
    [Order.IsContinuousPreorder L] [TopologicalSpace L] [Topology.IsLawson L] (b : L) :
    Continuous (fun a : L ↦ a ⊓ b) := by
  let f : L → L := fun a ↦ a ⊓ b
  have hlaw : ‹TopologicalSpace L› = Topology.lower L ⊓ Topology.scott L Set.univ :=
    Topology.IsLawson.topology_eq_lawson
  have hcont :
      @Continuous L L ‹TopologicalSpace L› (Topology.lower L ⊓ Topology.scott L Set.univ) f := by
    refine (continuous_inf_rng (t₂ := Topology.lower L) (t₃ := Topology.scott L Set.univ)).mpr
      ⟨?_, ?_⟩
    · have hlower_eq : Topology.lower L = generateFrom {s : Set L | ∃ c : L, (Ici c)ᶜ = s} := rfl
      change @Continuous L L ‹TopologicalSpace L› (Topology.lower L) f
      rw [hlower_eq]
      refine continuous_generateFrom_iff.mpr ?_
      rintro _ ⟨c, rfl⟩
      change IsOpen ((f ⁻¹' Set.Ici c)ᶜ)
      by_cases hcb : c ≤ b
      · have hpre : f ⁻¹' Set.Ici c = Set.Ici c := by
          ext a; simp only [f, mem_preimage, mem_Ici, le_inf_iff, hcb, and_true]
        rw [hpre, isOpen_compl_iff]
        have hcl : IsClosed[Topology.lower L] (Set.Ici c) := by
          let _ : TopologicalSpace L := Topology.lower L
          have _ : Topology.IsLower L := ⟨rfl⟩
          exact isClosed_Ici
        exact hcl.mono (hlaw.symm ▸ Topology.lawson_le_lower)
      · have hpre : f ⁻¹' Set.Ici c = ∅ := by
          ext a; simp only [f, mem_preimage, mem_Ici, le_inf_iff, mem_empty_iff_false, iff_false]
          exact fun ⟨_, hbad⟩ ↦ hcb hbad
        rw [hpre, compl_empty]
        exact isOpen_univ
    · have hscott : @Continuous L L (Topology.scott L Set.univ) (Topology.scott L Set.univ) f := by
        let _ : TopologicalSpace L := Topology.scott L Set.univ
        have _ : Topology.IsScott L Set.univ := ⟨rfl⟩
        exact (Topology.IsScott.scottContinuousOn_iff_continuous (D := univ)
          (fun _ _ _ ↦ trivial)).mp (scottContinuousOn_univ.mpr (scottContinuous_inf_right b))
      exact continuous_le_dom (hlaw.symm ▸ Topology.lawson_le_scott) hscott
  rwa [← hlaw] at hcont

/-- In any continuous complete lattice equipped with the Lawson topology, left-meeting
`b ↦ a ⊓ b` is continuous. -/
theorem continuous_inf_left_of_isLawson {L : Type*} [CompleteLattice L]
    [Order.IsContinuousPreorder L] [TopologicalSpace L] [Topology.IsLawson L] (a : L) :
    Continuous (fun b : L ↦ a ⊓ b) := by
  simpa only [inf_comm] using continuous_inf_right_of_isLawson a

/-- **Lawson Joint Continuity of Meet on Continuous Lattices**: binary meet is jointly continuous
(`ContinuousInf L`) on every continuous complete lattice with the Lawson topology. -/
theorem continuousInf_of_isLawson_isContinuousPreorder (L : Type*) [CompleteLattice L]
    [Order.IsContinuousPreorder L] [TopologicalSpace L] [Topology.IsLawson L] :
    ContinuousInf L := by
  have _ : CompactSpace L := Topology.IsLawson.compactSpace L
  have _ : T2Space L := Topology.IsLawson.t2Space L
  exact ContinuousInf.of_compactSpace_t2_separatelyContinuousInf L
    continuous_inf_right_of_isLawson continuous_inf_left_of_isLawson

/-- **Fundamental Theorem of the Lawson Topology on Continuous Lattices**: every continuous
complete lattice equipped with the Lawson topology is compact, Hausdorff, order-closed, normal, and
satisfies `ContinuousInf L`. -/
theorem lawsonTopology_continuousLattice_compactHausd (L : Type*) [CompleteLattice L]
    [Order.IsContinuousPreorder L] [TopologicalSpace L] [Topology.IsLawson L] :
    CompactSpace L ∧ T2Space L ∧ OrderClosedTopology L ∧ NormalSpace L ∧ ContinuousInf L :=
  ⟨Topology.IsLawson.compactSpace L, Topology.IsLawson.t2Space L,
   Topology.IsLawson.orderClosedTopology L, Topology.IsLawson.normalSpace L,
   continuousInf_of_isLawson_isContinuousPreorder L⟩

/-- `Topology.WithLawson L` corollary of `lawsonTopology_continuousLattice_compactHausd`. -/
theorem lawsonTopology_withLawson_continuousLattice_compactHausd (L : Type*) [CompleteLattice L]
    [Order.IsContinuousPreorder L] :
    CompactSpace (Topology.WithLawson L) ∧ T2Space (Topology.WithLawson L) ∧
      OrderClosedTopology (Topology.WithLawson L) ∧ NormalSpace (Topology.WithLawson L) ∧
      ContinuousInf (Topology.WithLawson L) :=
  lawsonTopology_continuousLattice_compactHausd (Topology.WithLawson L)

end LawsonMeetContinuity

/-! ### 3. The Hofmann–Mislove Theorem -/

section HofmannMislove

private lemma exists_le_of_directedOn_finset {P : Type*} [Preorder P] {𝒟 : Set P}
    (hne : 𝒟.Nonempty) (hdir : DirectedOn (· ≤ ·) 𝒟) (t : Finset P) (ht : ↑t ⊆ 𝒟) :
    ∃ W ∈ 𝒟, ∀ V ∈ t, V ≤ W := by
  classical
  induction t using Finset.induction with
  | empty =>
    obtain ⟨W₀, hW₀⟩ := hne
    exact ⟨W₀, hW₀, fun _ hmem ↦ False.elim (Finset.notMem_empty _ hmem)⟩
  | @insert a s _ ih =>
    have ha𝒟 : a ∈ 𝒟 := ht (Finset.mem_insert_self a s)
    obtain ⟨W₁, hW₁𝒟, hW₁⟩ := ih fun x hx ↦ ht (Finset.mem_insert_of_mem hx)
    obtain ⟨W, hW𝒟, haW, hW₁W⟩ := hdir a ha𝒟 W₁ hW₁𝒟
    refine ⟨W, hW𝒟, fun V hV ↦ ?_⟩
    rcases Finset.mem_insert.mp hV with rfl | hVs
    · exact haW
    · exact (hW₁ V hVs).trans hW₁W

/-- The Scott-open filter `{U : Opens X | K.1 ⊆ U}` of open neighborhoods of a compact
saturated subset `K : {K : Set X // TopologicalSpace.IsCompactSaturated K}`. -/
@[expose] def scottOpenFilterOfCompactSaturated {X : Type*} [TopologicalSpace X]
    (K : {K : Set X // TopologicalSpace.IsCompactSaturated K}) :
    ScottOpenFilter (TopologicalSpace.Opens X) :=
  ScottOpenFilter.ofSet {U : TopologicalSpace.Opens X | K.1 ⊆ U} <| by
    refine isScottOpenFilter_iff_dirSupInacc.mpr ⟨?_, ?_⟩
    · refine Order.IsPFilter.of_def ⟨⊤, Set.subset_univ _⟩ ?_
        (fun hUV hKU ↦ Set.Subset.trans hKU hUV)
      rintro U hKU V hKV
      exact ⟨U ⊓ V, Set.subset_inter hKU hKV, inf_le_left, inf_le_right⟩
    · intro 𝒟 h𝒟ne h𝒟dir U h𝒟lub hKU
      have hKU' : K.1 ⊆ (U : Set X) := hKU
      have hcov : K.1 ⊆ ⋃ W ∈ 𝒟, (W : Set X) := by
        simpa only [← h𝒟lub.sSup_eq, TopologicalSpace.Opens.coe_sSup] using hKU'
      obtain ⟨b', hb'𝒟, hb'fin, hKcov⟩ := K.2.isCompact.elim_finite_subcover_image
        (fun (W : TopologicalSpace.Opens X) (_ : W ∈ 𝒟) ↦ W.isOpen) hcov
      obtain ⟨W, hW𝒟, hWmax⟩ := exists_le_of_directedOn_finset h𝒟ne h𝒟dir hb'fin.toFinset
        (fun V hV ↦ hb'𝒟 (hb'fin.mem_toFinset.mp hV))
      refine ⟨W, hW𝒟, fun x hxK ↦ ?_⟩
      obtain ⟨V, hVb', hxV⟩ := Set.mem_iUnion₂.mp (hKcov hxK)
      exact (hWmax V (hb'fin.mem_toFinset.mpr hVb')) hxV

/-- Definitional unfolding for `scottOpenFilterOfCompactSaturated`. -/
theorem scottOpenFilterOfCompactSaturated_def {X : Type*} [TopologicalSpace X]
    (K : {K : Set X // TopologicalSpace.IsCompactSaturated K}) :
    (scottOpenFilterOfCompactSaturated K : Set (TopologicalSpace.Opens X)) =
      {U : TopologicalSpace.Opens X | K.1 ⊆ U} := rfl

/-- Membership characterization for `scottOpenFilterOfCompactSaturated`. -/
@[simp, grind =] theorem mem_scottOpenFilterOfCompactSaturated_iff {X : Type*} [TopologicalSpace X]
    {K : {K : Set X // TopologicalSpace.IsCompactSaturated K}} {U : TopologicalSpace.Opens X} :
    U ∈ scottOpenFilterOfCompactSaturated K ↔ K.1 ⊆ U := Iff.rfl

/-- Antitonicity of `scottOpenFilterOfCompactSaturated`. -/
theorem scottOpenFilterOfCompactSaturated_anti {X : Type*} [TopologicalSpace X] :
    Antitone (scottOpenFilterOfCompactSaturated (X := X)) :=
  fun _ _ hK₁₂ _ hU ↦ Set.Subset.trans hK₁₂ hU

/-- The kernel `⋂ U ∈ ℱ, (U : Set X)` of a Scott-open filter `ℱ` on `TopologicalSpace.Opens X`. -/
@[expose] def compactSaturatedKernel {X : Type*} [TopologicalSpace X]
    (ℱ : ScottOpenFilter (TopologicalSpace.Opens X)) : Set X := ⋂ U ∈ ℱ, (U : Set X)

/-- Definitional unfolding for `compactSaturatedKernel`. -/
theorem compactSaturatedKernel_def {X : Type*} [TopologicalSpace X]
    (ℱ : ScottOpenFilter (TopologicalSpace.Opens X)) :
    compactSaturatedKernel ℱ = ⋂ U ∈ ℱ, (U : Set X) := rfl

/-- Membership characterization for `compactSaturatedKernel`. -/
@[grind =] theorem mem_compactSaturatedKernel_iff {X : Type*} [TopologicalSpace X]
    {ℱ : ScottOpenFilter (TopologicalSpace.Opens X)} {x : X} :
    x ∈ compactSaturatedKernel ℱ ↔ ∀ U : TopologicalSpace.Opens X, U ∈ ℱ → x ∈ U := Set.mem_iInter₂

/-- For every Scott-open filter `ℱ` on `Opens X`, its kernel `compactSaturatedKernel ℱ` is
saturated (`StableUnderGeneralization`). -/
theorem stableUnderGeneralization_compactSaturatedKernel {X : Type*} [TopologicalSpace X]
    (ℱ : ScottOpenFilter (TopologicalSpace.Opens X)) :
    StableUnderGeneralization (compactSaturatedKernel ℱ) := by
  intro x y hxy hy
  rw [mem_compactSaturatedKernel_iff] at hy ⊢
  exact fun U hU ↦ hxy.mem_open U.isOpen (hy U hU)

/-- **Hofmann–Mislove Kernel Filter Membership Theorem**: in a quasi-sober space `X`, an open set
`V` belongs to a Scott-open filter `ℱ` on `Opens X` if and only if `compactSaturatedKernel ℱ ⊆ V`,
proved via Zorn's lemma on `{W : Opens X | V ≤ W ∧ W ∉ ℱ}` and sobriety. -/
theorem mem_filter_iff_compactSaturatedKernel_subset {X : Type*} [TopologicalSpace X] [QuasiSober X]
    (ℱ : ScottOpenFilter (TopologicalSpace.Opens X)) (V : TopologicalSpace.Opens X) :
    V ∈ ℱ ↔ compactSaturatedKernel ℱ ⊆ V := by
  refine ⟨fun hV x hx ↦ mem_compactSaturatedKernel_iff.mp hx V hV, fun hKV ↦ ?_⟩
  by_contra hVnot
  let 𝒮 : Set (TopologicalSpace.Opens X) := {W : TopologicalSpace.Opens X | V ≤ W ∧ W ∉ ℱ}
  obtain ⟨M, hVM, hMmax⟩ := zorn_le_nonempty₀ 𝒮 (fun 𝒞 h𝒞𝒮 h𝒞chain y hy𝒞 ↦ by
    refine ⟨sSup 𝒞, ⟨(h𝒞𝒮 hy𝒞).1.trans (le_sSup hy𝒞), fun hsupℱ ↦ ?_⟩,
      fun _ hz𝒞 ↦ le_sSup hz𝒞⟩
    obtain ⟨W, hW𝒞, hWℱ⟩ := ℱ.dirSupInacc ⟨y, hy𝒞⟩ h𝒞chain.directedOn (isLUB_sSup 𝒞) hsupℱ
    exact (h𝒞𝒮 hW𝒞).2 hWℱ) V ⟨le_rfl, hVnot⟩
  have hMnot : M ∉ ℱ := hMmax.prop.2
  let F : Set X := (M : Set X)ᶜ
  have hFne : F.Nonempty := by
    by_contra hFemp
    rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff, ← TopologicalSpace.Opens.coe_top] at hFemp
    exact hMnot (TopologicalSpace.Opens.ext hFemp ▸ ℱ.top_mem)
  have hFirr : IsIrreducible F := by
    refine ⟨hFne, fun A B hA hB ⟨x₁, hx₁F, hx₁A⟩ ⟨x₂, hx₂F, hx₂B⟩ ↦ ?_⟩
    let Ao : TopologicalSpace.Opens X := ⟨A, hA⟩
    let Bo : TopologicalSpace.Opens X := ⟨B, hB⟩
    have hMA : M ⊔ Ao ∈ ℱ := by
      by_contra hnot
      exact hx₁F (hMmax.le_of_ge ⟨hVM.trans le_sup_left, hnot⟩ le_sup_left (Or.inr hx₁A))
    have hMB : M ⊔ Bo ∈ ℱ := by
      by_contra hnot
      exact hx₂F (hMmax.le_of_ge ⟨hVM.trans le_sup_left, hnot⟩ le_sup_left (Or.inr hx₂B))
    have hMAB : M ⊔ (Ao ⊓ Bo) ∈ ℱ := by rw [sup_inf_left]; exact ℱ.inf_mem hMA hMB
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hABle : Ao ⊓ Bo ≤ M := fun z hz ↦ by
      by_contra hzM
      have hmem : z ∈ F ∩ (A ∩ B) := ⟨hzM, hz⟩
      rw [hdisj] at hmem; exact hmem
    exact hMnot (sup_of_le_left hABle ▸ hMAB)
  obtain ⟨x, hxgen⟩ := QuasiSober.sober hFirr M.isOpen.isClosed_compl
  have hxV : x ∉ (V : Set X) := fun hxV ↦ hxgen.mem (hVM hxV)
  have hxK : x ∈ compactSaturatedKernel ℱ := by
    rw [mem_compactSaturatedKernel_iff]
    intro U hUℱ; by_contra hxU
    have hFU : F ⊆ (U : Set X)ᶜ :=
      hxgen.def ▸ closure_minimal (Set.singleton_subset_iff.mpr hxU) U.isOpen.isClosed_compl
    have hUM : U ≤ M := fun z hzU ↦ by by_contra hzM; exact hFU hzM hzU
    exact hMnot (ℱ.mem_of_le hUM hUℱ)
  exact hxV (hKV hxK)

/-- In a quasi-sober space `X`, the kernel `compactSaturatedKernel ℱ` of every Scott-open filter
`ℱ` on `Opens X` is compact and saturated (`TopologicalSpace.IsCompactSaturated`). -/
theorem isCompactSaturated_compactSaturatedKernel {X : Type*} [TopologicalSpace X] [QuasiSober X]
    (ℱ : ScottOpenFilter (TopologicalSpace.Opens X)) :
    TopologicalSpace.IsCompactSaturated (compactSaturatedKernel ℱ) := by
  classical
  refine ⟨isCompact_of_finite_subcover fun {ι} U hUopen hcov ↦ ?_,
    stableUnderGeneralization_compactSaturatedKernel ℱ⟩
  let Uo : ι → TopologicalSpace.Opens X := fun i ↦ ⟨U i, hUopen i⟩
  let Wall : TopologicalSpace.Opens X := ⨆ i, Uo i
  have hWallℱ : Wall ∈ ℱ := (mem_filter_iff_compactSaturatedKernel_subset ℱ Wall).mpr fun x hx ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx)
    rw [TopologicalSpace.Opens.coe_iSup]
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  let 𝒟 : Set (TopologicalSpace.Opens X) := Set.range fun s : Finset ι ↦ s.sup Uo
  have h𝒟ne : 𝒟.Nonempty := ⟨⊥, ∅, by simp⟩
  have h𝒟dir : DirectedOn (· ≤ ·) 𝒟 := by
    rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩
    exact ⟨(s₁ ∪ s₂).sup Uo, ⟨s₁ ∪ s₂, rfl⟩,
      Finset.sup_mono Finset.subset_union_left, Finset.sup_mono Finset.subset_union_right⟩
  have h𝒟lub : IsLUB 𝒟 Wall := by
    refine ⟨?_, fun B hB ↦ iSup_le fun i ↦ ?_⟩
    · rintro _ ⟨s, rfl⟩; exact Finset.sup_le fun i _ ↦ le_iSup Uo i
    · have hi : Uo i = ({i} : Finset ι).sup Uo := by simp
      exact hi ▸ hB ⟨{i}, rfl⟩
  obtain ⟨_, ⟨s, rfl⟩, hsℱ⟩ := ℱ.dirSupInacc h𝒟ne h𝒟dir h𝒟lub hWallℱ
  have hKs := (mem_filter_iff_compactSaturatedKernel_subset ℱ _).mp hsℱ
  refine ⟨s, fun x hx ↦ ?_⟩
  have hx' : x ∈ ((s.sup Uo : TopologicalSpace.Opens X) : Set X) := hKs hx
  rw [TopologicalSpace.Opens.coe_finset_sup, Finset.sup_eq_iSup] at hx'
  simpa only [iSup_eq_iUnion, Set.mem_iUnion, Function.comp_apply, Uo,
    TopologicalSpace.Opens.coe_mk] using hx'

private lemma sInter_opens_superset_eq_of_isCompactSaturated {X : Type*} [TopologicalSpace X]
    (K : {K : Set X // TopologicalSpace.IsCompactSaturated K}) :
    (⋂ (U : TopologicalSpace.Opens X) (_ : K.1 ⊆ U), (U : Set X)) = K.1 := by
  refine Subset.antisymm (fun x hx ↦ ?_) (Set.subset_iInter₂ fun _ hKU ↦ hKU)
  by_contra hxK
  let U : TopologicalSpace.Opens X := ⟨(closure ({x} : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hKU : K.1 ⊆ U := fun y hyK hycl ↦
    hxK (K.2.stableUnderGeneralization (specializes_iff_mem_closure.mpr hycl) hyK)
  exact ((Set.mem_iInter₂.mp hx) U hKU) (subset_closure (Set.mem_singleton x))

/-- **Hofmann–Mislove Order Isomorphism**: in any quasi-sober space `X`, `ScottOpenFilter (Opens X)`
is order-isomorphic to `({K : Set X // TopologicalSpace.IsCompactSaturated K})ᵒᵈ`. -/
@[expose] noncomputable def hofmannMisloveOrderIso {X : Type*} [TopologicalSpace X] [QuasiSober X] :
    ScottOpenFilter (TopologicalSpace.Opens X) ≃o
      ({K : Set X // TopologicalSpace.IsCompactSaturated K})ᵒᵈ where
  toFun ℱ := OrderDual.toDual
    ⟨compactSaturatedKernel ℱ, isCompactSaturated_compactSaturatedKernel ℱ⟩
  invFun K := scottOpenFilterOfCompactSaturated K.ofDual
  left_inv ℱ := by
    ext U; change U ∈ scottOpenFilterOfCompactSaturated _ ↔ U ∈ ℱ
    rw [mem_scottOpenFilterOfCompactSaturated_iff]
    exact (mem_filter_iff_compactSaturatedKernel_subset ℱ U).symm
  right_inv K := by
    apply OrderDual.ofDual.injective; apply Subtype.ext
    change compactSaturatedKernel (scottOpenFilterOfCompactSaturated K.ofDual) = K.ofDual.1
    rw [compactSaturatedKernel_def]
    simpa only [mem_scottOpenFilterOfCompactSaturated_iff] using
      sInter_opens_superset_eq_of_isCompactSaturated K.ofDual
  map_rel_iff' {ℱ₁ ℱ₂} := by
    rw [Equiv.coe_fn_mk, OrderDual.toDual_le_toDual, Subtype.mk_le_mk]
    refine ⟨fun hsub U hU₁ ↦ ?_, fun hle x hx₂ ↦ ?_⟩
    · rw [mem_filter_iff_compactSaturatedKernel_subset] at hU₁ ⊢; exact hsub.trans hU₁
    · rw [mem_compactSaturatedKernel_iff] at hx₂ ⊢; exact fun U hU₁ ↦ hx₂ U (hle hU₁)

/-- Coercion formula for `hofmannMisloveOrderIso`. -/
@[simp, grind =] theorem coe_hofmannMisloveOrderIso_apply {X : Type*} [TopologicalSpace X]
    [QuasiSober X] (ℱ : ScottOpenFilter (TopologicalSpace.Opens X)) :
    ((hofmannMisloveOrderIso ℱ).ofDual : {K : Set X // TopologicalSpace.IsCompactSaturated K}).1 =
      compactSaturatedKernel ℱ := rfl

/-- Inverse evaluation formula for `hofmannMisloveOrderIso`. -/
@[simp, grind =] theorem hofmannMisloveOrderIso_symm_apply {X : Type*} [TopologicalSpace X]
    [QuasiSober X] (K : ({K : Set X // TopologicalSpace.IsCompactSaturated K})ᵒᵈ) :
    hofmannMisloveOrderIso.symm K = scottOpenFilterOfCompactSaturated K.ofDual := rfl

/-- In a quasi-sober space `X`, a Scott-open filter `ℱ` on `Opens X` is proper iff its kernel
`compactSaturatedKernel ℱ` is nonempty. -/
theorem isProper_iff_nonempty_compactSaturatedKernel {X : Type*} [TopologicalSpace X] [QuasiSober X]
    (ℱ : ScottOpenFilter (TopologicalSpace.Opens X)) :
    ℱ.IsProper ↔ (compactSaturatedKernel ℱ).Nonempty := by
  rw [ScottOpenFilter.isProper_iff_bot_notMem, mem_filter_iff_compactSaturatedKernel_subset]
  change ¬ (compactSaturatedKernel ℱ ⊆ ∅) ↔ (compactSaturatedKernel ℱ).Nonempty
  rw [Set.subset_empty_iff, Set.nonempty_iff_ne_empty]

/-- **Hofmann–Mislove Proper-Filter Restriction**: in any quasi-sober space `X`, proper Scott-open
filters on `TopologicalSpace.Opens X` are order-isomorphic to
`({K : Set X // K.Nonempty ∧ TopologicalSpace.IsCompactSaturated K})ᵒᵈ`. -/
@[expose] noncomputable def hofmannMisloveProperOrderIso {X : Type*} [TopologicalSpace X]
    [QuasiSober X] :
    {ℱ : ScottOpenFilter (TopologicalSpace.Opens X) // ℱ.IsProper} ≃o
      ({K : Set X // K.Nonempty ∧ TopologicalSpace.IsCompactSaturated K})ᵒᵈ where
  toFun ℱ := OrderDual.toDual
    ⟨compactSaturatedKernel ℱ.1, (isProper_iff_nonempty_compactSaturatedKernel ℱ.1).mp ℱ.2,
     isCompactSaturated_compactSaturatedKernel ℱ.1⟩
  invFun Q :=
    ⟨scottOpenFilterOfCompactSaturated ⟨Q.ofDual.1, Q.ofDual.2.2⟩, by
      rw [ScottOpenFilter.isProper_iff_bot_notMem, mem_scottOpenFilterOfCompactSaturated_iff]
      intro hbot; obtain ⟨_, hx⟩ := Q.ofDual.2.1; exact hbot hx⟩
  left_inv ℱ := by
    apply Subtype.ext; ext U; change U ∈ scottOpenFilterOfCompactSaturated _ ↔ U ∈ ℱ.1
    rw [mem_scottOpenFilterOfCompactSaturated_iff]
    exact (mem_filter_iff_compactSaturatedKernel_subset ℱ.1 U).symm
  right_inv Q := by
    apply OrderDual.ofDual.injective; apply Subtype.ext
    change compactSaturatedKernel
      (scottOpenFilterOfCompactSaturated ⟨Q.ofDual.1, Q.ofDual.2.2⟩) = Q.ofDual.1
    rw [compactSaturatedKernel_def]
    simpa only [mem_scottOpenFilterOfCompactSaturated_iff] using
      sInter_opens_superset_eq_of_isCompactSaturated ⟨Q.ofDual.1, Q.ofDual.2.2⟩
  map_rel_iff' {ℱ₁ ℱ₂} := by
    rw [Equiv.coe_fn_mk, OrderDual.toDual_le_toDual, Subtype.mk_le_mk]
    refine ⟨fun hsub U hU₁ ↦ ?_, fun hle x hx₂ ↦ ?_⟩
    · rw [mem_filter_iff_compactSaturatedKernel_subset] at hU₁ ⊢; exact hsub.trans hU₁
    · rw [mem_compactSaturatedKernel_iff] at hx₂ ⊢; exact fun U hU₁ ↦ hx₂ U (hle hU₁)

/-- Coercion formula for `hofmannMisloveProperOrderIso`. -/
@[simp, grind =] theorem coe_hofmannMisloveProperOrderIso_apply {X : Type*} [TopologicalSpace X]
    [QuasiSober X] (ℱ : {ℱ : ScottOpenFilter (TopologicalSpace.Opens X) // ℱ.IsProper}) :
    ((hofmannMisloveProperOrderIso ℱ).ofDual :
      {K : Set X // K.Nonempty ∧ TopologicalSpace.IsCompactSaturated K}).1 =
      compactSaturatedKernel ℱ.1 := rfl

/-- Inverse evaluation formula for `hofmannMisloveProperOrderIso`. -/
@[simp, grind =] theorem coe_hofmannMisloveProperOrderIso_symm_val {X : Type*} [TopologicalSpace X]
    [QuasiSober X] (Q : ({K : Set X // K.Nonempty ∧ TopologicalSpace.IsCompactSaturated K})ᵒᵈ) :
    (hofmannMisloveProperOrderIso.symm Q).1 =
      scottOpenFilterOfCompactSaturated ⟨Q.ofDual.1, Q.ofDual.2.2⟩ := rfl

/-- **Hofmann–Mislove Theorem**: in every quasi-sober (in particular, sober) space `X`, Scott-open
filters on `TopologicalSpace.Opens X` (resp. proper Scott-open filters) are in order-reversing
bijection with `({K : Set X // TopologicalSpace.IsCompactSaturated K})ᵒᵈ` (resp.
`({K : Set X // K.Nonempty ∧ TopologicalSpace.IsCompactSaturated K})ᵒᵈ`), via
`scottOpenFilterOfCompactSaturated` and `compactSaturatedKernel`. -/
theorem hofmannMislove_scottOpenFilter_soberCompactBij (X : Type*) [TopologicalSpace X]
    [QuasiSober X] :
    Nonempty (ScottOpenFilter (TopologicalSpace.Opens X) ≃o
      ({K : Set X // TopologicalSpace.IsCompactSaturated K})ᵒᵈ) ∧
      Nonempty ({ℱ : ScottOpenFilter (TopologicalSpace.Opens X) // ℱ.IsProper} ≃o
        ({K : Set X // K.Nonempty ∧ TopologicalSpace.IsCompactSaturated K})ᵒᵈ) ∧
      (∀ ℱ : ScottOpenFilter (TopologicalSpace.Opens X),
        TopologicalSpace.IsCompactSaturated (compactSaturatedKernel ℱ) ∧
          ∀ V : TopologicalSpace.Opens X, V ∈ ℱ ↔ compactSaturatedKernel ℱ ⊆ V) ∧
      (∀ K : {K : Set X // TopologicalSpace.IsCompactSaturated K},
        compactSaturatedKernel (scottOpenFilterOfCompactSaturated K) = K.1) :=
  ⟨⟨hofmannMisloveOrderIso⟩, ⟨hofmannMisloveProperOrderIso⟩,
   fun ℱ ↦ ⟨isCompactSaturated_compactSaturatedKernel ℱ,
     fun V ↦ mem_filter_iff_compactSaturatedKernel_subset ℱ V⟩,
   fun K ↦ by
     rw [compactSaturatedKernel_def]
     simpa only [mem_scottOpenFilterOfCompactSaturated_iff] using
       sInter_opens_superset_eq_of_isCompactSaturated K⟩

/-- **Hofmann–Mislove for Continuous Dcpos**: every continuous dcpo equipped with its Scott
topology satisfies the Hofmann–Mislove duality theorem. -/
theorem hofmannMislove_withScott_of_isContinuousDcpo (P : Type*) [PartialOrder P]
    [Order.IsDirectedComplete P] [Order.IsContinuousPreorder P] :
    Nonempty (ScottOpenFilter (TopologicalSpace.Opens (Topology.WithScott P)) ≃o
      ({K : Set (Topology.WithScott P) // TopologicalSpace.IsCompactSaturated K})ᵒᵈ) ∧
      Nonempty ({ℱ : ScottOpenFilter (TopologicalSpace.Opens (Topology.WithScott P)) //
        ℱ.IsProper} ≃o
        ({K : Set (Topology.WithScott P) //
          K.Nonempty ∧ TopologicalSpace.IsCompactSaturated K})ᵒᵈ) :=
  let h := hofmannMislove_scottOpenFilter_soberCompactBij (Topology.WithScott P)
  ⟨h.1, h.2.1⟩

end HofmannMislove

/-! ### 4. `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: `{true}` is a proper round Scott-open filter in `Bool`. -/
def principalTrueScottOpenFilterBool : ScottOpenFilter Bool :=
  ScottOpenFilter.ofRoundFilter ({true} : Set Bool) <| by
    refine ⟨Order.IsPFilter.of_def ⟨true, rfl⟩ ?_ ?_, fun y hy ↦ ?_⟩
    · rintro x rfl y rfl; exact ⟨true, rfl, le_rfl, le_rfl⟩
    · rintro a b hab rfl; simpa only [Set.mem_singleton_iff] using Bool.eq_true_of_true_le hab
    · obtain rfl := Set.mem_singleton_iff.mp hy
      exact ⟨true, rfl, (Order.wayBelow_self_iff_isCompactElement).mpr
        (Order.TotallyBelow.wayBelow Order.totallyBelow_true_true)⟩

/-- `principalTrueScottOpenFilterBool` is proper (`false ∉ {true}`). -/
theorem isProper_principalTrueScottOpenFilterBool : principalTrueScottOpenFilterBool.IsProper := by
  rw [ScottOpenFilter.isProper_iff_bot_notMem]
  exact fun hbot ↦ Bool.false_ne_true (Set.mem_singleton_iff.mp hbot)

/-- Positive `[Nontrivial]` witness: `{S : Set ℕ | 0 ∈ S}` is a proper round Scott-open filter in
`Set ℕ`. -/
def zeroMemScottOpenFilterSetNat : ScottOpenFilter (Set ℕ) :=
  ScottOpenFilter.ofRoundFilter {S : Set ℕ | 0 ∈ S} <| by
    refine ⟨Order.IsPFilter.of_def ⟨Set.univ, Set.mem_univ 0⟩ ?_ (fun hab ha ↦ hab ha),
      fun S hS ↦ ?_⟩
    · rintro A hA B hB; exact ⟨A ∩ B, ⟨hA, hB⟩, Set.inter_subset_left, Set.inter_subset_right⟩
    · refine ⟨{0}, Set.mem_singleton 0, ?_⟩
      have hk : IsCompactElement ({0} : Set ℕ) :=
        Order.isCompactElement_set_iff_isKuratowskiFinite.mpr (Order.isKuratowskiFinite_singleton 0)
      exact hk.wayBelow_of_le (Set.singleton_subset_iff.mpr hS)

/-- `zeroMemScottOpenFilterSetNat` is proper (`∅ ∉ {S | 0 ∈ S}`). -/
theorem isProper_zeroMemScottOpenFilterSetNat : zeroMemScottOpenFilterSetNat.IsProper := by
  rw [ScottOpenFilter.isProper_iff_bot_notMem]; exact fun hbot ↦ Set.notMem_empty 0 hbot

/-- Negative separation witness on `Set ℕ`: `{Set.univ}` is an `Order.IsPFilter` on `Set ℕ`, yet
neither a Scott-open filter nor a round filter (`Set.univ = ⋃ n, {k | k ≤ n}`). -/
theorem isPFilter_not_isScottOpenFilter_singleton_univ_set_nat :
    Order.IsPFilter ({(Set.univ : Set ℕ)} : Set (Set ℕ)) ∧
      ¬ IsScottOpenFilter ({(Set.univ : Set ℕ)} : Set (Set ℕ)) ∧
      ¬ IsRoundFilter ({(Set.univ : Set ℕ)} : Set (Set ℕ)) := by
  have hnotS : ¬ IsScottOpenFilter ({(Set.univ : Set ℕ)} : Set (Set ℕ)) := by
    intro hS
    let D : Set (Set ℕ) := Set.range fun n : ℕ ↦ {k : ℕ | k ≤ n}
    have hDne : D.Nonempty := ⟨{k : ℕ | k ≤ 0}, 0, rfl⟩
    have hDdir : DirectedOn (· ≤ ·) D := by
      rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      exact ⟨{k : ℕ | k ≤ max m n}, ⟨max m n, rfl⟩,
        fun k hk ↦ le_trans hk (le_max_left m n), fun k hk ↦ le_trans hk (le_max_right m n)⟩
    have hDlub : IsLUB D (Set.univ : Set ℕ) :=
      ⟨fun _ _ ↦ Set.subset_univ _, fun B hB n _ ↦ hB ⟨n, rfl⟩ (show n ≤ n from le_rfl)⟩
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hS.dirSupInacc hDne hDdir hDlub (Set.mem_singleton Set.univ)
    rw [Set.mem_singleton_iff] at hn
    dsimp only at hn
    have hmem : n + 1 ∈ ({k : ℕ | k ≤ n} : Set ℕ) := hn.symm ▸ Set.mem_univ _
    exact Nat.not_succ_le_self n hmem
  refine ⟨Order.IsPFilter.of_def ⟨Set.univ, rfl⟩ ?_ ?_, hnotS, fun hR ↦ hnotS hR.isScottOpenFilter⟩
  · rintro A rfl B rfl; exact ⟨Set.univ, rfl, le_rfl, le_rfl⟩
  · rintro A B hAB rfl; exact Set.eq_univ_of_univ_subset hAB

/-- Positive `[Nontrivial]` witnesses on `Bool`, `Set ℕ`, `Set.Icc (0 : ℝ) 1`, and `Prop` for
Scott-open filter local bases, Lawson compact-Hausdorff-`ContinuousInf`, and Hofmann–Mislove. -/
private theorem witness_positive_continuousLattices :
    (∀ y : Topology.WithScott Bool,
      (𝓝 y).HasBasis (fun ℱ : ScottOpenFilter (Topology.WithScott Bool) ↦ y ∈ ℱ)
        (fun ℱ ↦ (ℱ : Set (Topology.WithScott Bool)))) ∧
      (∀ y : Topology.WithScott (Set ℕ),
        (𝓝 y).HasBasis (fun ℱ : ScottOpenFilter (Topology.WithScott (Set ℕ)) ↦ y ∈ ℱ)
          (fun ℱ ↦ (ℱ : Set (Topology.WithScott (Set ℕ))))) ∧
      (∀ y : Topology.WithScott (Set.Icc (0 : ℝ) 1),
        (𝓝 y).HasBasis (fun ℱ : ScottOpenFilter (Topology.WithScott (Set.Icc (0 : ℝ) 1)) ↦ y ∈ ℱ)
          (fun ℱ ↦ (ℱ : Set (Topology.WithScott (Set.Icc (0 : ℝ) 1))))) ∧
      (CompactSpace (Topology.WithLawson Bool) ∧ T2Space (Topology.WithLawson Bool) ∧
        ContinuousInf (Topology.WithLawson Bool)) ∧
      (CompactSpace (Topology.WithLawson (Set ℕ)) ∧ T2Space (Topology.WithLawson (Set ℕ)) ∧
        ContinuousInf (Topology.WithLawson (Set ℕ))) ∧
      (CompactSpace (Topology.WithLawson (Set.Icc (0 : ℝ) 1)) ∧
        T2Space (Topology.WithLawson (Set.Icc (0 : ℝ) 1)) ∧
        ContinuousInf (Topology.WithLawson (Set.Icc (0 : ℝ) 1))) ∧
      (CompactSpace (Topology.WithLawson Prop) ∧ T2Space (Topology.WithLawson Prop) ∧
        ContinuousInf (Topology.WithLawson Prop)) ∧
      Nonempty (ScottOpenFilter (TopologicalSpace.Opens (Topology.WithScott Prop)) ≃o
        ({K : Set (Topology.WithScott Prop) // TopologicalSpace.IsCompactSaturated K})ᵒᵈ) :=
  ⟨(wayBelow_interpolation_completelyDist_scottOpen Bool).2.2.2.1,
   (wayBelow_interpolation_completelyDist_scottOpen (Set ℕ)).2.2.2.1,
   (wayBelow_interpolation_completelyDist_scottOpen (Set.Icc (0 : ℝ) 1)).2.2.2.1,
   ⟨(lawsonTopology_withLawson_continuousLattice_compactHausd Bool).1,
    (lawsonTopology_withLawson_continuousLattice_compactHausd Bool).2.1,
    (lawsonTopology_withLawson_continuousLattice_compactHausd Bool).2.2.2.2⟩,
   ⟨(lawsonTopology_withLawson_continuousLattice_compactHausd (Set ℕ)).1,
    (lawsonTopology_withLawson_continuousLattice_compactHausd (Set ℕ)).2.1,
    (lawsonTopology_withLawson_continuousLattice_compactHausd (Set ℕ)).2.2.2.2⟩,
   ⟨(lawsonTopology_withLawson_continuousLattice_compactHausd (Set.Icc (0 : ℝ) 1)).1,
    (lawsonTopology_withLawson_continuousLattice_compactHausd (Set.Icc (0 : ℝ) 1)).2.1,
    (lawsonTopology_withLawson_continuousLattice_compactHausd (Set.Icc (0 : ℝ) 1)).2.2.2.2⟩,
   ⟨(lawsonTopology_withLawson_continuousLattice_compactHausd Prop).1,
    (lawsonTopology_withLawson_continuousLattice_compactHausd Prop).2.1,
    (lawsonTopology_withLawson_continuousLattice_compactHausd Prop).2.2.2.2⟩,
   (hofmannMislove_withScott_of_isContinuousDcpo Prop).1⟩

/-- Negative `[Nontrivial]` sharpness witness for Part 2: `Order.FiniteOrUniv ℕ` is a nontrivial
complete lattice failing `Order.IsContinuousPreorder` and Lawson `ContinuousInf`. -/
theorem exists_nontrivial_completeLattice_not_continuousInf_withLawson :
    ∃ (L : Type) (_ : CompleteLattice L),
      Nontrivial L ∧ ¬ Order.IsContinuousPreorder L ∧ ¬ ContinuousInf (Topology.WithLawson L) := by
  classical
  refine ⟨Order.FiniteOrUniv ℕ, inferInstance, inferInstance, fun hcont ↦ ?_, fun hcinf ↦ ?_⟩
  · exact CompleteLattice.not_isMeetContinuous_finiteOrUniv
      (isMeetContinuous_of_isContinuousPreorder (Order.FiniteOrUniv ℕ))
  · let x : Topology.WithLawson (Order.FiniteOrUniv ℕ) :=
      Topology.WithLawson.toLawson (Order.FiniteOrUniv.singleton 1)
    let f : Topology.WithLawson (Order.FiniteOrUniv ℕ) →
        Topology.WithLawson (Order.FiniteOrUniv ℕ) := fun a ↦ a ⊓ x
    have hf : Continuous f := let _ := hcinf; continuous_id.inf continuous_const
    let W : Set (Topology.WithLawson (Order.FiniteOrUniv ℕ)) :=
      (Set.Iic (⊥ : Topology.WithLawson (Order.FiniteOrUniv ℕ)))ᶜ
    have hWscott : IsOpen[Topology.scott (Order.FiniteOrUniv ℕ) Set.univ]
        (Topology.WithLawson.ofLawson ⁻¹' W) := by
      let _ : TopologicalSpace (Order.FiniteOrUniv ℕ) :=
        Topology.scott (Order.FiniteOrUniv ℕ) Set.univ
      have _ : Topology.IsScott (Order.FiniteOrUniv ℕ) Set.univ := ⟨rfl⟩
      exact isClosed_Iic.isOpen_compl
    have hWopen : IsOpen W := by
      rw [Topology.WithLawson.isOpen_def]
      exact Topology.lawson_le_scott _ hWscott
    have htop_mem : (⊤ : Topology.WithLawson (Order.FiniteOrUniv ℕ)) ∈ f ⁻¹' W := by
      change ¬ ((⊤ : Order.FiniteOrUniv ℕ) ⊓ Order.FiniteOrUniv.singleton 1 ≤ ⊥)
      rw [top_inf_eq]
      intro hbot
      have h1 : (1 : ℕ) ∈ ((⊥ : Order.FiniteOrUniv ℕ) : Set ℕ) :=
        (Order.FiniteOrUniv.coe_le_coe.mpr hbot) (Set.mem_singleton 1)
      exact Set.notMem_empty 1 h1
    obtain ⟨U, ⟨t, _, V, hVscott, rfl⟩, htopU, hUsub⟩ :=
      (Topology.IsLawson.isTopologicalBasis
        (Topology.WithLawson (Order.FiniteOrUniv ℕ))).isOpen_iff.mp (hWopen.preimage hf) _ htop_mem
    have htempty : t = ∅ := by
      by_contra hne
      obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hne
      have htop_clos : (⊤ : Topology.WithLawson (Order.FiniteOrUniv ℕ)) ∈
          (upperClosure t : Set (Topology.WithLawson (Order.FiniteOrUniv ℕ))) := by
        rw [coe_upperClosure]
        exact Set.mem_iUnion₂.mpr ⟨a, ha, mem_Ici.mpr le_top⟩
      exact htopU.2 htop_clos
    subst htempty
    let p : ℕ → Order.FiniteOrUniv ℕ :=
      fun n ↦ ⟨((Finset.range (n + 1)).image (fun k ↦ 2 * k) : Set ℕ),
        Or.inl (Finset.finite_toSet _)⟩
    have hDdir : DirectedOn (· ≤ ·) (Set.range p) := by
      rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      refine ⟨p (max m n), ⟨max m n, rfl⟩, ?_, ?_⟩
      · intro k hk
        simp only [p, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hk ⊢
        obtain ⟨j, hj, rfl⟩ := hk
        exact ⟨j, Nat.lt_of_lt_of_le hj (Nat.succ_le_succ (le_max_left m n)), rfl⟩
      · intro k hk
        simp only [p, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hk ⊢
        obtain ⟨j, hj, rfl⟩ := hk
        exact ⟨j, Nat.lt_of_lt_of_le hj (Nat.succ_le_succ (le_max_right m n)), rfl⟩
    have hDlub : IsLUB (Set.range p) (⊤ : Order.FiniteOrUniv ℕ) := by
      refine ⟨fun _ _ ↦ le_top, fun b hb ↦ ?_⟩
      by_contra hnot
      have hnot_univ : ((b : Order.FiniteOrUniv ℕ) : Set ℕ) ≠ Set.univ :=
        fun heq ↦ hnot (Order.FiniteOrUniv.coe_le_coe.mp fun k _ ↦ by rw [heq]; trivial)
      have hbfin : ((b : Order.FiniteOrUniv ℕ) : Set ℕ).Finite := b.2.resolve_right hnot_univ
      let g : ℕ → ((b : Order.FiniteOrUniv ℕ) : Set ℕ) := fun k ↦
        ⟨2 * k, (Order.FiniteOrUniv.coe_le_coe.mp (hb ⟨k, rfl⟩)) (by
          simp only [p, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
          exact ⟨k, Nat.lt_succ_self k, rfl⟩)⟩
      have hg_inj : Function.Injective g := fun i j hij ↦ by
        have h2 : 2 * i = 2 * j := congrArg Subtype.val hij
        omega
      have : Finite ((b : Order.FiniteOrUniv ℕ) : Set ℕ) := hbfin.to_subtype
      have : Finite ℕ := Finite.of_injective g hg_inj
      exact not_finite ℕ
    have hVscott' : IsOpen[Topology.scott (Order.FiniteOrUniv ℕ) Set.univ]
        (Topology.WithLawson.ofLawson ⁻¹' V) := hVscott
    have hVinacc : DirSupInacc (Topology.WithLawson.ofLawson ⁻¹' V) := by
      let _ : TopologicalSpace (Order.FiniteOrUniv ℕ) :=
        Topology.scott (Order.FiniteOrUniv ℕ) Set.univ
      have _ : Topology.IsScott (Order.FiniteOrUniv ℕ) Set.univ := ⟨rfl⟩
      exact dirSupInaccOn_univ.mp
        ((Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).mp hVscott').2
    obtain ⟨_, ⟨n, rfl⟩, hpnV⟩ :=
      hVinacc (d := Set.range p) ⟨p 0, 0, rfl⟩ hDdir hDlub htopU.1
    have hpnU : Topology.WithLawson.toLawson (p n) ∈
        V \ (upperClosure (∅ : Set (Topology.WithLawson (Order.FiniteOrUniv ℕ))) : Set _) :=
      ⟨hpnV, by simp⟩
    have hzero : p n ⊓ Order.FiniteOrUniv.singleton 1 = ⊥ := by
      rw [← Order.FiniteOrUniv.coe_inj, Order.FiniteOrUniv.coe_inf, Order.FiniteOrUniv.coe_bot]
      ext a
      simp only [p, Order.FiniteOrUniv.coe_singleton, Finset.coe_image, Finset.coe_range,
        Set.mem_inter_iff, Set.mem_image, Set.mem_Iio, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨k, _, rfl⟩ h1; omega
    have hfx : f (Topology.WithLawson.toLawson (p n)) ∈ W := hUsub hpnU
    exact hfx (by change p n ⊓ Order.FiniteOrUniv.singleton 1 ≤ ⊥; rw [hzero])

/-- Proper Scott-open filter on `TopologicalSpace.Opens (Topology.WithScott ℕ)` consisting of all
nonempty Scott-open subsets of `ℕ`. -/
def nonemptyScottOpenFilterWithScottNat :
    ScottOpenFilter (TopologicalSpace.Opens (Topology.WithScott ℕ)) :=
  ScottOpenFilter.ofSet
    {U : TopologicalSpace.Opens (Topology.WithScott ℕ) |
      (U : Set (Topology.WithScott ℕ)).Nonempty} <| by
    refine isScottOpenFilter_iff_dirSupInacc.mpr ⟨?_, ?_⟩
    · refine Order.IsPFilter.of_def ⟨⊤, ⟨Topology.WithScott.toScott 0, trivial⟩⟩
        (fun U ⟨x, hx⟩ V ⟨y, hy⟩ ↦ ?_) (fun hUV hU ↦ hU.mono hUV)
      exact ⟨U ⊓ V, Topology.isIrreducible_univ_withScott_nat.isPreirreducible
        U V U.isOpen V.isOpen ⟨x, trivial, hx⟩ ⟨y, trivial, hy⟩
        |>.imp fun _ hz ↦ ⟨hz.2.1, hz.2.2⟩, inf_le_left, inf_le_right⟩
    · intro 𝒟 _ _ U h𝒟lub ⟨x, hxU⟩
      rw [← h𝒟lub.sSup_eq, TopologicalSpace.Opens.coe_sSup, Set.mem_iUnion₂] at hxU
      obtain ⟨W, hW𝒟, hxW⟩ := hxU; exact ⟨W, hW𝒟, x, hxW⟩

/-- `nonemptyScottOpenFilterWithScottNat` is proper (`⊥` is empty). -/
theorem isProper_nonemptyScottOpenFilterWithScottNat :
    nonemptyScottOpenFilterWithScottNat.IsProper := by
  rw [ScottOpenFilter.isProper_iff_bot_notMem]; rintro ⟨_, hx⟩; exact hx

/-- The kernel of `nonemptyScottOpenFilterWithScottNat` is empty. -/
theorem compactSaturatedKernel_nonemptyScottOpenFilterWithScottNat :
    compactSaturatedKernel nonemptyScottOpenFilterWithScottNat = ∅ := by
  ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx
  let n : ℕ := Topology.WithScott.ofScott x + 1
  let Un : TopologicalSpace.Opens (Topology.WithScott ℕ) :=
    ⟨Order.wayBelowIoi (Topology.WithScott.toScott n),
     Topology.IsScott.isOpen_wayBelowIoi (Topology.WithScott.toScott n)⟩
  have hUn : Un ∈ nonemptyScottOpenFilterWithScottNat :=
    ⟨Topology.WithScott.toScott n, (Nat.isCompactElement n).wayBelow_of_le le_rfl⟩
  have hxUn : x ∈ Un := (mem_compactSaturatedKernel_iff.mp hx) Un hUn
  exact Nat.not_succ_le_self (Topology.WithScott.ofScott x) (Order.WayBelow.le_of_preorder hxUn)

/-- **Counterexample to Hofmann–Mislove without Sobriety (`Topology.WithScott ℕ`)**:
`Topology.WithScott ℕ` is not quasi-sober, `scottOpenFilterOfCompactSaturated` is not surjective,
`nonemptyScottOpenFilterWithScottNat` violates `V ∈ ℱ ↔ compactSaturatedKernel ℱ ⊆ V`, and there
is no order isomorphism `ScottOpenFilter (Opens (WithScott ℕ)) ≃o
({K : Set (WithScott ℕ) // IsCompactSaturated K})ᵒᵈ`. -/
theorem not_hofmannMislove_withScott_nat :
    ¬ QuasiSober (Topology.WithScott ℕ) ∧
      ¬ Function.Surjective (scottOpenFilterOfCompactSaturated (X := Topology.WithScott ℕ)) ∧
      ¬ (∀ (ℱ : ScottOpenFilter (TopologicalSpace.Opens (Topology.WithScott ℕ)))
          (V : TopologicalSpace.Opens (Topology.WithScott ℕ)),
          V ∈ ℱ ↔ compactSaturatedKernel ℱ ⊆ V) ∧
      IsEmpty (ScottOpenFilter (TopologicalSpace.Opens (Topology.WithScott ℕ)) ≃o
        ({K : Set (Topology.WithScott ℕ) // TopologicalSpace.IsCompactSaturated K})ᵒᵈ) := by
  refine ⟨Topology.not_quasiSober_withScott_nat, ?_, ?_, ?_⟩
  · intro hsurj
    obtain ⟨K, hK⟩ := hsurj nonemptyScottOpenFilterWithScottNat
    rcases K.1.eq_empty_or_nonempty with hemp | ⟨x, hxK⟩
    · have hbot : (⊥ : TopologicalSpace.Opens (Topology.WithScott ℕ)) ∈
          nonemptyScottOpenFilterWithScottNat := by
        rw [← hK, mem_scottOpenFilterOfCompactSaturated_iff, hemp]; exact Set.empty_subset _
      obtain ⟨_, hz⟩ := hbot; exact hz
    · let n : ℕ := Topology.WithScott.ofScott x + 1
      let Un : TopologicalSpace.Opens (Topology.WithScott ℕ) :=
        ⟨Order.wayBelowIoi (Topology.WithScott.toScott n),
         Topology.IsScott.isOpen_wayBelowIoi (Topology.WithScott.toScott n)⟩
      have hUn : Un ∈ nonemptyScottOpenFilterWithScottNat :=
        ⟨Topology.WithScott.toScott n, (Nat.isCompactElement n).wayBelow_of_le le_rfl⟩
      rw [← hK, mem_scottOpenFilterOfCompactSaturated_iff] at hUn
      exact Nat.not_succ_le_self (Topology.WithScott.ofScott x)
        (Order.WayBelow.le_of_preorder (hUn hxK))
  · intro hall
    have hbot : (⊥ : TopologicalSpace.Opens (Topology.WithScott ℕ)) ∈
        nonemptyScottOpenFilterWithScottNat := by
      rw [hall nonemptyScottOpenFilterWithScottNat ⊥,
        compactSaturatedKernel_nonemptyScottOpenFilterWithScottNat]
      exact Set.empty_subset _
    obtain ⟨_, hz⟩ := hbot; exact hz
  · refine ⟨fun e ↦ ?_⟩
    let emp : ({K : Set (Topology.WithScott ℕ) // TopologicalSpace.IsCompactSaturated K})ᵒᵈ :=
      OrderDual.toDual ⟨∅, TopologicalSpace.isCompactSaturated_empty⟩
    have hle_emp :
        ∀ K : ({K : Set (Topology.WithScott ℕ) // TopologicalSpace.IsCompactSaturated K})ᵒᵈ,
          K ≤ emp := fun _ ↦ Set.empty_subset _
    have he_top : e ⊤ = emp := le_antisymm (hle_emp (e ⊤))
      (by simpa only [OrderIso.apply_symm_apply] using e.monotone (le_top : e.symm emp ≤ ⊤))
    have hprop_lt : nonemptyScottOpenFilterWithScottNat < ⊤ :=
      lt_of_le_of_ne le_top (ScottOpenFilter.isProper_iff_ne_top.mp
        isProper_nonemptyScottOpenFilterWithScottNat)
    have he_lt_emp : e nonemptyScottOpenFilterWithScottNat < emp :=
      he_top ▸ e.strictMono hprop_lt
    have hKne : (e nonemptyScottOpenFilterWithScottNat).ofDual.1.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]; intro hemp
      exact ne_of_lt he_lt_emp (OrderDual.ofDual.injective (Subtype.ext hemp))
    obtain ⟨x, hxK⟩ := hKne
    let y : Topology.WithScott ℕ := Topology.WithScott.toScott (Topology.WithScott.ofScott x + 1)
    let Ky : ({K : Set (Topology.WithScott ℕ) // TopologicalSpace.IsCompactSaturated K})ᵒᵈ :=
      OrderDual.toDual
        ⟨nhdsKer ({y} : Set (Topology.WithScott ℕ)),
          TopologicalSpace.isCompactSaturated_nhdsKer_singleton y⟩
    have hyKy : y ∈ Ky.ofDual.1 := subset_nhdsKer (Set.mem_singleton y)
    have hKy_lt_emp : Ky < emp := lt_of_le_of_ne (hle_emp Ky) fun heq ↦ by
      have hy_emp : y ∈ emp.ofDual.1 := congrArg
        (fun K : ({K : Set (Topology.WithScott ℕ) // TopologicalSpace.IsCompactSaturated K})ᵒᵈ ↦
          K.ofDual.1) heq ▸ hyKy
      exact hy_emp
    have he_lt_Ky : e nonemptyScottOpenFilterWithScottNat < Ky := by
      refine lt_of_le_of_ne ?_ fun heq ↦ ?_
      · change Ky.ofDual.1 ⊆ (e nonemptyScottOpenFilterWithScottNat).ofDual.1
        have hyK : y ∈ (e nonemptyScottOpenFilterWithScottNat).ofDual.1 := by
          have hsp : y ⤳ x := by
            rw [specializes_iff_mem_closure, Topology.IsScott.closure_singleton]
            exact Nat.le_succ (Topology.WithScott.ofScott x)
          exact (e nonemptyScottOpenFilterWithScottNat).ofDual.2.stableUnderGeneralization
            hsp hxK
        exact (PaperLib.TopologicalSpace.StableUnderGeneralization.nhdsKer_subset_iff
          (e nonemptyScottOpenFilterWithScottNat).ofDual.2.stableUnderGeneralization).mpr
          (Set.singleton_subset_iff.mpr hyK)
      · have hxKy : x ∈ Ky.ofDual.1 := congrArg
          (fun K : ({K : Set (Topology.WithScott ℕ) // TopologicalSpace.IsCompactSaturated K})ᵒᵈ ↦
            K.ofDual.1) heq ▸ hxK
        change x ∈ nhdsKer ({y} : Set (Topology.WithScott ℕ)) at hxKy
        rw [mem_nhdsKer_iff_specializes] at hxKy
        obtain ⟨z, hzy, hxz⟩ := hxKy
        rw [Set.mem_singleton_iff] at hzy
        subst hzy
        rw [specializes_iff_mem_closure, Topology.IsScott.closure_singleton] at hxz
        exact Nat.not_succ_le_self (Topology.WithScott.ofScott x) hxz
    have hinv_lt : nonemptyScottOpenFilterWithScottNat < e.symm Ky :=
      (OrderIso.symm_apply_apply e nonemptyScottOpenFilterWithScottNat).symm.trans_lt
        (e.symm.strictMono he_lt_Ky)
    have hinv_lt_top : e.symm Ky < ⊤ :=
      (e.symm.strictMono (he_top ▸ hKy_lt_emp)).trans_eq (OrderIso.symm_apply_apply e ⊤)
    have hinv_proper : (e.symm Ky).IsProper :=
      ScottOpenFilter.isProper_iff_ne_top.mpr (ne_of_lt hinv_lt_top)
    have hinv_le : e.symm Ky ≤ nonemptyScottOpenFilterWithScottNat := by
      intro U hU
      change (U : Set (Topology.WithScott ℕ)).Nonempty
      rw [Set.nonempty_iff_ne_empty]; intro hemp
      exact (ScottOpenFilter.isProper_iff_bot_notMem.mp hinv_proper)
        (TopologicalSpace.Opens.ext (hemp.trans TopologicalSpace.Opens.coe_bot.symm) ▸ hU)
    exact not_lt_of_ge hinv_le hinv_lt

end Witnesses

end PaperLib.Order.HofmannMislove
