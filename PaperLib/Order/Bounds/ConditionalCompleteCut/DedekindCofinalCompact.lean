module

public import PaperLib.Order.CompleteLattice.CompleteIrreducible
public import PaperLib.Order.BooleanAlgebra.Sikorski
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Completion
public import Mathlib.Order.ConditionallyCompleteLattice.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Image
import Mathlib.Dynamics.FixedPoints.Defs
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.Bounds.Image
import Mathlib.Order.Bounds.OrderIso
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.Concept
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Disjoint
import Mathlib.Order.FixedPoints
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
import Mathlib.Order.SetNotation
import Mathlib.Order.Sublattice
import Mathlib.Order.UpperLower.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dedekind–MacNeille Density, Cofinal/Coinitial Bounds, Funayama, and Interval Compactness

This module establishes the Banaschewski–Bruns characterization of Dedekind–MacNeille completions
via join-density and meet-density, exact cofinal supremum and coinitial infimum preservation with
monotone transport and interval/lower/upper/dense preservation theorems, Funayama's (1944)
distributive-lattice counterexample contrasted with Boolean MacNeille completeness via Sikorski's
uniqueness theorem, and the equivalence on lattices between conditional completeness (principality
of nonempty bounded Dedekind cuts), closed-interval compactness (Helly intersection property), and
interval fixed-point completeness. All proofs use only standard Lean axioms.

## Main declarations

- `Order.MedianGateCutCompare.dedekindMacNeille_joinMeetDense_char`: Banaschewski–Bruns
  characterization `IsSupDense (Set.range ι) ∧ IsInfDense (Set.range ι) ↔
  ∃! Φ : DedekindCut P ≃o L, ∀ x, Φ (DedekindCut.principal x) = ι x`, together with preservation of
  all existing `IsLUB` and `IsGLB` by `DedekindCut.principalEmbedding` and dense embeddings.
- `Order.MedianGateCutCompare.cofinalSubset_preservesSup_coinitialInf`: exact cofinal supremum
  and coinitial infimum preservation, `IsCoinitial` dual API and monotone image transport,
  preservation for `IsLowerSet`, `IsUpperSet`, `OrdConnected`, and
  `BoundedLatticeHom.IsDenseEmbedding`, the real cofinal `IsGLB` non-preservation counterexample,
  Funayama's (1944) distributive lattice `funayamaLattice ⊆ Set (ℕ ⊕ ℕ ⊕ ℕ)` whose `DedekindCut`
  fails distributivity, and Boolean MacNeille completeness (`dedekindCutEquivNormalIdeal` and
  uniqueness via Sikorski).
- `Order.MedianGateCutCompare.conditionalComplete_intervalCompact_fixed`: equivalence for any
  `[Lattice L]` between `IsCutConditionallyComplete L`, `IsIntervalCompact L`, and
  `IsIntervalFixedPointComplete L` (and `ConditionallyCompleteLattice L` for `[Nonempty L]`),
  together with positive witnesses on `ℝ` and negative witnesses on `ℚ`.
-/

public section

namespace Order.MedianGateCutCompare

universe u

open Set

/-! ### 1. Banaschewski–Bruns Characterization and Bound Preservation -/

section BanaschewskiBruns

/-- The principal cuts form a join-dense subset of `DedekindCut P` for any preorder `P`. -/
theorem isSupDense_range_principal (P : Type*) [Preorder P] :
    IsSupDense (Set.range (DedekindCut.principal : P → DedekindCut P)) := by
  intro c
  refine ⟨DedekindCut.principal '' c.left, Set.image_subset_range _ _, ?_⟩
  rw [sSup_image]; exact (DedekindCut.biSup_principal_left c).symm

/-- The principal cuts form a meet-dense subset of `DedekindCut P` for any preorder `P`. -/
theorem isInfDense_range_principal (P : Type*) [Preorder P] :
    IsInfDense (Set.range (DedekindCut.principal : P → DedekindCut P)) := by
  intro c
  refine ⟨DedekindCut.principal '' c.right, Set.image_subset_range _ _, ?_⟩
  rw [sInf_image]; exact (DedekindCut.biInf_principal_right c).symm

theorem isSupDense_range_principalEmbedding (P : Type*) [PartialOrder P] :
    IsSupDense (Set.range (DedekindCut.principalEmbedding : P ↪o DedekindCut P)) := by
  simpa only [DedekindCut.coe_principalEmbedding] using isSupDense_range_principal P

theorem isInfDense_range_principalEmbedding (P : Type*) [PartialOrder P] :
    IsInfDense (Set.range (DedekindCut.principalEmbedding : P ↪o DedekindCut P)) := by
  simpa only [DedekindCut.coe_principalEmbedding] using isInfDense_range_principal P

/-- `DedekindCut.principal` preserves and reflects all existing least upper bounds. -/
theorem isLUB_image_principal {P : Type*} [Preorder P] {S : Set P} {a : P} :
    IsLUB (DedekindCut.principal '' S) (DedekindCut.principal a) ↔ IsLUB S a := by
  refine ⟨fun h ↦ IsLUB.of_image (fun {_ _} ↦ DedekindCut.principal_le_principal) h,
    fun h ↦ ⟨?_, fun C hC ↦ ?_⟩⟩
  · rintro _ ⟨s, hs, rfl⟩; exact DedekindCut.principal_le_principal.mpr (h.1 hs)
  · rw [DedekindCut.principal_le_iff, ← DedekindCut.lowerBounds_right C]
    intro r hr; refine h.2 fun s hs ↦ ?_
    have hsC : s ∈ C.left := DedekindCut.principal_le_iff.mp (hC ⟨s, hs, rfl⟩)
    rw [← DedekindCut.lowerBounds_right C] at hsC; exact hsC hr

/-- `DedekindCut.principal` preserves and reflects all existing greatest lower bounds. -/
theorem isGLB_image_principal {P : Type*} [Preorder P] {S : Set P} {a : P} :
    IsGLB (DedekindCut.principal '' S) (DedekindCut.principal a) ↔ IsGLB S a := by
  refine ⟨fun h ↦ IsGLB.of_image (fun {_ _} ↦ DedekindCut.principal_le_principal) h,
    fun h ↦ ⟨?_, fun C hC ↦ ?_⟩⟩
  · rintro _ ⟨s, hs, rfl⟩; exact DedekindCut.principal_le_principal.mpr (h.1 hs)
  · rw [DedekindCut.le_principal_iff, ← DedekindCut.upperBounds_left C]
    intro l hl; refine h.2 fun s hs ↦ ?_
    have hsC : s ∈ C.right := DedekindCut.le_principal_iff.mp (hC ⟨s, hs, rfl⟩)
    rw [← DedekindCut.upperBounds_left C] at hsC; exact hsC hl

theorem isLUB_image_principalEmbedding {P : Type*} [PartialOrder P] {S : Set P} {a : P} :
    IsLUB (DedekindCut.principalEmbedding '' S) (DedekindCut.principalEmbedding a) ↔ IsLUB S a :=
  isLUB_image_principal

theorem isGLB_image_principalEmbedding {P : Type*} [PartialOrder P] {S : Set P} {a : P} :
    IsGLB (DedekindCut.principalEmbedding '' S) (DedekindCut.principalEmbedding a) ↔ IsGLB S a :=
  isGLB_image_principal

/-- Any meet-dense order embedding preserves and reflects `IsLUB`, and any join-dense one
preserves and reflects `IsGLB`. -/
theorem isLUB_image_of_isInfDense {P L : Type*} [Preorder P] [CompleteLattice L]
    {ι : P ↪o L} (hInf : IsInfDense (Set.range ι)) {S : Set P} {a : P} :
    IsLUB (ι '' S) (ι a) ↔ IsLUB S a := by
  refine ⟨fun h ↦ IsLUB.of_image ι.le_iff_le h, fun h ↦ ⟨?_, fun u hu ↦ ?_⟩⟩
  · rintro _ ⟨s, hs, rfl⟩; exact ι.monotone (h.1 hs)
  · rw [hInf.eq_sInf u]; refine le_sInf ?_; rintro w ⟨⟨y, rfl⟩, huy⟩
    exact ι.monotone (h.2 fun s hs ↦ ι.le_iff_le.mp ((hu ⟨s, hs, rfl⟩).trans huy))

theorem isGLB_image_of_isSupDense {P L : Type*} [Preorder P] [CompleteLattice L]
    {ι : P ↪o L} (hSup : IsSupDense (Set.range ι)) {S : Set P} {a : P} :
    IsGLB (ι '' S) (ι a) ↔ IsGLB S a := by
  refine ⟨fun h ↦ IsGLB.of_image ι.le_iff_le h, fun h ↦ ⟨?_, fun l hl ↦ ?_⟩⟩
  · rintro _ ⟨s, hs, rfl⟩; exact ι.monotone (h.1 hs)
  · rw [hSup.eq_sSup l]; refine sSup_le ?_; rintro w ⟨⟨y, rfl⟩, hyl⟩
    exact ι.monotone (h.2 fun s hs ↦ ι.le_iff_le.mp (hyl.trans (hl ⟨s, hs, rfl⟩)))

theorem preserves_isLUB_isGLB_of_joinMeetDense {P L : Type*} [Preorder P] [CompleteLattice L]
    {ι : P ↪o L} (hSup : IsSupDense (Set.range ι)) (hInf : IsInfDense (Set.range ι)) :
    (∀ {S : Set P} {a : P}, IsLUB S a → IsLUB (ι '' S) (ι a)) ∧
    (∀ {S : Set P} {a : P}, IsGLB S a → IsGLB (ι '' S) (ι a)) :=
  ⟨fun h ↦ (isLUB_image_of_isInfDense hInf).mpr h, fun h ↦ (isGLB_image_of_isSupDense hSup).mpr h⟩

/-- Canonical order isomorphism `DedekindCut P ≃o L` induced by a join-dense and meet-dense
order embedding `ι : P ↪o L` into a complete lattice `L`. -/
@[expose]
def dedekindCutIsoOfDense {P L : Type*} [Preorder P] [CompleteLattice L]
    (ι : P ↪o L) (hSup : IsSupDense (Set.range ι)) (hInf : IsInfDense (Set.range ι)) :
    DedekindCut P ≃o L where
  toFun A := sSup (ι '' A.left)
  invFun z :=
    { extent := {x : P | ι x ≤ z}
      intent := {y : P | z ≤ ι y}
      upperPolar_extent := by
        rw [upperPolar_le]; ext y
        refine ⟨fun hy ↦ ?_, fun hzy x hx ↦ ι.le_iff_le.mp (hx.trans hzy)⟩
        rw [hSup.eq_sSup z]
        refine sSup_le ?_; rintro _ ⟨⟨x, rfl⟩, hxz⟩; exact ι.monotone (hy hxz)
      lowerPolar_intent := by
        rw [lowerPolar_le]; ext x
        refine ⟨fun hx ↦ ?_, fun hxz y hy ↦ ι.le_iff_le.mp (hxz.trans hy)⟩
        rw [hInf.eq_sInf z]
        refine le_sInf ?_; rintro _ ⟨⟨y, rfl⟩, hzy⟩; exact ι.monotone (hx hzy) }
  left_inv A := by
    apply DedekindCut.ext; ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ le_sSup ⟨x, hx, rfl⟩⟩
    rw [← DedekindCut.lowerBounds_right A]; intro y hy
    refine ι.le_iff_le.mp (hx.trans (sSup_le ?_))
    rintro _ ⟨a, ha, rfl⟩; exact ι.monotone (Concept.rel_extent_intent ha hy)
  right_inv z := by
    have himg : ι '' {x : P | ι x ≤ z} = {w ∈ Set.range ι | w ≤ z} := by
      ext w; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun ⟨x, hxz, hwx⟩ ↦ ⟨⟨x, hwx⟩, hwx ▸ hxz⟩,
        fun ⟨⟨x, hwx⟩, hwz⟩ ↦ ⟨x, hwx.symm ▸ hwz, hwx⟩⟩
    change sSup (ι '' {x : P | ι x ≤ z}) = z
    rw [himg]; exact (hSup.eq_sSup z).symm
  map_rel_iff' {A B} := by
    refine ⟨fun h ↦ DedekindCut.left_subset_left_iff.mp fun x hx ↦ ?_,
      fun h ↦ sSup_le_sSup (Set.image_mono (DedekindCut.left_subset_left_iff.mpr h))⟩
    rw [← DedekindCut.lowerBounds_right B]; intro y hy
    have hxB : ι x ≤ sSup (ι '' B.left) := (le_sSup (s := ι '' A.left) ⟨x, hx, rfl⟩).trans h
    refine ι.le_iff_le.mp (hxB.trans (sSup_le ?_))
    rintro _ ⟨b, hb, rfl⟩; exact ι.monotone (Concept.rel_extent_intent hb hy)

theorem dedekindCutIsoOfDense_def {P L : Type*} [Preorder P] [CompleteLattice L]
    (ι : P ↪o L) (hSup : IsSupDense (Set.range ι)) (hInf : IsInfDense (Set.range ι))
    (A : DedekindCut P) : dedekindCutIsoOfDense ι hSup hInf A = sSup (ι '' A.left) := rfl

theorem dedekindCutIsoOfDense_apply {P L : Type*} [Preorder P] [CompleteLattice L]
    (ι : P ↪o L) (hSup : IsSupDense (Set.range ι)) (hInf : IsInfDense (Set.range ι))
    (A : DedekindCut P) : dedekindCutIsoOfDense ι hSup hInf A = sSup (ι '' A.left) := rfl

@[simp]
theorem dedekindCutIsoOfDense_principal {P L : Type*} [Preorder P] [CompleteLattice L]
    (ι : P ↪o L) (hSup : IsSupDense (Set.range ι)) (hInf : IsInfDense (Set.range ι)) (x : P) :
    dedekindCutIsoOfDense ι hSup hInf (DedekindCut.principal x) = ι x := by
  rw [dedekindCutIsoOfDense_apply]
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩; rw [DedekindCut.left_principal] at hy; exact ι.monotone hy
  · refine le_sSup ⟨x, ?_, rfl⟩; rw [DedekindCut.left_principal]; exact le_rfl

@[simp]
theorem dedekindCutIsoOfDense_symm_left {P L : Type*} [Preorder P] [CompleteLattice L]
    (ι : P ↪o L) (hSup : IsSupDense (Set.range ι)) (hInf : IsInfDense (Set.range ι)) (z : L) :
    ((dedekindCutIsoOfDense ι hSup hInf).symm z).left = {x : P | ι x ≤ z} := rfl

@[simp]
theorem dedekindCutIsoOfDense_symm_right {P L : Type*} [Preorder P] [CompleteLattice L]
    (ι : P ↪o L) (hSup : IsSupDense (Set.range ι)) (hInf : IsInfDense (Set.range ι)) (z : L) :
    ((dedekindCutIsoOfDense ι hSup hInf).symm z).right = {y : P | z ≤ ι y} := rfl

private theorem image_principal_eq {P L : Type*} [Preorder P] {f : DedekindCut P → L}
    {ι : P → L} (hf : ∀ x : P, f (DedekindCut.principal x) = ι x) (S : Set P) :
    f '' (DedekindCut.principal '' S) = ι '' S := by
  ext z; simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (hf x).symm⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨DedekindCut.principal x, ⟨x, hx, rfl⟩, hf x⟩

private theorem isLUB_principal_left {P : Type*} [Preorder P] (c : DedekindCut P) :
    IsLUB (DedekindCut.principal '' c.left) c := by
  refine ⟨fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ DedekindCut.principal_le_iff.mpr hx, fun u hu ↦ ?_⟩
  conv_lhs => rw [← DedekindCut.biSup_principal_left c, ← sSup_image]
  exact sSup_le hu

private theorem isGLB_principal_right {P : Type*} [Preorder P] (c : DedekindCut P) :
    IsGLB (DedekindCut.principal '' c.right) c := by
  refine ⟨fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ DedekindCut.le_principal_iff.mpr hx, fun l hl ↦ ?_⟩
  conv_rhs => rw [← DedekindCut.biInf_principal_right c, ← sInf_image]
  exact le_sInf hl

theorem dedekindCutIsoOfDense_apply_eq_sInf {P L : Type*} [Preorder P] [CompleteLattice L]
    (ι : P ↪o L) (hSup : IsSupDense (Set.range ι)) (hInf : IsInfDense (Set.range ι))
    (A : DedekindCut P) : dedekindCutIsoOfDense ι hSup hInf A = sInf (ι '' A.right) := by
  let e := dedekindCutIsoOfDense ι hSup hInf
  have himg := e.dual.isLUB_image'.mpr (isGLB_principal_right A).dual
  change IsGLB (e '' (DedekindCut.principal '' A.right)) (e A) at himg
  rw [image_principal_eq (dedekindCutIsoOfDense_principal ι hSup hInf) A.right] at himg
  exact himg.sInf_eq.symm

/-- Banaschewski–Bruns characterization of the Dedekind–MacNeille completion: an order embedding
`ι : P ↪o L` into a complete lattice `L` has join-dense and meet-dense range if and only if there
is a unique order isomorphism `Φ : DedekindCut P ≃o L` extending `ι` along
`DedekindCut.principal`. -/
theorem dedekindMacNeille_joinMeetDense_char {P L : Type*} [Preorder P] [CompleteLattice L]
    (ι : P ↪o L) :
    IsSupDense (Set.range ι) ∧ IsInfDense (Set.range ι) ↔
      ∃! Φ : DedekindCut P ≃o L, ∀ x : P, Φ (DedekindCut.principal x) = ι x := by
  refine ⟨fun ⟨hSup, hInf⟩ ↦ ?_, fun ⟨Φ, hΦ, _⟩ ↦ ?_⟩
  · refine ⟨dedekindCutIsoOfDense ι hSup hInf,
      dedekindCutIsoOfDense_principal ι hSup hInf, fun Ψ hΨ ↦ ?_⟩
    ext A
    have hΨ_lub := Ψ.isLUB_image'.mpr (isLUB_principal_left A)
    rw [image_principal_eq hΨ A.left] at hΨ_lub
    exact hΨ_lub.sSup_eq.symm
  · refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
    · let c := Φ.symm z
      have hz_lub := Φ.isLUB_image'.mpr (isLUB_principal_left c)
      rw [image_principal_eq hΦ c.left, Φ.apply_symm_apply z] at hz_lub
      exact ⟨ι '' c.left, Set.image_subset_range _ _, hz_lub.sSup_eq.symm⟩
    · let c := Φ.symm z
      have hz_glb := Φ.dual.isLUB_image'.mpr (isGLB_principal_right c).dual
      change IsGLB (Φ '' (DedekindCut.principal '' c.right)) (Φ c) at hz_glb
      rw [image_principal_eq hΦ c.right, Φ.apply_symm_apply z] at hz_glb
      exact ⟨ι '' c.right, Set.image_subset_range _ _, hz_glb.sInf_eq.symm⟩

end BanaschewskiBruns

/-! ### 2. Cofinal/Coinitial Bounds, Transport, Subset Preservation, Funayama, and Boolean Cuts -/

section CofinalCoinitial

/-- A cofinal subset `A ⊆ B` preserves and reflects `IsLUB`; a coinitial subset `A ⊆ B` preserves
and reflects `IsGLB`. -/
theorem isLUB_iff_of_isCofinalFor {α : Type*} [Preorder α] {A B : Set α} {a : α}
    (hco : IsCofinalFor B A) (hsub : A ⊆ B) : IsLUB A a ↔ IsLUB B a :=
  isLUB_congr (le_antisymm (upperBounds_mono_of_isCofinalFor hco) (upperBounds_mono_set hsub))

theorem isGLB_iff_of_isCoinitialFor {α : Type*} [Preorder α] {A B : Set α} {a : α}
    (hco : IsCoinitialFor B A) (hsub : A ⊆ B) : IsGLB A a ↔ IsGLB B a :=
  isGLB_congr (le_antisymm (lowerBounds_mono_of_isCoinitialFor hco) (lowerBounds_mono_set hsub))

theorem cofinal_coinitial_bdd_iff {α : Type*} [Preorder α] {A B : Set α} (hsub : A ⊆ B) :
    (IsCofinalFor B A → (BddAbove A ↔ BddAbove B)) ∧
    (IsCoinitialFor B A → (BddBelow A ↔ BddBelow B)) :=
  ⟨fun hco ↦ by
    have hub : upperBounds A = upperBounds B :=
      le_antisymm (upperBounds_mono_of_isCofinalFor hco) (upperBounds_mono_set hsub)
    simp only [BddAbove, hub],
   fun hco ↦ by
    have hlb : lowerBounds A = lowerBounds B :=
      le_antisymm (lowerBounds_mono_of_isCoinitialFor hco) (lowerBounds_mono_set hsub)
    simp only [BddBelow, hlb]⟩

theorem isLUB_iff_isTop_of_isCofinal {α : Type*} [Preorder α] {A : Set α}
    (hA : IsCofinal A) {a : α} : IsLUB A a ↔ IsTop a := by
  have hub : upperBounds A = {x : α | IsTop x} := by
    ext x; refine ⟨fun hx y ↦ ?_, fun hx y _ ↦ hx y⟩
    obtain ⟨z, hz, hyz⟩ := hA y; exact hyz.trans (hx hz)
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun y _ ↦ h y, fun b hb ↦ ?_⟩⟩
  · have ha : a ∈ upperBounds A := h.1; rwa [hub] at ha
  · rw [hub] at hb; exact hb a

theorem isGLB_iff_isBot_of_isCoinitial {α : Type*} [Preorder α] {A : Set α}
    (hA : IsCoinitial A) {a : α} : IsGLB A a ↔ IsBot a := by
  have hlb : lowerBounds A = {x : α | IsBot x} := by
    ext x; refine ⟨fun hx y ↦ ?_, fun hx y _ ↦ hx y⟩
    obtain ⟨z, hz, hzy⟩ := hA y; exact (hx hz).trans hzy
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun y _ ↦ h y, fun b hb ↦ ?_⟩⟩
  · have ha : a ∈ lowerBounds A := h.1; rwa [hlb] at ha
  · rw [hlb] at hb; exact hb a

/-- Exact cofinal supremum and coinitial infimum preservation for subsets of a preorder. -/
theorem cofinalSubset_preservesSup_coinitialInf {α : Type*} [Preorder α] {A B : Set α} :
    (IsCofinalFor B A → A ⊆ B → ∀ a : α, IsLUB A a ↔ IsLUB B a) ∧
    (IsCoinitialFor B A → A ⊆ B → ∀ a : α, IsGLB A a ↔ IsGLB B a) :=
  ⟨fun hco hsub _ ↦ isLUB_iff_of_isCofinalFor hco hsub,
   fun hco hsub _ ↦ isGLB_iff_of_isCoinitialFor hco hsub⟩

/-- Dual coinitiality API: empty set, nonempty, monotonicity, and `Set.univ`. -/
theorem isCoinitial_empty_iff {α : Type*} [LE α] : IsCoinitial (∅ : Set α) ↔ IsEmpty α :=
  ⟨fun h ↦ ⟨fun a ↦ by simpa using h a⟩, fun _ a ↦ isEmptyElim a⟩

theorem isCoinitial_nonempty {α : Type*} [LE α] [Nonempty α] {s : Set α} (hs : IsCoinitial s) :
    s.Nonempty := by
  inhabit α; exact (hs default).imp fun _ ↦ And.left

theorem isCoinitial_mono {α : Type*} [LE α] {s t : Set α} (hst : s ⊆ t) (hs : IsCoinitial s) :
    IsCoinitial t := fun a ↦ let ⟨b, hb, hba⟩ := hs a; ⟨b, hst hb, hba⟩

theorem isCoinitial_univ {α : Type*} [Preorder α] : IsCoinitial (Set.univ : Set α) :=
  fun a ↦ ⟨a, trivial, le_rfl⟩

/-- Monotone transport of coinitiality under a map with coinitial range, and order-isomorphism
equivalence. -/
theorem monotone_map_isCoinitial {α β : Type*} [Preorder α] [Preorder β] {f : α → β}
    (hf : Monotone f) (hrng : IsCoinitial (Set.range f)) {s : Set α} (hs : IsCoinitial s) :
    IsCoinitial (f '' s) := by
  intro b; obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hrng b; obtain ⟨c, hc, hca⟩ := hs a
  exact ⟨f c, Set.mem_image_of_mem f hc, (hf hca).trans ha⟩

theorem orderIso_map_isCoinitial_iff {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β)
    {s : Set α} : IsCoinitial (e '' s) ↔ IsCoinitial s := by
  refine ⟨fun h a ↦ ?_, fun h b ↦ ?_⟩
  · obtain ⟨y, ⟨c, hc, rfl⟩, hy⟩ := h (e a); exact ⟨c, hc, e.le_iff_le.mp hy⟩
  · obtain ⟨c, hc, hc'⟩ := h (e.symm b)
    exact ⟨e c, Set.mem_image_of_mem e hc, (e.monotone hc').trans_eq (e.apply_symm_apply b)⟩

/-- Antitone transport between cofinality and coinitiality. -/
theorem antitone_map_cofinal_coinitial {α β : Type*} [Preorder α] [Preorder β] {f : α → β}
    (hf : Antitone f) :
    (IsCoinitial (Set.range f) → ∀ {s : Set α}, IsCofinal s → IsCoinitial (f '' s)) ∧
    (IsCofinal (Set.range f) → ∀ {s : Set α}, IsCoinitial s → IsCofinal (f '' s)) := by
  refine ⟨fun hrng s hs b ↦ ?_, fun hrng s hs b ↦ ?_⟩
  · obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hrng b; obtain ⟨c, hc, hac⟩ := hs a
    exact ⟨f c, Set.mem_image_of_mem f hc, (hf hac).trans ha⟩
  · obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hrng b; obtain ⟨c, hc, hca⟩ := hs a
    exact ⟨f c, Set.mem_image_of_mem f hc, ha.trans (hf hca)⟩

/-- Monotone image transport of `BddAbove`/`IsLUB` across cofinal subsets and `BddBelow`/`IsGLB`
across coinitial subsets. -/
theorem monotone_cofinal_coinitial_transport {α β : Type*} [Preorder α] [Preorder β]
    {f : α → β} (hf : Monotone f) {A B : Set α} (hsub : A ⊆ B) :
    (IsCofinalFor B A → (BddAbove (f '' A) ↔ BddAbove (f '' B)) ∧
      ∀ c : β, IsLUB (f '' A) c ↔ IsLUB (f '' B) c) ∧
    (IsCoinitialFor B A → (BddBelow (f '' A) ↔ BddBelow (f '' B)) ∧
      ∀ c : β, IsGLB (f '' A) c ↔ IsGLB (f '' B) c) :=
  ⟨fun hco ↦ ⟨(cofinal_coinitial_bdd_iff (Set.image_mono hsub)).1 (hco.image_of_monotone hf),
    fun _ ↦ isLUB_iff_of_isCofinalFor (hco.image_of_monotone hf) (Set.image_mono hsub)⟩,
   fun hco ↦ ⟨(cofinal_coinitial_bdd_iff (Set.image_mono hsub)).2 (hco.image_of_monotone hf),
    fun _ ↦ isGLB_iff_of_isCoinitialFor (hco.image_of_monotone hf) (Set.image_mono hsub)⟩⟩

/-- A cofinal order embedding preserves and reflects `BddAbove`, and a coinitial order embedding
preserves and reflects `BddBelow`. -/
theorem orderEmbedding_cofinal_bddAbove {α β : Type*} [Preorder α] [Preorder β]
    (e : α ↪o β) (hco : IsCofinal (Set.range e)) (s : Set α) :
    BddAbove (e '' s) ↔ BddAbove s := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, e.monotone.map_bddAbove⟩
  obtain ⟨_, ⟨x, rfl⟩, hux⟩ := hco u
  exact ⟨x, fun y hy ↦ e.le_iff_le.mp ((hu ⟨y, hy, rfl⟩).trans hux)⟩

theorem orderEmbedding_coinitial_bddBelow {α β : Type*} [Preorder α] [Preorder β]
    (e : α ↪o β) (hco : IsCoinitial (Set.range e)) (s : Set α) :
    BddBelow (e '' s) ↔ BddBelow s := by
  refine ⟨fun ⟨l, hl⟩ ↦ ?_, e.monotone.map_bddBelow⟩
  obtain ⟨_, ⟨x, rfl⟩, hlx⟩ := hco l
  exact ⟨x, fun y hy ↦ e.le_iff_le.mp (hlx.trans (hl ⟨y, hy, rfl⟩))⟩

/-- Lower sets preserve and reflect nonempty `IsGLB` (and all `IsLUB` in a meet-semilattice);
upper sets preserve and reflect nonempty `IsLUB` (and all `IsGLB` in a join-semilattice). -/
theorem isGLB_subtype_iff_of_isLowerSet {α : Type*} [Preorder α] {Y : Set α}
    (hY : IsLowerSet Y) {S : Set Y} (hSne : S.Nonempty) {a : Y} :
    IsGLB ((↑) '' S) (a : α) ↔ IsGLB S a := by
  refine ⟨fun h ↦ IsGLB.of_image Subtype.coe_le_coe h, fun h ↦
    ⟨fun _ ⟨s, hs, hse⟩ ↦ hse ▸ h.1 hs, fun l hl ↦ ?_⟩⟩
  obtain ⟨s₀, hs₀⟩ := hSne
  have hm_lb : (⟨l, hY (hl ⟨s₀, hs₀, rfl⟩) s₀.2⟩ : Y) ∈ lowerBounds S := fun s hs ↦ hl ⟨s, hs, rfl⟩
  exact h.2 hm_lb

theorem isLUB_subtype_iff_of_isLowerSet {α : Type*} [SemilatticeInf α] {Y : Set α}
    (hY : IsLowerSet Y) {S : Set Y} {a : Y} :
    IsLUB ((↑) '' S) (a : α) ↔ IsLUB S a := by
  refine ⟨fun h ↦ IsLUB.of_image Subtype.coe_le_coe h, fun h ↦
    ⟨(Subtype.mono_coe (· ∈ Y)).mem_upperBounds_image h.1, fun u hu ↦ ?_⟩⟩
  have hm_ub : (⟨(a : α) ⊓ u, hY inf_le_left a.2⟩ : Y) ∈ upperBounds S :=
    fun s hs ↦ le_inf (h.1 hs) (hu ⟨s, hs, rfl⟩)
  exact le_trans (h.2 hm_ub) inf_le_right

theorem isLUB_subtype_iff_of_isUpperSet {α : Type*} [Preorder α] {Y : Set α}
    (hY : IsUpperSet Y) {S : Set Y} (hSne : S.Nonempty) {a : Y} :
    IsLUB ((↑) '' S) (a : α) ↔ IsLUB S a := by
  refine ⟨fun h ↦ IsLUB.of_image Subtype.coe_le_coe h, fun h ↦
    ⟨(Subtype.mono_coe (· ∈ Y)).mem_upperBounds_image h.1, fun u hu ↦ ?_⟩⟩
  obtain ⟨s₀, hs₀⟩ := hSne
  have hm_ub : (⟨u, hY (hu ⟨s₀, hs₀, rfl⟩) s₀.2⟩ : Y) ∈ upperBounds S := fun s hs ↦ hu ⟨s, hs, rfl⟩
  exact h.2 hm_ub

theorem isGLB_subtype_iff_of_isUpperSet {α : Type*} [SemilatticeSup α] {Y : Set α}
    (hY : IsUpperSet Y) {S : Set Y} {a : Y} :
    IsGLB ((↑) '' S) (a : α) ↔ IsGLB S a := by
  refine ⟨fun h ↦ IsGLB.of_image Subtype.coe_le_coe h, fun h ↦
    ⟨fun _ ⟨s, hs, hse⟩ ↦ hse ▸ h.1 hs, fun l hl ↦ ?_⟩⟩
  have hm_lb : (⟨(a : α) ⊔ l, hY le_sup_left a.2⟩ : Y) ∈ lowerBounds S :=
    fun s hs ↦ sup_le (h.1 hs) (hl ⟨s, hs, rfl⟩)
  exact le_trans le_sup_right (h.2 hm_lb)

/-- An order-connected subset of a lattice preserves and reflects all nonempty `IsLUB` and
`IsGLB`. -/
theorem ordConnected_lattice_preserves_bounds {α : Type*} [Lattice α] {Y : Set α}
    [hY : Y.OrdConnected] {S : Set Y} (hSne : S.Nonempty) {a : Y} :
    (IsLUB ((↑) '' S) (a : α) ↔ IsLUB S a) ∧ (IsGLB ((↑) '' S) (a : α) ↔ IsGLB S a) := by
  obtain ⟨s₀, hs₀⟩ := hSne
  refine ⟨⟨fun h ↦ IsLUB.of_image Subtype.coe_le_coe h, fun h ↦
      ⟨(Subtype.mono_coe (· ∈ Y)).mem_upperBounds_image h.1, fun u hu ↦ ?_⟩⟩,
    ⟨fun h ↦ IsGLB.of_image Subtype.coe_le_coe h, fun h ↦
      ⟨fun _ ⟨s, hs, hse⟩ ↦ hse ▸ h.1 hs, fun l hl ↦ ?_⟩⟩⟩
  · have hmY : (a : α) ⊓ u ∈ Y :=
      hY.out s₀.2 a.2 ⟨le_inf (h.1 hs₀) (hu ⟨s₀, hs₀, rfl⟩), inf_le_left⟩
    have hm_ub : (⟨(a : α) ⊓ u, hmY⟩ : Y) ∈ upperBounds S :=
      fun s hs ↦ le_inf (h.1 hs) (hu ⟨s, hs, rfl⟩)
    exact le_trans (h.2 hm_ub) inf_le_right
  · have hmY : (a : α) ⊔ l ∈ Y :=
      hY.out a.2 s₀.2 ⟨le_sup_left, sup_le (h.1 hs₀) (hl ⟨s₀, hs₀, rfl⟩)⟩
    have hm_lb : (⟨(a : α) ⊔ l, hmY⟩ : Y) ∈ lowerBounds S :=
      fun s hs ↦ sup_le (h.1 hs) (hl ⟨s, hs, rfl⟩)
    exact le_trans le_sup_right (h.2 hm_lb)

/-- A dense Boolean embedding preserves and reflects all existing `IsLUB` and `IsGLB`. -/
theorem isLUB_image_of_isDenseEmbedding {B C : Type*} [BooleanAlgebra B] [BooleanAlgebra C]
    {f : BoundedLatticeHom B C} (hf : f.IsDenseEmbedding) {S : Set B} {a : B} :
    IsLUB (f '' S) (f a) ↔ IsLUB S a := by
  have hf_le : ∀ {x y : B}, f x ≤ f y ↔ x ≤ y := fun {x y} ↦
    ⟨fun hxy ↦ sdiff_eq_bot_iff.mp (hf.1 ((by rw [map_sdiff' f, sdiff_eq_bot_iff.mpr hxy] :
      f (x \ y) = ⊥).trans (map_bot f).symm)), fun hxy ↦ OrderHomClass.mono f hxy⟩
  refine ⟨fun h ↦ IsLUB.of_image hf_le h, fun h ↦
    ⟨(OrderHomClass.mono f).mem_upperBounds_image h.1, fun u hu ↦ ?_⟩⟩
  by_contra hnot
  obtain ⟨b, hbne, hfb⟩ := hf.2 (f a \ u) (sdiff_eq_bot_iff.not.mpr hnot)
  rw [le_sdiff] at hfb
  have hlt : a ⊓ bᶜ < a := lt_of_le_of_ne inf_le_left fun heq ↦ hbne <|
    disjoint_self.mp (le_compl_iff_disjoint_right.mp ((hf_le.mp hfb.1).trans (heq ▸ inf_le_right)))
  have hnot_ub : ¬ (a ⊓ bᶜ ∈ upperBounds S) := fun hub ↦ lt_irrefl a ((h.2 hub).trans_lt hlt)
  rw [mem_upperBounds] at hnot_ub; push Not at hnot_ub
  obtain ⟨s, hs, hns⟩ := hnot_ub
  have hsb : s ⊓ b ≠ ⊥ := fun hbot ↦ hns (le_inf (h.1 hs) (disjoint_iff.mpr hbot).le_compl_right)
  have hf_sb : f (s ⊓ b) = ⊥ := le_bot_iff.mp <| by
    rw [map_inf]; exact le_trans (inf_le_inf (hu ⟨s, hs, rfl⟩) le_rfl) hfb.2.symm.le_bot
  exact hsb (hf.1 (hf_sb.trans (map_bot f).symm))

theorem isGLB_image_of_isDenseEmbedding {B C : Type*} [BooleanAlgebra B] [BooleanAlgebra C]
    {f : BoundedLatticeHom B C} (hf : f.IsDenseEmbedding) {S : Set B} {a : B} :
    IsGLB (f '' S) (f a) ↔ IsGLB S a := by
  have hf_le : ∀ {x y : B}, f x ≤ f y ↔ x ≤ y := fun {x y} ↦
    ⟨fun hxy ↦ sdiff_eq_bot_iff.mp (hf.1 ((by rw [map_sdiff' f, sdiff_eq_bot_iff.mpr hxy] :
      f (x \ y) = ⊥).trans (map_bot f).symm)), fun hxy ↦ OrderHomClass.mono f hxy⟩
  refine ⟨fun h ↦ IsGLB.of_image hf_le h, fun h ↦
    ⟨fun _ ⟨s, hs, hse⟩ ↦ hse ▸ OrderHomClass.mono f (h.1 hs), fun l hl ↦ ?_⟩⟩
  by_contra hnot
  obtain ⟨b, hbne, hfb⟩ := hf.2 (l \ f a) (sdiff_eq_bot_iff.not.mpr hnot)
  rw [le_sdiff] at hfb
  have hba_disj : Disjoint b a := disjoint_iff.mpr <| hf.1 <| by
    rw [map_inf, map_bot]; exact disjoint_iff.mp hfb.2
  have hlt : a < a ⊔ b := lt_of_le_of_ne le_sup_left fun heq ↦
    hbne (disjoint_self.mp (hba_disj.mono_right (heq ▸ le_sup_right)))
  have hnot_lb : ¬ (a ⊔ b ∈ lowerBounds S) := fun hlb ↦ lt_irrefl a (hlt.trans_le (h.2 hlb))
  rw [mem_lowerBounds] at hnot_lb; push Not at hnot_lb
  obtain ⟨s, hs, hns⟩ := hnot_lb
  have hsb : b \ s ≠ ⊥ := fun hbot ↦ hns (sup_le (h.1 hs) (sdiff_eq_bot_iff.mp hbot))
  have hf_bs : f (b \ s) = ⊥ := by
    rw [map_sdiff' f, sdiff_eq_bot_iff]; exact hfb.1.trans (hl ⟨s, hs, rfl⟩)
  exact hsb (hf.1 (hf_bs.trans (map_bot f).symm))

/-! #### 2a. Sharpness Counterexample: Cofinal Embedding Failing to Preserve `IsGLB` -/

/-- The subset `{0} ∪ (1, 2]` of `[0, 2]` in `ℝ`. -/
@[expose]
def cofinalSubsetReal : Set ℝ := {0} ∪ Set.Ioc 1 2

theorem cofinalSubsetReal_def : cofinalSubsetReal = {0} ∪ Set.Ioc (1 : ℝ) 2 := rfl

@[simp]
theorem mem_cofinalSubsetReal {x : ℝ} :
    x ∈ cofinalSubsetReal ↔ x = 0 ∨ (1 < x ∧ x ≤ 2) := Iff.rfl

/-- Canonical order embedding `{0} ∪ (1, 2] ↪o [0, 2]` in `ℝ`. -/
@[expose]
def cofinalSubsetRealEmbedding : cofinalSubsetReal ↪o Set.Icc (0 : ℝ) 2 where
  toFun x := ⟨x.1, by
    rcases x.2 with hx0 | ⟨h1, h2⟩
    · have : x.1 = 0 := hx0; rw [this]; exact ⟨le_rfl, by norm_num⟩
    · exact ⟨by linarith, h2⟩⟩
  inj' _ _ h := Subtype.ext (congrArg (fun z : Set.Icc (0 : ℝ) 2 ↦ (z : ℝ)) h)
  map_rel_iff' := Iff.rfl

@[simp]
theorem coe_cofinalSubsetRealEmbedding (x : cofinalSubsetReal) :
    ((cofinalSubsetRealEmbedding x : Set.Icc (0 : ℝ) 2) : ℝ) = x.1 := rfl

/-- Sharpness counterexample: `cofinalSubsetRealEmbedding` has cofinal range in `[0, 2]`, yet
fails to preserve the greatest lower bound `0` of `(1, 2]` (whose true GLB in `[0, 2]` is `1`). -/
theorem cofinalSubsetReal_isCofinal_and_not_preserves_isGLB :
    IsCofinal (Set.range cofinalSubsetRealEmbedding) ∧
    ∃ (S : Set cofinalSubsetReal) (a : cofinalSubsetReal),
      S.Nonempty ∧ IsGLB S a ∧
      ¬ IsGLB (cofinalSubsetRealEmbedding '' S) (cofinalSubsetRealEmbedding a) := by
  have h2mem : (2 : ℝ) ∈ cofinalSubsetReal := Or.inr ⟨by norm_num, le_rfl⟩
  have hco : IsCofinal (Set.range cofinalSubsetRealEmbedding) := fun y ↦ by
    refine ⟨cofinalSubsetRealEmbedding ⟨2, h2mem⟩, ⟨⟨2, h2mem⟩, rfl⟩, ?_⟩
    rw [← Subtype.coe_le_coe, coe_cofinalSubsetRealEmbedding]
    exact y.2.2
  let S : Set cofinalSubsetReal := {x : cofinalSubsetReal | (1 : ℝ) < x.1}
  let a : cofinalSubsetReal := ⟨0, Or.inl rfl⟩
  have hSne : S.Nonempty := ⟨⟨2, h2mem⟩, by change (1 : ℝ) < 2; norm_num⟩
  have hGLB : IsGLB S a := by
    refine ⟨fun x hx ↦ ?_, fun l hl ↦ ?_⟩
    · change (0 : ℝ) ≤ x.1; linarith [show (1 : ℝ) < x.1 from hx]
    · change l.1 ≤ (0 : ℝ)
      rcases l.2 with hl0 | ⟨hl1, hl2⟩
      · exact le_of_eq hl0
      · exfalso
        have hmid : (⟨(1 + l.1) / 2, Or.inr ⟨by linarith, by linarith⟩⟩ : cofinalSubsetReal) ∈
            S := by
          change (1 : ℝ) < (1 + l.1) / 2; linarith
        linarith [show l.1 ≤ (1 + l.1) / 2 from hl hmid]
  have hnot : ¬ IsGLB (cofinalSubsetRealEmbedding '' S) (cofinalSubsetRealEmbedding a) := by
    intro h
    have h1lb : (⟨1, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 2) ∈
        lowerBounds (cofinalSubsetRealEmbedding '' S) := by
      rintro _ ⟨x, hx, rfl⟩
      rw [← Subtype.coe_le_coe, coe_cofinalSubsetRealEmbedding]
      exact le_of_lt hx
    have hle := h.2 h1lb
    rw [← Subtype.coe_le_coe, coe_cofinalSubsetRealEmbedding] at hle
    change (1 : ℝ) ≤ 0 at hle
    linarith
  exact ⟨hco, S, a, hSne, hGLB, hnot⟩

/-! #### 2b. Funayama (1944) Distributive-Lattice MacNeille Counterexample -/

/-- First `ℕ`-summand slice of a subset of `ℕ ⊕ ℕ ⊕ ℕ`. -/
@[expose]
def funayamaSlice1 (S : Set (ℕ ⊕ ℕ ⊕ ℕ)) : Set ℕ := Sum.inl ⁻¹' S

/-- Second `ℕ`-summand slice of a subset of `ℕ ⊕ ℕ ⊕ ℕ`. -/
@[expose]
def funayamaSlice2 (S : Set (ℕ ⊕ ℕ ⊕ ℕ)) : Set ℕ := (Sum.inr ∘ Sum.inl) ⁻¹' S

/-- Third `ℕ`-summand slice of a subset of `ℕ ⊕ ℕ ⊕ ℕ`. -/
@[expose]
def funayamaSlice3 (S : Set (ℕ ⊕ ℕ ⊕ ℕ)) : Set ℕ := (Sum.inr ∘ Sum.inr) ⁻¹' S

@[simp]
theorem mem_funayamaSlice1 {S : Set (ℕ ⊕ ℕ ⊕ ℕ)} {n : ℕ} :
    n ∈ funayamaSlice1 S ↔ Sum.inl n ∈ S := Iff.rfl

@[simp]
theorem mem_funayamaSlice2 {S : Set (ℕ ⊕ ℕ ⊕ ℕ)} {n : ℕ} :
    n ∈ funayamaSlice2 S ↔ Sum.inr (Sum.inl n) ∈ S := Iff.rfl

@[simp]
theorem mem_funayamaSlice3 {S : Set (ℕ ⊕ ℕ ⊕ ℕ)} {n : ℕ} :
    n ∈ funayamaSlice3 S ↔ Sum.inr (Sum.inr n) ∈ S := Iff.rfl

/-- Membership predicate for Funayama's (1944) sublattice of `Set (ℕ ⊕ ℕ ⊕ ℕ)`. -/
@[expose]
def FunayamaMem (S : Set (ℕ ⊕ ℕ ⊕ ℕ)) : Prop :=
  (funayamaSlice1 S = ∅ ∨ (funayamaSlice1 S)ᶜ.Finite) ∧
  ((funayamaSlice2 S).Finite ∨ (funayamaSlice2 S)ᶜ.Finite) ∧
  ((funayamaSlice3 S).Finite ∨ (funayamaSlice3 S)ᶜ.Finite) ∧
  ((funayamaSlice2 S)ᶜ.Finite → ∀ k : ℕ, 2 * k ∈ funayamaSlice1 S) ∧
  ((funayamaSlice3 S)ᶜ.Finite → ∀ k : ℕ, 2 * k + 1 ∈ funayamaSlice1 S)

theorem funayamaMem_def (S : Set (ℕ ⊕ ℕ ⊕ ℕ)) :
    FunayamaMem S =
      ((funayamaSlice1 S = ∅ ∨ (funayamaSlice1 S)ᶜ.Finite) ∧
      ((funayamaSlice2 S).Finite ∨ (funayamaSlice2 S)ᶜ.Finite) ∧
      ((funayamaSlice3 S).Finite ∨ (funayamaSlice3 S)ᶜ.Finite) ∧
      ((funayamaSlice2 S)ᶜ.Finite → ∀ k : ℕ, 2 * k ∈ funayamaSlice1 S) ∧
      ((funayamaSlice3 S)ᶜ.Finite → ∀ k : ℕ, 2 * k + 1 ∈ funayamaSlice1 S)) := rfl

/-- Funayama's (1944) concrete distributive lattice `L ⊆ Set (ℕ ⊕ ℕ ⊕ ℕ)`. -/
@[expose]
def funayamaLattice : Sublattice (Set (ℕ ⊕ ℕ ⊕ ℕ)) where
  carrier := {S : Set (ℕ ⊕ ℕ ⊕ ℕ) | FunayamaMem S}
  supClosed' S hS T hT := by
    rcases hS with ⟨hS1, hS2, hS3, hS4, hS5⟩; rcases hT with ⟨hT1, hT2, hT3, hT4, hT5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rcases hS1 with hS1e | hS1c <;> rcases hT1 with hT1e | hT1c
      · exact Or.inl <| by
          change funayamaSlice1 S ∪ funayamaSlice1 T = ∅; rw [hS1e, hT1e, empty_union]
      · exact Or.inr <| by
          rw [funayamaSlice1, preimage_union, compl_union]; exact hT1c.subset inter_subset_right
      · exact Or.inr <| by
          rw [funayamaSlice1, preimage_union, compl_union]; exact hS1c.subset inter_subset_left
      · exact Or.inr <| by
          rw [funayamaSlice1, preimage_union, compl_union]; exact hS1c.subset inter_subset_left
    · rcases hS2 with hS2f | hS2c <;> rcases hT2 with hT2f | hT2c
      · exact Or.inl (hS2f.union hT2f)
      · exact Or.inr <| by
          rw [funayamaSlice2, preimage_union, compl_union]; exact hT2c.subset inter_subset_right
      · exact Or.inr <| by
          rw [funayamaSlice2, preimage_union, compl_union]; exact hS2c.subset inter_subset_left
      · exact Or.inr <| by
          rw [funayamaSlice2, preimage_union, compl_union]; exact hS2c.subset inter_subset_left
    · rcases hS3 with hS3f | hS3c <;> rcases hT3 with hT3f | hT3c
      · exact Or.inl (hS3f.union hT3f)
      · exact Or.inr <| by
          rw [funayamaSlice3, preimage_union, compl_union]; exact hT3c.subset inter_subset_right
      · exact Or.inr <| by
          rw [funayamaSlice3, preimage_union, compl_union]; exact hS3c.subset inter_subset_left
      · exact Or.inr <| by
          rw [funayamaSlice3, preimage_union, compl_union]; exact hS3c.subset inter_subset_left
    · intro hc k
      rcases hS2 with hS2f | hS2c <;> rcases hT2 with hT2f | hT2c
      · exact absurd (Set.union_compl_self _ ▸ (hS2f.union hT2f).union hc) Set.infinite_univ
      · exact Or.inr (hT4 hT2c k)
      · exact Or.inl (hS4 hS2c k)
      · exact Or.inl (hS4 hS2c k)
    · intro hc k
      rcases hS3 with hS3f | hS3c <;> rcases hT3 with hT3f | hT3c
      · exact absurd (Set.union_compl_self _ ▸ (hS3f.union hT3f).union hc) Set.infinite_univ
      · exact Or.inr (hT5 hT3c k)
      · exact Or.inl (hS5 hS3c k)
      · exact Or.inl (hS5 hS3c k)
  infClosed' S hS T hT := by
    rcases hS with ⟨hS1, hS2, hS3, hS4, hS5⟩; rcases hT with ⟨hT1, hT2, hT3, hT4, hT5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rcases hS1 with hS1e | hS1c <;> rcases hT1 with hT1e | hT1c
      · exact Or.inl <| by
          change funayamaSlice1 S ∩ funayamaSlice1 T = ∅; rw [hS1e, empty_inter]
      · exact Or.inl <| by
          change funayamaSlice1 S ∩ funayamaSlice1 T = ∅; rw [hS1e, empty_inter]
      · exact Or.inl <| by
          change funayamaSlice1 S ∩ funayamaSlice1 T = ∅; rw [hT1e, inter_empty]
      · exact Or.inr <| by
          rw [funayamaSlice1, preimage_inter, compl_inter]; exact hS1c.union hT1c
    · rcases hS2 with hS2f | hS2c <;> rcases hT2 with hT2f | hT2c
      · exact Or.inl <| by rw [funayamaSlice2, preimage_inter]; exact hS2f.subset inter_subset_left
      · exact Or.inl <| by rw [funayamaSlice2, preimage_inter]; exact hS2f.subset inter_subset_left
      · exact Or.inl <| by rw [funayamaSlice2, preimage_inter]; exact hT2f.subset inter_subset_right
      · exact Or.inr <| by
          rw [funayamaSlice2, preimage_inter, compl_inter]; exact hS2c.union hT2c
    · rcases hS3 with hS3f | hS3c <;> rcases hT3 with hT3f | hT3c
      · exact Or.inl <| by rw [funayamaSlice3, preimage_inter]; exact hS3f.subset inter_subset_left
      · exact Or.inl <| by rw [funayamaSlice3, preimage_inter]; exact hS3f.subset inter_subset_left
      · exact Or.inl <| by rw [funayamaSlice3, preimage_inter]; exact hT3f.subset inter_subset_right
      · exact Or.inr <| by
          rw [funayamaSlice3, preimage_inter, compl_inter]; exact hS3c.union hT3c
    · intro hc k; rw [funayamaSlice2, preimage_inter, compl_inter] at hc
      exact ⟨hS4 (hc.subset subset_union_left) k, hT4 (hc.subset subset_union_right) k⟩
    · intro hc k; rw [funayamaSlice3, preimage_inter, compl_inter] at hc
      exact ⟨hS5 (hc.subset subset_union_left) k, hT5 (hc.subset subset_union_right) k⟩

@[simp]
theorem mem_funayamaLattice {S : Set (ℕ ⊕ ℕ ⊕ ℕ)} :
    S ∈ funayamaLattice ↔ FunayamaMem S := Iff.rfl

private theorem not_finite_of_compl_finite_nat {E : Set ℕ} (hfin : E.Finite) : ¬ Eᶜ.Finite :=
  fun hc ↦ Set.infinite_univ (Set.union_compl_self E ▸ hfin.union hc)

private theorem funayamaMem_empty : FunayamaMem ∅ :=
  ⟨Or.inl rfl, Or.inl Set.finite_empty, Or.inl Set.finite_empty,
    fun hc ↦ absurd hc (not_finite_of_compl_finite_nat Set.finite_empty),
    fun hc ↦ absurd hc (not_finite_of_compl_finite_nat Set.finite_empty)⟩

private theorem funayamaMem_univ : FunayamaMem Set.univ :=
  ⟨Or.inr (by simp [funayamaSlice1]), Or.inr (by simp [funayamaSlice2]),
   Or.inr (by simp [funayamaSlice3]), fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩

private theorem funayamaMem_rangeInl : FunayamaMem (Set.range Sum.inl) := by
  have hs1 : funayamaSlice1 (Set.range Sum.inl) = Set.univ := by ext n; simp
  have hs2 : funayamaSlice2 (Set.range Sum.inl) = ∅ := by ext n; simp
  have hs3 : funayamaSlice3 (Set.range Sum.inl) = ∅ := by ext n; simp
  refine ⟨Or.inr (by rw [hs1, Set.compl_univ]; exact Set.finite_empty),
    Or.inl (by rw [hs2]; exact Set.finite_empty),
    Or.inl (by rw [hs3]; exact Set.finite_empty),
    fun _ k ↦ ?_, fun _ k ↦ ?_⟩ <;> simp

/-- `funayamaLattice` is a nontrivial distributive lattice. -/
theorem funayamaLattice_nontrivial : Nontrivial funayamaLattice :=
  ⟨⟨⟨∅, funayamaMem_empty⟩, ⟨Set.univ, funayamaMem_univ⟩,
    fun h ↦ Set.empty_ne_univ (congrArg Subtype.val h)⟩⟩

/-- Funayama (1944) counterexample: `funayamaLattice` is a distributive lattice whose
Dedekind–MacNeille completion `DedekindCut funayamaLattice` is not distributive. -/
theorem funayama_dedekindCut_not_distrib :
    ∃ A B C : DedekindCut funayamaLattice,
      A ≠ ⊥ ∧ A ⊓ B = ⊥ ∧ A ⊓ C = ⊥ ∧ A ≤ B ⊔ C ∧ A ⊓ (B ⊔ C) ≠ (A ⊓ B) ⊔ (A ⊓ C) := by
  let botL : funayamaLattice := ⟨∅, funayamaMem_empty⟩
  have hbotL_least : ∀ x : funayamaLattice, botL ≤ x := fun _ ↦ Set.empty_subset _
  have hbot_left : (⊥ : DedekindCut funayamaLattice).left = {botL} := by
    ext x; rw [Set.mem_singleton_iff, ← DedekindCut.principal_le_iff]
    have hbot_mem : botL ∈ (⊥ : DedekindCut funayamaLattice).left := by
      rw [← DedekindCut.lowerBounds_right]; exact fun _ _ ↦ hbotL_least _
    refine ⟨fun h ↦ le_antisymm ?_ (hbotL_least x), fun hx ↦ by
      subst hx; exact DedekindCut.principal_le_iff.mpr hbot_mem⟩
    exact DedekindCut.principal_le_principal.mp (h.trans bot_le)
  let aL : funayamaLattice := ⟨Set.range Sum.inl, funayamaMem_rangeInl⟩
  let A : DedekindCut funayamaLattice := DedekindCut.principal aL
  have hAne : A ≠ ⊥ := fun h ↦ by
    have ha_mem : aL ∈ (⊥ : DedekindCut funayamaLattice).left :=
      h ▸ (DedekindCut.left_principal aL).symm ▸ Set.mem_Iic.mpr le_rfl
    rw [hbot_left, Set.mem_singleton_iff] at ha_mem
    have h0 : Sum.inl 0 ∈ aL.1 := Set.mem_range_self 0
    rw [ha_mem] at h0; exact h0
  let B₀ : Set funayamaLattice :=
    {x : funayamaLattice | funayamaSlice1 x.1 = ∅ ∧ funayamaSlice3 x.1 = ∅}
  let C₀ : Set funayamaLattice :=
    {x : funayamaLattice | funayamaSlice1 x.1 = ∅ ∧ funayamaSlice2 x.1 = ∅}
  let B : DedekindCut funayamaLattice := Concept.ofObjects (· ≤ ·) B₀
  let C : DedekindCut funayamaLattice := Concept.ofObjects (· ≤ ·) C₀
  have hB_slice2 : ∀ u ∈ B.right, funayamaSlice2 u.1 = Set.univ := fun u hu ↦ by
    change u ∈ upperPolar (· ≤ ·) B₀ at hu; rw [upperPolar_le] at hu
    ext n; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hs1 : funayamaSlice1 {Sum.inr (Sum.inl n)} = ∅ := by ext k; simp
    have hs2 : funayamaSlice2 {Sum.inr (Sum.inl n)} = {n} := by ext k; simp
    have hs3 : funayamaSlice3 {Sum.inr (Sum.inl n)} = ∅ := by ext k; simp
    have hf2 : (funayamaSlice2 {Sum.inr (Sum.inl n)}).Finite := hs2 ▸ Set.finite_singleton n
    have hf3 : (funayamaSlice3 {Sum.inr (Sum.inl n)}).Finite := hs3 ▸ Set.finite_empty
    exact hu (a := ⟨{Sum.inr (Sum.inl n)}, ⟨Or.inl hs1, Or.inl hf2, Or.inl hf3,
      fun hc ↦ absurd hc (not_finite_of_compl_finite_nat hf2),
      fun hc ↦ absurd hc (not_finite_of_compl_finite_nat hf3)⟩⟩) ⟨hs1, hs3⟩ (Set.mem_singleton _)
  have hC_slice3 : ∀ v ∈ C.right, funayamaSlice3 v.1 = Set.univ := fun v hv ↦ by
    change v ∈ upperPolar (· ≤ ·) C₀ at hv; rw [upperPolar_le] at hv
    ext n; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hs1 : funayamaSlice1 {Sum.inr (Sum.inr n)} = ∅ := by ext k; simp
    have hs2 : funayamaSlice2 {Sum.inr (Sum.inr n)} = ∅ := by ext k; simp
    have hs3 : funayamaSlice3 {Sum.inr (Sum.inr n)} = {n} := by ext k; simp
    have hf2 : (funayamaSlice2 {Sum.inr (Sum.inr n)}).Finite := hs2 ▸ Set.finite_empty
    have hf3 : (funayamaSlice3 {Sum.inr (Sum.inr n)}).Finite := hs3 ▸ Set.finite_singleton n
    exact hv (a := ⟨{Sum.inr (Sum.inr n)}, ⟨Or.inl hs1, Or.inl hf2, Or.inl hf3,
      fun hc ↦ absurd hc (not_finite_of_compl_finite_nat hf2),
      fun hc ↦ absurd hc (not_finite_of_compl_finite_nat hf3)⟩⟩) ⟨hs1, hs2⟩ (Set.mem_singleton _)
  have hB_left_slice1 : ∀ x ∈ B.left, funayamaSlice1 x.1 = ∅ := fun x hx ↦ by
    have hodd_miss : ∀ k : ℕ, 2 * k + 1 ∉ funayamaSlice1 x.1 := fun k hmem ↦ by
      let uSet : Set (ℕ ⊕ ℕ ⊕ ℕ) :=
        {p | p ≠ Sum.inl (2 * k + 1) ∧ ∀ m, p ≠ Sum.inr (Sum.inr m)}
      have hu1 : funayamaSlice1 uSet = {2 * k + 1}ᶜ := by ext m; simp [uSet, funayamaSlice1]
      have hu2 : funayamaSlice2 uSet = Set.univ := by ext m; simp [uSet, funayamaSlice2]
      have hu3 : funayamaSlice3 uSet = ∅ := by ext m; simp [uSet, funayamaSlice3]
      have hf3 : (funayamaSlice3 uSet).Finite := hu3 ▸ Set.finite_empty
      have huB : (⟨uSet, ⟨Or.inr (by rw [hu1, compl_compl]; exact Set.finite_singleton _),
          Or.inr (by rw [hu2, Set.compl_univ]; exact Set.finite_empty), Or.inl hf3,
          fun _ j ↦ by rw [hu1]; simp; omega,
          fun hc ↦ absurd hc (not_finite_of_compl_finite_nat hf3)⟩⟩
            : funayamaLattice) ∈ B.right := by
        change (⟨uSet, _⟩ : funayamaLattice) ∈ upperPolar (· ≤ ·) B₀; rw [upperPolar_le]
        intro b hb p hp; rcases p with m | (m | m)
        · exact absurd (show m ∈ funayamaSlice1 b.1 from hp) (by rw [hb.1]; simp)
        · exact ⟨by simp, fun _ ↦ by simp⟩
        · exact absurd (show m ∈ funayamaSlice3 b.1 from hp) (by rw [hb.2]; simp)
      exact ((Concept.rel_extent_intent hx huB) hmem).1 rfl
    rcases x.2.1 with h0 | hc
    · exact h0
    · exfalso
      exact (Set.infinite_range_of_injective (f := fun k : ℕ ↦ 2 * k + 1)
        fun _ _ h ↦ by dsimp at h; omega) (hc.subset (by rintro _ ⟨k, rfl⟩; exact hodd_miss k))
  have hC_left_slice1 : ∀ x ∈ C.left, funayamaSlice1 x.1 = ∅ := fun x hx ↦ by
    have heven_miss : ∀ k : ℕ, 2 * k ∉ funayamaSlice1 x.1 := fun k hmem ↦ by
      let vSet : Set (ℕ ⊕ ℕ ⊕ ℕ) :=
        {p | p ≠ Sum.inl (2 * k) ∧ ∀ m, p ≠ Sum.inr (Sum.inl m)}
      have hv1 : funayamaSlice1 vSet = {2 * k}ᶜ := by ext m; simp [vSet, funayamaSlice1]
      have hv2 : funayamaSlice2 vSet = ∅ := by ext m; simp [vSet, funayamaSlice2]
      have hv3 : funayamaSlice3 vSet = Set.univ := by ext m; simp [vSet, funayamaSlice3]
      have hf2 : (funayamaSlice2 vSet).Finite := hv2 ▸ Set.finite_empty
      have hvC : (⟨vSet, ⟨Or.inr (by rw [hv1, compl_compl]; exact Set.finite_singleton _),
          Or.inl hf2, Or.inr (by rw [hv3, Set.compl_univ]; exact Set.finite_empty),
          fun hc ↦ absurd hc (not_finite_of_compl_finite_nat hf2),
          fun _ j ↦ by rw [hv1]; simp; omega⟩⟩ : funayamaLattice) ∈ C.right := by
        change (⟨vSet, _⟩ : funayamaLattice) ∈ upperPolar (· ≤ ·) C₀; rw [upperPolar_le]
        intro c hc p hp; rcases p with m | (m | m)
        · exact absurd (show m ∈ funayamaSlice1 c.1 from hp) (by rw [hc.1]; simp)
        · exact absurd (show m ∈ funayamaSlice2 c.1 from hp) (by rw [hc.2]; simp)
        · exact ⟨by simp, fun _ ↦ by simp⟩
      exact ((Concept.rel_extent_intent hx hvC) hmem).1 rfl
    rcases x.2.1 with h0 | hc
    · exact h0
    · exfalso
      exact (Set.infinite_range_of_injective (f := fun k : ℕ ↦ 2 * k)
        fun _ _ h ↦ by dsimp at h; omega) (hc.subset (by rintro _ ⟨k, rfl⟩; exact heven_miss k))
  have h_inf_bot : ∀ X : DedekindCut funayamaLattice,
      (∀ x ∈ X.left, funayamaSlice1 x.1 = ∅) → A ⊓ X = ⊥ := fun X hX1 ↦ by
    apply le_antisymm _ bot_le; rw [← DedekindCut.left_subset_left_iff, hbot_left]
    intro x hx
    have hxA : x ≤ aL := DedekindCut.principal_le_iff.mp
      (DedekindCut.principal_le_iff.mpr (DedekindCut.left_subset_left_iff.mpr inf_le_left hx))
    have hx1 := hX1 x (DedekindCut.left_subset_left_iff.mpr inf_le_right hx)
    rw [Set.mem_singleton_iff]; apply Subtype.ext; ext p
    refine ⟨fun hp ↦ ?_, fun hp ↦ False.elim hp⟩
    rcases p with m | (m | m)
    · have hm : m ∈ funayamaSlice1 x.1 := hp; rw [hx1] at hm; exact hm
    · rcases hxA hp with ⟨_, h⟩; cases h
    · rcases hxA hp with ⟨_, h⟩; cases h
  have hAB : A ⊓ B = ⊥ := h_inf_bot B hB_left_slice1
  have hAC : A ⊓ C = ⊥ := h_inf_bot C hC_left_slice1
  have hA_le_BC : A ≤ B ⊔ C := by
    rw [DedekindCut.principal_le_iff, ← DedekindCut.lowerBounds_right (B ⊔ C)]
    intro w hw
    have hw2 : (funayamaSlice2 w.1)ᶜ.Finite := by
      rw [hB_slice2 w (DedekindCut.right_subset_right_iff.mpr le_sup_left hw), Set.compl_univ]
      exact Set.finite_empty
    have hw3 : (funayamaSlice3 w.1)ᶜ.Finite := by
      rw [hC_slice3 w (DedekindCut.right_subset_right_iff.mpr le_sup_right hw), Set.compl_univ]
      exact Set.finite_empty
    rintro p ⟨n, rfl⟩
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact w.2.2.2.2.1 hw2 k
    · exact w.2.2.2.2.2 hw3 k
  refine ⟨A, B, C, hAne, hAB, hAC, hA_le_BC, ?_⟩
  rw [inf_eq_left.mpr hA_le_BC, hAB, hAC, bot_sup_eq]
  exact hAne

/-- `DedekindCut funayamaLattice` admits no `DistribLattice` structure compatible with its
partial order. -/
theorem funayama_dedekindCut_no_distribLattice :
    ∀ d : DistribLattice (DedekindCut funayamaLattice),
      d.toPartialOrder = (inferInstance : PartialOrder (DedekindCut funayamaLattice)) → False := by
  intro d hd
  obtain ⟨A, B, C, _, hAB, hAC, _, hne⟩ := funayama_dedekindCut_not_distrib
  have hle : d.toPartialOrder.toPreorder.toLE =
      (inferInstance : PartialOrder (DedekindCut funayamaLattice)).toPreorder.toLE := by
    rw [hd]
  have hsup : ∀ x y : DedekindCut funayamaLattice, d.sup x y = x ⊔ y := fun x y ↦ by
    have h1 : IsLUB {x, y} (d.sup x y) := by
      rw [← hle]; exact @isLUB_pair _ d.toSemilatticeSup x y
    exact h1.unique isLUB_pair
  have hinf : ∀ x y : DedekindCut funayamaLattice, d.inf x y = x ⊓ y := fun x y ↦ by
    have h1 : IsGLB {x, y} (d.inf x y) := by
      rw [← hle]; exact @isGLB_pair _ d.toSemilatticeInf x y
    exact h1.unique isGLB_pair
  have hdist : d.inf A (d.sup B C) = d.sup (d.inf A B) (d.inf A C) := @inf_sup_left _ d A B C
  rw [hsup, hinf, hinf, hinf, hsup] at hdist
  exact hne hdist

/-! #### 2c. Boolean MacNeille Completeness via Normal Ideals and Sikorski -/

private theorem disjointPolar_disjointPolar_eq_lowerBounds_upperBounds {B : Type*}
    [BooleanAlgebra B] (S : Set B) :
    BooleanAlgebra.disjointPolar (BooleanAlgebra.disjointPolar S) =
      lowerBounds (upperBounds S) := by
  ext x; simp only [BooleanAlgebra.mem_disjointPolar, mem_lowerBounds, mem_upperBounds]
  refine ⟨fun hx u hu ↦ ?_, fun hx y hy ↦ ?_⟩
  · exact disjoint_compl_left_iff.mp (hx uᶜ fun z hz ↦ disjoint_compl_right_iff.mpr (hu z hz))
  · exact disjoint_comm.mp (le_compl_iff_disjoint_right.mp
      (hx yᶜ fun z hz ↦ le_compl_iff_disjoint_right.mpr (hy z hz)))

/-- Canonical order isomorphism `DedekindCut B ≃o BooleanAlgebra.NormalIdeal B` for any Boolean
algebra `B`. -/
@[expose]
def dedekindCutEquivNormalIdeal (B : Type*) [BooleanAlgebra B] :
    DedekindCut B ≃o BooleanAlgebra.NormalIdeal B where
  toFun A := ⟨A.left, by
    rw [disjointPolar_disjointPolar_eq_lowerBounds_upperBounds, DedekindCut.upperBounds_left,
      DedekindCut.lowerBounds_right]⟩
  invFun I :=
    ⟨(I : Set B), upperBounds (I : Set B), rfl, by
      rw [lowerPolar_le, ← disjointPolar_disjointPolar_eq_lowerBounds_upperBounds,
        I.disjointPolar_disjointPolar_coe]⟩
  left_inv _ := DedekindCut.ext rfl
  right_inv _ := SetLike.ext fun _ ↦ Iff.rfl
  map_rel_iff' := DedekindCut.left_subset_left_iff

theorem dedekindCutEquivNormalIdeal_def {B : Type*} [BooleanAlgebra B] (A : DedekindCut B) :
    (dedekindCutEquivNormalIdeal B A : Set B) = A.left := rfl

@[simp]
theorem coe_dedekindCutEquivNormalIdeal {B : Type*} [BooleanAlgebra B] (A : DedekindCut B) :
    ((dedekindCutEquivNormalIdeal B A : BooleanAlgebra.NormalIdeal B) : Set B) = A.left := rfl

@[simp]
theorem left_dedekindCutEquivNormalIdeal_symm {B : Type*} [BooleanAlgebra B]
    (I : BooleanAlgebra.NormalIdeal B) :
    ((dedekindCutEquivNormalIdeal B).symm I).left = (I : Set B) := rfl

@[simp]
theorem dedekindCutEquivNormalIdeal_principal (B : Type*) [BooleanAlgebra B] (b : B) :
    dedekindCutEquivNormalIdeal B (DedekindCut.principal b) =
      BooleanAlgebra.NormalIdeal.ofElem B b :=
  SetLike.ext fun _ ↦ Iff.rfl

/-- Explicit `CompleteBooleanAlgebra` structure on `DedekindCut B` extending its canonical
`CompleteLattice` projection definitionally. -/
@[expose, instance_reducible]
def dedekindCutCompleteBooleanAlgebra (B : Type*) [BooleanAlgebra B] :
    CompleteBooleanAlgebra (DedekindCut B) :=
  let e := dedekindCutEquivNormalIdeal B
  let complCut : DedekindCut B → DedekindCut B := fun A ↦ e.symm (e A)ᶜ
  { (inferInstance : CompleteLattice (DedekindCut B)) with
    compl := complCut
    sdiff := fun A C ↦ A ⊓ complCut C
    himp := fun A C ↦ C ⊔ complCut A
    sdiff_eq := fun _ _ ↦ rfl
    himp_eq := fun _ _ ↦ rfl
    le_sup_inf := fun K I J ↦ by
      rw [← e.le_iff_le]; change e ((K ⊔ I) ⊓ (K ⊔ J)) ≤ e (K ⊔ (I ⊓ J))
      rw [map_inf e, map_sup e, map_sup e, map_sup e, map_inf e]; exact le_sup_inf
    inf_compl_le_bot := fun A ↦ by
      rw [← e.le_iff_le, map_inf e, map_bot e, e.apply_symm_apply]
      exact (inf_compl_eq_bot' (x := e A)).le
    top_le_sup_compl := fun A ↦ by
      rw [← e.le_iff_le, map_sup e, map_top e, e.apply_symm_apply]
      exact (sup_compl_eq_top (x := e A)).ge }

/-- Principal cut embedding `B → DedekindCut B` as a `BoundedLatticeHom`. -/
@[expose]
def principalBoundedLatticeHom (B : Type*) [BooleanAlgebra B] :
    BoundedLatticeHom B (DedekindCut B) where
  toFun := DedekindCut.principal
  map_sup' a b := by
    have h := ((isLUB_image_principal (P := B) (S := {a, b}) (a := a ⊔ b)).mpr isLUB_pair).sSup_eq
    rw [Set.image_pair, sSup_pair] at h; exact h.symm
  map_inf' a b := by
    have h := ((isGLB_image_principal (P := B) (S := {a, b}) (a := a ⊓ b)).mpr isGLB_pair).sInf_eq
    rw [Set.image_pair, sInf_pair] at h; exact h.symm
  map_top' := by
    apply le_antisymm le_top; rw [← DedekindCut.left_subset_left_iff]
    intro x _; exact (DedekindCut.left_principal (⊤ : B)).symm ▸ Set.mem_Iic.mpr le_top
  map_bot' := by
    apply le_antisymm _ bot_le; rw [← DedekindCut.left_subset_left_iff]
    intro x hx; rw [DedekindCut.left_principal, Set.mem_Iic, le_bot_iff] at hx
    subst hx; rw [← DedekindCut.lowerBounds_right]; exact fun _ _ ↦ bot_le

@[simp]
theorem principalBoundedLatticeHom_apply (B : Type*) [BooleanAlgebra B] (b : B) :
    principalBoundedLatticeHom B b = DedekindCut.principal b := rfl

/-- `principalBoundedLatticeHom B` is a dense Boolean embedding into `DedekindCut B`. -/
theorem isDenseEmbedding_principalBoundedLatticeHom (B : Type*) [BooleanAlgebra B] :
    (principalBoundedLatticeHom B).IsDenseEmbedding := by
  refine ⟨fun _ _ h ↦ DedekindCut.principal_inj.mp h, fun A hAne ↦ ?_⟩
  have hex : ∃ b ∈ A.left, b ≠ (⊥ : B) := by
    by_contra hall; push Not at hall; apply hAne; apply le_antisymm _ bot_le
    rw [← DedekindCut.left_subset_left_iff]; intro x hx; rw [hall x hx]
    rw [← DedekindCut.lowerBounds_right]; exact fun _ _ ↦ bot_le
  obtain ⟨b, hbA, hbne⟩ := hex
  exact ⟨b, hbne, DedekindCut.principal_le_iff.mpr hbA⟩

/-- Uniqueness of the Boolean MacNeille completion via Sikorski's extension theorem. -/
theorem dedekindCut_unique_of_isDenseEmbedding {B C : Type*} [BooleanAlgebra B]
    [CompleteBooleanAlgebra C] {ι : BoundedLatticeHom B C} (hι : ι.IsDenseEmbedding) :
    ∃! Φ : DedekindCut B ≃o C, ∀ b : B, Φ (DedekindCut.principal b) = ι b := by
  let _ := dedekindCutCompleteBooleanAlgebra B
  exact CompleteBooleanAlgebra.existsUnique_orderIso_of_isDenseEmbedding
    (isDenseEmbedding_principalBoundedLatticeHom B) hι

/-- For an injective bounded lattice homomorphism `ι : B → C` into a complete Boolean algebra `C`,
Boolean join-density `ι.IsDenseEmbedding` is equivalent to `IsSupDense (Set.range ι) ∧
IsInfDense (Set.range ι)`. -/
theorem boolean_isDenseEmbedding_iff_joinMeetDense {B C : Type*} [BooleanAlgebra B]
    [CompleteBooleanAlgebra C] (ι : BoundedLatticeHom B C) (hι : Function.Injective ι) :
    ι.IsDenseEmbedding ↔ IsSupDense (Set.range ι) ∧ IsInfDense (Set.range ι) := by
  refine ⟨fun hde ↦ ?_, fun ⟨hSup, _⟩ ↦ ⟨hι, fun c hc ↦ ?_⟩⟩
  · have hSup : IsSupDense (Set.range ι) := by
      rw [isSupDense_iff_eq_sSup]; intro z
      let s := sSup {w ∈ Set.range ι | w ≤ z}
      refine le_antisymm ?_ (sSup_le fun _ hw ↦ hw.2)
      by_contra hnot
      obtain ⟨b, hbne, hfb⟩ := hde.2 (z \ s) (sdiff_eq_bot_iff.not.mpr hnot)
      rw [le_sdiff] at hfb
      have hmem : ι b ≤ s := le_sSup ⟨⟨b, rfl⟩, hfb.1⟩
      exact hbne (hι ((disjoint_self.mp (hfb.2.mono_right hmem)).trans (map_bot ι).symm))
    have hInf : IsInfDense (Set.range ι) := by
      rw [isInfDense_iff]; intro z
      refine ⟨compl '' {w ∈ Set.range ι | w ≤ zᶜ}, ?_, ?_⟩
      · rintro _ ⟨_, ⟨⟨b, rfl⟩, _⟩, rfl⟩; exact ⟨bᶜ, map_compl' ι b⟩
      · rw [← compl_sSup', ← hSup.eq_sSup zᶜ, compl_compl]
    exact ⟨hSup, hInf⟩
  · by_contra hall; push Not at hall
    have hc_eq := hSup.eq_sSup c
    have hle : sSup {w ∈ Set.range ι | w ≤ c} ≤ ⊥ := sSup_le <| by
      rintro _ ⟨⟨b, rfl⟩, hbc⟩
      by_cases hb : b = ⊥
      · subst hb; exact (map_bot ι).le
      · exact absurd hbc (hall b hb)
    exact hc (le_bot_iff.mp (hc_eq ▸ hle))

end CofinalCoinitial

/-! ### 3. Conditional Completeness, Interval Compactness, and Interval Fixed Points -/

section ConditionalCompleteIntervalCompactFixed

/-- Cut conditional completeness: every nonempty bounded Dedekind cut in `L` is principal. -/
@[expose]
def IsCutConditionallyComplete (L : Type*) [Preorder L] : Prop :=
  ∀ c : DedekindCut L, c.left.Nonempty → c.right.Nonempty → ∃ a : L, c = DedekindCut.principal a

theorem isCutConditionallyComplete_def (L : Type*) [Preorder L] :
    IsCutConditionallyComplete L =
      (∀ c : DedekindCut L, c.left.Nonempty → c.right.Nonempty →
        ∃ a : L, c = DedekindCut.principal a) := rfl

/-- Closed-interval compactness (Helly intersection property): every nonempty family of closed
intervals `[a i, b i]` that pairwise intersect has nonempty total intersection. -/
@[expose]
def IsIntervalCompact (L : Type u) [Preorder L] : Prop :=
  ∀ {ι : Type u} [Nonempty ι] (a b : ι → L),
    (∀ i, a i ≤ b i) →
    (∀ i j, (Set.Icc (a i) (b i) ∩ Set.Icc (a j) (b j)).Nonempty) →
    (⋂ i, Set.Icc (a i) (b i)).Nonempty

theorem isIntervalCompact_def (L : Type u) [Preorder L] :
    IsIntervalCompact L =
      (∀ {ι : Type u} [Nonempty ι] (a b : ι → L),
        (∀ i, a i ≤ b i) →
        (∀ i j, (Set.Icc (a i) (b i) ∩ Set.Icc (a j) (b j)).Nonempty) →
        (⋂ i, Set.Icc (a i) (b i)).Nonempty) := rfl

/-- Interval fixed-point completeness (Knaster–Tarski property on closed intervals): for every
`a ≤ b` and monotone map `f : L → L` preserving `[a, b]`, the fixed points of `f` in `[a, b]`
form a nonempty complete lattice in their induced order. -/
@[expose]
def IsIntervalFixedPointComplete (L : Type*) [Preorder L] : Prop :=
  ∀ a b : L, a ≤ b → ∀ f : L → L, Monotone f → Set.MapsTo f (Set.Icc a b) (Set.Icc a b) →
    let F := {x : L // x ∈ Set.Icc a b ∧ f x = x}
    Nonempty F ∧ ∀ S : Set F, (∃ u : F, IsLUB S u) ∧ (∃ l : F, IsGLB S l)

theorem isIntervalFixedPointComplete_def (L : Type*) [Preorder L] :
    IsIntervalFixedPointComplete L =
      (∀ a b : L, a ≤ b → ∀ f : L → L, Monotone f → Set.MapsTo f (Set.Icc a b) (Set.Icc a b) →
        let F := {x : L // x ∈ Set.Icc a b ∧ f x = x}
        Nonempty F ∧ ∀ S : Set F, (∃ u : F, IsLUB S u) ∧ (∃ l : F, IsGLB S l)) := rfl

private theorem exists_isLUB_of_isCutConditionallyComplete {L : Type*} [Preorder L]
    (hcut : IsCutConditionallyComplete L) {s : Set L} (hne : s.Nonempty) (hbdd : BddAbove s) :
    ∃ m : L, IsLUB s m := by
  let c : DedekindCut L := Concept.ofObjects (· ≤ ·) s
  obtain ⟨m, hm⟩ := hcut c ⟨hne.some, subset_lowerPolar_upperPolar (· ≤ ·) s hne.some_mem⟩
    ⟨hbdd.some, hbdd.some_mem⟩
  refine ⟨m, fun x hx ↦ ?_, fun u hu ↦ ?_⟩
  · have hxm : x ∈ (DedekindCut.principal m).left :=
      hm ▸ subset_lowerPolar_upperPolar (· ≤ ·) s hx
    rwa [DedekindCut.left_principal, Set.mem_Iic] at hxm
  · have hm_mem : m ∈ c.left := hm ▸ (DedekindCut.left_principal m).symm ▸ Set.mem_Iic.mpr le_rfl
    have hu_mem : u ∈ c.right := by change u ∈ upperPolar (· ≤ ·) s; rw [upperPolar_le]; exact hu
    exact Concept.rel_extent_intent hm_mem hu_mem

/-- Every conditionally complete lattice is cut conditionally complete. -/
theorem isCutConditionallyComplete_of_conditionallyCompleteLattice (L : Type*)
    [ConditionallyCompleteLattice L] : IsCutConditionallyComplete L := by
  intro c ⟨s₀, hs₀⟩ ⟨u₀, hu₀⟩
  have hLUB : IsLUB c.left (sSup c.left) :=
    isLUB_csSup ⟨s₀, hs₀⟩ ⟨u₀, fun _ hs ↦ Concept.rel_extent_intent hs hu₀⟩
  refine ⟨sSup c.left, DedekindCut.ext ?_⟩; rw [DedekindCut.left_principal]; ext x
  refine ⟨fun hx ↦ hLUB.1 hx, fun hx ↦ ?_⟩
  have hm_lb : sSup c.left ∈ lowerBounds c.right :=
    fun _ hu ↦ hLUB.2 fun _ hs ↦ Concept.rel_extent_intent hs hu
  rw [DedekindCut.lowerBounds_right c] at hm_lb
  exact DedekindCut.isLowerSet_left c hx hm_lb

private theorem isCutConditionallyComplete_of_lattice_eq {L : Type*} (lat₁ : Lattice L)
    (ccl : ConditionallyCompleteLattice L) (h : ccl.toLattice = lat₁) :
    @IsCutConditionallyComplete L lat₁.toSemilatticeInf.toPartialOrder.toPreorder := by
  subst h
  let _ := ccl
  exact isCutConditionallyComplete_of_conditionallyCompleteLattice L

/-- On a nonempty lattice, `IsCutConditionallyComplete` is equivalent to admitting a compatible
`ConditionallyCompleteLattice` structure. -/
theorem isCutConditionallyComplete_iff_exists_conditionallyCompleteLattice (L : Type*)
    [Lattice L] [Nonempty L] :
    IsCutConditionallyComplete L ↔
      ∃ inst : ConditionallyCompleteLattice L, inst.toLattice = (inferInstance : Lattice L) := by
  refine ⟨fun hcut ↦ ?_, fun ⟨inst, hlat⟩ ↦ isCutConditionallyComplete_of_lattice_eq _ inst hlat⟩
  classical
  let sSupFn : Set L → L := fun s ↦
    if h : s.Nonempty ∧ BddAbove s then
      Classical.choose (exists_isLUB_of_isCutConditionallyComplete hcut h.1 h.2)
    else Classical.arbitrary L
  let _ : SupSet L := ⟨sSupFn⟩
  have hsSup : ∀ s : Set L, BddAbove s → s.Nonempty → IsLUB s (sSup s) := by
    intro s hbdd hne
    change IsLUB s (sSupFn s)
    dsimp only [sSupFn]
    split_ifs with h
    · exact Classical.choose_spec (exists_isLUB_of_isCutConditionallyComplete hcut hne hbdd)
    · exact absurd ⟨hne, hbdd⟩ h
  exact ⟨conditionallyCompleteLatticeOfLatticeOfsSup L hsSup, rfl⟩

/-- Every cut conditionally complete preorder is interval compact. -/
theorem isIntervalCompact_of_isCutConditionallyComplete {L : Type u} [Preorder L]
    (hcut : IsCutConditionallyComplete L) : IsIntervalCompact L := by
  intro ι hne a b hab hpw
  let c : DedekindCut L := Concept.ofObjects (· ≤ ·) (Set.range a)
  obtain ⟨i₀⟩ := hne
  have hcl : c.left.Nonempty := ⟨a i₀, subset_lowerPolar_upperPolar (· ≤ ·) _ ⟨i₀, rfl⟩⟩
  have hcr : c.right.Nonempty := by
    refine ⟨b i₀, ?_⟩; change b i₀ ∈ upperPolar (· ≤ ·) (Set.range a); rw [upperPolar_le]
    rintro _ ⟨i, rfl⟩; obtain ⟨_, hxi, hxj⟩ := hpw i i₀; exact hxi.1.trans hxj.2
  obtain ⟨m, hm⟩ := hcut c hcl hcr
  refine ⟨m, Set.mem_iInter.mpr fun i ↦ ⟨?_, ?_⟩⟩
  · have hmem : a i ∈ (DedekindCut.principal m).left :=
      hm ▸ subset_lowerPolar_upperPolar (· ≤ ·) _ ⟨i, rfl⟩
    rwa [DedekindCut.left_principal, Set.mem_Iic] at hmem
  · have hm_mem : m ∈ c.left := hm ▸ (DedekindCut.left_principal m).symm ▸ Set.mem_Iic.mpr le_rfl
    have hbi : b i ∈ c.right := by
      change b i ∈ upperPolar (· ≤ ·) (Set.range a); rw [upperPolar_le]
      rintro _ ⟨j, rfl⟩; obtain ⟨_, hxj, hxi⟩ := hpw j i; exact hxj.1.trans hxi.2
    exact Concept.rel_extent_intent hm_mem hbi

/-- Every interval compact lattice is cut conditionally complete. -/
theorem isCutConditionallyComplete_of_isIntervalCompact {L : Type u} [Lattice L]
    (hic : IsIntervalCompact L) : IsCutConditionallyComplete L := by
  intro c ⟨s₀, hs₀⟩ ⟨u₀, hu₀⟩
  let ι := c.left × c.right
  have : Nonempty ι := ⟨(⟨s₀, hs₀⟩, ⟨u₀, hu₀⟩)⟩
  let a : ι → L := fun p ↦ p.1.1
  let b : ι → L := fun p ↦ p.2.1
  have hab : ∀ p : ι, a p ≤ b p := fun p ↦ Concept.rel_extent_intent p.1.2 p.2.2
  have hpw : ∀ p q : ι, (Set.Icc (a p) (b p) ∩ Set.Icc (a q) (b q)).Nonempty := by
    intro p q; rw [Set.Icc_inter_Icc, Set.nonempty_Icc]
    exact sup_le (le_inf (Concept.rel_extent_intent p.1.2 p.2.2)
        (Concept.rel_extent_intent p.1.2 q.2.2))
      (le_inf (Concept.rel_extent_intent q.1.2 p.2.2)
        (Concept.rel_extent_intent q.1.2 q.2.2))
  obtain ⟨m, hm⟩ := hic a b hab hpw
  rw [Set.mem_iInter] at hm
  refine ⟨m, DedekindCut.ext ?_⟩; rw [DedekindCut.left_principal]; ext x
  refine ⟨fun hx ↦ (hm (⟨x, hx⟩, ⟨u₀, hu₀⟩)).1, fun hx ↦ ?_⟩
  have hm_lb : m ∈ lowerBounds c.right := fun u hu ↦ (hm (⟨s₀, hs₀⟩, ⟨u, hu⟩)).2
  rw [DedekindCut.lowerBounds_right c] at hm_lb
  exact DedekindCut.isLowerSet_left c hx hm_lb

/-- Every cut conditionally complete lattice satisfies interval fixed-point completeness. -/
theorem isIntervalFixedPointComplete_of_isCutConditionallyComplete {L : Type*} [Lattice L]
    (hcut : IsCutConditionallyComplete L) : IsIntervalFixedPointComplete L := by
  classical
  intro a b hab f hf hf_map F
  have hex : ∀ S : Set (Set.Icc a b), S.Nonempty →
      ∃ m : Set.Icc a b, IsLUB S m := fun S hne ↦ by
    obtain ⟨m, hm⟩ := exists_isLUB_of_isCutConditionallyComplete hcut
      (hne.image Subtype.val) ⟨b, by rintro _ ⟨x, _, rfl⟩; exact x.2.2⟩
    have hm_icc : m ∈ Set.Icc a b :=
      ⟨hne.some.2.1.trans (hm.1 ⟨hne.some, hne.some_mem, rfl⟩),
       hm.2 fun _ ⟨x, _, hxe⟩ ↦ hxe ▸ x.2.2⟩
    exact ⟨⟨m, hm_icc⟩, (ordConnected_lattice_preserves_bounds hne (a := ⟨m, hm_icc⟩)).1.mp hm⟩
  let sSupIcc : Set (Set.Icc a b) → Set.Icc a b := fun S ↦
    if h : S.Nonempty then Classical.choose (hex S h) else ⟨a, Set.left_mem_Icc.mpr hab⟩
  let _ : SupSet (Set.Icc a b) := ⟨sSupIcc⟩
  have hLUB_Icc : ∀ S : Set (Set.Icc a b), IsLUB S (sSup S) := fun S ↦ by
    by_cases hne : S.Nonempty
    · change IsLUB S (sSupIcc S); dsimp only [sSupIcc]; split_ifs
      exact Classical.choose_spec (hex S hne)
    · change IsLUB S (sSupIcc S); dsimp only [sSupIcc]; split_ifs
      rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨fun _ hx ↦ False.elim hx, fun u _ ↦ u.2.1⟩
  let clIcc : CompleteLattice (Set.Icc a b) := completeLatticeOfSup (Set.Icc a b) hLUB_Icc
  let g : Set.Icc a b →o Set.Icc a b := ⟨fun x ↦ ⟨f x.1, hf_map x.2⟩, fun _ _ h ↦ hf h⟩
  let _ := @fixedPoints.completeLattice (Set.Icc a b) clIcc g
  let e : F ≃o Function.fixedPoints ⇑g :=
    { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, Subtype.ext x.2.2⟩
      invFun := fun y ↦ ⟨y.1.1, y.1.2, congrArg Subtype.val y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  refine ⟨⟨e.symm ⟨@OrderHom.lfp _ clIcc g, @OrderHom.isFixedPt_lfp _ clIcc g⟩⟩, fun S ↦ ?_⟩
  refine ⟨⟨e.symm (sSup (e '' S)), e.isLUB_image.mp (isLUB_sSup (e '' S))⟩,
    ⟨e.symm (sInf (e '' S)), ?_⟩⟩
  have hinf : IsGLB (e '' S) (e (e.symm (sInf (e '' S)))) := by
    rw [e.apply_symm_apply]; exact isGLB_sInf (e '' S)
  exact IsGLB.of_image e.le_iff_le hinf

/-- Extraction of least and greatest fixed points from `IsIntervalFixedPointComplete`. -/
theorem IsIntervalFixedPointComplete.exists_isLeast_isGreatest {L : Type*} [Preorder L]
    (hfp : IsIntervalFixedPointComplete L) {a b : L} (hab : a ≤ b) {f : L → L}
    (hf : Monotone f) (hf_map : Set.MapsTo f (Set.Icc a b) (Set.Icc a b)) :
    ∃ l g : L,
      IsLeast {x ∈ Set.Icc a b | f x = x} l ∧ IsGreatest {x ∈ Set.Icc a b | f x = x} g := by
  obtain ⟨_, hS⟩ := hfp a b hab f hf hf_map
  obtain ⟨⟨u, hu⟩, ⟨l, hl⟩⟩ := hS Set.univ
  refine ⟨l.1, u.1, ⟨l.2, fun x hx ↦ hl.1 (Set.mem_univ (⟨x, hx⟩ : _))⟩,
    ⟨u.2, fun x hx ↦ hu.1 (Set.mem_univ (⟨x, hx⟩ : _))⟩⟩

/-- Every lattice satisfying `IsIntervalFixedPointComplete` is cut conditionally complete. -/
theorem isCutConditionallyComplete_of_isIntervalFixedPointComplete {L : Type*} [Lattice L]
    (hfp : IsIntervalFixedPointComplete L) : IsCutConditionallyComplete L := by
  intro c ⟨s₀, hs₀⟩ ⟨u₀, hu₀⟩
  have hsu : s₀ ≤ u₀ := Concept.rel_extent_intent hs₀ hu₀
  obtain ⟨_, hS⟩ := hfp s₀ u₀ hsu id monotone_id (Set.mapsTo_id _)
  let F := {x : L // x ∈ Set.Icc s₀ u₀ ∧ id x = x}
  let S : Set F := {x : F | x.1 ∈ c.left}
  obtain ⟨m, hm_lub⟩ := (hS S).1
  have hm_right : m.1 ∈ c.right := by
    rw [← DedekindCut.upperBounds_left c]; intro s hs
    have hs'_mem : (s ⊔ s₀) ⊓ u₀ ∈ Set.Icc s₀ u₀ := ⟨le_inf le_sup_right hsu, inf_le_right⟩
    have hs'_left : (s ⊔ s₀) ⊓ u₀ ∈ c.left := by
      have hsup_left : s ⊔ s₀ ∈ c.left := by
        rw [← DedekindCut.lowerBounds_right c]; intro u hu
        exact sup_le (Concept.rel_extent_intent hs hu) (Concept.rel_extent_intent hs₀ hu)
      exact DedekindCut.isLowerSet_left c inf_le_left hsup_left
    have hle : (⟨(s ⊔ s₀) ⊓ u₀, hs'_mem, rfl⟩ : F) ≤ m := hm_lub.1 hs'_left
    exact (le_inf le_sup_left (Concept.rel_extent_intent hs hu₀)).trans hle
  have hm_left : m.1 ∈ c.left := by
    rw [← DedekindCut.lowerBounds_right c]; intro u hu
    have hu'_mem : u ⊓ u₀ ∈ Set.Icc s₀ u₀ :=
      ⟨le_inf (Concept.rel_extent_intent hs₀ hu) hsu, inf_le_right⟩
    have hu'_ub : (⟨u ⊓ u₀, hu'_mem, rfl⟩ : F) ∈ upperBounds S := fun x hx ↦
      le_inf (Concept.rel_extent_intent hx hu) x.2.1.2
    have hle : m ≤ (⟨u ⊓ u₀, hu'_mem, rfl⟩ : F) := hm_lub.2 hu'_ub
    exact Subtype.coe_le_coe.mpr hle |>.trans inf_le_left
  refine ⟨m.1, DedekindCut.ext ?_⟩; rw [DedekindCut.left_principal]; ext x
  exact ⟨fun hx ↦ Concept.rel_extent_intent (c := c) hx hm_right,
    fun hx ↦ DedekindCut.isLowerSet_left c hx hm_left⟩

/-- Equivalence on any lattice between cut conditional completeness, closed-interval compactness,
and interval fixed-point completeness. -/
theorem conditionalComplete_intervalCompact_fixed (L : Type u) [Lattice L] :
    (IsCutConditionallyComplete L ↔ IsIntervalCompact L) ∧
    (IsCutConditionallyComplete L ↔ IsIntervalFixedPointComplete L) :=
  ⟨⟨isIntervalCompact_of_isCutConditionallyComplete,
    isCutConditionallyComplete_of_isIntervalCompact⟩,
   ⟨isIntervalFixedPointComplete_of_isCutConditionallyComplete,
    isCutConditionallyComplete_of_isIntervalFixedPointComplete⟩⟩

/-! #### 3a. Positive and Negative Witnesses (`ℝ` and `ℚ`) -/

/-- `ℝ` is cut conditionally complete, interval compact, and interval fixed-point complete. -/
theorem real_conditionalComplete_intervalCompact_fixed :
    IsCutConditionallyComplete ℝ ∧ IsIntervalCompact ℝ ∧ IsIntervalFixedPointComplete ℝ := by
  have hcut : IsCutConditionallyComplete ℝ :=
    isCutConditionallyComplete_of_conditionallyCompleteLattice ℝ
  exact ⟨hcut, (conditionalComplete_intervalCompact_fixed ℝ).1.mp hcut,
    (conditionalComplete_intervalCompact_fixed ℝ).2.mp hcut⟩

private theorem rat_sq_ne_two (q : ℚ) : q * q ≠ 2 := by
  intro h
  have hq : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
    have h1 := congrArg (fun x : ℚ ↦ x * (q.den : ℚ) ^ 2) h
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    rw [← Rat.num_div_den q] at h1; field_simp at h1; linarith
  have hnat : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    have hz : (q.num : ℤ) ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast hq
    have hnat_z : (q.num.natAbs ^ 2 : ℤ) = (2 * q.den ^ 2 : ℤ) := by
      rw [Int.natAbs_sq]; exact hz
    exact Int.ofNat.inj hnat_z
  have h2a : 2 ∣ q.num.natAbs := by
    by_contra hodd; have hm : q.num.natAbs % 2 = 1 := by omega
    have hsq := congrArg (· % 2) hnat; rw [pow_two, Nat.mul_mod, hm] at hsq; omega
  obtain ⟨k, hk⟩ := h2a
  have hnat2 : q.den ^ 2 = 2 * k ^ 2 := by
    have hk2 : q.num.natAbs ^ 2 = 4 * k ^ 2 := by rw [hk]; ring
    linarith
  have h2b : 2 ∣ q.den := by
    by_contra hodd; have hm : q.den % 2 = 1 := by omega
    have hsq := congrArg (· % 2) hnat2; rw [pow_two, Nat.mul_mod, hm] at hsq; omega
  exact absurd (Nat.dvd_gcd ⟨k, hk⟩ h2b) (by rw [q.reduced]; decide)

/-- `ℚ` fails cut conditional completeness, interval compactness, and interval fixed-point
completeness. -/
theorem rat_not_conditionalComplete_intervalCompact_fixed :
    ¬ IsCutConditionallyComplete ℚ ∧ ¬ IsIntervalCompact ℚ ∧ ¬ IsIntervalFixedPointComplete ℚ := by
  have hnot_cut : ¬ IsCutConditionallyComplete ℚ := by
    intro hcut
    let S : Set ℚ := {q : ℚ | q ≤ 0 ∨ q * q < 2}
    let c : DedekindCut ℚ := Concept.ofObjects (· ≤ ·) S
    have hcl : c.left.Nonempty := ⟨0, subset_lowerPolar_upperPolar (· ≤ ·) S (Or.inl le_rfl)⟩
    have hcr : c.right.Nonempty := by
      refine ⟨2, ?_⟩; change (2 : ℚ) ∈ upperPolar (· ≤ ·) S; rw [upperPolar_le]
      intro q hq; rcases hq with hq0 | hq2
      · linarith
      · by_contra hgt; push Not at hgt; nlinarith
    obtain ⟨m, hm⟩ := hcut c hcl hcr
    have hm0 : 0 ≤ m := by
      have h0m : (0 : ℚ) ∈ (DedekindCut.principal m).left :=
        hm ▸ subset_lowerPolar_upperPolar (· ≤ ·) S (Or.inl le_rfl)
      rwa [DedekindCut.left_principal, Set.mem_Iic] at h0m
    have hm_left : m ∈ c.left :=
      hm ▸ (DedekindCut.left_principal m).symm ▸ Set.mem_Iic.mpr le_rfl
    have hm_ub : m ∈ upperBounds S := by
      have hm_right : m ∈ c.right := by
        rw [← DedekindCut.upperBounds_left c, hm, DedekindCut.left_principal]
        exact fun _ hq ↦ hq
      change m ∈ upperPolar (· ≤ ·) S at hm_right; rwa [upperPolar_le] at hm_right
    let t : ℚ := (2 * m + 2) / (m + 2)
    have hden : 0 < m + 2 := by positivity
    rcases lt_trichotomy (m * m) 2 with hlt | heq | hgt
    · have ht_lt2 : t * t < 2 := by
        have h : 2 - t * t = 2 * (2 - m * m) / (m + 2) ^ 2 := by dsimp [t]; field_simp; ring
        have : 0 < 2 - t * t := h ▸ div_pos (by linarith) (sq_pos_of_pos hden); linarith
      have hm_lt_t : m < t := by
        have h : t - m = (2 - m * m) / (m + 2) := by dsimp [t]; field_simp; ring
        have : 0 < t - m := h ▸ div_pos (by linarith) hden; linarith
      exact absurd (hm_ub (Or.inr ht_lt2)) (not_le_of_gt hm_lt_t)
    · exact rat_sq_ne_two m heq
    · have ht_pos : 0 < t := by dsimp [t]; positivity
      have ht_gt2 : 2 < t * t := by
        have h : t * t - 2 = 2 * (m * m - 2) / (m + 2) ^ 2 := by dsimp [t]; field_simp; ring
        have : 0 < t * t - 2 := h ▸ div_pos (by linarith) (sq_pos_of_pos hden); linarith
      have ht_lt_m : t < m := by
        have h : m - t = (m * m - 2) / (m + 2) := by dsimp [t]; field_simp; ring
        have : 0 < m - t := h ▸ div_pos (by linarith) hden; linarith
      have ht_right : t ∈ c.right := by
        change t ∈ upperPolar (· ≤ ·) S; rw [upperPolar_le]
        intro q hq; rcases hq with hq0 | hq2
        · exact hq0.trans ht_pos.le
        · by_contra hqt; push Not at hqt; nlinarith
      exact absurd (Concept.rel_extent_intent hm_left ht_right) (not_le_of_gt ht_lt_m)
  exact ⟨hnot_cut,
    fun h ↦ hnot_cut ((conditionalComplete_intervalCompact_fixed ℚ).1.mpr h),
    fun h ↦ hnot_cut ((conditionalComplete_intervalCompact_fixed ℚ).2.mpr h)⟩

/-- Explicit monotone endomorphism of `ℚ` preserving `[1, 2]` with no fixed point in `[1, 2]`. -/
theorem exists_monotone_rat_interval_no_fixedPoint :
    ∃ f : ℚ → ℚ, Monotone f ∧ Set.MapsTo f (Set.Icc 1 2) (Set.Icc 1 2) ∧
      ∀ x ∈ Set.Icc (1 : ℚ) 2, f x ≠ x := by
  let clamp : ℚ → ℚ := fun x ↦ max 1 (min 2 x)
  let f : ℚ → ℚ := fun x ↦ (2 * clamp x + 2) / (clamp x + 2)
  have hclamp_mono : Monotone clamp := fun _ _ hxy ↦ max_le_max_left 1 (min_le_min_left 2 hxy)
  have hclamp_mem : ∀ x : ℚ, clamp x ∈ Set.Icc 1 2 := fun x ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  refine ⟨f, fun x y hxy ↦ ?_, fun x hx ↦ ?_, fun x hx hfx ↦ ?_⟩
  · have hdx : 0 < clamp x + 2 := by linarith [(hclamp_mem x).1]
    have hdy : 0 < clamp y + 2 := by linarith [(hclamp_mem y).1]
    have hdiff : f y - f x = 2 * (clamp y - clamp x) / ((clamp y + 2) * (clamp x + 2)) := by
      dsimp [f]; field_simp; ring
    have hnonneg : 0 ≤ f y - f x := hdiff ▸ div_nonneg
      (mul_nonneg (by norm_num) (sub_nonneg.mpr (hclamp_mono hxy))) (mul_pos hdy hdx).le
    linarith
  · have hx_mem := hclamp_mem x
    have hd : 0 < clamp x + 2 := by linarith [hx_mem.1]
    exact ⟨(le_div_iff₀ hd).mpr (by linarith [hx_mem.1]),
      (div_le_iff₀ hd).mpr (by linarith [hx_mem.2])⟩
  · have hc_eq : clamp x = x := by dsimp [clamp]; rw [min_eq_right hx.2, max_eq_right hx.1]
    have hd : x + 2 ≠ 0 := by linarith [hx.1]
    dsimp [f] at hfx; rw [hc_eq, div_eq_iff hd] at hfx
    exact rat_sq_ne_two x (by linarith)

end ConditionalCompleteIntervalCompactFixed

end Order.MedianGateCutCompare
