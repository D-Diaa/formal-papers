module

public import PaperLib.Topology.Separation.PSpace

/-!
# Bitopological Spaces, Pairwise Continuity, Paths, and Pairwise $P$-Spaces

This module introduces Kelly's bitopological spaces $(X, \tau_1, \tau_2)$ as a bundled
structure `PaperLib.Topology.BitopologicalSpace` carrying two `TopologicalSpace` structures on
the same carrier type, together with duality (`swap`), diagonal/discrete/indiscrete, product,
and unit-interval constructions, per-topology open/closed/closure/neighborhood APIs, pairwise
continuity, pairwise homeomorphisms, bitopological paths, and pairwise $P$-spaces.

## Main definitions

- `PaperLib.Topology.BitopologicalSpace`: bundled bitopological space $(X, \tau_1, \tau_2)$.
- `PaperLib.Topology.BitopologicalSpace.swap`,
  `PaperLib.Topology.BitopologicalSpace.ofTopologicalSpace`,
  `PaperLib.Topology.BitopologicalSpace.discrete`,
  `PaperLib.Topology.BitopologicalSpace.indiscrete`,
  `PaperLib.Topology.BitopologicalSpace.prod`,
  `PaperLib.Topology.BitopologicalSpace.unitInterval`: standard bitopological constructions.
- `PaperLib.Topology.BitopologicalSpace.IsOpen₁`, `PaperLib.Topology.BitopologicalSpace.IsOpen₂`,
  `PaperLib.Topology.BitopologicalSpace.IsClosed₁`,
  `PaperLib.Topology.BitopologicalSpace.IsClosed₂`,
  `PaperLib.Topology.BitopologicalSpace.closure₁`,
  `PaperLib.Topology.BitopologicalSpace.closure₂`,
  `PaperLib.Topology.BitopologicalSpace.nhds₁`, `PaperLib.Topology.BitopologicalSpace.nhds₂`:
  per-topology predicates and operators.
- `PaperLib.Topology.BitopologicalSpace.IsPairwiseContinuous`,
  `PaperLib.Topology.BitopologicalSpace.IsPairwiseHomeomorph`,
  `PaperLib.Topology.BitopologicalSpace.IsBitopologicalPath`: pairwise morphisms, equivalences,
  and paths.
- `PaperLib.Topology.BitopologicalSpace.IsPairwisePSpace`: pairwise $P$-spaces.

## Main results

- `PaperLib.Topology.BitopologicalSpace.isPairwiseContinuous_iff_isOpen_preimage`: open-preimage
  characterization of pairwise continuity, along with closure under identity, composition,
  constants, product projections, and pairings.
- `PaperLib.Topology.BitopologicalSpace.IsPairwiseHomeomorph.refl`,
  `PaperLib.Topology.BitopologicalSpace.IsPairwiseHomeomorph.symm`,
  `PaperLib.Topology.BitopologicalSpace.IsPairwiseHomeomorph.trans`: equivalence-relation
  properties of pairwise homeomorphisms.
- `PaperLib.Topology.BitopologicalSpace.isPairwisePSpace_iff_forall_isClosed_iUnion`: countable
  closed union characterization of pairwise $P$-spaces, and
  `PaperLib.Topology.BitopologicalSpace.isPairwisePSpace_discrete`.

## References

- J. C. Kelly, *Bitopological Spaces*, Proc. London Math. Soc. (3) 13 (1963), 71–89,
  DOI: 10.1112/plms/s3-13.1.71.
- M. J. Saegrove, *Pairwise Complete Regularity and Compactification in Bitopological Spaces*,
  J. London Math. Soc. (2) 7 (1973), 286–290, DOI: 10.1112/jlms/s2-7.2.286.
-/

public section

namespace PaperLib.Topology

/-- A bitopological space $(X, \tau_1, \tau_2)$ consists of a carrier type $X$ equipped with two
topologies $\tau_1$ and $\tau_2$. -/
@[ext]
structure BitopologicalSpace (X : Type*) where
  /-- The first topology $\tau_1$ on $X$. -/
  top₁ : TopologicalSpace X
  /-- The second topology $\tau_2$ on $X$. -/
  top₂ : TopologicalSpace X

namespace BitopologicalSpace

/-! ### Core constructions -/

section Constructions

variable {X Y : Type*}

/-- Swap the two topologies of $(X, \tau_1, \tau_2)$ to form $(X, \tau_2, \tau_1)$. -/
def swap (b : BitopologicalSpace X) : BitopologicalSpace X := ⟨b.top₂, b.top₁⟩

lemma swap_def (b : BitopologicalSpace X) : b.swap = ⟨b.top₂, b.top₁⟩ := by rfl

@[simp, grind =] lemma swap_top₁ (b : BitopologicalSpace X) : b.swap.top₁ = b.top₂ := by rfl

@[simp, grind =] lemma swap_top₂ (b : BitopologicalSpace X) : b.swap.top₂ = b.top₁ := by rfl

@[simp, grind =] lemma swap_swap (b : BitopologicalSpace X) : b.swap.swap = b := by rfl

/-- Embed a single topological space $(X, \tau)$ as the bitopological space $(X, \tau, \tau)$. -/
def ofTopologicalSpace (t : TopologicalSpace X) : BitopologicalSpace X := ⟨t, t⟩

lemma ofTopologicalSpace_def (t : TopologicalSpace X) :
    ofTopologicalSpace t = ⟨t, t⟩ := by rfl

@[simp, grind =] lemma ofTopologicalSpace_top₁ (t : TopologicalSpace X) :
    (ofTopologicalSpace t).top₁ = t := by rfl

@[simp, grind =] lemma ofTopologicalSpace_top₂ (t : TopologicalSpace X) :
    (ofTopologicalSpace t).top₂ = t := by rfl

@[simp, grind =] lemma ofTopologicalSpace_swap (t : TopologicalSpace X) :
    (ofTopologicalSpace t).swap = ofTopologicalSpace t := by rfl

/-- The discrete bitopological space $(X, \perp, \perp)$ where every subset is open in both
topologies. -/
def discrete (X : Type*) : BitopologicalSpace X := ⟨⊥, ⊥⟩

lemma discrete_def (X : Type*) : discrete X = ⟨⊥, ⊥⟩ := by rfl

@[simp, grind =] lemma discrete_top₁ (X : Type*) : (discrete X).top₁ = ⊥ := by rfl

@[simp, grind =] lemma discrete_top₂ (X : Type*) : (discrete X).top₂ = ⊥ := by rfl

@[simp, grind =] lemma discrete_swap (X : Type*) : (discrete X).swap = discrete X := by rfl

/-- The indiscrete bitopological space $(X, \top, \top)$ where only $\emptyset$ and $X$ are open
in each topology. -/
def indiscrete (X : Type*) : BitopologicalSpace X := ⟨⊤, ⊤⟩

lemma indiscrete_def (X : Type*) : indiscrete X = ⟨⊤, ⊤⟩ := by rfl

@[simp, grind =] lemma indiscrete_top₁ (X : Type*) : (indiscrete X).top₁ = ⊤ := by rfl

@[simp, grind =] lemma indiscrete_top₂ (X : Type*) : (indiscrete X).top₂ = ⊤ := by rfl

@[simp, grind =] lemma indiscrete_swap (X : Type*) : (indiscrete X).swap = indiscrete X := by rfl

/-- The product bitopological space $(X \times Y, \tau_1 \times \sigma_1, \tau_2 \times \sigma_2)$.
-/
def prod (bX : BitopologicalSpace X) (bY : BitopologicalSpace Y) :
    BitopologicalSpace (X × Y) :=
  ⟨@instTopologicalSpaceProd X Y bX.top₁ bY.top₁,
    @instTopologicalSpaceProd X Y bX.top₂ bY.top₂⟩

lemma prod_def (bX : BitopologicalSpace X) (bY : BitopologicalSpace Y) :
    bX.prod bY =
      ⟨@instTopologicalSpaceProd X Y bX.top₁ bY.top₁,
        @instTopologicalSpaceProd X Y bX.top₂ bY.top₂⟩ := by rfl

@[simp, grind =] lemma prod_top₁ (bX : BitopologicalSpace X) (bY : BitopologicalSpace Y) :
    (bX.prod bY).top₁ = @instTopologicalSpaceProd X Y bX.top₁ bY.top₁ := by rfl

@[simp, grind =] lemma prod_top₂ (bX : BitopologicalSpace X) (bY : BitopologicalSpace Y) :
    (bX.prod bY).top₂ = @instTopologicalSpaceProd X Y bX.top₂ bY.top₂ := by rfl

@[simp, grind =] lemma prod_swap (bX : BitopologicalSpace X) (bY : BitopologicalSpace Y) :
    (bX.prod bY).swap = bX.swap.prod bY.swap := by rfl

/-- The unit interval $[0, 1]$ equipped with the standard subspace topology in both slots. -/
def unitInterval : BitopologicalSpace _root_.unitInterval :=
  ofTopologicalSpace (inferInstance : TopologicalSpace _root_.unitInterval)

lemma unitInterval_def :
    BitopologicalSpace.unitInterval =
      ofTopologicalSpace (inferInstance : TopologicalSpace _root_.unitInterval) := by rfl

@[simp, grind =] lemma unitInterval_top₁ :
    BitopologicalSpace.unitInterval.top₁ =
      (inferInstance : TopologicalSpace _root_.unitInterval) := by rfl

@[simp, grind =] lemma unitInterval_top₂ :
    BitopologicalSpace.unitInterval.top₂ =
      (inferInstance : TopologicalSpace _root_.unitInterval) := by rfl

@[simp, grind =] lemma unitInterval_swap :
    BitopologicalSpace.unitInterval.swap = BitopologicalSpace.unitInterval := by rfl

end Constructions

/-! ### Per-topology open, closed, closure, and neighborhood API -/

section PerTopology

variable {X : Type*} {b : BitopologicalSpace X} {s t : Set X} {x : X}

/-- A subset $s \subseteq X$ is $\tau_1$-open in `b`. -/
def IsOpen₁ (b : BitopologicalSpace X) (s : Set X) : Prop := @IsOpen X b.top₁ s

lemma isOpen₁_def (b : BitopologicalSpace X) (s : Set X) :
    b.IsOpen₁ s = @IsOpen X b.top₁ s := by rfl

@[grind =] lemma isOpen₁_iff : b.IsOpen₁ s ↔ @IsOpen X b.top₁ s := by rfl

/-- A subset $s \subseteq X$ is $\tau_2$-open in `b`. -/
def IsOpen₂ (b : BitopologicalSpace X) (s : Set X) : Prop := @IsOpen X b.top₂ s

lemma isOpen₂_def (b : BitopologicalSpace X) (s : Set X) :
    b.IsOpen₂ s = @IsOpen X b.top₂ s := by rfl

@[grind =] lemma isOpen₂_iff : b.IsOpen₂ s ↔ @IsOpen X b.top₂ s := by rfl

/-- A subset $s \subseteq X$ is $\tau_1$-closed in `b`. -/
def IsClosed₁ (b : BitopologicalSpace X) (s : Set X) : Prop := @IsClosed X b.top₁ s

lemma isClosed₁_def (b : BitopologicalSpace X) (s : Set X) :
    b.IsClosed₁ s = @IsClosed X b.top₁ s := by rfl

@[grind =] lemma isClosed₁_iff : b.IsClosed₁ s ↔ @IsClosed X b.top₁ s := by rfl

/-- A subset $s \subseteq X$ is $\tau_2$-closed in `b`. -/
def IsClosed₂ (b : BitopologicalSpace X) (s : Set X) : Prop := @IsClosed X b.top₂ s

lemma isClosed₂_def (b : BitopologicalSpace X) (s : Set X) :
    b.IsClosed₂ s = @IsClosed X b.top₂ s := by rfl

@[grind =] lemma isClosed₂_iff : b.IsClosed₂ s ↔ @IsClosed X b.top₂ s := by rfl

/-- The $\tau_1$-closure of a subset $s \subseteq X$ in `b`. -/
def closure₁ (b : BitopologicalSpace X) (s : Set X) : Set X := @closure X b.top₁ s

lemma closure₁_def (b : BitopologicalSpace X) (s : Set X) :
    b.closure₁ s = @closure X b.top₁ s := by rfl

/-- The $\tau_2$-closure of a subset $s \subseteq X$ in `b`. -/
def closure₂ (b : BitopologicalSpace X) (s : Set X) : Set X := @closure X b.top₂ s

lemma closure₂_def (b : BitopologicalSpace X) (s : Set X) :
    b.closure₂ s = @closure X b.top₂ s := by rfl

/-- The $\tau_1$-neighborhood filter of $x \in X$ in `b`. -/
def nhds₁ (b : BitopologicalSpace X) (x : X) : Filter X := @nhds X b.top₁ x

lemma nhds₁_def (b : BitopologicalSpace X) (x : X) :
    b.nhds₁ x = @nhds X b.top₁ x := by rfl

/-- The $\tau_2$-neighborhood filter of $x \in X$ in `b`. -/
def nhds₂ (b : BitopologicalSpace X) (x : X) : Filter X := @nhds X b.top₂ x

lemma nhds₂_def (b : BitopologicalSpace X) (x : X) :
    b.nhds₂ x = @nhds X b.top₂ x := by rfl

@[simp, grind =] lemma isOpen₁_swap : b.swap.IsOpen₁ s ↔ b.IsOpen₂ s := by rfl

@[simp, grind =] lemma isOpen₂_swap : b.swap.IsOpen₂ s ↔ b.IsOpen₁ s := by rfl

@[simp, grind =] lemma isClosed₁_swap : b.swap.IsClosed₁ s ↔ b.IsClosed₂ s := by rfl

@[simp, grind =] lemma isClosed₂_swap : b.swap.IsClosed₂ s ↔ b.IsClosed₁ s := by rfl

@[simp, grind =] lemma closure₁_swap : b.swap.closure₁ s = b.closure₂ s := by rfl

@[simp, grind =] lemma closure₂_swap : b.swap.closure₂ s = b.closure₁ s := by rfl

@[simp, grind =] lemma nhds₁_swap : b.swap.nhds₁ x = b.nhds₂ x := by rfl

@[simp, grind =] lemma nhds₂_swap : b.swap.nhds₂ x = b.nhds₁ x := by rfl

@[simp] lemma isOpen₁_empty : b.IsOpen₁ ∅ := @isOpen_empty X b.top₁

@[simp] lemma isOpen₂_empty : b.IsOpen₂ ∅ := @isOpen_empty X b.top₂

@[simp] lemma isOpen₁_univ : b.IsOpen₁ Set.univ := @isOpen_univ X b.top₁

@[simp] lemma isOpen₂_univ : b.IsOpen₂ Set.univ := @isOpen_univ X b.top₂

@[simp] lemma isClosed₁_empty : b.IsClosed₁ ∅ := @isClosed_empty X b.top₁

@[simp] lemma isClosed₂_empty : b.IsClosed₂ ∅ := @isClosed_empty X b.top₂

@[simp] lemma isClosed₁_univ : b.IsClosed₁ Set.univ := @isClosed_univ X b.top₁

@[simp] lemma isClosed₂_univ : b.IsClosed₂ Set.univ := @isClosed_univ X b.top₂

@[simp, grind =] lemma isClosed₁_compl_iff : b.IsClosed₁ sᶜ ↔ b.IsOpen₁ s :=
  @isClosed_compl_iff X b.top₁ s

@[simp, grind =] lemma isClosed₂_compl_iff : b.IsClosed₂ sᶜ ↔ b.IsOpen₂ s :=
  @isClosed_compl_iff X b.top₂ s

@[simp, grind =] lemma isOpen₁_compl_iff : b.IsOpen₁ sᶜ ↔ b.IsClosed₁ s :=
  @isOpen_compl_iff X s b.top₁

@[simp, grind =] lemma isOpen₂_compl_iff : b.IsOpen₂ sᶜ ↔ b.IsClosed₂ s :=
  @isOpen_compl_iff X s b.top₂

lemma IsOpen₁.isClosed₁_compl (hs : b.IsOpen₁ s) : b.IsClosed₁ sᶜ :=
  isClosed₁_compl_iff.mpr hs

lemma IsOpen₂.isClosed₂_compl (hs : b.IsOpen₂ s) : b.IsClosed₂ sᶜ :=
  isClosed₂_compl_iff.mpr hs

lemma IsClosed₁.isOpen₁_compl (hs : b.IsClosed₁ s) : b.IsOpen₁ sᶜ :=
  isOpen₁_compl_iff.mpr hs

lemma IsClosed₂.isOpen₂_compl (hs : b.IsClosed₂ s) : b.IsOpen₂ sᶜ :=
  isOpen₂_compl_iff.mpr hs

lemma IsOpen₁.inter (hs : b.IsOpen₁ s) (ht : b.IsOpen₁ t) : b.IsOpen₁ (s ∩ t) :=
  @IsOpen.inter X b.top₁ s t hs ht

lemma IsOpen₂.inter (hs : b.IsOpen₂ s) (ht : b.IsOpen₂ t) : b.IsOpen₂ (s ∩ t) :=
  @IsOpen.inter X b.top₂ s t hs ht

lemma IsOpen₁.union (hs : b.IsOpen₁ s) (ht : b.IsOpen₁ t) : b.IsOpen₁ (s ∪ t) :=
  @IsOpen.union X s t b.top₁ hs ht

lemma IsOpen₂.union (hs : b.IsOpen₂ s) (ht : b.IsOpen₂ t) : b.IsOpen₂ (s ∪ t) :=
  @IsOpen.union X s t b.top₂ hs ht

lemma IsClosed₁.inter (hs : b.IsClosed₁ s) (ht : b.IsClosed₁ t) : b.IsClosed₁ (s ∩ t) :=
  @IsClosed.inter X s t b.top₁ hs ht

lemma IsClosed₂.inter (hs : b.IsClosed₂ s) (ht : b.IsClosed₂ t) : b.IsClosed₂ (s ∩ t) :=
  @IsClosed.inter X s t b.top₂ hs ht

lemma IsClosed₁.union (hs : b.IsClosed₁ s) (ht : b.IsClosed₁ t) : b.IsClosed₁ (s ∪ t) :=
  @IsClosed.union X s t b.top₁ hs ht

lemma IsClosed₂.union (hs : b.IsClosed₂ s) (ht : b.IsClosed₂ t) : b.IsClosed₂ (s ∪ t) :=
  @IsClosed.union X s t b.top₂ hs ht

lemma isOpen₁_sUnion {S : Set (Set X)} (hS : ∀ u ∈ S, b.IsOpen₁ u) : b.IsOpen₁ (⋃₀ S) :=
  @isOpen_sUnion X b.top₁ S hS

lemma isOpen₂_sUnion {S : Set (Set X)} (hS : ∀ u ∈ S, b.IsOpen₂ u) : b.IsOpen₂ (⋃₀ S) :=
  @isOpen_sUnion X b.top₂ S hS

lemma isOpen₁_iUnion {ι : Sort*} {f : ι → Set X} (hf : ∀ i, b.IsOpen₁ (f i)) :
    b.IsOpen₁ (⋃ i, f i) :=
  @isOpen_iUnion X ι b.top₁ f hf

lemma isOpen₂_iUnion {ι : Sort*} {f : ι → Set X} (hf : ∀ i, b.IsOpen₂ (f i)) :
    b.IsOpen₂ (⋃ i, f i) :=
  @isOpen_iUnion X ι b.top₂ f hf

lemma isOpen₁_biUnion {ι : Type*} {I : Set ι} {f : ι → Set X} (hf : ∀ i ∈ I, b.IsOpen₁ (f i)) :
    b.IsOpen₁ (⋃ i ∈ I, f i) :=
  @isOpen_biUnion X ι b.top₁ I f hf

lemma isOpen₂_biUnion {ι : Type*} {I : Set ι} {f : ι → Set X} (hf : ∀ i ∈ I, b.IsOpen₂ (f i)) :
    b.IsOpen₂ (⋃ i ∈ I, f i) :=
  @isOpen_biUnion X ι b.top₂ I f hf

lemma isClosed₁_biUnion_finset {ι : Type*} (I : Finset ι) {f : ι → Set X}
    (hf : ∀ i ∈ I, b.IsClosed₁ (f i)) : b.IsClosed₁ (⋃ i ∈ I, f i) :=
  @Set.Finite.isClosed_biUnion X ι b.top₁ (I : Set ι) f I.finite_toSet hf

lemma isClosed₂_biUnion_finset {ι : Type*} (I : Finset ι) {f : ι → Set X}
    (hf : ∀ i ∈ I, b.IsClosed₂ (f i)) : b.IsClosed₂ (⋃ i ∈ I, f i) :=
  @Set.Finite.isClosed_biUnion X ι b.top₂ (I : Set ι) f I.finite_toSet hf

lemma isClosed₁_sUnion_of_finite {S : Set (Set X)} (hfin : S.Finite)
    (hS : ∀ u ∈ S, b.IsClosed₁ u) : b.IsClosed₁ (⋃₀ S) :=
  @Set.Finite.isClosed_sUnion X b.top₁ S hfin hS

lemma isClosed₂_sUnion_of_finite {S : Set (Set X)} (hfin : S.Finite)
    (hS : ∀ u ∈ S, b.IsClosed₂ u) : b.IsClosed₂ (⋃₀ S) :=
  @Set.Finite.isClosed_sUnion X b.top₂ S hfin hS

lemma isOpen₁_iff_mem_nhds₁ : b.IsOpen₁ s ↔ ∀ y ∈ s, s ∈ b.nhds₁ y :=
  @isOpen_iff_mem_nhds X b.top₁ s

lemma isOpen₂_iff_mem_nhds₂ : b.IsOpen₂ s ↔ ∀ y ∈ s, s ∈ b.nhds₂ y :=
  @isOpen_iff_mem_nhds X b.top₂ s

lemma IsOpen₁.mem_nhds₁ (hs : b.IsOpen₁ s) (hx : x ∈ s) : s ∈ b.nhds₁ x :=
  @IsOpen.mem_nhds X b.top₁ x s hs hx

lemma IsOpen₂.mem_nhds₂ (hs : b.IsOpen₂ s) (hx : x ∈ s) : s ∈ b.nhds₂ x :=
  @IsOpen.mem_nhds X b.top₂ x s hs hx

lemma mem_nhds₁_iff : s ∈ b.nhds₁ x ↔ ∃ u ⊆ s, b.IsOpen₁ u ∧ x ∈ u :=
  @_root_.mem_nhds_iff X b.top₁ x s

lemma mem_nhds₂_iff : s ∈ b.nhds₂ x ↔ ∃ u ⊆ s, b.IsOpen₂ u ∧ x ∈ u :=
  @_root_.mem_nhds_iff X b.top₂ x s

lemma subset_closure₁ : s ⊆ b.closure₁ s := @subset_closure X b.top₁ s

lemma subset_closure₂ : s ⊆ b.closure₂ s := @subset_closure X b.top₂ s

lemma isClosed₁_closure₁ : b.IsClosed₁ (b.closure₁ s) := @isClosed_closure X b.top₁ s

lemma isClosed₂_closure₂ : b.IsClosed₂ (b.closure₂ s) := @isClosed_closure X b.top₂ s

lemma closure₁_mono (h : s ⊆ t) : b.closure₁ s ⊆ b.closure₁ t :=
  @closure_mono X b.top₁ s t h

lemma closure₂_mono (h : s ⊆ t) : b.closure₂ s ⊆ b.closure₂ t :=
  @closure_mono X b.top₂ s t h

lemma closure₁_minimal (h : s ⊆ t) (ht : b.IsClosed₁ t) : b.closure₁ s ⊆ t :=
  @closure_minimal X b.top₁ s t h ht

lemma closure₂_minimal (h : s ⊆ t) (ht : b.IsClosed₂ t) : b.closure₂ s ⊆ t :=
  @closure_minimal X b.top₂ s t h ht

@[simp, grind =] lemma closure₁_union :
    b.closure₁ (s ∪ t) = b.closure₁ s ∪ b.closure₁ t :=
  @closure_union X b.top₁ s t

@[simp, grind =] lemma closure₂_union :
    b.closure₂ (s ∪ t) = b.closure₂ s ∪ b.closure₂ t :=
  @closure_union X b.top₂ s t

@[simp, grind =] lemma closure₁_empty : b.closure₁ ∅ = ∅ := @closure_empty X b.top₁

@[simp, grind =] lemma closure₂_empty : b.closure₂ ∅ = ∅ := @closure_empty X b.top₂

@[simp, grind =] lemma closure₁_univ : b.closure₁ Set.univ = Set.univ := @closure_univ X b.top₁

@[simp, grind =] lemma closure₂_univ : b.closure₂ Set.univ = Set.univ := @closure_univ X b.top₂

lemma closure₁_eq_self_of_isClosed₁ (hs : b.IsClosed₁ s) : b.closure₁ s = s :=
  @IsClosed.closure_eq X b.top₁ s hs

lemma closure₂_eq_self_of_isClosed₂ (hs : b.IsClosed₂ s) : b.closure₂ s = s :=
  @IsClosed.closure_eq X b.top₂ s hs

lemma mem_closure₁_iff : x ∈ b.closure₁ s ↔ ∀ o, b.IsOpen₁ o → x ∈ o → (o ∩ s).Nonempty :=
  @_root_.mem_closure_iff X b.top₁ x s

lemma mem_closure₂_iff : x ∈ b.closure₂ s ↔ ∀ o, b.IsOpen₂ o → x ∈ o → (o ∩ s).Nonempty :=
  @_root_.mem_closure_iff X b.top₂ x s

lemma closure₁_iUnion_subset {ι : Sort*} (f : ι → Set X) :
    (⋃ i, b.closure₁ (f i)) ⊆ b.closure₁ (⋃ i, f i) :=
  Set.iUnion_subset fun i ↦ b.closure₁_mono (Set.subset_iUnion f i)

lemma closure₂_iUnion_subset {ι : Sort*} (f : ι → Set X) :
    (⋃ i, b.closure₂ (f i)) ⊆ b.closure₂ (⋃ i, f i) :=
  Set.iUnion_subset fun i ↦ b.closure₂_mono (Set.subset_iUnion f i)

lemma closure₁_sUnion_of_finite {S : Set (Set X)} (hfin : S.Finite) :
    b.closure₁ (⋃₀ S) = ⋃ u ∈ S, b.closure₁ u :=
  @Set.Finite.closure_sUnion X b.top₁ S hfin

lemma closure₂_sUnion_of_finite {S : Set (Set X)} (hfin : S.Finite) :
    b.closure₂ (⋃₀ S) = ⋃ u ∈ S, b.closure₂ u :=
  @Set.Finite.closure_sUnion X b.top₂ S hfin

@[simp] lemma isOpen₁_discrete (s : Set X) : (discrete X).IsOpen₁ s :=
  @isOpen_discrete X ⊥ (discreteTopology_bot X) s

@[simp] lemma isOpen₂_discrete (s : Set X) : (discrete X).IsOpen₂ s :=
  isOpen₁_discrete s

@[simp] lemma isClosed₁_discrete (s : Set X) : (discrete X).IsClosed₁ s := by
  rw [← isOpen₁_compl_iff]
  exact isOpen₁_discrete sᶜ

@[simp] lemma isClosed₂_discrete (s : Set X) : (discrete X).IsClosed₂ s :=
  isClosed₁_discrete s

@[simp, grind =] lemma closure₁_discrete (s : Set X) : (discrete X).closure₁ s = s :=
  closure₁_eq_self_of_isClosed₁ (isClosed₁_discrete s)

@[simp, grind =] lemma closure₂_discrete (s : Set X) : (discrete X).closure₂ s = s :=
  closure₂_eq_self_of_isClosed₂ (isClosed₂_discrete s)

end PerTopology

/-! ### Pairwise continuity, pairwise homeomorphisms, and bitopological paths -/

section Morphisms

variable {X Y Z : Type*}

/-- A map $f : (X, \tau_1, \tau_2) \to (Y, \sigma_1, \sigma_2)$ is **pairwise continuous** if it
is continuous both from $(X, \tau_1)$ to $(Y, \sigma_1)$ and from $(X, \tau_2)$ to $(Y, \sigma_2)$.
-/
def IsPairwiseContinuous (bX : BitopologicalSpace X) (bY : BitopologicalSpace Y)
    (f : X → Y) : Prop :=
  @Continuous X Y bX.top₁ bY.top₁ f ∧ @Continuous X Y bX.top₂ bY.top₂ f

lemma isPairwiseContinuous_def (bX : BitopologicalSpace X) (bY : BitopologicalSpace Y)
    (f : X → Y) :
    bX.IsPairwiseContinuous bY f =
      (@Continuous X Y bX.top₁ bY.top₁ f ∧ @Continuous X Y bX.top₂ bY.top₂ f) := by rfl

@[grind =] lemma isPairwiseContinuous_iff {bX : BitopologicalSpace X}
    {bY : BitopologicalSpace Y} {f : X → Y} :
    bX.IsPairwiseContinuous bY f ↔
      @Continuous X Y bX.top₁ bY.top₁ f ∧ @Continuous X Y bX.top₂ bY.top₂ f := by rfl

/-- The identity map is pairwise continuous. -/
theorem isPairwiseContinuous_id (bX : BitopologicalSpace X) :
    bX.IsPairwiseContinuous bX id :=
  ⟨@continuous_id X bX.top₁, @continuous_id X bX.top₂⟩

/-- Composition of pairwise continuous maps is pairwise continuous. -/
theorem IsPairwiseContinuous.comp {bX : BitopologicalSpace X} {bY : BitopologicalSpace Y}
    {bZ : BitopologicalSpace Z} {g : Y → Z} {f : X → Y}
    (hg : bY.IsPairwiseContinuous bZ g) (hf : bX.IsPairwiseContinuous bY f) :
    bX.IsPairwiseContinuous bZ (g ∘ f) :=
  ⟨@Continuous.comp X Y Z bX.top₁ bY.top₁ bZ.top₁ f g hg.1 hf.1,
    @Continuous.comp X Y Z bX.top₂ bY.top₂ bZ.top₂ f g hg.2 hf.2⟩

/-- Pairwise continuity is preserved by swapping both bitopological structures. -/
theorem IsPairwiseContinuous.swap {bX : BitopologicalSpace X} {bY : BitopologicalSpace Y}
    {f : X → Y} (hf : bX.IsPairwiseContinuous bY f) :
    bX.swap.IsPairwiseContinuous bY.swap f :=
  ⟨hf.2, hf.1⟩

@[simp, grind =] lemma isPairwiseContinuous_swap_iff {bX : BitopologicalSpace X}
    {bY : BitopologicalSpace Y} {f : X → Y} :
    bX.swap.IsPairwiseContinuous bY.swap f ↔ bX.IsPairwiseContinuous bY f :=
  ⟨fun h ↦ ⟨h.2, h.1⟩, IsPairwiseContinuous.swap⟩

/-- Every constant map between bitopological spaces is pairwise continuous. -/
theorem isPairwiseContinuous_const (bX : BitopologicalSpace X) (bY : BitopologicalSpace Y)
    (y : Y) : bX.IsPairwiseContinuous bY (fun _ ↦ y) :=
  ⟨@continuous_const X Y bX.top₁ bY.top₁ y, @continuous_const X Y bX.top₂ bY.top₂ y⟩

/-- The first projection from a product bitopological space is pairwise continuous. -/
theorem isPairwiseContinuous_fst (bX : BitopologicalSpace X) (bY : BitopologicalSpace Y) :
    (bX.prod bY).IsPairwiseContinuous bX Prod.fst :=
  ⟨@continuous_fst X Y bX.top₁ bY.top₁, @continuous_fst X Y bX.top₂ bY.top₂⟩

/-- The second projection from a product bitopological space is pairwise continuous. -/
theorem isPairwiseContinuous_snd (bX : BitopologicalSpace X) (bY : BitopologicalSpace Y) :
    (bX.prod bY).IsPairwiseContinuous bY Prod.snd :=
  ⟨@continuous_snd X Y bX.top₁ bY.top₁, @continuous_snd X Y bX.top₂ bY.top₂⟩

/-- Pairing two pairwise continuous maps into a product bitopological space is pairwise continuous.
-/
theorem IsPairwiseContinuous.prodMk {bX : BitopologicalSpace X} {bY : BitopologicalSpace Y}
    {bZ : BitopologicalSpace Z} {f : X → Y} {g : X → Z}
    (hf : bX.IsPairwiseContinuous bY f) (hg : bX.IsPairwiseContinuous bZ g) :
    bX.IsPairwiseContinuous (bY.prod bZ) (fun x ↦ (f x, g x)) :=
  ⟨@Continuous.prodMk Y Z X bY.top₁ bZ.top₁ bX.top₁ f g hf.1 hg.1,
    @Continuous.prodMk Y Z X bY.top₂ bZ.top₂ bX.top₂ f g hf.2 hg.2⟩

/-- Preimages of $\sigma_1$-open sets under a pairwise continuous map are $\tau_1$-open. -/
theorem IsPairwiseContinuous.isOpen₁_preimage {bX : BitopologicalSpace X}
    {bY : BitopologicalSpace Y} {f : X → Y} (hf : bX.IsPairwiseContinuous bY f)
    {s : Set Y} (hs : bY.IsOpen₁ s) : bX.IsOpen₁ (f ⁻¹' s) :=
  @IsOpen.preimage X Y bX.top₁ bY.top₁ f hf.1 s hs

/-- Preimages of $\sigma_2$-open sets under a pairwise continuous map are $\tau_2$-open. -/
theorem IsPairwiseContinuous.isOpen₂_preimage {bX : BitopologicalSpace X}
    {bY : BitopologicalSpace Y} {f : X → Y} (hf : bX.IsPairwiseContinuous bY f)
    {s : Set Y} (hs : bY.IsOpen₂ s) : bX.IsOpen₂ (f ⁻¹' s) :=
  @IsOpen.preimage X Y bX.top₂ bY.top₂ f hf.2 s hs

/-- Open-preimage characterization of pairwise continuity. -/
theorem isPairwiseContinuous_iff_isOpen_preimage {bX : BitopologicalSpace X}
    {bY : BitopologicalSpace Y} {f : X → Y} :
    bX.IsPairwiseContinuous bY f ↔
      (∀ s, bY.IsOpen₁ s → bX.IsOpen₁ (f ⁻¹' s)) ∧
        (∀ s, bY.IsOpen₂ s → bX.IsOpen₂ (f ⁻¹' s)) := by
  simp only [isPairwiseContinuous_iff, isOpen₁_iff, isOpen₂_iff, continuous_def]

/-- A bijection $f : X \simeq Y$ is a **pairwise homeomorphism** between `bX` and `bY` if both $f$
and $f^{-1}$ are pairwise continuous. -/
def IsPairwiseHomeomorph (bX : BitopologicalSpace X) (bY : BitopologicalSpace Y)
    (f : X ≃ Y) : Prop :=
  bX.IsPairwiseContinuous bY f ∧ bY.IsPairwiseContinuous bX f.symm

lemma isPairwiseHomeomorph_def (bX : BitopologicalSpace X) (bY : BitopologicalSpace Y)
    (f : X ≃ Y) :
    bX.IsPairwiseHomeomorph bY f =
      (bX.IsPairwiseContinuous bY f ∧ bY.IsPairwiseContinuous bX f.symm) := by rfl

@[grind =] lemma isPairwiseHomeomorph_iff {bX : BitopologicalSpace X}
    {bY : BitopologicalSpace Y} {f : X ≃ Y} :
    bX.IsPairwiseHomeomorph bY f ↔
      bX.IsPairwiseContinuous bY f ∧ bY.IsPairwiseContinuous bX f.symm := by rfl

/-- The identity equivalence is a pairwise homeomorphism. -/
theorem IsPairwiseHomeomorph.refl (bX : BitopologicalSpace X) :
    bX.IsPairwiseHomeomorph bX (Equiv.refl X) :=
  ⟨isPairwiseContinuous_id bX, isPairwiseContinuous_id bX⟩

/-- The inverse of a pairwise homeomorphism is a pairwise homeomorphism. -/
theorem IsPairwiseHomeomorph.symm {bX : BitopologicalSpace X} {bY : BitopologicalSpace Y}
    {f : X ≃ Y} (hf : bX.IsPairwiseHomeomorph bY f) :
    bY.IsPairwiseHomeomorph bX f.symm :=
  ⟨hf.2, hf.1⟩

/-- The composition of pairwise homeomorphisms is a pairwise homeomorphism. -/
theorem IsPairwiseHomeomorph.trans {bX : BitopologicalSpace X} {bY : BitopologicalSpace Y}
    {bZ : BitopologicalSpace Z} {f : X ≃ Y} {g : Y ≃ Z}
    (hf : bX.IsPairwiseHomeomorph bY f) (hg : bY.IsPairwiseHomeomorph bZ g) :
    bX.IsPairwiseHomeomorph bZ (f.trans g) :=
  ⟨hg.1.comp hf.1, hf.2.comp hg.2⟩

/-- Pairwise homeomorphisms are preserved by swapping both bitopological structures. -/
theorem IsPairwiseHomeomorph.swap {bX : BitopologicalSpace X} {bY : BitopologicalSpace Y}
    {f : X ≃ Y} (hf : bX.IsPairwiseHomeomorph bY f) :
    bX.swap.IsPairwiseHomeomorph bY.swap f :=
  ⟨hf.1.swap, hf.2.swap⟩

/-- A map $\gamma : [0, 1] \to X$ is a **bitopological path** from $x$ to $y$ in `bX` if it is
pairwise continuous from `BitopologicalSpace.unitInterval` to `bX` with $\gamma(0) = x$ and
$\gamma(1) = y$. -/
def IsBitopologicalPath (bX : BitopologicalSpace X) (x y : X)
    (γ : _root_.unitInterval → X) : Prop :=
  BitopologicalSpace.unitInterval.IsPairwiseContinuous bX γ ∧ γ 0 = x ∧ γ 1 = y

lemma isBitopologicalPath_def (bX : BitopologicalSpace X) (x y : X)
    (γ : _root_.unitInterval → X) :
    bX.IsBitopologicalPath x y γ =
      (BitopologicalSpace.unitInterval.IsPairwiseContinuous bX γ ∧ γ 0 = x ∧ γ 1 = y) := by rfl

@[grind =] lemma isBitopologicalPath_iff {bX : BitopologicalSpace X} {x y : X}
    {γ : _root_.unitInterval → X} :
    bX.IsBitopologicalPath x y γ ↔
      BitopologicalSpace.unitInterval.IsPairwiseContinuous bX γ ∧ γ 0 = x ∧ γ 1 = y := by rfl

/-- Bitopological paths are invariant under swapping the two topologies. -/
theorem IsBitopologicalPath.swap {bX : BitopologicalSpace X} {x y : X}
    {γ : _root_.unitInterval → X} (hγ : bX.IsBitopologicalPath x y γ) :
    bX.swap.IsBitopologicalPath x y γ :=
  ⟨by simpa only [unitInterval_swap] using hγ.1.swap, hγ.2⟩

/-- Every constant map on $[0, 1]$ is a bitopological path from $x$ to $x$. -/
theorem isBitopologicalPath_const (bX : BitopologicalSpace X) (x : X) :
    bX.IsBitopologicalPath x x (fun _ ↦ x) :=
  ⟨isPairwiseContinuous_const BitopologicalSpace.unitInterval bX x, rfl, rfl⟩

end Morphisms

/-! ### Pairwise $P$-spaces -/

section PairwisePSpace

variable {X : Type*} {b : BitopologicalSpace X}

/-- A bitopological space $(X, \tau_1, \tau_2)$ is a **pairwise $P$-space** if both $(X, \tau_1)$
and $(X, \tau_2)$ are $P$-spaces. -/
def IsPairwisePSpace (b : BitopologicalSpace X) : Prop :=
  @TopologicalSpace.IsPSpace X b.top₁ ∧ @TopologicalSpace.IsPSpace X b.top₂

lemma isPairwisePSpace_def (b : BitopologicalSpace X) :
    b.IsPairwisePSpace =
      (@TopologicalSpace.IsPSpace X b.top₁ ∧ @TopologicalSpace.IsPSpace X b.top₂) := by rfl

@[grind =] lemma isPairwisePSpace_iff :
    b.IsPairwisePSpace ↔
      @TopologicalSpace.IsPSpace X b.top₁ ∧ @TopologicalSpace.IsPSpace X b.top₂ := by rfl

/-- Pairwise $P$-space is preserved by swapping the two topologies. -/
theorem IsPairwisePSpace.swap (hb : b.IsPairwisePSpace) : b.swap.IsPairwisePSpace :=
  ⟨hb.2, hb.1⟩

@[simp, grind =] lemma isPairwisePSpace_swap_iff :
    b.swap.IsPairwisePSpace ↔ b.IsPairwisePSpace :=
  ⟨fun h ↦ ⟨h.2, h.1⟩, IsPairwisePSpace.swap⟩

/-- In a pairwise $P$-space, every countable union of $\tau_1$-closed sets is $\tau_1$-closed. -/
theorem IsPairwisePSpace.isClosed₁_iUnion (hb : b.IsPairwisePSpace) {F : ℕ → Set X}
    (hF : ∀ n, b.IsClosed₁ (F n)) : b.IsClosed₁ (⋃ n, F n) :=
  (@TopologicalSpace.isPSpace_iff_forall_isClosed_iUnion X b.top₁).mp hb.1 F hF

/-- In a pairwise $P$-space, every countable union of $\tau_2$-closed sets is $\tau_2$-closed. -/
theorem IsPairwisePSpace.isClosed₂_iUnion (hb : b.IsPairwisePSpace) {F : ℕ → Set X}
    (hF : ∀ n, b.IsClosed₂ (F n)) : b.IsClosed₂ (⋃ n, F n) :=
  (@TopologicalSpace.isPSpace_iff_forall_isClosed_iUnion X b.top₂).mp hb.2 F hF

/-- A bitopological space is a pairwise $P$-space iff every countable union of $\tau_1$-closed sets
is $\tau_1$-closed and every countable union of $\tau_2$-closed sets is $\tau_2$-closed. -/
theorem isPairwisePSpace_iff_forall_isClosed_iUnion :
    b.IsPairwisePSpace ↔
      (∀ F : ℕ → Set X, (∀ n, b.IsClosed₁ (F n)) → b.IsClosed₁ (⋃ n, F n)) ∧
        (∀ F : ℕ → Set X, (∀ n, b.IsClosed₂ (F n)) → b.IsClosed₂ (⋃ n, F n)) := by
  simp only [isPairwisePSpace_iff, isClosed₁_iff, isClosed₂_iff,
    @TopologicalSpace.isPSpace_iff_forall_isClosed_iUnion X b.top₁,
    @TopologicalSpace.isPSpace_iff_forall_isClosed_iUnion X b.top₂]

/-- Every discrete bitopological space is a pairwise $P$-space. -/
theorem isPairwisePSpace_discrete (X : Type*) : (discrete X).IsPairwisePSpace := by
  rw [isPairwisePSpace_iff_forall_isClosed_iUnion]
  exact ⟨fun F _ ↦ isClosed₁_discrete _, fun F _ ↦ isClosed₂_discrete _⟩

end PairwisePSpace

end BitopologicalSpace

end PaperLib.Topology
