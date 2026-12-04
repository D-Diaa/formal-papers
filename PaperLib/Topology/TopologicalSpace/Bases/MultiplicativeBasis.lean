module

public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.Order.UpperLowerSetTopology

/-!
# Multiplicative Topological Bases

This module defines the predicate `PaperLib.TopologicalSpace.IsMultiplicativeBasis` asserting
that a family $\mathcal{B} \subseteq \mathcal{P}(X)$ of subsets of a topological space $X$ is a
topological basis containing the whole space $X$ and the empty set $\emptyset$ and closed under
binary intersections. We establish closure under finite intersections, compatibility with
`FiniteInter`, functorial constructions along inducing maps, induced topologies, subspaces, infima
of topologies, binary products, and homeomorphisms, a characterization of zero-dimensional spaces
via clopen multiplicative bases, and explicit non-vacuity and non-tautology witnesses on Alexandrov
lower-set spaces.

## Main declarations

- `PaperLib.TopologicalSpace.IsMultiplicativeBasis`,
  `PaperLib.TopologicalSpace.isMultiplicativeBasis_iff`:
  predicate asserting that a family $\mathcal{B} \subseteq \mathcal{P}(X)$ is a topological basis
  containing $X$ and $\emptyset$ and closed under binary intersections.
- `PaperLib.TopologicalSpace.IsMultiplicativeBasis.finiteInter`,
  `PaperLib.TopologicalSpace.isMultiplicativeBasis_iff_isTopologicalBasis_and_finiteInter`,
  `PaperLib.TopologicalSpace.IsMultiplicativeBasis.finset_inf_mem`,
  `PaperLib.TopologicalSpace.IsMultiplicativeBasis.inf_finset_mem`,
  `PaperLib.TopologicalSpace.IsMultiplicativeBasis.sInter_mem`:
  finite-intersection closure and `FiniteInter` characterization of multiplicative topological
  bases.
- `PaperLib.Topology.IsInducing.isMultiplicativeBasis`,
  `PaperLib.TopologicalSpace.IsMultiplicativeBasis.induced`,
  `PaperLib.TopologicalSpace.IsMultiplicativeBasis.subtype`,
  `PaperLib.TopologicalSpace.IsMultiplicativeBasis.inf`,
  `PaperLib.TopologicalSpace.IsMultiplicativeBasis.prod`: functoriality under inducing maps,
  induced and subspace topologies, infima of topologies, and binary products.
- `PaperLib.TopologicalSpace.zeroDimensionalSpace_iff_isMultiplicativeBasis_isClopen`,
  `PaperLib.TopologicalSpace.isMultiplicativeBasis_isClopen`: characterization of
  `ZeroDimensionalSpace` via the clopen multiplicative basis.
- `PaperLib.Homeomorph.isMultiplicativeBasis_image`,
  `PaperLib.Homeomorph.isMultiplicativeBasis_preimage`,
  `PaperLib.Homeomorph.isMultiplicativeBasis_image_iff`,
  `PaperLib.Homeomorph.isMultiplicativeBasis_preimage_iff`:
  transport and equivalence invariance of multiplicative topological bases along homeomorphisms.
- `PaperLib.TopologicalSpace.isMultiplicativeBasis_withLowerSet_insert_range_Iic`,
  `PaperLib.TopologicalSpace.insert_range_Iic_withLowerSet_prod_nat_ne_setOf_isOpen`,
  `PaperLib.TopologicalSpace.exists_nontrivial_isMultiplicativeBasis`,
  `PaperLib.TopologicalSpace.not_isMultiplicativeBasis_pair_empty_univ_withLowerSet_nat`,
  `PaperLib.TopologicalSpace.exists_nontrivial_not_isMultiplicativeBasis`: positive
  proper-basis and negative binary-intersection-closed witnesses on Alexandrov lower-set spaces.
-/

public section

open TopologicalSpace

namespace PaperLib.TopologicalSpace

section Core

variable {X : Type*} [t : TopologicalSpace X]

/-- Let $X$ be a topological space. A collection $\mathcal{B} \subseteq \mathcal{P}(X)$ of subsets
of $X$ is a multiplicative topological basis if $\mathcal{B}$ is a topological basis of $X$,
contains the whole space $X$ and the empty set $\emptyset$, and is closed under binary
intersections. -/
@[expose]
def IsMultiplicativeBasis (B : Set (Set X)) : Prop :=
  IsTopologicalBasis B ∧ Set.univ ∈ B ∧ ∅ ∈ B ∧
    ∀ ⦃U : Set X⦄, U ∈ B → ∀ ⦃V : Set X⦄, V ∈ B → U ∩ V ∈ B

/-- Unfolding characterization of `PaperLib.TopologicalSpace.IsMultiplicativeBasis`. -/
@[grind =]
lemma isMultiplicativeBasis_iff {B : Set (Set X)} :
    IsMultiplicativeBasis B ↔
      IsTopologicalBasis B ∧ Set.univ ∈ B ∧ ∅ ∈ B ∧
        ∀ ⦃U : Set X⦄, U ∈ B → ∀ ⦃V : Set X⦄, V ∈ B → U ∩ V ∈ B :=
  Iff.rfl

/-- Every multiplicative topological basis is a topological basis. -/
lemma IsMultiplicativeBasis.isTopologicalBasis {B : Set (Set X)}
    (hB : IsMultiplicativeBasis B) : IsTopologicalBasis B :=
  hB.1

/-- A multiplicative topological basis contains the whole space `Set.univ`. -/
lemma IsMultiplicativeBasis.univ_mem {B : Set (Set X)} (hB : IsMultiplicativeBasis B) :
    Set.univ ∈ B :=
  hB.2.1

/-- A multiplicative topological basis contains the empty set $\emptyset$. -/
lemma IsMultiplicativeBasis.empty_mem {B : Set (Set X)} (hB : IsMultiplicativeBasis B) :
    ∅ ∈ B :=
  hB.2.2.1

/-- A multiplicative topological basis is closed under binary intersections. -/
lemma IsMultiplicativeBasis.inter_mem {B : Set (Set X)} (hB : IsMultiplicativeBasis B)
    {U V : Set X} (hU : U ∈ B) (hV : V ∈ B) : U ∩ V ∈ B :=
  hB.2.2.2 hU hV

/-- Every multiplicative topological basis satisfies `FiniteInter`. -/
lemma IsMultiplicativeBasis.finiteInter {B : Set (Set X)}
    (hB : IsMultiplicativeBasis B) : FiniteInter B :=
  ⟨hB.univ_mem, fun _ hU _ hV ↦ hB.inter_mem hU hV⟩

/-- A collection $\mathcal{B}$ of subsets of $X$ is a multiplicative topological basis if and only
if it is a topological basis, satisfies `FiniteInter`, and contains $\emptyset$. -/
lemma isMultiplicativeBasis_iff_isTopologicalBasis_and_finiteInter {B : Set (Set X)} :
    IsMultiplicativeBasis B ↔ IsTopologicalBasis B ∧ FiniteInter B ∧ ∅ ∈ B :=
  ⟨fun h ↦ ⟨h.isTopologicalBasis, h.finiteInter, h.empty_mem⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂.univ_mem, h₃, h₂.inter_mem⟩⟩

/-- Every member of a multiplicative topological basis is an open subset. -/
lemma IsMultiplicativeBasis.isOpen {B : Set (Set X)} (hB : IsMultiplicativeBasis B)
    {U : Set X} (hU : U ∈ B) : IsOpen U :=
  hB.isTopologicalBasis.isOpen hU

/-- The union of all members of a multiplicative topological basis is the whole space. -/
lemma IsMultiplicativeBasis.sUnion_eq {B : Set (Set X)} (hB : IsMultiplicativeBasis B) :
    ⋃₀ B = Set.univ :=
  hB.isTopologicalBasis.sUnion_eq

/-- A multiplicative topological basis generates the topology of the ambient space. -/
lemma IsMultiplicativeBasis.eq_generateFrom {B : Set (Set X)} (hB : IsMultiplicativeBasis B) :
    t = generateFrom B :=
  hB.isTopologicalBasis.eq_generateFrom

/-- A multiplicative topological basis is closed under finite `Finset`-indexed intersections. -/
lemma IsMultiplicativeBasis.finset_inf_mem {ι : Type*} {B : Set (Set X)}
    (hB : IsMultiplicativeBasis B) (s : Finset ι) (U : ι → Set X) (hU : ∀ i ∈ s, U i ∈ B) :
    (⋂ i ∈ s, U i) ∈ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB.univ_mem
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact hB.inter_mem (hU a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hU i (Finset.mem_insert_of_mem hi))

/-- A multiplicative topological basis is closed under lattice `Finset.inf` of subsets. -/
lemma IsMultiplicativeBasis.inf_finset_mem {ι : Type*} {B : Set (Set X)}
    (hB : IsMultiplicativeBasis B) (s : Finset ι) (U : ι → Set X) (hU : ∀ i ∈ s, U i ∈ B) :
    s.inf U ∈ B := by
  rw [Finset.inf_set_eq_iInter]
  exact hB.finset_inf_mem s U hU

/-- A multiplicative topological basis is closed under finite set-indexed intersections. -/
lemma IsMultiplicativeBasis.sInter_mem {B : Set (Set X)} (hB : IsMultiplicativeBasis B)
    {S : Set (Set X)} (hS : S.Finite) (hSB : S ⊆ B) :
    ⋂₀ S ∈ B := by
  have h_eq : ⋂₀ S = ⋂ U ∈ hS.toFinset, U := by
    ext x
    simp only [Set.mem_sInter, Set.mem_iInter, Set.Finite.mem_toFinset]
  rw [h_eq]
  exact hB.finset_inf_mem hS.toFinset id fun U hU ↦ hSB (hS.mem_toFinset.mp hU)

variable (X) in
/-- For any topological space $X$, the collection $\{U \subseteq X \mid U\text{ is open}\}$ of all
open subsets of $X$ is a multiplicative topological basis. -/
theorem isMultiplicativeBasis_setOf_isOpen :
    IsMultiplicativeBasis {U : Set X | IsOpen U} :=
  ⟨isTopologicalBasis_opens, isOpen_univ, isOpen_empty, fun _ hU _ hV ↦ hU.inter hV⟩

end Core

end PaperLib.TopologicalSpace

namespace PaperLib.Topology

/-- Pulling back a multiplicative topological basis along an inducing map yields a multiplicative
topological basis on the domain. -/
protected theorem IsInducing.isMultiplicativeBasis {X Y : Type*} [t : TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : _root_.Topology.IsInducing f) {B : Set (Set Y)}
    (hB : PaperLib.TopologicalSpace.IsMultiplicativeBasis B) :
    PaperLib.TopologicalSpace.IsMultiplicativeBasis (Set.preimage f '' B) := by
  refine ⟨hf.isTopologicalBasis hB.isTopologicalBasis,
    ⟨Set.univ, hB.univ_mem, Set.preimage_univ⟩, ⟨∅, hB.empty_mem, Set.preimage_empty⟩, ?_⟩
  rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩
  exact ⟨U ∩ V, hB.inter_mem hU hV, Set.preimage_inter⟩

end PaperLib.Topology

namespace PaperLib.TopologicalSpace

section SubtypeAndZeroDim

variable {X : Type*} [t : TopologicalSpace X]

/-- Restricting a multiplicative topological basis of $X$ to any subspace $S \subseteq X$ yields a
multiplicative topological basis of $S$. -/
theorem IsMultiplicativeBasis.subtype {B : Set (Set X)} (hB : IsMultiplicativeBasis B)
    (s : Set X) :
    IsMultiplicativeBasis (Set.preimage ((↑) : s → X) '' B) :=
  PaperLib.Topology.IsInducing.isMultiplicativeBasis Topology.IsInducing.subtypeVal hB

/-- A topological space $X$ is zero-dimensional if and only if the collection of clopen subsets of
$X$ forms a multiplicative topological basis. -/
theorem zeroDimensionalSpace_iff_isMultiplicativeBasis_isClopen :
    ZeroDimensionalSpace X ↔ IsMultiplicativeBasis {U : Set X | IsClopen U} := by
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  refine ⟨fun h ↦ ⟨h, ⟨isClosed_univ, isOpen_univ⟩, ⟨isClosed_empty, isOpen_empty⟩, ?_⟩,
    IsMultiplicativeBasis.isTopologicalBasis⟩
  exact fun _ hU _ hV ↦ ⟨hU.1.inter hV.1, hU.2.inter hV.2⟩

/-- In a zero-dimensional topological space $X$, the collection of clopen subsets forms a
multiplicative topological basis. -/
theorem isMultiplicativeBasis_isClopen [ZeroDimensionalSpace X] :
    IsMultiplicativeBasis {U : Set X | IsClopen U} :=
  zeroDimensionalSpace_iff_isMultiplicativeBasis_isClopen.mp ‹_›

end SubtypeAndZeroDim

section InducedAndInf

/-- Pulling back a multiplicative topological basis along a map `f : X → Y` yields a
multiplicative topological basis for the induced topology on $X$. -/
protected theorem IsMultiplicativeBasis.induced {X Y : Type*} [s : TopologicalSpace Y]
    (f : X → Y) {B : Set (Set Y)} (hB : IsMultiplicativeBasis B) :
    IsMultiplicativeBasis (t := induced f s) (Set.preimage f '' B) :=
  PaperLib.Topology.IsInducing.isMultiplicativeBasis (t := induced f s)
    (Topology.IsInducing.induced f) hB

/-- Pairwise intersections of members of multiplicative topological bases for two topologies
$t_1, t_2$ on $X$ form a multiplicative topological basis for the infimum topology
$t_1 \sqcap t_2$. -/
protected theorem IsMultiplicativeBasis.inf {X : Type*} {t₁ t₂ : TopologicalSpace X}
    {B₁ B₂ : Set (Set X)} (h₁ : IsMultiplicativeBasis (t := t₁) B₁)
    (h₂ : IsMultiplicativeBasis (t := t₂) B₂) :
    IsMultiplicativeBasis (t := t₁ ⊓ t₂) (Set.image2 (· ∩ ·) B₁ B₂) := by
  refine ⟨(h₁.isTopologicalBasis (t := t₁)).inf (h₂.isTopologicalBasis (t := t₂)),
    ⟨Set.univ, h₁.univ_mem (t := t₁), Set.univ, h₂.univ_mem (t := t₂),
      Set.univ_inter Set.univ⟩,
    ⟨∅, h₁.empty_mem (t := t₁), ∅, h₂.empty_mem (t := t₂), Set.empty_inter ∅⟩, ?_⟩
  rintro _ ⟨U₁, hU₁, U₂, hU₂, rfl⟩ _ ⟨V₁, hV₁, V₂, hV₂, rfl⟩
  exact ⟨U₁ ∩ V₁, h₁.inter_mem (t := t₁) hU₁ hV₁, U₂ ∩ V₂, h₂.inter_mem (t := t₂) hU₂ hV₂,
    Set.inter_inter_inter_comm U₁ V₁ U₂ V₂⟩

/-- Pairwise Cartesian products of members of multiplicative topological bases of $X$ and $Y$ form
a multiplicative topological basis of the product space $X \times Y$. -/
protected theorem IsMultiplicativeBasis.prod {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {B₁ : Set (Set X)} {B₂ : Set (Set Y)}
    (h₁ : IsMultiplicativeBasis B₁) (h₂ : IsMultiplicativeBasis B₂) :
    IsMultiplicativeBasis (Set.image2 (· ×ˢ ·) B₁ B₂) := by
  simpa only [Set.image2_image_left, Set.image2_image_right, Set.prod_eq] using
    (h₁.induced Prod.fst).inf (h₂.induced Prod.snd)

end InducedAndInf

end PaperLib.TopologicalSpace

namespace PaperLib.Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma preimage_eq_image_symm (e : X ≃ₜ Y) :
    (fun V : Set Y ↦ e ⁻¹' V) = fun V : Set Y ↦ e.symm '' V := by
  ext V x
  simp only [Set.mem_preimage, Set.mem_image]
  exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
    fun ⟨y, hy, hxy⟩ ↦ hxy ▸ (e.apply_symm_apply y).symm ▸ hy⟩

/-- Let $e : X \simeq_t Y$ be a homeomorphism of topological spaces. If $\mathcal{B}$ is a
multiplicative topological basis of $X$, then the direct-image family
$\{e(U) \mid U \in \mathcal{B}\}$ is a multiplicative topological basis of $Y$. -/
lemma isMultiplicativeBasis_image (e : X ≃ₜ Y) {B : Set (Set X)}
    (hB : PaperLib.TopologicalSpace.IsMultiplicativeBasis B) :
    PaperLib.TopologicalSpace.IsMultiplicativeBasis ((fun U : Set X ↦ e '' U) '' B) := by
  have h_eq : (fun U : Set X ↦ e '' U) = Set.preimage e.symm := by
    simpa only [Homeomorph.symm_symm] using (preimage_eq_image_symm e.symm).symm
  rw [h_eq]
  exact PaperLib.Topology.IsInducing.isMultiplicativeBasis e.symm.isInducing hB

/-- Let $e : X \simeq_t Y$ be a homeomorphism of topological spaces. If $\mathcal{B}$ is a
multiplicative topological basis of $Y$, then the preimage family
$\{e^{-1}(V) \mid V \in \mathcal{B}\}$ is a multiplicative topological basis of $X$. -/
lemma isMultiplicativeBasis_preimage (e : X ≃ₜ Y) {B : Set (Set Y)}
    (hB : PaperLib.TopologicalSpace.IsMultiplicativeBasis B) :
    PaperLib.TopologicalSpace.IsMultiplicativeBasis ((fun V : Set Y ↦ e ⁻¹' V) '' B) := by
  rw [preimage_eq_image_symm e]
  exact isMultiplicativeBasis_image e.symm hB

/-- A homeomorphism $e : X \simeq_t Y$ preserves and reflects multiplicative topological bases
under setwise image. -/
theorem isMultiplicativeBasis_image_iff (e : X ≃ₜ Y) {B : Set (Set X)} :
    PaperLib.TopologicalSpace.IsMultiplicativeBasis ((fun U : Set X ↦ e '' U) '' B) ↔
      PaperLib.TopologicalSpace.IsMultiplicativeBasis B := by
  refine ⟨fun h ↦ ?_, isMultiplicativeBasis_image e⟩
  have h_inv : ((fun V : Set Y ↦ e.symm '' V) '' ((fun U : Set X ↦ e '' U) '' B)) = B := by
    ext U
    simp only [Set.mem_image, exists_exists_and_eq_and]
    have h_comp : ∀ W : Set X, e.symm '' (e '' W) = W := fun W ↦ by
      rw [Set.image_image]
      simp only [e.symm_apply_apply, Set.image_id']
    constructor
    · rintro ⟨W, hW, rfl⟩
      rwa [h_comp]
    · exact fun hU ↦ ⟨U, hU, h_comp U⟩
  rw [← h_inv]
  exact isMultiplicativeBasis_image e.symm h

/-- A homeomorphism $e : X \simeq_t Y$ preserves and reflects multiplicative topological bases
under setwise preimage. -/
theorem isMultiplicativeBasis_preimage_iff (e : X ≃ₜ Y) {B : Set (Set Y)} :
    PaperLib.TopologicalSpace.IsMultiplicativeBasis ((fun V : Set Y ↦ e ⁻¹' V) '' B) ↔
      PaperLib.TopologicalSpace.IsMultiplicativeBasis B := by
  rw [preimage_eq_image_symm e]
  exact isMultiplicativeBasis_image_iff e.symm

end PaperLib.Homeomorph

section AlexandrovLowerSetWitnesses

open Topology

namespace PaperLib.TopologicalSpace

/-- For any meet-semilattice $\alpha$ endowed with the Alexandrov lower-set topology
`Topology.WithLowerSet`, the family consisting of $\emptyset$, the whole space, and all principal
ideals $(-\infty, a]$ is a multiplicative topological basis. -/
theorem isMultiplicativeBasis_withLowerSet_insert_range_Iic (α : Type*) [SemilatticeInf α] :
    IsMultiplicativeBasis
      (insert (∅ : Set (WithLowerSet α))
        (insert Set.univ (Set.range fun a : α ↦ Set.Iic (WithLowerSet.toLowerSet a)))) := by
  refine ⟨isTopologicalBasis_of_isOpen_of_nhds ?_ ?_,
    Set.mem_insert_of_mem _ (Set.mem_insert _ _), Set.mem_insert _ _, ?_⟩
  · rintro U (rfl | rfl | ⟨a, rfl⟩)
    · exact isOpen_empty
    · exact isOpen_univ
    · exact Topology.IsLowerSet.isOpen_iff_isLowerSet.mpr (IsLowerSet.Iic _)
  · intro x V hxV hV
    induction x using WithLowerSet.rec with
    | toLowerSet a =>
      have hlow : IsLowerSet V := Topology.IsLowerSet.isOpen_iff_isLowerSet.mp hV
      refine ⟨Set.Iic (WithLowerSet.toLowerSet a),
        Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨a, rfl⟩), Set.self_mem_Iic, ?_⟩
      intro y hy
      exact hlow (Set.mem_Iic.mp hy) hxV
  · rintro U (rfl | rfl | ⟨a, rfl⟩) V hV
    · simp only [Set.empty_inter, Set.mem_insert_iff, true_or]
    · simpa only [Set.univ_inter] using hV
    · rcases hV with rfl | rfl | ⟨b, rfl⟩
      · simp only [Set.inter_empty, Set.mem_insert_iff, true_or]
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨a, (Set.inter_univ _).symm⟩)
      · refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨a ⊓ b, ?_⟩)
        ext x
        induction x using WithLowerSet.rec with
        | toLowerSet c =>
          simp only [Set.mem_Iic, Set.mem_inter_iff, WithLowerSet.toLowerSet_le_iff, le_inf_iff]

/-- On `Topology.WithLowerSet` over $\mathbb{N}$, the family consisting of $\emptyset$, the whole
space, and all initial segments $\{0, \dots, n\}$ is a multiplicative topological basis. -/
theorem isMultiplicativeBasis_withLowerSet_nat :
    IsMultiplicativeBasis
      (insert (∅ : Set (WithLowerSet ℕ))
        (insert Set.univ (Set.range fun n : ℕ ↦ Set.Iic (WithLowerSet.toLowerSet n)))) :=
  isMultiplicativeBasis_withLowerSet_insert_range_Iic ℕ

/-- On `Topology.WithLowerSet` over $\mathbb{N} \times \mathbb{N}$, the multiplicative topological
basis of principal lower sets together with $\emptyset$ and the whole space is strictly smaller than
the collection of all open subsets. -/
theorem insert_range_Iic_withLowerSet_prod_nat_ne_setOf_isOpen :
    insert (∅ : Set (WithLowerSet (ℕ × ℕ)))
      (insert Set.univ
        (Set.range fun p : ℕ × ℕ ↦ Set.Iic (WithLowerSet.toLowerSet p))) ≠
      {U : Set (WithLowerSet (ℕ × ℕ)) | IsOpen U} := by
  intro h
  let W : Set (WithLowerSet (ℕ × ℕ)) :=
    Set.Iic (WithLowerSet.toLowerSet (1, 0)) ∪ Set.Iic (WithLowerSet.toLowerSet (0, 1))
  have hW_open : IsOpen W :=
    (Topology.IsLowerSet.isOpen_iff_isLowerSet.mpr (IsLowerSet.Iic _)).union
      (Topology.IsLowerSet.isOpen_iff_isLowerSet.mpr (IsLowerSet.Iic _))
  have hW_mem : W ∈ insert (∅ : Set (WithLowerSet (ℕ × ℕ)))
      (insert Set.univ
        (Set.range fun p : ℕ × ℕ ↦ Set.Iic (WithLowerSet.toLowerSet p))) := by
    rw [h]
    exact hW_open
  have h10W : WithLowerSet.toLowerSet (1, 0) ∈ W := Or.inl Set.self_mem_Iic
  have h01W : WithLowerSet.toLowerSet (0, 1) ∈ W := Or.inr Set.self_mem_Iic
  have h11_not : WithLowerSet.toLowerSet (1, 1) ∉ W := by
    rintro (h1 | h2)
    · rw [Set.mem_Iic, WithLowerSet.toLowerSet_le_iff, Prod.mk_le_mk] at h1
      omega
    · rw [Set.mem_Iic, WithLowerSet.toLowerSet_le_iff, Prod.mk_le_mk] at h2
      omega
  rcases hW_mem with h_emp | h_univ | ⟨⟨a, b⟩, hab⟩
  · rw [h_emp] at h10W
    exact h10W
  · exact h11_not (h_univ ▸ Set.mem_univ _)
  · dsimp only at hab
    have h10 : WithLowerSet.toLowerSet (1, 0) ∈ Set.Iic (WithLowerSet.toLowerSet (a, b)) :=
      hab.symm ▸ h10W
    have h01 : WithLowerSet.toLowerSet (0, 1) ∈ Set.Iic (WithLowerSet.toLowerSet (a, b)) :=
      hab.symm ▸ h01W
    rw [Set.mem_Iic, WithLowerSet.toLowerSet_le_iff, Prod.mk_le_mk] at h10 h01
    have h11 : WithLowerSet.toLowerSet (1, 1) ∈ Set.Iic (WithLowerSet.toLowerSet (a, b)) := by
      rw [Set.mem_Iic, WithLowerSet.toLowerSet_le_iff, Prod.mk_le_mk]
      exact ⟨h10.1, h01.2⟩
    exact h11_not (hab ▸ h11)

/-- Positive non-vacuity witness: there exists a nontrivial topological space admitting a proper
multiplicative topological basis strictly smaller than the collection of all open subsets. -/
theorem exists_nontrivial_isMultiplicativeBasis :
    ∃ (X : Type) (t : TopologicalSpace X)
      (B : {S : Set (Set X) // S ≠ {U : Set X | IsOpen[t] U}}),
      Nontrivial X ∧ @IsMultiplicativeBasis X t B.1 :=
  ⟨WithLowerSet (ℕ × ℕ), inferInstance,
    ⟨insert ∅ (insert Set.univ
      (Set.range fun p : ℕ × ℕ ↦ Set.Iic (WithLowerSet.toLowerSet p))),
      insert_range_Iic_withLowerSet_prod_nat_ne_setOf_isOpen⟩,
    ⟨⟨WithLowerSet.toLowerSet (0, 0), WithLowerSet.toLowerSet (1, 0),
      mt WithLowerSet.toLowerSet_inj.mp (by decide)⟩⟩,
    isMultiplicativeBasis_withLowerSet_insert_range_Iic (ℕ × ℕ)⟩

private lemma inter_mem_pair_empty_univ (X : Type*) {U V : Set X}
    (hU : U ∈ ({∅, Set.univ} : Set (Set X))) (hV : V ∈ ({∅, Set.univ} : Set (Set X))) :
    U ∩ V ∈ ({∅, Set.univ} : Set (Set X)) := by
  rcases hU with rfl | rfl
  · simp only [Set.empty_inter, Set.mem_insert_iff, true_or]
  · simpa only [Set.univ_inter] using hV

/-- Non-tautology witness on `Topology.WithLowerSet` over $\mathbb{N}$: the two-element collection
$\{\emptyset, X\}$ contains $\emptyset$ and $X$ and is closed under binary intersections, yet is not
a multiplicative topological basis because it fails to separate $0$ from $1$. -/
theorem not_isMultiplicativeBasis_pair_empty_univ_withLowerSet_nat :
    ¬ IsMultiplicativeBasis ({∅, Set.univ} : Set (Set (WithLowerSet ℕ))) := by
  intro h
  have hopen : IsOpen (Set.Iic (WithLowerSet.toLowerSet (0 : ℕ))) :=
    Topology.IsLowerSet.isOpen_iff_isLowerSet.mpr (IsLowerSet.Iic _)
  obtain ⟨U, hU, h0U, hUsub⟩ :=
    h.isTopologicalBasis.exists_subset_of_mem_open Set.self_mem_Iic hopen
  rcases hU with rfl | rfl
  · exact h0U
  · have h1 : WithLowerSet.toLowerSet 1 ∈ Set.Iic (WithLowerSet.toLowerSet 0) :=
      hUsub (Set.mem_univ _)
    rw [Set.mem_Iic, WithLowerSet.toLowerSet_le_iff] at h1
    omega

/-- Non-tautology witness: there exists a nontrivial topological space and a binary-intersection
closed family containing $\emptyset$ and $X$ that is not a multiplicative topological basis. -/
theorem exists_nontrivial_not_isMultiplicativeBasis :
    ∃ (X : Type) (t : TopologicalSpace X)
      (B : {S : Set (Set X) // Set.univ ∈ S ∧ ∅ ∈ S ∧
        ∀ ⦃U : Set X⦄, U ∈ S → ∀ ⦃V : Set X⦄, V ∈ S → U ∩ V ∈ S}),
      Nontrivial X ∧ ¬ @IsMultiplicativeBasis X t B.1 :=
  ⟨WithLowerSet ℕ, inferInstance,
    ⟨{∅, Set.univ}, Set.mem_insert_of_mem _ (Set.mem_singleton _), Set.mem_insert _ _,
      fun _ hU _ hV ↦ inter_mem_pair_empty_univ _ hU hV⟩,
    ⟨⟨WithLowerSet.toLowerSet 0, WithLowerSet.toLowerSet 1,
      mt WithLowerSet.toLowerSet_inj.mp (by decide)⟩⟩,
    not_isMultiplicativeBasis_pair_empty_univ_withLowerSet_nat⟩

end PaperLib.TopologicalSpace

end AlexandrovLowerSetWitnesses

end
