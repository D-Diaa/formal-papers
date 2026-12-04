module

public import TauCeti.AlgebraicGeometry.Compactification.AffineLine
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic

import TauCeti.AlgebraicGeometry.Compactification.Refinement
import TauCeti.AlgebraicGeometry.Compactification.Uniqueness
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Boundary Subschemes, Properness Rigidity, Modifications, and Dimension Bounds

For a compactification $C = (\overline{X}, j, p)$ of a scheme morphism $f : X \to S$, this module
develops its Zariski boundary $\partial C := \overline{X} \setminus j(X)$, its reduced induced
boundary subscheme $\partial_{\mathrm{red}} C \hookrightarrow \overline{X}$, properness and
rigidity characterizations, non-dense coproduct compactifications over arbitrary nonempty bases,
refinement modifications, and Krull dimension bounds.

## Main declarations

* `TauCeti.Compactification.boundaryCloseds`, `TauCeti.Compactification.boundaryIdealSheaf`,
  `TauCeti.Compactification.boundary`, `TauCeti.Compactification.boundaryι`,
  `TauCeti.Compactification.boundaryToBase`, `TauCeti.Compactification.IsBoundarySupported`:
  boundary closed subset, reduced boundary subscheme, and boundary-supported ideal sheaves.
* `TauCeti.Compactification.isEmpty_pullback_j_boundaryι`,
  `TauCeti.Compactification.isBoundarySupported_iff_disjoint`,
  `TauCeti.Compactification.isBoundarySupported_iff_comap_eq_top`: interior-boundary partition,
  empty scheme-theoretic intersection, and characterizations of boundary support.
* `TauCeti.Compactification.isProper_tfae`, `TauCeti.Compactification.isProper_tfae_of_isDominant`,
  `TauCeti.DenseCompactification.isInitialIdentity`, `TauCeti.DenseCompactification.isoIdentity`,
  `TauCeti.DenseCompactification.isTerminalIdentity`, `TauCeti.Compactification.coprodBase`,
  `TauCeti.Compactification.exists_not_isDominant_and_nonempty_boundary`,
  `TauCeti.Compactification.coprodIdSpec`: properness criteria, dense rigidity, and non-dense
  coproduct compactifications over arbitrary nonempty bases.
* `TauCeti.Compactification.preimage_opensRange_j_eq`, `TauCeti.Compactification.boundaryMap`,
  `TauCeti.Compactification.preimage_boundaryCloseds_eq`,
  `TauCeti.Compactification.isModification_hom_h`, `TauCeti.Compactification.birational_Xbar`,
  `TauCeti.DenseCompactification.instIsModificationHomH`,
  `TauCeti.Compactification.topologicalKrullDim_Xbar_eq`,
  `TauCeti.Compactification.topologicalKrullDim_boundary_lt`: interior exactness, boundary maps,
  modifications, birationality, and boundary dimension drop.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe u

namespace TauCeti

/-! ### 1. Boundary closed subset, reduced boundary subscheme, and boundary support -/

namespace Compactification

section BoundaryDefs

variable {X S : Scheme.{u}} {f : X ⟶ S} (C : Compactification f)

/-- The Zariski closed boundary subset $\partial C = \overline{X} \setminus j(X)$ of $C$. -/
def boundaryCloseds : Closeds C.Xbar := C.j.opensRange.compl

/-- Definitional equation for the boundary closed subset `C.boundaryCloseds`. -/
theorem boundaryCloseds_def : C.boundaryCloseds = C.j.opensRange.compl := by rfl

/-- A point of $\overline{X}$ lies in $\partial C$ if and only if it lies outside $j(X)$. -/
@[simp, grind =]
theorem mem_boundaryCloseds_iff {x : C.Xbar} : x ∈ C.boundaryCloseds ↔ x ∉ Set.range C.j := by
  rw [boundaryCloseds_def]; change x ∉ C.j.opensRange ↔ x ∉ Set.range C.j; simp

/-- As a subset of $\overline{X}$, $\partial C$ is the complement of $j(X)$. -/
@[simp]
theorem coe_boundaryCloseds : (C.boundaryCloseds : Set C.Xbar) = (Set.range C.j)ᶜ := by ext; simp

/-- The vanishing ideal sheaf $\mathcal{I}_{\partial C}$ cutting out $\partial C$. -/
noncomputable def boundaryIdealSheaf : C.Xbar.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal C.boundaryCloseds

/-- Definitional equation for the reduced boundary ideal sheaf `C.boundaryIdealSheaf`. -/
theorem boundaryIdealSheaf_def :
    C.boundaryIdealSheaf = Scheme.IdealSheafData.vanishingIdeal C.boundaryCloseds := by rfl

/-- The closed support of $\mathcal{I}_{\partial C}$ equals $\partial C$. -/
@[simp] theorem support_boundaryIdealSheaf : C.boundaryIdealSheaf.support = C.boundaryCloseds := by
  rw [boundaryIdealSheaf_def]
  exact SetLike.coe_injective (Scheme.IdealSheafData.coe_support_vanishingIdeal C.boundaryCloseds)

/-- The reduced boundary closed subscheme $\partial_{\mathrm{red}} C$ of $C$. -/
@[expose, instance_reducible]
noncomputable def boundary : Scheme.{u} := C.boundaryIdealSheaf.subscheme

/-- Definitional equation for the reduced boundary closed subscheme `C.boundary`. -/
theorem boundary_def : C.boundary = C.boundaryIdealSheaf.subscheme := rfl

/-- The canonical closed immersion $\iota_{\partial C} : \partial_{\mathrm{red}} C \hookrightarrow
\overline{X}$. -/
noncomputable def boundaryι : C.boundary ⟶ C.Xbar := C.boundaryIdealSheaf.subschemeι

/-- Definitional equation for the canonical closed immersion `C.boundaryι`. -/
theorem boundaryι_def : C.boundaryι = C.boundaryIdealSheaf.subschemeι := by rfl

/-- The structure morphism $p_{\partial C} = p \circ \iota_{\partial C} :
\partial_{\mathrm{red}} C \to S$ over $S$. -/
noncomputable def boundaryToBase : C.boundary ⟶ S := C.boundaryι ≫ C.p

/-- Definitional equation for the boundary structure morphism `C.boundaryToBase`. -/
theorem boundaryToBase_def : C.boundaryToBase = C.boundaryι ≫ C.p := by rfl

/-- The boundary inclusion $\iota_{\partial C}$ is a closed immersion. -/
instance isClosedImmersion_boundaryι : IsClosedImmersion C.boundaryι := by
  rw [boundaryι_def]; infer_instance

/-- The reduced boundary subscheme $\partial_{\mathrm{red}} C$ is reduced. -/
instance isReduced_boundary : IsReduced C.boundary := by
  rw [boundary_def, boundaryIdealSheaf_def]; infer_instance

/-- The structure morphism $\partial_{\mathrm{red}} C \to S$ is proper. -/
instance isProper_boundaryToBase : IsProper C.boundaryToBase := by
  rw [boundaryToBase_def]; infer_instance

/-- The kernel ideal sheaf of $\iota_{\partial C}$ is $\mathcal{I}_{\partial C}$. -/
@[simp] theorem ker_boundaryι : C.boundaryι.ker = C.boundaryIdealSheaf := by
  rw [boundaryι_def, Scheme.IdealSheafData.ker_subschemeι]

/-- The set-theoretic image of $\iota_{\partial C}$ is the boundary closed subset
$\partial C$. -/
@[simp] theorem range_boundaryι : Set.range C.boundaryι = (C.boundaryCloseds : Set C.Xbar) := by
  rw [boundaryι_def, Scheme.IdealSheafData.range_subschemeι, support_boundaryIdealSheaf]

/-- The open interior $j(X)$ and the closed boundary $\partial C$ are disjoint in $\overline{X}$. -/
theorem disjoint_range_j_boundaryCloseds :
    Disjoint (Set.range C.j) (C.boundaryCloseds : Set C.Xbar) := by
  rw [coe_boundaryCloseds]; exact disjoint_compl_right

/-- The open interior $j(X)$ and the closed boundary $\partial C$ partition $\overline{X}$. -/
theorem range_j_union_boundaryCloseds :
    Set.range C.j ∪ (C.boundaryCloseds : Set C.Xbar) = Set.univ := by
  rw [coe_boundaryCloseds]; exact Set.union_compl_self (Set.range C.j)

/-- The open interior $j(X)$ and the closed boundary $\partial C$ are complementary in
$\overline{X}$. -/
theorem isCompl_range_j_boundaryCloseds :
    IsCompl (Set.range C.j) (C.boundaryCloseds : Set C.Xbar) := by
  rw [coe_boundaryCloseds]; exact isCompl_compl

/-- The scheme-theoretic fiber product $X \times_{\overline{X}} \partial_{\mathrm{red}} C$ along
$j$ and $\iota_{\partial C}$ is empty. -/
instance isEmpty_pullback_j_boundaryι : IsEmpty ↑(Limits.pullback C.j C.boundaryι) := by
  rw [Scheme.isEmpty_pullback_iff, range_boundaryι]; exact C.disjoint_range_j_boundaryCloseds

/-- A quasi-coherent ideal sheaf $\mathcal{I}$ on $\overline{X}$ is boundary-supported on $C$ if
$\mathrm{V}(\mathcal{I}) \subseteq \partial C$. -/
def IsBoundarySupported (I : C.Xbar.IdealSheafData) : Prop :=
  (I.support : Set C.Xbar) ⊆ C.boundaryCloseds

/-- Definitional characterization of `C.IsBoundarySupported I` via set-theoretic inclusion. -/
theorem isBoundarySupported_def {I : C.Xbar.IdealSheafData} :
    C.IsBoundarySupported I ↔ (I.support : Set C.Xbar) ⊆ C.boundaryCloseds := by rfl

/-- An ideal sheaf $\mathcal{I}$ is boundary-supported on $C$ if and only if
$\mathrm{V}(\mathcal{I}) \le \partial C$ in `Closeds C.Xbar`. -/
@[simp, grind =] theorem isBoundarySupported_iff {I : C.Xbar.IdealSheafData} :
    C.IsBoundarySupported I ↔ I.support ≤ C.boundaryCloseds := by
  rw [isBoundarySupported_def, SetLike.coe_subset_coe]

/-- An ideal sheaf $\mathcal{I}$ on $\overline{X}$ is boundary-supported on $C$ if and only if
$j(X)$ and $\mathrm{V}(\mathcal{I})$ are disjoint subsets of $\overline{X}$. -/
theorem isBoundarySupported_iff_disjoint {I : C.Xbar.IdealSheafData} :
    C.IsBoundarySupported I ↔ Disjoint (Set.range C.j) (I.support : Set C.Xbar) := by
  rw [isBoundarySupported_def, coe_boundaryCloseds, Set.subset_compl_iff_disjoint_left]

/-- An ideal sheaf $\mathcal{I}$ on $\overline{X}$ is boundary-supported on $C$ if and only if its
pullback $j^*\mathcal{I}$ to $X$ is the unit ideal sheaf $\mathcal{O}_X$. -/
theorem isBoundarySupported_iff_comap_eq_top {I : C.Xbar.IdealSheafData} :
    C.IsBoundarySupported I ↔ I.comap C.j = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap,
    ← Closeds.coe_eq_empty, Closeds.coe_preimage, Set.preimage_eq_empty_iff, disjoint_comm,
    ← isBoundarySupported_iff_disjoint]

/-- The reduced boundary ideal sheaf $\mathcal{I}_{\partial C}$ is boundary-supported on $C$. -/
theorem isBoundarySupported_boundaryIdealSheaf : C.IsBoundarySupported C.boundaryIdealSheaf := by
  simp

/-- The unit ideal sheaf $\mathcal{O}_{\overline{X}}$ is boundary-supported on $C$. -/
theorem isBoundarySupported_top : C.IsBoundarySupported ⊤ := by simp

/-- Boundary support is upward-closed in the lattice of ideal sheaves on $\overline{X}$. -/
theorem IsBoundarySupported.of_le {I J : C.Xbar.IdealSheafData} (hJI : J ≤ I)
    (hJ : C.IsBoundarySupported J) : C.IsBoundarySupported I :=
  C.isBoundarySupported_iff.mpr ((Scheme.IdealSheafData.support_antitone hJI).trans
    (C.isBoundarySupported_iff.mp hJ))

end BoundaryDefs

section ProjectiveLineWitnesses

open AlgebraicGeometry

/-- Over any field $K$, $\mathbb{P}^1_K$ has at least two distinct points. -/
scoped instance instNontrivialXbarProjectiveLine (K : Type u) [Field K] :
    Nontrivial (projectiveLine.denseCompactification K).obj.Xbar := by
  rw [projectiveLine.denseCompactification_Xbar]
  obtain ⟨x₀⟩ : Nonempty (Spec (.of K)) := inferInstance
  obtain ⟨p₀⟩ : Nonempty (Spec (.of (Polynomial K))) := inferInstance
  refine ⟨⟨projectiveLine.polynomialChartι K 0 p₀, projectiveLine.infinitySection K x₀, fun h ↦ ?_⟩⟩
  have hmem : projectiveLine.infinitySection K x₀ ∈
      Set.range (projectiveLine.polynomialChartι K 0) := ⟨p₀, h⟩
  rw [← Set.notMem_compl_iff, ← projectiveLine.range_infinitySection K] at hmem
  exact hmem ⟨x₀, rfl⟩

/-- Over any field $K$, the lattice of ideal sheaves on $\mathbb{P}^1_K$ is nontrivial. -/
scoped instance instNontrivialIdealSheafProjectiveLine (K : Type u) [Field K] :
    Nontrivial (projectiveLine.denseCompactification K).obj.Xbar.IdealSheafData := by
  refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
  obtain ⟨p₀⟩ : Nonempty (Spec (.of (Polynomial K))) := inferInstance
  have hp : (projectiveLine.denseCompactification K).obj.j p₀ ∈
      ((⊥ : (projectiveLine.denseCompactification K).obj.Xbar.IdealSheafData).support : Set _) := by
    rw [Scheme.IdealSheafData.support_bot]; trivial
  rw [h, Scheme.IdealSheafData.support_top] at hp; exact hp

/-- Positive witness for `IsBoundarySupported`: over any field $K$, the reduced boundary ideal
sheaf of $\mathbb{A}^1_K \hookrightarrow \mathbb{P}^1_K$ is proper (not equal to $\top$). -/
theorem boundaryIdealSheaf_projectiveLine_ne_top (K : Type u) [Field K] :
    (projectiveLine.denseCompactification K).obj.boundaryIdealSheaf ≠ ⊤ := by
  intro htop
  obtain ⟨x₀⟩ : Nonempty (Spec (.of K)) := inferInstance
  have hmem : projectiveLine.infinitySection K x₀ ∈
      (projectiveLine.denseCompactification K).obj.boundaryCloseds := by
    rw [mem_boundaryCloseds_iff, projectiveLine.denseCompactification_j,
      ← Set.mem_compl_iff, ← projectiveLine.range_infinitySection K]; exact ⟨x₀, rfl⟩
  have hsup := congrArg Scheme.IdealSheafData.support htop
  rw [support_boundaryIdealSheaf, Scheme.IdealSheafData.support_top] at hsup
  rw [hsup] at hmem; exact hmem

/-- Over any field $K$, there exists a proper boundary-supported ideal sheaf on $\mathbb{P}^1_K$. -/
theorem exists_isBoundarySupported_ne_top_projectiveLine (K : Type u) [Field K] :
    ∃ I : (projectiveLine.denseCompactification K).obj.Xbar.IdealSheafData,
      I ≠ ⊤ ∧ (projectiveLine.denseCompactification K).obj.IsBoundarySupported I :=
  ⟨(projectiveLine.denseCompactification K).obj.boundaryIdealSheaf,
    boundaryIdealSheaf_projectiveLine_ne_top K, isBoundarySupported_boundaryIdealSheaf _⟩

/-- Negative witness for `IsBoundarySupported`: over any field $K$, the zero ideal sheaf $\bot$ on
$\mathbb{P}^1_K$ is not boundary-supported for $\mathbb{A}^1_K \hookrightarrow \mathbb{P}^1_K$. -/
theorem not_isBoundarySupported_bot_projectiveLine (K : Type u) [Field K] :
    ¬ (projectiveLine.denseCompactification K).obj.IsBoundarySupported ⊥ := by
  rw [isBoundarySupported_iff, Scheme.IdealSheafData.support_bot, top_le_iff]
  intro htop
  obtain ⟨p₀⟩ : Nonempty (Spec (.of (Polynomial K))) := inferInstance
  have hmem : (projectiveLine.denseCompactification K).obj.j p₀ ∈
      (projectiveLine.denseCompactification K).obj.boundaryCloseds := by rw [htop]; trivial
  exact (mem_boundaryCloseds_iff _).mp hmem ⟨p₀, rfl⟩

/-- Over any field $K$, there exists an ideal sheaf on $\mathbb{P}^1_K$ that is not
boundary-supported for $\mathbb{A}^1_K \hookrightarrow \mathbb{P}^1_K$. -/
theorem exists_not_isBoundarySupported_projectiveLine (K : Type u) [Field K] :
    ∃ I : (projectiveLine.denseCompactification K).obj.Xbar.IdealSheafData,
      ¬ (projectiveLine.denseCompactification K).obj.IsBoundarySupported I :=
  ⟨⊥, not_isBoundarySupported_bot_projectiveLine K⟩

end ProjectiveLineWitnesses

/-! ### 2. Properness criteria, vanishing of the boundary, and rigidity -/

section PropernessCriteria

variable {X S : Scheme.{u}} {f : X ⟶ S} (C : Compactification f)

/-- For any compactification $C$ of $f$, $f$ is proper if and only if $j : X \hookrightarrow
\overline{X}$ is proper. -/
theorem isProper_iff_isProper_j : IsProper f ↔ IsProper C.j := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have : IsProper (C.j ≫ C.p) := by rw [C.obj.ι_π]; infer_instance
    exact IsProper.of_comp C.j C.p
  · rw [← C.obj.ι_π]; infer_instance

/-- For any compactification $C$ of $f$, $f$ is proper if and only if $j : X \hookrightarrow
\overline{X}$ is a closed immersion. -/
theorem isProper_iff_isClosedImmersion_j : IsProper f ↔ IsClosedImmersion C.j := by
  rw [C.isProper_iff_isProper_j]
  refine ⟨fun _ ↦ IsClosedImmersion.of_isPreimmersion C.j ?_, fun _ ↦ inferInstance⟩
  rw [← Set.image_univ]; exact C.j.isClosedMap _ isClosed_univ

/-- For any compactification $C$ of $f$, $f$ is proper if and only if $j(X)$ is closed in
$\overline{X}$. -/
theorem isProper_iff_isClosed_range_j : IsProper f ↔ IsClosed (Set.range C.j) := by
  rw [C.isProper_iff_isClosedImmersion_j]
  exact ⟨fun _ ↦ C.j.isClosedEmbedding.isClosed_range, IsClosedImmersion.of_isPreimmersion C.j⟩

/-- Without any density hypothesis on $C$, the conditions `IsProper f`, `IsProper C.j`,
`IsClosedImmersion C.j`, and `IsClosed (Set.range C.j)` are equivalent. -/
theorem isProper_tfae :
    [IsProper f, IsProper C.j, IsClosedImmersion C.j, IsClosed (Set.range C.j)].TFAE := by
  tfae_have 1 ↔ 2 := C.isProper_iff_isProper_j
  tfae_have 1 ↔ 3 := C.isProper_iff_isClosedImmersion_j
  tfae_have 1 ↔ 4 := C.isProper_iff_isClosed_range_j; tfae_finish

/-- When $j(X)$ is topologically dense in $\overline{X}$, $f$ is proper if and only if $j$ is
surjective. -/
theorem isProper_iff_surjective_j [IsDominant C.j] : IsProper f ↔ Function.Surjective C.j := by
  rw [C.isProper_iff_isClosed_range_j, ← Set.range_eq_univ]
  exact ⟨fun h ↦ h.closure_eq.symm.trans C.j.denseRange.closure_eq, fun h ↦ h ▸ isClosed_univ⟩

/-- When $j(X)$ is topologically dense in $\overline{X}$, $f$ is proper if and only if $j$ is an
isomorphism of schemes. -/
theorem isProper_iff_isIso_j [IsDominant C.j] : IsProper f ↔ IsIso C.j := by
  rw [C.isProper_iff_surjective_j, isIso_iff_isOpenImmersion_and_surjective]
  exact ⟨fun h ↦ ⟨inferInstance, ⟨h⟩⟩, fun ⟨_, h⟩ ↦ h.1⟩

/-- When $j(X)$ is topologically dense in $\overline{X}$, $f$ is proper if and only if
$\partial C = \emptyset$. -/
theorem isProper_iff_boundaryCloseds_eq_bot [IsDominant C.j] :
    IsProper f ↔ C.boundaryCloseds = ⊥ := by
  rw [C.isProper_iff_surjective_j, ← Set.range_eq_univ, ← Closeds.coe_eq_empty,
    coe_boundaryCloseds, Set.compl_empty_iff]

/-- When $j(X)$ is topologically dense in $\overline{X}$, $f$ is proper if and only if
$\partial_{\mathrm{red}} C$ is empty. -/
theorem isProper_iff_isEmpty_boundary [IsDominant C.j] : IsProper f ↔ IsEmpty C.boundary := by
  rw [C.isProper_iff_boundaryCloseds_eq_bot, ← Closeds.coe_eq_empty, ← range_boundaryι,
    Set.range_eq_empty_iff]

/-- For a compactification $C$ with topologically dense interior, properness of $f$ is equivalent to
properness, closed-immersion, closed-range, isomorphism, and surjectivity properties of $j$, and to
emptiness of $\partial C$ and $\partial_{\mathrm{red}} C$. -/
theorem isProper_tfae_of_isDominant [IsDominant C.j] :
    [IsProper f, IsProper C.j, IsClosedImmersion C.j, IsClosed (Set.range C.j), IsIso C.j,
      Function.Surjective C.j, C.boundaryCloseds = ⊥, IsEmpty C.boundary].TFAE := by
  tfae_have 1 ↔ 2 := C.isProper_iff_isProper_j
  tfae_have 1 ↔ 3 := C.isProper_iff_isClosedImmersion_j
  tfae_have 1 ↔ 4 := C.isProper_iff_isClosed_range_j; tfae_have 1 ↔ 5 := C.isProper_iff_isIso_j
  tfae_have 1 ↔ 6 := C.isProper_iff_surjective_j
  tfae_have 1 ↔ 7 := C.isProper_iff_boundaryCloseds_eq_bot
  tfae_have 1 ↔ 8 := C.isProper_iff_isEmpty_boundary; tfae_finish

end PropernessCriteria

section NonRigidityWitness

private theorem isClosedImmersion_coprod_inl (A B : Scheme.{u}) :
    IsClosedImmersion (Limits.coprod.inl : A ⟶ A ⨿ B) :=
  IsClosedImmersion.of_isPreimmersion _ <| (isCompl_range_inl_inr A B).symm.compl_eq ▸
    (Limits.coprod.inr : B ⟶ A ⨿ B).isOpenEmbedding.isOpen_range.isClosed_compl

private theorem isProper_coprod_desc_id {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] :
    IsProper (Limits.coprod.desc f (𝟙 S)) := by
  have hfac : Limits.coprod.map f (𝟙 S) ≫ Limits.coprod.desc (𝟙 S) (𝟙 S) =
      Limits.coprod.desc f (𝟙 S) := by apply Limits.coprod.hom_ext <;> simp
  have : IsProper (Limits.coprod.map f (𝟙 S)) :=
    IsZariskiLocalAtTarget.coprodMap f (𝟙 S) inferInstance inferInstance
  rw [← hfac]; infer_instance

/-- For any proper morphism $f : X \to S$, embedding $X$ into $X \amalg S$ via `Limits.coprod.inl`
with proper structure morphism `Limits.coprod.desc f (𝟙 S)` defines a compactification of $f$ with
an extra copy of $S$ at infinity. -/
@[expose, instance_reducible]
noncomputable def coprodBase {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] : Compactification f :=
  @ofHom _ _ _ _ (Limits.coprod.inl : X ⟶ X ⨿ S) (Limits.coprod.desc f (𝟙 S)) inferInstance
    (by have := isClosedImmersion_coprod_inl X S; infer_instance)
    (by exact isProper_coprod_desc_id f) (Limits.coprod.inl_desc _ _)

/-- Definitional equation for the non-dense coproduct compactification `coprodBase f`. -/
theorem coprodBase_def {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] :
    coprodBase f = @ofHom _ _ _ _ (Limits.coprod.inl : X ⟶ X ⨿ S) (Limits.coprod.desc f (𝟙 S))
      inferInstance (by have := isClosedImmersion_coprod_inl X S; infer_instance)
      (by exact isProper_coprod_desc_id f) (Limits.coprod.inl_desc _ _) := rfl

/-- The ambient scheme of `coprodBase f` is $X \amalg S$. -/
@[simp] theorem coprodBase_Xbar {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] :
    (coprodBase f).Xbar = (X ⨿ S) := rfl

/-- The open immersion of `coprodBase f` is the left coproduct inclusion
$X \hookrightarrow X \amalg S$. -/
@[simp] theorem coprodBase_j {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] :
    (coprodBase f).j = (Limits.coprod.inl : X ⟶ X ⨿ S) := rfl

/-- The structure morphism of `coprodBase f` is `Limits.coprod.desc f (𝟙 S)`. -/
@[simp] theorem coprodBase_p {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] :
    (coprodBase f).p = Limits.coprod.desc f (𝟙 S) := rfl

/-- Over any nonempty scheme $S$, `(coprodBase f).j` is not topologically dominant. -/
theorem not_isDominant_j_coprodBase {X S : Scheme.{u}} [Nonempty S] (f : X ⟶ S) [IsProper f] :
    ¬ IsDominant (coprodBase f).j := by
  intro hd; obtain ⟨s₀⟩ : Nonempty S := inferInstance
  have := isClosedImmersion_coprod_inl X S
  have hcl : IsClosed (Set.range (Limits.coprod.inl : X ⟶ X ⨿ S)) :=
    (Limits.coprod.inl : X ⟶ X ⨿ S).isClosedEmbedding.isClosed_range
  have huniv : Set.range (Limits.coprod.inl : X ⟶ X ⨿ S) = Set.univ :=
    hcl.closure_eq.symm.trans hd.denseRange.closure_eq
  obtain ⟨x, hx⟩ := Set.range_eq_univ.mp huniv ((Limits.coprod.inr : S ⟶ X ⨿ S) s₀)
  exact inl_ne_inr X S x s₀ hx

/-- Over any nonempty scheme $S$, `(coprodBase f).j` is not scheme-theoretically dominant. -/
theorem not_isSchemeTheoreticallyDominant_j_coprodBase {X S : Scheme.{u}} [Nonempty S]
    (f : X ⟶ S) [IsProper f] : ¬ IsSchemeTheoreticallyDominant (coprodBase f).j :=
  fun _ ↦ not_isDominant_j_coprodBase f inferInstance

/-- Over any nonempty scheme $S$, `coprodBase f` has nonempty reduced boundary. -/
theorem nonempty_boundary_coprodBase {X S : Scheme.{u}} [Nonempty S] (f : X ⟶ S) [IsProper f] :
    Nonempty (coprodBase f).boundary := by
  obtain ⟨s₀⟩ : Nonempty S := inferInstance
  have hmem : (Limits.coprod.inr : S ⟶ X ⨿ S) s₀ ∈
      ((coprodBase f).boundaryCloseds : Set (coprodBase f).Xbar) := by
    rw [SetLike.mem_coe, mem_boundaryCloseds_iff, coprodBase_j]
    rintro ⟨x, hx⟩; exact inl_ne_inr X S x s₀ hx
  rw [← range_boundaryι] at hmem; obtain ⟨b, _⟩ := hmem; exact ⟨b⟩

/-- Over any nonempty scheme $S$, `(coprodBase f).j` is not an isomorphism, despite $f$ being
proper. -/
theorem not_isIso_j_coprodBase {X S : Scheme.{u}} [Nonempty S] (f : X ⟶ S) [IsProper f] :
    ¬ IsIso (coprodBase f).j := by
  intro hj; obtain ⟨s₀⟩ : Nonempty S := inferInstance
  obtain ⟨x, hx⟩ := ((isIso_iff_isOpenImmersion_and_surjective (coprodBase f).j).mp hj).2.1
    ((Limits.coprod.inr : S ⟶ X ⨿ S) s₀)
  rw [coprodBase_j] at hx; exact inl_ne_inr X S x s₀ hx

/-- Over any nonempty scheme $S$, every proper morphism $f : X \to S$ admits a non-dense
compactification whose boundary is nonempty and whose open immersion $j$ is not an isomorphism. -/
theorem exists_not_isDominant_and_nonempty_boundary {X S : Scheme.{u}} [Nonempty S]
    (f : X ⟶ S) [IsProper f] :
    ∃ C : Compactification f, ¬ IsDominant C.j ∧ ¬ IsSchemeTheoreticallyDominant C.j ∧
      Nonempty C.boundary ∧ ¬ IsIso C.j :=
  ⟨coprodBase f, not_isDominant_j_coprodBase f, not_isSchemeTheoreticallyDominant_j_coprodBase f,
    nonempty_boundary_coprodBase f, not_isIso_j_coprodBase f⟩

/-- Over any field $K$, `coprodBase (𝟙 (Spec (.of K)))` embeds $\mathrm{Spec}(K)$ into
$\mathrm{Spec}(K) \amalg \mathrm{Spec}(K)$ as a non-dense compactification of
$\mathrm{id}_{\mathrm{Spec}(K)}$. -/
@[expose, instance_reducible]
noncomputable def coprodIdSpec (K : Type u) [Field K] : Compactification (𝟙 (Spec (.of K))) :=
  coprodBase (𝟙 (Spec (.of K)))

/-- Definitional equation for `coprodIdSpec K`. -/
theorem coprodIdSpec_def (K : Type u) [Field K] : coprodIdSpec K = coprodBase (𝟙 (Spec (.of K))) :=
  rfl

/-- The ambient scheme of `coprodIdSpec K` is $\mathrm{Spec}(K) \amalg \mathrm{Spec}(K)$. -/
@[simp] theorem coprodIdSpec_Xbar (K : Type u) [Field K] :
    (coprodIdSpec K).Xbar = (Spec (.of K) ⨿ Spec (.of K)) := rfl

/-- The open immersion of `coprodIdSpec K` is the left coproduct inclusion
$\mathrm{Spec}(K) \hookrightarrow \mathrm{Spec}(K) \amalg \mathrm{Spec}(K)$. -/
@[simp] theorem coprodIdSpec_j (K : Type u) [Field K] :
    (coprodIdSpec K).j = (Limits.coprod.inl : Spec (.of K) ⟶ Spec (.of K) ⨿ Spec (.of K)) := rfl

/-- The structure morphism of `coprodIdSpec K` is the fold morphism
$\mathrm{Spec}(K) \amalg \mathrm{Spec}(K) \to \mathrm{Spec}(K)$. -/
@[simp] theorem coprodIdSpec_p (K : Type u) [Field K] :
    (coprodIdSpec K).p = Limits.coprod.desc (𝟙 (Spec (.of K))) (𝟙 (Spec (.of K))) := rfl

/-- Over any field $K$, `(coprodIdSpec K).Xbar` has at least two distinct points. -/
scoped instance instNontrivialXbarCoprodIdSpec (K : Type u) [Field K] :
    Nontrivial (coprodIdSpec K).Xbar := by
  rw [coprodIdSpec_Xbar]; obtain ⟨x₀⟩ : Nonempty (Spec (.of K)) := inferInstance
  exact ⟨⟨(Limits.coprod.inl : Spec (.of K) ⟶ Spec (.of K) ⨿ Spec (.of K)) x₀,
    (Limits.coprod.inr : Spec (.of K) ⟶ Spec (.of K) ⨿ Spec (.of K)) x₀,
    inl_ne_inr (Spec (.of K)) (Spec (.of K)) x₀ x₀⟩⟩

/-- Over any field $K$, $\mathrm{id}_{\mathrm{Spec}(K)}$ admits a non-dense compactification with
nontrivial ambient scheme, nonempty boundary, and non-isomorphic open immersion. -/
theorem exists_nonempty_boundary_and_not_isIso_j (K : Type u) [Field K] :
    ∃ C : Compactification (𝟙 (Spec (.of K))),
      Nontrivial C.Xbar ∧ ¬ IsDominant C.j ∧ ¬ IsSchemeTheoreticallyDominant C.j ∧
        Nonempty C.boundary ∧ ¬ IsIso C.j :=
  ⟨coprodIdSpec K, inferInstance, not_isDominant_j_coprodBase _,
    not_isSchemeTheoreticallyDominant_j_coprodBase _, nonempty_boundary_coprodBase _,
    not_isIso_j_coprodBase _⟩

end NonRigidityWitness

end Compactification

namespace DenseCompactification

section Rigidity

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]

/-- When $f$ is proper, $(X, \mathrm{id}_X, f)$ is initial in `DenseCompactification f`. -/
noncomputable def isInitialIdentity : Limits.IsInitial (identity (f := f)) :=
  Limits.IsInitial.ofUniqueHom
    (fun D ↦ ObjectProperty.homMk ((Compactification.isInitialIdentity f).to D.obj))
    (fun _ _ ↦ ObjectProperty.hom_ext _ (Compactification.hom_unique _ _))

/-- The underlying ambient scheme morphism of `(isInitialIdentity f).to D` is `D.obj.j`. -/
@[simp] theorem isInitialIdentity_to_hom_hom_h (D : DenseCompactification f) :
    ((isInitialIdentity f).to D).hom.hom.h = D.obj.j :=
  Compactification.isInitialIdentity_to_hom_h f D.obj

/-- When $f$ is proper, $(X, \mathrm{id}_X, f)$ is terminal in `DenseCompactification f`. -/
noncomputable def isTerminalIdentity : Limits.IsTerminal (identity (f := f)) :=
  Limits.IsTerminal.ofUniqueHom
    (fun D ↦
      have : IsIso D.obj.j := D.obj.isProper_iff_isIso_j.mp inferInstance
      ObjectProperty.homMk <| ObjectProperty.homMk
        { h := inv D.obj.j
          ι_h := IsIso.hom_inv_id D.obj.j
          h_π := (IsIso.inv_comp_eq D.obj.j).mpr D.obj.obj.ι_π.symm })
    (fun _ _ ↦ ObjectProperty.hom_ext _ (Compactification.hom_unique _ _))

variable {f}

/-- Precomposing the canonical morphism `D ⟶ identity` with `D.obj.j` recovers `𝟙 X`. -/
@[reassoc]
theorem j_isTerminalIdentity_from_hom_hom_h (D : DenseCompactification f) :
    D.obj.j ≫ ((isTerminalIdentity f).from D).hom.hom.h = 𝟙 X :=
  ((isTerminalIdentity f).from D).hom.hom.ι_h

/-- Postcomposing the ambient morphism of `(isTerminalIdentity f).from D` with `D.obj.j`
recovers `𝟙 D.obj.Xbar`. -/
@[reassoc (attr := simp)]
theorem isTerminalIdentity_from_hom_hom_h_j (D : DenseCompactification f) :
    ((isTerminalIdentity f).from D).hom.hom.h ≫ D.obj.j = 𝟙 D.obj.Xbar := by
  have : IsIso D.obj.j := D.obj.isProper_iff_isIso_j.mp inferInstance
  rw [← cancel_epi D.obj.j, j_isTerminalIdentity_from_hom_hom_h_assoc]
  exact (Category.comp_id D.obj.j).symm

/-- When $f$ is proper, every schematically dense compactification $D$ of $f$ is canonically
isomorphic to $(X, \mathrm{id}_X, f)$. -/
noncomputable def isoIdentity (D : DenseCompactification f) : D ≅ identity (f := f) where
  hom := (isTerminalIdentity f).from D
  inv := (isInitialIdentity f).to D
  hom_inv_id := ObjectProperty.hom_ext _ (Compactification.hom_unique _ _)
  inv_hom_id := ObjectProperty.hom_ext _ (Compactification.hom_unique _ _)

/-- The forward morphism of `D.isoIdentity` is `(isTerminalIdentity f).from D`. -/
@[simp] theorem isoIdentity_hom (D : DenseCompactification f) :
    D.isoIdentity.hom = (isTerminalIdentity f).from D := by rfl

/-- The inverse morphism of `D.isoIdentity` is `(isInitialIdentity f).to D`. -/
@[simp] theorem isoIdentity_inv (D : DenseCompactification f) :
    D.isoIdentity.inv = (isInitialIdentity f).to D := by rfl

/-- The isomorphism from $D$ to $(X, \mathrm{id}_X, f)$ in `DenseCompactification f` is unique. -/
theorem eq_isoIdentity {D : DenseCompactification f} (e : D ≅ identity (f := f)) :
    e = D.isoIdentity := by ext1; exact ObjectProperty.hom_ext _ (Compactification.hom_unique _ _)

end Rigidity

end DenseCompactification

/-! ### 3. Interior exactness, modifications between dominant compactifications, and dimension -/

namespace Compactification

section Modifications

variable {X S : Scheme.{u}} {f : X ⟶ S}

/-- For any morphism $\varphi : C \to D$ of compactifications, $j_C(X) \subseteq h^{-1}(j_D(X))$. -/
theorem opensRange_j_le_preimage {C D : Compactification f} (φ : C ⟶ D) :
    C.j.opensRange ≤ φ.hom.h ⁻¹ᵁ D.j.opensRange := by
  rintro x ⟨y, rfl⟩; change (C.j ≫ φ.hom.h) y ∈ D.j.opensRange; rw [φ.hom.ι_h]; exact ⟨y, rfl⟩

/-- If $C$ has topologically dense interior, then for every refinement $\varphi : C \to D$ with
ambient morphism $h : \overline{X}_C \to \overline{X}_D$, $h^{-1}(j_D(X)) = j_C(X)$. -/
theorem preimage_opensRange_j_eq {C D : Compactification f} (φ : C ⟶ D) [IsDominant C.j] :
    φ.hom.h ⁻¹ᵁ D.j.opensRange = C.j.opensRange := by
  refine le_antisymm ?_ (opensRange_j_le_preimage φ)
  set U := D.j.opensRange; set W := φ.hom.h ⁻¹ᵁ U
  have hrange_le : Set.range C.j ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]; exact opensRange_j_le_preimage φ
  set j' : X ⟶ W.toScheme := IsOpenImmersion.lift W.ι C.j hrange_le
  have hj' : j' ≫ W.ι = C.j := IsOpenImmersion.lift_fac W.ι C.j hrange_le
  let e : X ≅ U.toScheme := IsOpenImmersion.isoOfRangeEq D.j U.ι (by simp [U])
  have he : e.hom ≫ U.ι = D.j := IsOpenImmersion.isoOfRangeEq_hom_fac D.j U.ι _
  have hcomp : j' ≫ ((φ.hom.h ∣_ U) ≫ e.inv) = 𝟙 X := by
    rw [← cancel_mono e.hom, ← cancel_mono U.ι]
    calc (j' ≫ ((φ.hom.h ∣_ U) ≫ e.inv)) ≫ e.hom ≫ U.ι
        = j' ≫ (φ.hom.h ∣_ U) ≫ U.ι := by simp
      _ = j' ≫ W.ι ≫ φ.hom.h := by rw [morphismRestrict_ι]
      _ = (j' ≫ W.ι) ≫ φ.hom.h := (Category.assoc _ _ _).symm
      _ = D.j := by rw [hj', φ.hom.ι_h]
      _ = 𝟙 X ≫ e.hom ≫ U.ι := by simp [he]
  have : IsProper j' := by
    have : IsProper (j' ≫ ((φ.hom.h ∣_ U) ≫ e.inv)) := by rw [hcomp]; infer_instance
    exact IsProper.of_comp j' ((φ.hom.h ∣_ U) ≫ e.inv)
  have hclosed : IsClosed (Set.range j') := by
    rw [← Set.image_univ]; exact j'.isClosedMap _ isClosed_univ
  have hdense : Dense (Set.range j') := by
    have hpre : Set.range j' = W.ι ⁻¹' Set.range C.j := by
      ext y
      refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx ▸ congrArg (fun k ↦ k x) hj'.symm⟩,
        fun ⟨x, hx⟩ ↦ ⟨x, W.ι.isOpenEmbedding.injective ?_⟩⟩
      simpa [← Scheme.Hom.comp_apply, hj'] using hx
    rw [hpre]; exact C.j.denseRange.preimage W.ι.isOpenEmbedding.isOpenMap
  have huniv : Set.range j' = Set.univ := hclosed.closure_eq.symm.trans hdense.closure_eq
  intro w hw; obtain ⟨x, hx⟩ := Set.range_eq_univ.mp huniv ⟨w, hw⟩
  exact ⟨x, by simpa [← Scheme.Hom.comp_apply, hj'] using congrArg W.ι hx⟩

/-- If $C$ has topologically dense interior, then for every refinement $\varphi : C \to D$,
$h^{-1}(\partial D) = \partial C$. -/
theorem preimage_boundaryCloseds_eq {C D : Compactification f} (φ : C ⟶ D) [IsDominant C.j] :
    φ.hom.h ⁻¹' (D.boundaryCloseds : Set D.Xbar) = (C.boundaryCloseds : Set C.Xbar) := by
  ext x; have hmem := SetLike.ext_iff.mp (preimage_opensRange_j_eq φ) x
  simpa only [Set.mem_preimage, SetLike.mem_coe, mem_boundaryCloseds_iff,
    Scheme.Hom.mem_preimage, Scheme.Hom.mem_opensRange, Set.mem_range] using not_congr hmem

/-- When $C$ has topologically dense interior, any refinement $\varphi : C \to D$ restricts to a
unique scheme morphism $\partial_{\mathrm{red}}(\varphi) : \partial_{\mathrm{red}} C \to
\partial_{\mathrm{red}} D$ between the reduced boundary subschemes. -/
noncomputable def boundaryMap {C D : Compactification f} (φ : C ⟶ D) [IsDominant C.j] :
    C.boundary ⟶ D.boundary :=
  have hsub : Set.range (C.boundaryι ≫ φ.hom.h) ⊆ D.boundaryCloseds := by
    rintro _ ⟨y, rfl⟩
    change φ.hom.h (C.boundaryι y) ∈ (D.boundaryCloseds : Set D.Xbar)
    rw [← Set.mem_preimage, preimage_boundaryCloseds_eq φ, ← range_boundaryι]; exact ⟨y, rfl⟩
  IsClosedImmersion.lift D.boundaryι (C.boundaryι ≫ φ.hom.h) (by
    rw [ker_boundaryι, boundaryIdealSheaf_def]
    exact Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset _ hsub)

/-- The induced boundary morphism $\partial_{\mathrm{red}}(\varphi)$ intertwines the boundary
closed immersions with `φ.hom.h`. -/
@[reassoc (attr := simp)]
theorem boundaryMap_boundaryι {C D : Compactification f} (φ : C ⟶ D) [IsDominant C.j] :
    boundaryMap φ ≫ D.boundaryι = C.boundaryι ≫ φ.hom.h :=
  IsClosedImmersion.lift_fac _ _ _

/-- The induced boundary morphism $\partial_{\mathrm{red}}(\varphi)$ is a morphism over $S$. -/
@[reassoc (attr := simp)]
theorem boundaryMap_boundaryToBase {C D : Compactification f} (φ : C ⟶ D) [IsDominant C.j] :
    boundaryMap φ ≫ D.boundaryToBase = C.boundaryToBase := by
  rw [boundaryToBase_def, boundaryMap_boundaryι_assoc, φ.hom.h_π, ← boundaryToBase_def]

/-- Uniqueness of the induced boundary morphism $\partial_{\mathrm{red}}(\varphi)$. -/
theorem eq_boundaryMap {C D : Compactification f} (φ : C ⟶ D) [IsDominant C.j]
    {g : C.boundary ⟶ D.boundary} (hg : g ≫ D.boundaryι = C.boundaryι ≫ φ.hom.h) :
    g = boundaryMap φ := by rw [← cancel_mono D.boundaryι, hg, boundaryMap_boundaryι]

/-- The induced boundary morphism of the identity refinement is the identity on
$\partial_{\mathrm{red}} C$. -/
@[simp] theorem boundaryMap_id (C : Compactification f) [IsDominant C.j] :
    boundaryMap (𝟙 C) = 𝟙 C.boundary :=
  (eq_boundaryMap (𝟙 C) (by simp)).symm

/-- The induced boundary morphism preserves composition of refinements between dominant
compactifications. -/
@[simp] theorem boundaryMap_comp {C D E : Compactification f} (φ : C ⟶ D) (ψ : D ⟶ E)
    [IsDominant C.j] [IsDominant D.j] :
    boundaryMap (φ ≫ ψ) = boundaryMap φ ≫ boundaryMap ψ :=
  (eq_boundaryMap (φ ≫ ψ) (by simp)).symm

/-- The induced boundary morphism $\partial_{\mathrm{red}}(\varphi)$ is proper. -/
instance isProper_boundaryMap {C D : Compactification f} (φ : C ⟶ D) [IsDominant C.j] :
    IsProper (boundaryMap φ) := by
  have : IsProper (boundaryMap φ ≫ D.boundaryι) := by rw [boundaryMap_boundaryι]; infer_instance
  exact IsProper.of_comp (boundaryMap φ) D.boundaryι

/-- When $C$ has topologically dense interior, $h : \overline{X}_C \to \overline{X}_D$ restricts to
an isomorphism over $j_D(X) \subseteq \overline{X}_D$. -/
theorem isIso_hom_h_restrict_opensRange_j {C D : Compactification f} (φ : C ⟶ D) [IsDominant C.j] :
    IsIso (φ.hom.h ∣_ D.j.opensRange) := by
  refine φ.hom.h.isIso_morphismRestrict_of_isIso_comp C.j (preimage_opensRange_j_eq φ).le ?_
  rw [φ.hom.ι_h]; exact D.j.isIso_morphismRestrict_of_le_opensRange le_rfl

/-- If $D$ has topologically dense interior, then $h : \overline{X}_C \to \overline{X}_D$ is
surjective for every refinement $\varphi : C \to D$. -/
theorem surjective_hom_h {C D : Compactification f} (φ : C ⟶ D) [IsDominant D.j] :
    Function.Surjective φ.hom.h := by
  rw [← Set.range_eq_univ]
  have hclosed : IsClosed (Set.range φ.hom.h) := by
    rw [← Set.image_univ]; exact φ.hom.h.isClosedMap _ isClosed_univ
  have hsub : Set.range D.j ⊆ Set.range φ.hom.h := by
    rintro _ ⟨x, rfl⟩; exact ⟨C.j x, congrArg (fun k ↦ k x) φ.hom.ι_h⟩
  exact Set.univ_subset_iff.mp (D.j.denseRange.closure_eq ▸ hclosed.closure_subset_iff.mpr hsub)

/-- For any refinement $\varphi : C \to D$ between compactifications with topologically dense
interiors, $\partial_{\mathrm{red}}(\varphi)$ is surjective. -/
theorem surjective_boundaryMap {C D : Compactification f} (φ : C ⟶ D)
    [IsDominant C.j] [IsDominant D.j] : Function.Surjective (boundaryMap φ) := by
  intro y; obtain ⟨z, hz⟩ := surjective_hom_h φ (D.boundaryι y)
  have hz_mem : z ∈ (C.boundaryCloseds : Set C.Xbar) := by
    rw [← preimage_boundaryCloseds_eq φ, Set.mem_preimage, hz, ← range_boundaryι]; exact ⟨y, rfl⟩
  rw [← range_boundaryι] at hz_mem; obtain ⟨w, rfl⟩ := hz_mem
  exact ⟨w, D.boundaryι.isClosedEmbedding.injective
    (by simpa only [← Scheme.Hom.comp_apply, boundaryMap_boundaryι] using hz)⟩

/-- Every refinement $\varphi : C \to D$ between compactifications with topologically dense
interiors is a proper modification (`TauCeti.AlgebraicGeometry.IsModification`). -/
theorem isModification_hom_h {C D : Compactification f} (φ : C ⟶ D)
    [IsDominant C.j] [IsDominant D.j] : TauCeti.AlgebraicGeometry.IsModification φ.hom.h where
  exists_isIso_morphismRestrict :=
    ⟨D.j.opensRange, D.j.denseRange, by
      rw [preimage_opensRange_j_eq φ]; exact C.j.denseRange, isIso_hom_h_restrict_opensRange_j φ⟩

/-- Any two compactifications of $f$ whose open interiors are topologically dense have birational
ambient schemes. -/
theorem birational_Xbar (C₁ C₂ : Compactification f) [IsDominant C₁.j] [IsDominant C₂.j] :
    C₁.Xbar.Birational C₂.Xbar := by
  have h₁ := isModification_hom_h (commonRefinementFst C₁ C₂)
  have h₂ := isModification_hom_h (commonRefinementSnd C₁ C₂)
  exact (@TauCeti.AlgebraicGeometry.IsModification.birational _ _ _ h₁).symm.trans
    (@TauCeti.AlgebraicGeometry.IsModification.birational _ _ _ h₂)

end Modifications

section KrullDimension

/-- Over $\mathrm{Spec}(K)$ for a field $K$, any dominant compactification $C$ of $f$ satisfies
$\dim \overline{X} = \dim X$. -/
theorem topologicalKrullDim_Xbar_eq {K : Type u} [Field K] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of K)} (C : Compactification f) [IsDominant C.j] :
    topologicalKrullDim C.Xbar = topologicalKrullDim X := by
  have : CompactSpace C.Xbar := QuasiCompact.compactSpace_of_compactSpace C.p
  have hs : IsLocallyClosed (Set.range C.j) := C.j.isOpenEmbedding.isOpen_range.isLocallyClosed
  have h := TauCeti.AlgebraicGeometry.topologicalKrullDim_closure_of_isLocallyClosed C.p hs
  rwa [C.j.denseRange.closure_eq, (Homeomorph.Set.univ C.Xbar).isHomeomorph.topologicalKrullDim_eq,
    TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion C.j] at h

/-- Over $\mathrm{Spec}(K)$ for a field $K$, if $X$ is nonempty and $C$ is a compactification of
$f : X \to \mathrm{Spec}(K)$ with topologically dense interior, then
$\dim \partial_{\mathrm{red}} C < \dim X$. -/
theorem topologicalKrullDim_boundary_lt {K : Type u} [Field K] {X : Scheme.{u}} [Nonempty X]
    {f : X ⟶ Spec (.of K)} (C : Compactification f) [IsDominant C.j] :
    topologicalKrullDim C.boundary < topologicalKrullDim X := by
  have : CompactSpace C.Xbar := QuasiCompact.compactSpace_of_compactSpace C.p
  have hs : IsLocallyClosed (Set.range C.j) := C.j.isOpenEmbedding.isOpen_range.isLocallyClosed
  have h := TauCeti.AlgebraicGeometry.topologicalKrullDim_closure_sdiff_lt_of_isLocallyClosed C.p hs
    (Set.range_nonempty C.j)
  have hrange : closure (Set.range C.j) \ Set.range C.j = Set.range C.boundaryι := by
    rw [C.j.denseRange.closure_eq, ← Set.compl_eq_univ_sdiff, range_boundaryι, coe_boundaryCloseds]
  rwa [hrange, TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion C.boundaryι,
    TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion C.j] at h

end KrullDimension

end Compactification

namespace DenseCompactification

/-- Every morphism between schematically dense compactifications is a proper modification on ambient
schemes. -/
instance instIsModificationHomH {X S : Scheme.{u}} {f : X ⟶ S}
    {D₁ D₂ : DenseCompactification f} (φ : D₁ ⟶ D₂) :
    TauCeti.AlgebraicGeometry.IsModification φ.hom.hom.h :=
  Compactification.isModification_hom_h φ.hom

end DenseCompactification

end TauCeti
