module

public import PaperLib.Topology.DomainTopology.HyperspaceFunctor
public import PaperLib.Topology.DomainTopology.ProjectiveLimit
public import PaperLib.Topology.DomainTopology.Rudin
public import PaperLib.Topology.Sets.SpecializationClosure.Defs

/-!
# Non-Hausdorff Closed, Perfect, and Proper Maps and Quasi-Adjoints

This module develops the domain-topological theory of non-Hausdorff closed, perfect, and proper
continuous maps alongside their Smyth-hyperspace quasi-adjoints:

1. **Down-closed, non-Hausdorff perfect, and non-Hausdorff proper maps**:
   `TopologicalSpace.IsDownClosedMap` (requiring $f$ continuous and $\downarrow f(F)$ closed for
   every closed $F$), `TopologicalSpace.IsNonHausdorffPerfectMap` (requiring $f$ continuous and
   preimages of compact saturated sets to be compact saturated), and their conjunction
   `TopologicalSpace.IsNonHausdorffProperMap`, together with identity, composition, homeomorphism,
   and $T_1$-codomain closed-map collapse lemmas.
2. **Quasi-adjoints in the zero-included Smyth hyperspace**:
   `TopologicalSpace.IsQuasiAdjoint` and `TopologicalSpace.HasQuasiAdjoint` for continuous maps
   $r : C(X, Y)$ and $\varsigma : C(Y, P_{S,\emptyset}(X))$, specialization-order and
   specialization-preorder characterizations (`TopologicalSpace.isQuasiAdjoint_iff_specializes`,
   `TopologicalSpace.isQuasiAdjoint_iff_specialization`), the explicit carrier formula
   `TopologicalSpace.IsQuasiAdjoint.carrier_eq_preimage_nhdsKer`, and uniqueness
   `TopologicalSpace.IsQuasiAdjoint.unique`.
3. **Examples and counterexamples**:
   `TopologicalSpace.isNonHausdorffProperMap_id_bool`,
   `TopologicalSpace.isQuasiAdjoint_id_smythZeroUnit_bool`,
   `TopologicalSpace.not_isDownClosedMap_subtypeVal_pos_nat`,
   `TopologicalSpace.not_isNonHausdorffPerfectMap_const_nat`, and a constant `Bool → Unit`
   quasi-adjoint example separating the specialization orientations.

## Main declarations

- `TopologicalSpace.IsDownClosedMap`, `TopologicalSpace.IsNonHausdorffPerfectMap`,
  `TopologicalSpace.IsNonHausdorffProperMap`: definitions, `_def`/`_iff` characterizations,
  dot-notation accessors, identity, composition, homeomorphism stability, and
  `TopologicalSpace.isDownClosedMap_iff_isClosedMap`.
- `TopologicalSpace.IsQuasiAdjoint`, `TopologicalSpace.HasQuasiAdjoint`,
  `TopologicalSpace.isQuasiAdjoint_iff_specialization`,
  `TopologicalSpace.isQuasiAdjoint_iff_specializes`,
  `TopologicalSpace.IsQuasiAdjoint.carrier_eq_preimage_nhdsKer`,
  `TopologicalSpace.IsQuasiAdjoint.unique`: quasi-adjoints into `SmythHyperspaceZero` and
  their uniqueness.
- `TopologicalSpace.isNonHausdorffProperMap_id_bool`,
  `TopologicalSpace.isQuasiAdjoint_id_smythZeroUnit_bool`,
  `TopologicalSpace.not_isDownClosedMap_subtypeVal_pos_nat`,
  `TopologicalSpace.not_isNonHausdorffPerfectMap_const_nat`: examples and counterexamples.
-/

public section

open Set Topology

namespace TopologicalSpace

/-! ### 1. Down-Closed, Non-Hausdorff Perfect, and Non-Hausdorff Proper Maps -/

section NonHausdorffMaps

/-- A map $f : X \to Y$ between topological spaces is *down-closed* if it is continuous and for
every closed subset $F \subseteq X$, the specialization closure
$\downarrow f(F) = \{y \in Y \mid \exists x \in F,\, f(x) \rightsquigarrow y\}$ is closed in
$Y$. -/
@[expose]
def IsDownClosedMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) : Prop :=
  Continuous f ∧
    ∀ F : Set X, IsClosed F →
      IsClosed (PaperLib.TopologicalSpace.specializationClosure (f '' F))

/-- Definitional unfolding of `TopologicalSpace.IsDownClosedMap`. -/
theorem isDownClosedMap_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) :
    IsDownClosedMap f =
      (Continuous f ∧ ∀ F : Set X, IsClosed F →
        IsClosed (PaperLib.TopologicalSpace.specializationClosure (f '' F))) :=
  rfl

/-- Unfolding equivalence for `TopologicalSpace.IsDownClosedMap`. -/
theorem isDownClosedMap_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} :
    IsDownClosedMap f ↔
      Continuous f ∧ ∀ F : Set X, IsClosed F →
        IsClosed (PaperLib.TopologicalSpace.specializationClosure (f '' F)) :=
  Iff.rfl

/-- A down-closed map is continuous. -/
theorem IsDownClosedMap.continuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsDownClosedMap f) : Continuous f :=
  hf.1

/-- Under a down-closed map, the specialization closure of the image of any closed subset is
closed. -/
theorem IsDownClosedMap.isClosed_specializationClosure_image {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsDownClosedMap f) {F : Set X} (hF : IsClosed F) :
    IsClosed (PaperLib.TopologicalSpace.specializationClosure (f '' F)) :=
  hf.2 F hF

/-- For a continuous map `f : X → Y` and any `s : Set X`, saturating `f '' specializationClosure s`
by specialization yields `specializationClosure (f '' s)`. -/
theorem specializationClosure_image_specializationClosure {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) (s : Set X) :
    PaperLib.TopologicalSpace.specializationClosure
        (f '' PaperLib.TopologicalSpace.specializationClosure s) =
      PaperLib.TopologicalSpace.specializationClosure (f '' s) := by
  refine Subset.antisymm (fun z hz ↦ ?_)
    (PaperLib.TopologicalSpace.specializationClosure_mono
      (image_mono PaperLib.TopologicalSpace.subset_specializationClosure))
  obtain ⟨y, ⟨x', hx', rfl⟩, hyz⟩ :=
    PaperLib.TopologicalSpace.mem_specializationClosure_iff.mp hz
  obtain ⟨x, hx, hxx'⟩ := PaperLib.TopologicalSpace.mem_specializationClosure_iff.mp hx'
  exact PaperLib.TopologicalSpace.mem_specializationClosure_iff.mpr
    ⟨f x, mem_image_of_mem f hx, (hxx'.map hf).trans hyz⟩

/-- The identity map on any topological space is down-closed. -/
theorem isDownClosedMap_id (X : Type*) [TopologicalSpace X] : IsDownClosedMap (id : X → X) :=
  ⟨continuous_id, fun F hF ↦ by
    simpa only [image_id, PaperLib.TopologicalSpace.IsClosed.specializationClosure_eq hF]
      using hF⟩

/-- Down-closed maps are closed under composition. -/
theorem IsDownClosedMap.comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : Y → Z} {f : X → Y}
    (hg : IsDownClosedMap g) (hf : IsDownClosedMap f) :
    IsDownClosedMap (g ∘ f) := by
  refine ⟨hg.continuous.comp hf.continuous, fun F hF ↦ ?_⟩
  rw [image_comp, ← specializationClosure_image_specializationClosure hg.continuous (f '' F)]
  exact hg.isClosed_specializationClosure_image (hf.isClosed_specializationClosure_image hF)

/-- Every homeomorphism (in the sense of `IsHomeomorph`) is down-closed. -/
theorem IsDownClosedMap.of_isHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsHomeomorph f) : IsDownClosedMap f := by
  refine ⟨hf.continuous, fun F hF ↦ ?_⟩
  have himg : IsClosed (f '' F) := by
    rw [← isOpen_compl_iff, ← Set.image_compl_eq hf.bijective]
    exact hf.isOpenMap _ hF.isOpen_compl
  rwa [PaperLib.TopologicalSpace.IsClosed.specializationClosure_eq himg]

/-- When the codomain is a $T_1$ space, `IsDownClosedMap f` is equivalent to `Continuous f ∧
IsClosedMap f`. -/
theorem isDownClosedMap_iff_continuous_and_isClosedMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T1Space Y] {f : X → Y} :
    IsDownClosedMap f ↔ Continuous f ∧ IsClosedMap f := by
  simp [isDownClosedMap_iff, IsClosedMap, PaperLib.TopologicalSpace.specializationClosure_eq_self]

/-- For a continuous map into a $T_1$ space, `IsDownClosedMap f` coincides with `IsClosedMap f`. -/
theorem isDownClosedMap_iff_isClosedMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space Y] {f : X → Y} (hf : Continuous f) :
    IsDownClosedMap f ↔ IsClosedMap f := by
  rw [isDownClosedMap_iff_continuous_and_isClosedMap]
  exact and_iff_right hf

/-- A map $f : X \to Y$ between topological spaces is *non-Hausdorff perfect* if it is continuous
and the preimage of every compact saturated subset of $Y$ is compact saturated in $X$. -/
@[expose]
def IsNonHausdorffPerfectMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  Continuous f ∧ ∀ Q : Set Y, IsCompactSaturated Q → IsCompactSaturated (f ⁻¹' Q)

/-- Definitional unfolding of `TopologicalSpace.IsNonHausdorffPerfectMap`. -/
theorem isNonHausdorffPerfectMap_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) :
    IsNonHausdorffPerfectMap f =
      (Continuous f ∧ ∀ Q : Set Y, IsCompactSaturated Q → IsCompactSaturated (f ⁻¹' Q)) :=
  rfl

/-- Unfolding equivalence for `TopologicalSpace.IsNonHausdorffPerfectMap`. -/
theorem isNonHausdorffPerfectMap_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} :
    IsNonHausdorffPerfectMap f ↔
      Continuous f ∧ ∀ Q : Set Y, IsCompactSaturated Q → IsCompactSaturated (f ⁻¹' Q) :=
  Iff.rfl

/-- A non-Hausdorff perfect map is continuous. -/
theorem IsNonHausdorffPerfectMap.continuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsNonHausdorffPerfectMap f) : Continuous f :=
  hf.1

/-- Under a non-Hausdorff perfect map, the preimage of every compact saturated subset is compact
saturated. -/
theorem IsNonHausdorffPerfectMap.isCompactSaturated_preimage {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsNonHausdorffPerfectMap f) {Q : Set Y}
    (hQ : IsCompactSaturated Q) : IsCompactSaturated (f ⁻¹' Q) :=
  hf.2 Q hQ

/-- The identity map on any topological space is non-Hausdorff perfect. -/
theorem isNonHausdorffPerfectMap_id (X : Type*) [TopologicalSpace X] :
    IsNonHausdorffPerfectMap (id : X → X) :=
  ⟨continuous_id, fun _ hQ ↦ hQ⟩

/-- Non-Hausdorff perfect maps are closed under composition. -/
theorem IsNonHausdorffPerfectMap.comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : Y → Z} {f : X → Y}
    (hg : IsNonHausdorffPerfectMap g) (hf : IsNonHausdorffPerfectMap f) :
    IsNonHausdorffPerfectMap (g ∘ f) :=
  ⟨hg.continuous.comp hf.continuous, fun Q hQ ↦ by
    rw [preimage_comp]
    exact hf.isCompactSaturated_preimage (hg.isCompactSaturated_preimage hQ)⟩

/-- Every homeomorphism (in the sense of `IsHomeomorph`) is non-Hausdorff perfect. -/
theorem IsNonHausdorffPerfectMap.of_isHomeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsHomeomorph f) : IsNonHausdorffPerfectMap f := by
  have hfull : IsFullMap f := fun U hU ↦
    ⟨f '' U, hf.isOpenMap U hU, (hf.bijective.injective.preimage_image U).symm⟩
  have hind : Topology.IsInducing f := (isFullMap_iff_isInducing hf.continuous).mp hfull
  have hrange : IsClosed (Set.range f) := by
    rw [hf.bijective.surjective.range_eq]
    exact isClosed_univ
  refine ⟨hf.continuous, fun Q hQ ↦ ⟨hind.isCompact_preimage hrange hQ.isCompact, ?_⟩⟩
  exact hQ.stableUnderGeneralization.preimage hf.continuous

/-- A map $f : X \to Y$ between topological spaces is *non-Hausdorff proper* if it is both
down-closed and non-Hausdorff perfect. -/
@[expose]
def IsNonHausdorffProperMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  IsDownClosedMap f ∧ IsNonHausdorffPerfectMap f

/-- Definitional unfolding of `TopologicalSpace.IsNonHausdorffProperMap`. -/
theorem isNonHausdorffProperMap_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) :
    IsNonHausdorffProperMap f = (IsDownClosedMap f ∧ IsNonHausdorffPerfectMap f) :=
  rfl

/-- Unfolding equivalence for `TopologicalSpace.IsNonHausdorffProperMap`. -/
theorem isNonHausdorffProperMap_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} :
    IsNonHausdorffProperMap f ↔ IsDownClosedMap f ∧ IsNonHausdorffPerfectMap f :=
  Iff.rfl

/-- Every non-Hausdorff proper map is down-closed. -/
theorem IsNonHausdorffProperMap.isDownClosedMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsNonHausdorffProperMap f) : IsDownClosedMap f :=
  hf.1

/-- Every non-Hausdorff proper map is non-Hausdorff perfect. -/
theorem IsNonHausdorffProperMap.isNonHausdorffPerfectMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsNonHausdorffProperMap f) :
    IsNonHausdorffPerfectMap f :=
  hf.2

/-- Every non-Hausdorff proper map is continuous. -/
theorem IsNonHausdorffProperMap.continuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsNonHausdorffProperMap f) : Continuous f :=
  hf.isDownClosedMap.continuous

/-- Under a non-Hausdorff proper map, the specialization closure of the image of any closed subset
is closed. -/
theorem IsNonHausdorffProperMap.isClosed_specializationClosure_image {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsNonHausdorffProperMap f)
    {F : Set X} (hF : IsClosed F) :
    IsClosed (PaperLib.TopologicalSpace.specializationClosure (f '' F)) :=
  hf.isDownClosedMap.isClosed_specializationClosure_image hF

/-- Under a non-Hausdorff proper map, the preimage of every compact saturated subset is compact
saturated. -/
theorem IsNonHausdorffProperMap.isCompactSaturated_preimage {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsNonHausdorffProperMap f) {Q : Set Y}
    (hQ : IsCompactSaturated Q) : IsCompactSaturated (f ⁻¹' Q) :=
  hf.isNonHausdorffPerfectMap.isCompactSaturated_preimage hQ

/-- The identity map on any topological space is non-Hausdorff proper. -/
theorem isNonHausdorffProperMap_id (X : Type*) [TopologicalSpace X] :
    IsNonHausdorffProperMap (id : X → X) :=
  ⟨isDownClosedMap_id X, isNonHausdorffPerfectMap_id X⟩

/-- Non-Hausdorff proper maps are closed under composition. -/
theorem IsNonHausdorffProperMap.comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : Y → Z} {f : X → Y}
    (hg : IsNonHausdorffProperMap g) (hf : IsNonHausdorffProperMap f) :
    IsNonHausdorffProperMap (g ∘ f) :=
  ⟨hg.isDownClosedMap.comp hf.isDownClosedMap,
    hg.isNonHausdorffPerfectMap.comp hf.isNonHausdorffPerfectMap⟩

/-- Every homeomorphism (in the sense of `IsHomeomorph`) is non-Hausdorff proper. -/
theorem IsNonHausdorffProperMap.of_isHomeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsHomeomorph f) : IsNonHausdorffProperMap f :=
  ⟨IsDownClosedMap.of_isHomeomorph hf, IsNonHausdorffPerfectMap.of_isHomeomorph hf⟩

end NonHausdorffMaps

/-! ### 2. Quasi-Adjoints in the Smyth Hyperspace with Empty Set -/

section QuasiAdjoint

/-- A continuous map $\varsigma : Y \to P_{S,\emptyset}(X)$ is a *quasi-adjoint* to a continuous
map $r : X \to Y$ if $r(\varsigma(y)) \subseteq \mathord{\uparrow} y$ for every $y \in Y$ and
$x \in \varsigma(r(x))$ for every $x \in X$. -/
@[expose]
def IsQuasiAdjoint {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (r : C(X, Y)) (ς : C(Y, SmythHyperspaceZero X)) : Prop :=
  (∀ y : Y, r '' (ς y).carrier ⊆ nhdsKer ({y} : Set Y)) ∧ (∀ x : X, x ∈ (ς (r x)).carrier)

/-- Definitional unfolding of `TopologicalSpace.IsQuasiAdjoint`. -/
theorem isQuasiAdjoint_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (r : C(X, Y)) (ς : C(Y, SmythHyperspaceZero X)) :
    IsQuasiAdjoint r ς =
      ((∀ y : Y, r '' (ς y).carrier ⊆ nhdsKer ({y} : Set Y)) ∧
        (∀ x : X, x ∈ (ς (r x)).carrier)) :=
  rfl

/-- Unfolding equivalence for `TopologicalSpace.IsQuasiAdjoint`. -/
theorem isQuasiAdjoint_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {r : C(X, Y)} {ς : C(Y, SmythHyperspaceZero X)} :
    IsQuasiAdjoint r ς ↔
      (∀ y : Y, r '' (ς y).carrier ⊆ nhdsKer ({y} : Set Y)) ∧
        (∀ x : X, x ∈ (ς (r x)).carrier) :=
  Iff.rfl

/-- First quasi-adjointness condition: `r '' (ς y).carrier ⊆ nhdsKer {y}` for every `y : Y`. -/
theorem IsQuasiAdjoint.image_carrier_subset_nhdsKer {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {r : C(X, Y)} {ς : C(Y, SmythHyperspaceZero X)}
    (h : IsQuasiAdjoint r ς) (y : Y) : r '' (ς y).carrier ⊆ nhdsKer ({y} : Set Y) :=
  h.1 y

/-- Second quasi-adjointness condition: `x ∈ (ς (r x)).carrier` for every `x : X`. -/
theorem IsQuasiAdjoint.mem_carrier_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {r : C(X, Y)} {ς : C(Y, SmythHyperspaceZero X)}
    (h : IsQuasiAdjoint r ς) (x : X) : x ∈ (ς (r x)).carrier :=
  h.2 x

private lemma smythHyperspaceZero_specializes_iff_subset {X : Type*} [TopologicalSpace X]
    {K₁ K₂ : SmythHyperspaceZero X} :
    K₂ ⤳ K₁ ↔ K₂.carrier ⊆ K₁.carrier :=
  UpperVietorisSpace.specializes_iff_subset (𝒢 := compactSaturateds X)
    (fun _ hK ↦ hK.stableUnderGeneralization)

/-- Specialization characterization of `IsQuasiAdjoint`: condition (a) is
`smythZeroMap r (ς y) ⤳ smythZeroUnit Y y` and condition (b) is
`smythZeroUnit X x ⤳ ς (r x)` (equivalently reverse inclusion of saturated carriers in
`SmythHyperspaceZero`). -/
theorem isQuasiAdjoint_iff_specializes {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {r : C(X, Y)} {ς : C(Y, SmythHyperspaceZero X)} :
    IsQuasiAdjoint r ς ↔
      (∀ y : Y, smythZeroMap r (ς y) ⤳ smythZeroUnit Y y) ∧
        (∀ x : X, smythZeroUnit X x ⤳ ς (r x)) := by
  simp only [isQuasiAdjoint_iff, smythHyperspaceZero_specializes_iff_subset,
    carrier_smythZeroMap, carrier_smythZeroUnit]
  refine and_congr (forall_congr' fun y ↦ ?_) (forall_congr' fun x ↦ ?_)
  · exact (PaperLib.TopologicalSpace.StableUnderGeneralization.nhdsKer_subset_iff
      (PaperLib.TopologicalSpace.stableUnderGeneralization_nhdsKer ({y} : Set Y))).symm
  · refine ⟨fun hx ↦ PaperLib.TopologicalSpace.StableUnderGeneralization.nhdsKer_singleton_subset
        (ς (r x)).mem_family.stableUnderGeneralization hx,
      fun hsub ↦ hsub (subset_nhdsKer (mem_singleton x))⟩

/-- Specialization-preorder characterization of `IsQuasiAdjoint` using `Specialization.toEquiv`:
`smythZeroUnit Y y ≤ smythZeroMap r (ς y)` and `ς (r x) ≤ smythZeroUnit X x`. -/
theorem isQuasiAdjoint_iff_specialization {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {r : C(X, Y)} {ς : C(Y, SmythHyperspaceZero X)} :
    IsQuasiAdjoint r ς ↔
      (∀ y : Y,
        Specialization.toEquiv (smythZeroUnit Y y) ≤
          Specialization.toEquiv (smythZeroMap r (ς y))) ∧
        (∀ x : X,
          Specialization.toEquiv (ς (r x)) ≤
            Specialization.toEquiv (smythZeroUnit X x)) := by
  simpa only [Specialization.toEquiv_le_toEquiv] using
    (isQuasiAdjoint_iff_specializes (r := r) (ς := ς))

/-- The canonical unit `smythZeroUnit X` is a quasi-adjoint to `ContinuousMap.id X`. -/
theorem isQuasiAdjoint_id (X : Type*) [TopologicalSpace X] :
    IsQuasiAdjoint (ContinuousMap.id X) (smythZeroUnit X) :=
  ⟨fun y ↦ by simp, fun x ↦ by simp [subset_nhdsKer (mem_singleton x)]⟩

/-- A continuous map $r : C(X, Y)$ *has a quasi-adjoint* if there exists a continuous map
$\varsigma : C(Y, P_{S,\emptyset}(X))$ satisfying `IsQuasiAdjoint r ς`. -/
@[expose]
def HasQuasiAdjoint {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (r : C(X, Y)) : Prop :=
  ∃ ς : C(Y, SmythHyperspaceZero X), IsQuasiAdjoint r ς

/-- Definitional unfolding of `TopologicalSpace.HasQuasiAdjoint`. -/
theorem hasQuasiAdjoint_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (r : C(X, Y)) :
    HasQuasiAdjoint r = (∃ ς : C(Y, SmythHyperspaceZero X), IsQuasiAdjoint r ς) :=
  rfl

/-- Unfolding equivalence for `TopologicalSpace.HasQuasiAdjoint`. -/
theorem hasQuasiAdjoint_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {r : C(X, Y)} :
    HasQuasiAdjoint r ↔ ∃ ς : C(Y, SmythHyperspaceZero X), IsQuasiAdjoint r ς :=
  Iff.rfl

/-- Any explicit quasi-adjoint witnesses `HasQuasiAdjoint`. -/
theorem IsQuasiAdjoint.hasQuasiAdjoint {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {r : C(X, Y)} {ς : C(Y, SmythHyperspaceZero X)} (h : IsQuasiAdjoint r ς) :
    HasQuasiAdjoint r :=
  ⟨ς, h⟩

/-- The identity continuous map admits a quasi-adjoint. -/
theorem hasQuasiAdjoint_id (X : Type*) [TopologicalSpace X] :
    HasQuasiAdjoint (ContinuousMap.id X) :=
  (isQuasiAdjoint_id X).hasQuasiAdjoint

/-- Every quasi-adjoint $\varsigma$ to $r : C(X, Y)$ necessarily satisfies
$\varsigma(y) = r^{-1}(\mathord{\uparrow} y)$ for all $y \in Y$. -/
theorem IsQuasiAdjoint.carrier_eq_preimage_nhdsKer {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {r : C(X, Y)} {ς : C(Y, SmythHyperspaceZero X)}
    (h : IsQuasiAdjoint r ς) (y : Y) :
    (ς y).carrier = r ⁻¹' nhdsKer ({y} : Set Y) := by
  refine Subset.antisymm (image_subset_iff.mp (h.1 y)) fun x hx ↦ ?_
  have hsp : r x ⤳ y := mem_nhdsKer_singleton.mp hx
  have hspec : ς (r x) ⤳ ς y := hsp.map ς.continuous
  have hsub : (ς (r x)).carrier ⊆ (ς y).carrier :=
    smythHyperspaceZero_specializes_iff_subset.mp hspec
  exact hsub (h.2 x)

/-- Quasi-adjoints are unique whenever they exist. -/
theorem IsQuasiAdjoint.unique {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {r : C(X, Y)} {ς₁ ς₂ : C(Y, SmythHyperspaceZero X)}
    (h₁ : IsQuasiAdjoint r ς₁) (h₂ : IsQuasiAdjoint r ς₂) : ς₁ = ς₂ :=
  ContinuousMap.ext fun y ↦ UpperVietorisSpace.ext
    ((h₁.carrier_eq_preimage_nhdsKer y).trans (h₂.carrier_eq_preimage_nhdsKer y).symm)

end QuasiAdjoint

/-! ### 3. Examples and Counterexamples -/

section Examples

/-- The identity map on `Bool` is non-Hausdorff proper. -/
theorem isNonHausdorffProperMap_id_bool : IsNonHausdorffProperMap (id : Bool → Bool) :=
  isNonHausdorffProperMap_id Bool

/-- `smythZeroUnit Bool` is a quasi-adjoint to `ContinuousMap.id Bool`. -/
theorem isQuasiAdjoint_id_smythZeroUnit_bool :
    IsQuasiAdjoint (ContinuousMap.id Bool) (smythZeroUnit Bool) :=
  isQuasiAdjoint_id Bool

/-- On `ℕ` equipped with the cofinite topology, `Subtype.val` from `{n : ℕ // 0 < n}` to `ℕ` is
continuous and not down-closed. -/
theorem not_isDownClosedMap_subtypeVal_pos_nat :
    let _ : TopologicalSpace ℕ := TopologicalSpace.cofinite
    Continuous (Subtype.val : {n : ℕ // 0 < n} → ℕ) ∧
      ¬ IsDownClosedMap (Subtype.val : {n : ℕ // 0 < n} → ℕ) := by
  intro tCof
  refine ⟨continuous_subtype_val, fun hdc ↦ ?_⟩
  have himg : (Subtype.val : {n : ℕ // 0 < n} → ℕ) '' Set.univ = {n : ℕ | 0 < n} := by
    ext n
    simp
  have hcl : IsClosed[tCof]
      (@PaperLib.TopologicalSpace.specializationClosure ℕ tCof {n : ℕ | 0 < n}) := by
    simpa only [himg] using hdc.isClosed_specializationClosure_image isClosed_univ
  have ht1 : @T1Space ℕ tCof := ⟨fun n ↦ by
    change IsClosed[TopologicalSpace.cofinite] ({n} : Set ℕ)
    rw [← isOpen_compl_iff]
    exact fun _ ↦ by simp⟩
  have hpos_cl : IsClosed[tCof] ({n : ℕ | 0 < n}) := by
    rwa [@PaperLib.TopologicalSpace.specializationClosure_eq_self ℕ tCof ht1] at hcl
  have hopen_zero : IsOpen[tCof] ({0} : Set ℕ) := by
    have hcomp : ({0} : Set ℕ) = ({n : ℕ | 0 < n})ᶜ := by
      ext n
      simp [Nat.pos_iff_ne_zero]
    rw [hcomp]
    exact hpos_cl.isOpen_compl
  have hfin : ({0} : Set ℕ)ᶜ.Finite := hopen_zero (singleton_nonempty 0)
  exact Set.infinite_univ_iff.mpr inferInstance ((hfin.union (Set.finite_singleton 0)).subset
    fun n _ ↦ by by_cases hn : n = 0 <;> simp [hn])

/-- `Subtype.val : {x : ℝ // 0 < x} → ℝ` (with the standard Euclidean topology) is continuous and
not down-closed. -/
theorem not_isDownClosedMap_subtypeVal_pos_real :
    Continuous (Subtype.val : {x : ℝ // 0 < x} → ℝ) ∧
      ¬ IsDownClosedMap (Subtype.val : {x : ℝ // 0 < x} → ℝ) := by
  refine ⟨continuous_subtype_val, fun hdc ↦ ?_⟩
  have himg : (Subtype.val : {x : ℝ // 0 < x} → ℝ) '' Set.univ = Ioi (0 : ℝ) := by
    ext x
    simp
  have hcl : IsClosed (PaperLib.TopologicalSpace.specializationClosure (Ioi (0 : ℝ))) := by
    simpa only [himg] using hdc.isClosed_specializationClosure_image isClosed_univ
  rw [PaperLib.TopologicalSpace.specializationClosure_eq_self] at hcl
  have hmem : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by
    rw [closure_Ioi]
    exact mem_Ici.mpr le_rfl
  have h0 : (0 : ℝ) ∈ Ioi (0 : ℝ) := hcl.closure_eq ▸ hmem
  exact lt_irrefl (0 : ℝ) h0

/-- The constant map `fun _ : ℕ ↦ ()` from `ℕ` to `Unit` is continuous and down-closed, yet not
non-Hausdorff perfect because `Set.univ : Set ℕ` is not compact. -/
theorem not_isNonHausdorffPerfectMap_const_nat :
    Continuous (fun _ : ℕ ↦ ()) ∧
      IsDownClosedMap (fun _ : ℕ ↦ ()) ∧
      ¬ IsNonHausdorffPerfectMap (fun _ : ℕ ↦ ()) := by
  refine ⟨continuous_const, ⟨continuous_const, fun F _ ↦ ?_⟩, fun hperf ↦ ?_⟩
  · have hsub : IsClosed ((fun _ : ℕ ↦ ()) '' F) := by
      rcases F.eq_empty_or_nonempty with rfl | ⟨n, hn⟩
      · simp
      · have huniv : (fun _ : ℕ ↦ ()) '' F = Set.univ :=
          eq_univ_of_forall fun u ↦ ⟨n, hn, Subsingleton.elim _ u⟩
        rw [huniv]
        exact isClosed_univ
    rwa [PaperLib.TopologicalSpace.IsClosed.specializationClosure_eq hsub]
  · have hcomp : IsCompact (Set.univ : Set ℕ) :=
      (hperf.isCompactSaturated_preimage
        ⟨isCompact_univ, stableUnderGeneralization_univ⟩).isCompact
    obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun n : ℕ ↦ ({n} : Set ℕ))
      (fun _ ↦ isOpen_discrete _) fun n _ ↦ mem_iUnion.mpr ⟨n, mem_singleton n⟩
    have hm : t.sup id + 1 ∈ ⋃ n ∈ t, ({n} : Set ℕ) := ht (mem_univ _)
    obtain ⟨n, hnt, hmn⟩ := mem_iUnion₂.mp hm
    have hle : n ≤ t.sup id := Finset.le_sup (f := id) hnt
    have heq : t.sup id + 1 = n := mem_singleton_iff.mp hmn
    omega

/-- The constant map `ContinuousMap.const Bool () : C(Bool, Unit)` admits the constant
quasi-adjoint sending `()` to `Set.univ`, illustrating that `IsQuasiAdjoint` holds even though
`ς (r true) ⤳ smythZeroUnit Bool true` fails. -/
theorem isQuasiAdjoint_const_bool_unit :
    let ς : C(Unit, SmythHyperspaceZero Bool) :=
      ContinuousMap.const Unit ⟨Set.univ, isCompact_univ, stableUnderGeneralization_univ⟩
    IsQuasiAdjoint (ContinuousMap.const Bool ()) ς ∧
      ¬ (ς (ContinuousMap.const Bool () true) ⤳ smythZeroUnit Bool true) := by
  intro ς
  refine ⟨⟨?_, fun _ ↦ mem_univ _⟩, fun hspec ↦ ?_⟩
  · rintro y _ ⟨x, -, rfl⟩
    exact subset_nhdsKer (Subsingleton.elim (ContinuousMap.const Bool () x) y ▸ mem_singleton y)
  · have hsub :
        (ς (ContinuousMap.const Bool () true)).carrier ⊆ (smythZeroUnit Bool true).carrier :=
      smythHyperspaceZero_specializes_iff_subset.mp hspec
    have hmem : false ∈ (smythZeroUnit Bool true).carrier := hsub (mem_univ false)
    rw [carrier_smythZeroUnit, (isOpen_discrete ({true} : Set Bool)).nhdsKer_eq] at hmem
    cases hmem

end Examples

end TopologicalSpace
