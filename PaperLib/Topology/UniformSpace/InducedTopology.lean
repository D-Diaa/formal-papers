module

public import PaperLib.Topology.UniformSpace.QuasiUniformity

/-!
# Functorial Constructions and Induced Topologies of Pre-Uniform and Quasi-Uniform Spaces

This module develops discrete and indiscrete uniformities, pullback (`comapPreUniformity`) and
subspace (`subspacePreUniformity`) structures, binary intersections, binary joins
(`supPreUniformity`), and binary products (`prodPreUniformity`) of pre-uniform, quasi-uniform,
and symmetric uniform structures, together with the induced topology `inducedTopology`, its
neighborhood filter characterization for quasi-uniformities, continuity of uniformly continuous
maps, and compatibility with `[UniformSpace X]`.

## Main declarations

- `QuasiUniformity.discreteUniformity`, `QuasiUniformity.indiscreteUniformity`: discrete and
  indiscrete entourage families and their extremal universal properties.
- `QuasiUniformity.comapPreUniformity`, `QuasiUniformity.subspacePreUniformity`: pullback and
  subspace pre-uniformities, quasi-uniformities, and symmetric uniformities.
- `QuasiUniformity.supPreUniformity`, `QuasiUniformity.prodEntourage`,
  `QuasiUniformity.prodPreUniformity`: binary joins and binary products of pre-uniformities,
  quasi-uniformities, and symmetric uniformities.
- `QuasiUniformity.inducedTopology`: topology induced by a pre-uniformity, interior and
  neighborhood filter characterization for quasi-uniformities, continuity of uniformly continuous
  maps, and compatibility `QuasiUniformity.inducedTopology_uniformity` with `[UniformSpace X]`.
- `QuasiUniformity.isOpen_Ici_inducedTopology_leFilter_real`,
  `QuasiUniformity.not_isOpen_Iic_inducedTopology_leFilter_real`: asymmetric topological
  realization on $\mathbb{R}$ via the upper-order quasi-uniformity.
-/

@[expose] public section

section DiscreteAndIndiscreteUniformities

namespace QuasiUniformity

universe u v

variable {X : Type u} {Y : Type v}

/-- The discrete uniformity $\mathcal{U}_{\mathrm{disc}}(X) = \{U \subseteq X \times X \mid
\Delta_X \subseteq U\}$ on a type $X$, consisting of all entourages on $X$. -/
def discreteUniformity (X : Type u) : Set (Set (X × X)) :=
  {U : Set (X × X) | IsEntourage U}

/-- Definitional unfolding of `discreteUniformity`. -/
lemma discreteUniformity_def (X : Type u) :
    discreteUniformity X = {U : Set (X × X) | IsEntourage U} := rfl

/-- A relation $U \subseteq X \times X$ belongs to `discreteUniformity X` if and only if it is
an entourage on $X$. -/
@[simp, grind =]
lemma mem_discreteUniformity {U : Set (X × X)} :
    U ∈ discreteUniformity X ↔ IsEntourage U := Iff.rfl

/-- The indiscrete uniformity $\mathcal{U}_{\mathrm{indisc}}(X) = \{X \times X\}$ on a type $X$,
consisting solely of the universal relation on $X$. -/
def indiscreteUniformity (X : Type u) : Set (Set (X × X)) := {Set.univ}

/-- Definitional unfolding of `indiscreteUniformity`. -/
lemma indiscreteUniformity_def (X : Type u) : indiscreteUniformity X = {Set.univ} := rfl

/-- A relation $U \subseteq X \times X$ belongs to `indiscreteUniformity X` if and only if
$U = X \times X$. -/
@[simp, grind =]
lemma mem_indiscreteUniformity {U : Set (X × X)} :
    U ∈ indiscreteUniformity X ↔ U = Set.univ := Set.mem_singleton_iff

/-- The pullback of an entourage on $Y$ along any map $f : X \to Y$ is an entourage on $X$. -/
theorem _root_.IsEntourage.entouragePreimage {V : Set (Y × Y)} (hV : IsEntourage V)
    (f : X → Y) : IsEntourage (entouragePreimage f V) :=
  isEntourage_of_forall_refl fun x ↦ mem_entouragePreimage.mpr (hV.refl (f x))

/-- The discrete uniformity $\mathcal{U}_{\mathrm{disc}}(X)$ is a pre-uniformity on $X$. -/
theorem isPreUniformity_discreteUniformity (X : Type u) :
    IsPreUniformity (discreteUniformity X) :=
  isPreUniformity_iff.mpr ⟨isEntourage_univ, fun _ hU ↦ hU, fun _ hU _ hV ↦ hU.inter hV,
    fun _ hU _ hUV ↦ hU.mono hUV⟩

/-- The discrete uniformity $\mathcal{U}_{\mathrm{disc}}(X)$ is a quasi-uniformity on $X$. -/
theorem isQuasiUniformity_discreteUniformity (X : Type u) :
    IsQuasiUniformity (discreteUniformity X) := by
  refine isQuasiUniformity_iff.mpr ⟨isPreUniformity_discreteUniformity X, fun U hU ↦ ?_⟩
  refine ⟨Set.diagonal X, isEntourage_diagonal, ?_⟩
  rw [entourageComp_diagonal_left]
  exact isEntourage_iff.mp hU

/-- The discrete uniformity $\mathcal{U}_{\mathrm{disc}}(X)$ is a symmetric uniformity on $X$. -/
theorem isSymmetricUniformity_discreteUniformity (X : Type u) :
    IsSymmetricUniformity (discreteUniformity X) := by
  refine isSymmetricUniformity_iff.mpr ⟨isQuasiUniformity_discreteUniformity X, fun U hU ↦ ?_⟩
  refine ⟨Set.diagonal X, isEntourage_diagonal, ?_⟩
  rw [entourageSymm_diagonal]
  exact isEntourage_iff.mp hU

/-- The indiscrete uniformity $\mathcal{U}_{\mathrm{indisc}}(X)$ is a pre-uniformity on $X$. -/
theorem isPreUniformity_indiscreteUniformity (X : Type u) :
    IsPreUniformity (indiscreteUniformity X) := by
  refine isPreUniformity_iff.mpr ⟨Set.mem_singleton _, ?_, ?_, ?_⟩
  · intro U hU
    rw [mem_indiscreteUniformity.mp hU]
    exact isEntourage_univ
  · intro U hU V hV
    rw [mem_indiscreteUniformity.mp hU, mem_indiscreteUniformity.mp hV, Set.univ_inter]
    exact Set.mem_singleton _
  · intro U hU V hUV
    rw [mem_indiscreteUniformity.mp hU] at hUV
    exact Set.mem_singleton_iff.mpr (Set.eq_univ_of_univ_subset hUV)

/-- The indiscrete uniformity $\mathcal{U}_{\mathrm{indisc}}(X)$ is a quasi-uniformity on $X$. -/
theorem isQuasiUniformity_indiscreteUniformity (X : Type u) :
    IsQuasiUniformity (indiscreteUniformity X) := by
  refine isQuasiUniformity_iff.mpr ⟨isPreUniformity_indiscreteUniformity X, fun U hU ↦ ?_⟩
  rw [mem_indiscreteUniformity.mp hU]
  exact ⟨Set.univ, Set.mem_singleton _, Set.subset_univ _⟩

/-- The indiscrete uniformity $\mathcal{U}_{\mathrm{indisc}}(X)$ is a symmetric uniformity on
$X$. -/
theorem isSymmetricUniformity_indiscreteUniformity (X : Type u) :
    IsSymmetricUniformity (indiscreteUniformity X) := by
  refine isSymmetricUniformity_iff.mpr ⟨isQuasiUniformity_indiscreteUniformity X, fun U hU ↦ ?_⟩
  rw [mem_indiscreteUniformity.mp hU]
  exact ⟨Set.univ, Set.mem_singleton _, Set.subset_univ _⟩

/-- Every pre-uniformity $\mathcal{U}$ on $X$ contains the indiscrete uniformity
$\mathcal{U}_{\mathrm{indisc}}(X)$. -/
theorem indiscreteUniformity_subset {𝒰 : Set (Set (X × X))} (h𝒰 : IsPreUniformity 𝒰) :
    indiscreteUniformity X ⊆ 𝒰 := by
  intro U hU
  rw [mem_indiscreteUniformity.mp hU]
  exact h𝒰.univ_mem

/-- Every pre-uniformity $\mathcal{U}$ on $X$ is contained in the discrete uniformity
$\mathcal{U}_{\mathrm{disc}}(X)$. -/
theorem subset_discreteUniformity {𝒰 : Set (Set (X × X))} (h𝒰 : IsPreUniformity 𝒰) :
    𝒰 ⊆ discreteUniformity X := fun _ hU ↦ h𝒰.isEntourage hU

/-- Every map $f : X \to Y$ is uniformly continuous from the discrete uniformity on $X$ to any
pre-uniformity $\mathcal{V}$ on $Y$. -/
theorem isEntourageUniformContinuous_discreteUniformity {𝒱 : Set (Set (Y × Y))}
    (h𝒱 : IsPreUniformity 𝒱) (f : X → Y) :
    IsEntourageUniformContinuous (discreteUniformity X) 𝒱 f :=
  isEntourageUniformContinuous_iff.mpr fun _ hV ↦ (h𝒱.isEntourage hV).entouragePreimage f

/-- Every map $f : X \to Y$ is uniformly continuous from any pre-uniformity $\mathcal{U}$ on $X$
to the indiscrete uniformity on $Y$. -/
theorem isEntourageUniformContinuous_indiscreteUniformity {𝒰 : Set (Set (X × X))}
    (h𝒰 : IsPreUniformity 𝒰) (f : X → Y) :
    IsEntourageUniformContinuous 𝒰 (indiscreteUniformity Y) f := by
  refine isEntourageUniformContinuous_iff.mpr fun V hV ↦ ?_
  rw [mem_indiscreteUniformity.mp hV, entouragePreimage_univ]
  exact h𝒰.univ_mem

end QuasiUniformity

end DiscreteAndIndiscreteUniformities

section ComapAndSubspaceStructures

namespace QuasiUniformity

universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- The pullback (comap) family $f^*\mathcal{V} = \{U \subseteq X \times X \mid \exists V \in
\mathcal{V},\ (f \times f)^{-1}(V) \subseteq U\}$ of a family of relations $\mathcal{V}$ on $Y$
along a map $f : X \to Y$. -/
def comapPreUniformity (f : X → Y) (𝒱 : Set (Set (Y × Y))) : Set (Set (X × X)) :=
  {U : Set (X × X) | ∃ V ∈ 𝒱, entouragePreimage f V ⊆ U}

/-- Definitional unfolding of `comapPreUniformity`. -/
lemma comapPreUniformity_def (f : X → Y) (𝒱 : Set (Set (Y × Y))) :
    comapPreUniformity f 𝒱 = {U : Set (X × X) | ∃ V ∈ 𝒱, entouragePreimage f V ⊆ U} := rfl

/-- Membership of a relation $U \subseteq X \times X$ in `comapPreUniformity f 𝒱`. -/
@[grind =]
lemma mem_comapPreUniformity {f : X → Y} {𝒱 : Set (Set (Y × Y))} {U : Set (X × X)} :
    U ∈ comapPreUniformity f 𝒱 ↔ ∃ V ∈ 𝒱, entouragePreimage f V ⊆ U := Iff.rfl

/-- The subspace family $\iota_S^*\mathcal{U}$ induced on a subset $S \subseteq X$ by a family
$\mathcal{U}$ of relations on $X$. -/
def subspacePreUniformity (S : Set X) (𝒰 : Set (Set (X × X))) : Set (Set (S × S)) :=
  comapPreUniformity (Subtype.val : S → X) 𝒰

/-- Definitional unfolding of `subspacePreUniformity`. -/
lemma subspacePreUniformity_def (S : Set X) (𝒰 : Set (Set (X × X))) :
    subspacePreUniformity S 𝒰 = comapPreUniformity (Subtype.val : S → X) 𝒰 := rfl

/-- Membership of a relation $U \subseteq S \times S$ in `subspacePreUniformity S 𝒰`. -/
@[grind =]
lemma mem_subspacePreUniformity {S : Set X} {𝒰 : Set (Set (X × X))} {U : Set (S × S)} :
    U ∈ subspacePreUniformity S 𝒰 ↔
      ∃ V ∈ 𝒰, entouragePreimage (Subtype.val : S → X) V ⊆ U := Iff.rfl

/-- The pullback $f^*\mathcal{V}$ of a pre-uniformity $\mathcal{V}$ on $Y$ along any map
$f : X \to Y$ is a pre-uniformity on $X$. -/
theorem _root_.IsPreUniformity.comap {𝒱 : Set (Set (Y × Y))} (h𝒱 : IsPreUniformity 𝒱)
    (f : X → Y) : IsPreUniformity (comapPreUniformity f 𝒱) := by
  refine isPreUniformity_iff.mpr
    ⟨⟨Set.univ, h𝒱.univ_mem, (entouragePreimage_univ f).le⟩, ?_, ?_, ?_⟩
  · rintro U ⟨V, hV, hVU⟩
    exact ((h𝒱.isEntourage hV).entouragePreimage f).mono hVU
  · rintro U₁ ⟨V₁, hV₁, hV₁U₁⟩ U₂ ⟨V₂, hV₂, hV₂U₂⟩
    refine ⟨V₁ ∩ V₂, h𝒱.inter_mem hV₁ hV₂, ?_⟩
    rw [entouragePreimage_inter]
    exact Set.inter_subset_inter hV₁U₁ hV₂U₂
  · rintro U ⟨V, hV, hVU⟩ W hUW
    exact ⟨V, hV, Set.Subset.trans hVU hUW⟩

/-- The pullback $f^*\mathcal{V}$ of a quasi-uniformity $\mathcal{V}$ on $Y$ along any map
$f : X \to Y$ is a quasi-uniformity on $X$. -/
theorem _root_.IsQuasiUniformity.comap {𝒱 : Set (Set (Y × Y))} (h𝒱 : IsQuasiUniformity 𝒱)
    (f : X → Y) : IsQuasiUniformity (comapPreUniformity f 𝒱) := by
  refine isQuasiUniformity_iff.mpr ⟨h𝒱.isPreUniformity.comap f, ?_⟩
  rintro U ⟨V, hV, hVU⟩
  rcases h𝒱.exists_comp_subset hV with ⟨W, hW, hWV⟩
  refine ⟨entouragePreimage f W, ⟨W, hW, Set.Subset.rfl⟩, ?_⟩
  exact Set.Subset.trans (entourageComp_entouragePreimage_subset f W W)
    (Set.Subset.trans (entouragePreimage_mono f hWV) hVU)

/-- The pullback $f^*\mathcal{V}$ of a symmetric uniformity $\mathcal{V}$ on $Y$ along any map
$f : X \to Y$ is a symmetric uniformity on $X$. -/
theorem _root_.IsSymmetricUniformity.comap {𝒱 : Set (Set (Y × Y))}
    (h𝒱 : IsSymmetricUniformity 𝒱) (f : X → Y) :
    IsSymmetricUniformity (comapPreUniformity f 𝒱) := by
  refine isSymmetricUniformity_iff.mpr ⟨h𝒱.isQuasiUniformity.comap f, ?_⟩
  rintro U ⟨V, hV, hVU⟩
  rcases h𝒱.exists_symm_subset hV with ⟨W, hW, hWV⟩
  refine ⟨entouragePreimage f W, ⟨W, hW, Set.Subset.rfl⟩, ?_⟩
  rw [entourageSymm_entouragePreimage]
  exact Set.Subset.trans (entouragePreimage_mono f hWV) hVU

/-- Any map $f : X \to Y$ is uniformly continuous from $(X, f^*\mathcal{V})$ to
$(Y, \mathcal{V})$. -/
theorem isEntourageUniformContinuous_comapPreUniformity (f : X → Y)
    (𝒱 : Set (Set (Y × Y))) :
    IsEntourageUniformContinuous (comapPreUniformity f 𝒱) 𝒱 f :=
  isEntourageUniformContinuous_iff.mpr fun V hV ↦ ⟨V, hV, Set.Subset.rfl⟩

/-- Given a pre-uniformity $\mathcal{U}$ on $X$ and a family $\mathcal{V}$ on $Y$, a map
$f : X \to Y$ is uniformly continuous from $(X, \mathcal{U})$ to $(Y, \mathcal{V})$ if and only if
$f^*\mathcal{V} \subseteq \mathcal{U}$. -/
theorem isEntourageUniformContinuous_iff_comapPreUniformity_subset
    {𝒰 : Set (Set (X × X))} (h𝒰 : IsPreUniformity 𝒰) {𝒱 : Set (Set (Y × Y))} {f : X → Y} :
    IsEntourageUniformContinuous 𝒰 𝒱 f ↔ comapPreUniformity f 𝒱 ⊆ 𝒰 := by
  rw [isEntourageUniformContinuous_iff]
  refine ⟨fun hf U ⟨V, hV, hVU⟩ ↦ h𝒰.mem_of_superset (hf V hV) hVU, ?_⟩
  exact fun h V hV ↦ h ⟨V, hV, Set.Subset.rfl⟩

/-- Universal property of the pullback structure: for any pre-uniformity $\mathcal{W}$ on $Z$, a
map $h : Z \to X$ is uniformly continuous into $(X, f^*\mathcal{V})$ if and only if $f \circ h$ is
uniformly continuous into $(Y, \mathcal{V})$. -/
theorem isEntourageUniformContinuous_into_comapPreUniformity_iff
    {𝒲 : Set (Set (Z × Z))} (h𝒲 : IsPreUniformity 𝒲) {𝒱 : Set (Set (Y × Y))}
    {f : X → Y} {h : Z → X} :
    IsEntourageUniformContinuous 𝒲 (comapPreUniformity f 𝒱) h ↔
      IsEntourageUniformContinuous 𝒲 𝒱 (f ∘ h) := by
  constructor
  · intro hh
    exact (isEntourageUniformContinuous_comapPreUniformity f 𝒱).comp hh
  · intro hfh
    refine isEntourageUniformContinuous_iff.mpr ?_
    rintro U ⟨V, hV, hVU⟩
    have hpre : entouragePreimage h (entouragePreimage f V) ⊆ entouragePreimage h U :=
      entouragePreimage_mono h hVU
    rw [← entouragePreimage_comp] at hpre
    exact h𝒲.mem_of_superset (isEntourageUniformContinuous_iff.mp hfh V hV) hpre

/-- Pulling back a pre-uniformity $\mathcal{U}$ along the identity map on $X$ recovers
$\mathcal{U}$. -/
theorem comapPreUniformity_id {𝒰 : Set (Set (X × X))} (h𝒰 : IsPreUniformity 𝒰) :
    comapPreUniformity id 𝒰 = 𝒰 := by
  ext U
  simp only [mem_comapPreUniformity, entouragePreimage_id]
  exact ⟨fun ⟨V, hV, hVU⟩ ↦ h𝒰.mem_of_superset hV hVU, fun hU ↦ ⟨U, hU, Set.Subset.rfl⟩⟩

/-- Contravariant functoriality of `comapPreUniformity`: pulling back along $g \circ f$ equals
pulling back along $g$ followed by pulling back along $f$. -/
theorem comapPreUniformity_comp (f : X → Y) (g : Y → Z) (𝒲 : Set (Set (Z × Z))) :
    comapPreUniformity (g ∘ f) 𝒲 = comapPreUniformity f (comapPreUniformity g 𝒲) := by
  ext U
  simp only [mem_comapPreUniformity, entouragePreimage_comp]
  exact ⟨fun ⟨W, hW, hWU⟩ ↦ ⟨entouragePreimage g W, ⟨W, hW, Set.Subset.rfl⟩, hWU⟩,
    fun ⟨V, ⟨W, hW, hWV⟩, hVU⟩ ↦ ⟨W, hW, Set.Subset.trans (entouragePreimage_mono f hWV) hVU⟩⟩

/-- The subspace restriction $\iota_S^*\mathcal{U}$ of a pre-uniformity $\mathcal{U}$ on $X$ to
any subset $S \subseteq X$ is a pre-uniformity on $S$. -/
theorem _root_.IsPreUniformity.subspace {𝒰 : Set (Set (X × X))} (h𝒰 : IsPreUniformity 𝒰)
    (S : Set X) : IsPreUniformity (subspacePreUniformity S 𝒰) :=
  h𝒰.comap (Subtype.val : S → X)

/-- The subspace restriction $\iota_S^*\mathcal{U}$ of a quasi-uniformity $\mathcal{U}$ on $X$ to
any subset $S \subseteq X$ is a quasi-uniformity on $S$. -/
theorem _root_.IsQuasiUniformity.subspace {𝒰 : Set (Set (X × X))} (h𝒰 : IsQuasiUniformity 𝒰)
    (S : Set X) : IsQuasiUniformity (subspacePreUniformity S 𝒰) :=
  h𝒰.comap (Subtype.val : S → X)

/-- The subspace restriction $\iota_S^*\mathcal{U}$ of a symmetric uniformity $\mathcal{U}$ on $X$
to any subset $S \subseteq X$ is a symmetric uniformity on $S$. -/
theorem _root_.IsSymmetricUniformity.subspace {𝒰 : Set (Set (X × X))}
    (h𝒰 : IsSymmetricUniformity 𝒰) (S : Set X) :
    IsSymmetricUniformity (subspacePreUniformity S 𝒰) :=
  h𝒰.comap (Subtype.val : S → X)

/-- The subtype inclusion $\iota_S : S \to X$ is uniformly continuous from the subspace structure
on $S$ to $\mathcal{U}$. -/
theorem isEntourageUniformContinuous_subtypeVal (S : Set X) (𝒰 : Set (Set (X × X))) :
    IsEntourageUniformContinuous (subspacePreUniformity S 𝒰) 𝒰 (Subtype.val : S → X) :=
  isEntourageUniformContinuous_comapPreUniformity (Subtype.val : S → X) 𝒰

end QuasiUniformity

end ComapAndSubspaceStructures

section IntersectionsJoinsAndProducts

namespace QuasiUniformity

universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- The binary join $\mathcal{U} \vee \mathcal{V} = \{W \subseteq X \times X \mid \exists U \in
\mathcal{U},\ \exists V \in \mathcal{V},\ U \cap V \subseteq W\}$ of two families of relations on
$X$. -/
def supPreUniformity (𝒰 𝒱 : Set (Set (X × X))) : Set (Set (X × X)) :=
  {W : Set (X × X) | ∃ U ∈ 𝒰, ∃ V ∈ 𝒱, U ∩ V ⊆ W}

/-- Definitional unfolding of `supPreUniformity`. -/
lemma supPreUniformity_def (𝒰 𝒱 : Set (Set (X × X))) :
    supPreUniformity 𝒰 𝒱 = {W : Set (X × X) | ∃ U ∈ 𝒰, ∃ V ∈ 𝒱, U ∩ V ⊆ W} := rfl

/-- Membership of a relation $W \subseteq X \times X$ in `supPreUniformity 𝒰 𝒱`. -/
@[grind =]
lemma mem_supPreUniformity {𝒰 𝒱 : Set (Set (X × X))} {W : Set (X × X)} :
    W ∈ supPreUniformity 𝒰 𝒱 ↔ ∃ U ∈ 𝒰, ∃ V ∈ 𝒱, U ∩ V ⊆ W := Iff.rfl

/-- The product relation $U \boxtimes V = \{((x_1, y_1), (x_2, y_2)) \mid (x_1, x_2) \in U \wedge
(y_1, y_2) \in V\}$ on $X \times Y$ associated to relations $U \subseteq X \times X$ and
$V \subseteq Y \times Y$. -/
def prodEntourage (U : Set (X × X)) (V : Set (Y × Y)) : Set ((X × Y) × (X × Y)) :=
  {p : (X × Y) × (X × Y) | (p.1.1, p.2.1) ∈ U ∧ (p.1.2, p.2.2) ∈ V}

/-- Definitional unfolding of `prodEntourage`. -/
lemma prodEntourage_def (U : Set (X × X)) (V : Set (Y × Y)) :
    prodEntourage U V = {p : (X × Y) × (X × Y) | (p.1.1, p.2.1) ∈ U ∧ (p.1.2, p.2.2) ∈ V} := rfl

/-- Coordinatewise membership characterization for `prodEntourage U V`. -/
@[simp, grind =]
lemma mem_prodEntourage {U : Set (X × X)} {V : Set (Y × Y)} {p : (X × Y) × (X × Y)} :
    p ∈ prodEntourage U V ↔ (p.1.1, p.2.1) ∈ U ∧ (p.1.2, p.2.2) ∈ V := Iff.rfl

/-- The binary product $\mathcal{U} \times_{\mathrm{unif}} \mathcal{V} = \{W \subseteq (X \times Y)
\times (X \times Y) \mid \exists U \in \mathcal{U},\ \exists V \in \mathcal{V},\ U \boxtimes V
\subseteq W\}$ of two families of relations on $X$ and $Y$. -/
def prodPreUniformity (𝒰 : Set (Set (X × X))) (𝒱 : Set (Set (Y × Y))) :
    Set (Set ((X × Y) × (X × Y))) :=
  {W : Set ((X × Y) × (X × Y)) | ∃ U ∈ 𝒰, ∃ V ∈ 𝒱, prodEntourage U V ⊆ W}

/-- Definitional unfolding of `prodPreUniformity`. -/
lemma prodPreUniformity_def (𝒰 : Set (Set (X × X))) (𝒱 : Set (Set (Y × Y))) :
    prodPreUniformity 𝒰 𝒱 =
      {W : Set ((X × Y) × (X × Y)) | ∃ U ∈ 𝒰, ∃ V ∈ 𝒱, prodEntourage U V ⊆ W} := rfl

/-- Membership of a relation $W$ on $X \times Y$ in `prodPreUniformity 𝒰 𝒱`. -/
@[grind =]
lemma mem_prodPreUniformity {𝒰 : Set (Set (X × X))} {𝒱 : Set (Set (Y × Y))}
    {W : Set ((X × Y) × (X × Y))} :
    W ∈ prodPreUniformity 𝒰 𝒱 ↔ ∃ U ∈ 𝒰, ∃ V ∈ 𝒱, prodEntourage U V ⊆ W := Iff.rfl

/-- Monotonicity of `prodEntourage` in both relation arguments. -/
lemma prodEntourage_mono {U₁ U₂ : Set (X × X)} {V₁ V₂ : Set (Y × Y)}
    (hU : U₁ ⊆ U₂) (hV : V₁ ⊆ V₂) : prodEntourage U₁ V₁ ⊆ prodEntourage U₂ V₂ :=
  fun _ ⟨hp₁, hp₂⟩ ↦ ⟨hU hp₁, hV hp₂⟩

/-- The binary intersection $\mathcal{U} \cap \mathcal{V}$ of two pre-uniformities on $X$ is a
pre-uniformity on $X$. -/
theorem _root_.IsPreUniformity.inter {𝒰 𝒱 : Set (Set (X × X))}
    (h𝒰 : IsPreUniformity 𝒰) (h𝒱 : IsPreUniformity 𝒱) : IsPreUniformity (𝒰 ∩ 𝒱) :=
  isPreUniformity_iff.mpr ⟨⟨h𝒰.univ_mem, h𝒱.univ_mem⟩,
    fun _ hU ↦ h𝒰.isEntourage hU.1,
    fun _ hU _ hV ↦ ⟨h𝒰.inter_mem hU.1 hV.1, h𝒱.inter_mem hU.2 hV.2⟩,
    fun _ hU _ hUV ↦ ⟨h𝒰.mem_of_superset hU.1 hUV, h𝒱.mem_of_superset hU.2 hUV⟩⟩

/-- The binary join $\mathcal{U} \vee \mathcal{V}$ of two pre-uniformities on $X$ is a
pre-uniformity on $X$. -/
theorem _root_.IsPreUniformity.sup {𝒰 𝒱 : Set (Set (X × X))}
    (h𝒰 : IsPreUniformity 𝒰) (h𝒱 : IsPreUniformity 𝒱) :
    IsPreUniformity (supPreUniformity 𝒰 𝒱) := by
  refine isPreUniformity_iff.mpr
    ⟨⟨Set.univ, h𝒰.univ_mem, Set.univ, h𝒱.univ_mem, Set.subset_univ _⟩, ?_, ?_, ?_⟩
  · rintro W ⟨U, hU, V, hV, hUVW⟩
    exact ((h𝒰.isEntourage hU).inter (h𝒱.isEntourage hV)).mono hUVW
  · rintro W₁ ⟨U₁, hU₁, V₁, hV₁, h₁⟩ W₂ ⟨U₂, hU₂, V₂, hV₂, h₂⟩
    refine ⟨U₁ ∩ U₂, h𝒰.inter_mem hU₁ hU₂, V₁ ∩ V₂, h𝒱.inter_mem hV₁ hV₂, ?_⟩
    rintro p ⟨⟨hpU₁, hpU₂⟩, ⟨hpV₁, hpV₂⟩⟩
    exact ⟨h₁ ⟨hpU₁, hpV₁⟩, h₂ ⟨hpU₂, hpV₂⟩⟩
  · rintro W₁ ⟨U, hU, V, hV, hUVW₁⟩ W₂ hW₁₂
    exact ⟨U, hU, V, hV, Set.Subset.trans hUVW₁ hW₁₂⟩

/-- The binary join $\mathcal{U} \vee \mathcal{V}$ of two quasi-uniformities on $X$ is a
quasi-uniformity on $X$. -/
theorem _root_.IsQuasiUniformity.sup {𝒰 𝒱 : Set (Set (X × X))}
    (h𝒰 : IsQuasiUniformity 𝒰) (h𝒱 : IsQuasiUniformity 𝒱) :
    IsQuasiUniformity (supPreUniformity 𝒰 𝒱) := by
  refine isQuasiUniformity_iff.mpr ⟨h𝒰.isPreUniformity.sup h𝒱.isPreUniformity, ?_⟩
  rintro W ⟨U, hU, V, hV, hUVW⟩
  rcases h𝒰.exists_comp_subset hU with ⟨U', hU', hU'U⟩
  rcases h𝒱.exists_comp_subset hV with ⟨V', hV', hV'V⟩
  refine ⟨U' ∩ V', ⟨U', hU', V', hV', Set.Subset.rfl⟩, ?_⟩
  rintro ⟨x, z⟩ hp
  rcases mem_entourageComp.mp hp with ⟨y, ⟨hxyU, hxyV⟩, ⟨hyzU, hyzV⟩⟩
  exact hUVW ⟨hU'U (mem_entourageComp.mpr ⟨y, hxyU, hyzU⟩),
    hV'V (mem_entourageComp.mpr ⟨y, hxyV, hyzV⟩)⟩

/-- The binary join $\mathcal{U} \vee \mathcal{V}$ of two symmetric uniformities on $X$ is a
symmetric uniformity on $X$. -/
theorem _root_.IsSymmetricUniformity.sup {𝒰 𝒱 : Set (Set (X × X))}
    (h𝒰 : IsSymmetricUniformity 𝒰) (h𝒱 : IsSymmetricUniformity 𝒱) :
    IsSymmetricUniformity (supPreUniformity 𝒰 𝒱) := by
  refine isSymmetricUniformity_iff.mpr ⟨h𝒰.isQuasiUniformity.sup h𝒱.isQuasiUniformity, ?_⟩
  rintro W ⟨U, hU, V, hV, hUVW⟩
  rcases h𝒰.exists_symm_subset hU with ⟨U', hU', hU'U⟩
  rcases h𝒱.exists_symm_subset hV with ⟨V', hV', hV'V⟩
  refine ⟨U' ∩ V', ⟨U', hU', V', hV', Set.Subset.rfl⟩, ?_⟩
  intro p hp
  rw [entourageSymm_inter] at hp
  exact hUVW ⟨hU'U hp.1, hV'V hp.2⟩

/-- If $U$ is an entourage on $X$ and $V$ is an entourage on $Y$, then $U \boxtimes V$ is an
entourage on $X \times Y$. -/
theorem _root_.IsEntourage.prod {U : Set (X × X)} {V : Set (Y × Y)}
    (hU : IsEntourage U) (hV : IsEntourage V) : IsEntourage (prodEntourage U V) :=
  isEntourage_of_forall_refl fun ⟨x, y⟩ ↦ ⟨hU.refl x, hV.refl y⟩

/-- Binary intersection distributes coordinatewise over `prodEntourage`. -/
@[simp, grind =]
theorem prodEntourage_inter (U₁ U₂ : Set (X × X)) (V₁ V₂ : Set (Y × Y)) :
    prodEntourage (U₁ ∩ U₂) (V₁ ∩ V₂) = prodEntourage U₁ V₁ ∩ prodEntourage U₂ V₂ := by
  ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
  simp only [mem_prodEntourage, Set.mem_inter_iff]
  tauto

/-- Taking the converse `entourageSymm` commutes with `prodEntourage`. -/
@[simp, grind =]
theorem entourageSymm_prodEntourage (U : Set (X × X)) (V : Set (Y × Y)) :
    entourageSymm (prodEntourage U V) = prodEntourage (entourageSymm U) (entourageSymm V) := by
  ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
  simp

/-- Relational composition `entourageComp` distributes coordinatewise over `prodEntourage`. -/
@[simp, grind =]
theorem entourageComp_prodEntourage (U₁ U₂ : Set (X × X)) (V₁ V₂ : Set (Y × Y)) :
    entourageComp (prodEntourage U₁ V₁) (prodEntourage U₂ V₂) =
      prodEntourage (entourageComp U₁ U₂) (entourageComp V₁ V₂) := by
  ext ⟨⟨x₁, y₁⟩, ⟨x₃, y₃⟩⟩
  simp only [mem_entourageComp, mem_prodEntourage, Prod.exists]
  exact ⟨fun ⟨x₂, y₂, ⟨hx₁₂, hy₁₂⟩, ⟨hx₂₃, hy₂₃⟩⟩ ↦ ⟨⟨x₂, hx₁₂, hx₂₃⟩, ⟨y₂, hy₁₂, hy₂₃⟩⟩,
    fun ⟨⟨x₂, hx₁₂, hx₂₃⟩, ⟨y₂, hy₁₂, hy₂₃⟩⟩ ↦ ⟨x₂, y₂, ⟨hx₁₂, hy₁₂⟩, ⟨hx₂₃, hy₂₃⟩⟩⟩

/-- The product $\mathcal{U} \times_{\mathrm{unif}} \mathcal{V}$ of two pre-uniformities on $X$
and $Y$ is a pre-uniformity on $X \times Y$. -/
theorem _root_.IsPreUniformity.prod {𝒰 : Set (Set (X × X))} {𝒱 : Set (Set (Y × Y))}
    (h𝒰 : IsPreUniformity 𝒰) (h𝒱 : IsPreUniformity 𝒱) :
    IsPreUniformity (prodPreUniformity 𝒰 𝒱) := by
  refine isPreUniformity_iff.mpr
    ⟨⟨Set.univ, h𝒰.univ_mem, Set.univ, h𝒱.univ_mem, Set.subset_univ _⟩, ?_, ?_, ?_⟩
  · rintro W ⟨U, hU, V, hV, hUVW⟩
    exact ((h𝒰.isEntourage hU).prod (h𝒱.isEntourage hV)).mono hUVW
  · rintro W₁ ⟨U₁, hU₁, V₁, hV₁, h₁⟩ W₂ ⟨U₂, hU₂, V₂, hV₂, h₂⟩
    refine ⟨U₁ ∩ U₂, h𝒰.inter_mem hU₁ hU₂, V₁ ∩ V₂, h𝒱.inter_mem hV₁ hV₂, ?_⟩
    rw [prodEntourage_inter]
    exact Set.inter_subset_inter h₁ h₂
  · rintro W₁ ⟨U, hU, V, hV, hUVW₁⟩ W₂ hW₁₂
    exact ⟨U, hU, V, hV, Set.Subset.trans hUVW₁ hW₁₂⟩

/-- The product $\mathcal{U} \times_{\mathrm{unif}} \mathcal{V}$ of two quasi-uniformities on $X$
and $Y$ is a quasi-uniformity on $X \times Y$. -/
theorem _root_.IsQuasiUniformity.prod {𝒰 : Set (Set (X × X))} {𝒱 : Set (Set (Y × Y))}
    (h𝒰 : IsQuasiUniformity 𝒰) (h𝒱 : IsQuasiUniformity 𝒱) :
    IsQuasiUniformity (prodPreUniformity 𝒰 𝒱) := by
  refine isQuasiUniformity_iff.mpr ⟨h𝒰.isPreUniformity.prod h𝒱.isPreUniformity, ?_⟩
  rintro W ⟨U, hU, V, hV, hUVW⟩
  rcases h𝒰.exists_comp_subset hU with ⟨U', hU', hU'U⟩
  rcases h𝒱.exists_comp_subset hV with ⟨V', hV', hV'V⟩
  refine ⟨prodEntourage U' V', ⟨U', hU', V', hV', Set.Subset.rfl⟩, ?_⟩
  rw [entourageComp_prodEntourage]
  exact Set.Subset.trans (prodEntourage_mono hU'U hV'V) hUVW

/-- The product $\mathcal{U} \times_{\mathrm{unif}} \mathcal{V}$ of two symmetric uniformities on
$X$ and $Y$ is a symmetric uniformity on $X \times Y$. -/
theorem _root_.IsSymmetricUniformity.prod {𝒰 : Set (Set (X × X))} {𝒱 : Set (Set (Y × Y))}
    (h𝒰 : IsSymmetricUniformity 𝒰) (h𝒱 : IsSymmetricUniformity 𝒱) :
    IsSymmetricUniformity (prodPreUniformity 𝒰 𝒱) := by
  refine isSymmetricUniformity_iff.mpr ⟨h𝒰.isQuasiUniformity.prod h𝒱.isQuasiUniformity, ?_⟩
  rintro W ⟨U, hU, V, hV, hUVW⟩
  rcases h𝒰.exists_symm_subset hU with ⟨U', hU', hU'U⟩
  rcases h𝒱.exists_symm_subset hV with ⟨V', hV', hV'V⟩
  refine ⟨prodEntourage U' V', ⟨U', hU', V', hV', Set.Subset.rfl⟩, ?_⟩
  rw [entourageSymm_prodEntourage]
  exact Set.Subset.trans (prodEntourage_mono hU'U hV'V) hUVW

/-- The first projection $\pi_1 : X \times Y \to X$ is uniformly continuous from the product
family $\mathcal{U} \times_{\mathrm{unif}} \mathcal{V}$ to $\mathcal{U}$ whenever $\mathcal{V}$ is
a pre-uniformity on $Y$. -/
theorem isEntourageUniformContinuous_fst (𝒰 : Set (Set (X × X))) {𝒱 : Set (Set (Y × Y))}
    (h𝒱 : IsPreUniformity 𝒱) :
    IsEntourageUniformContinuous (prodPreUniformity 𝒰 𝒱) 𝒰 (Prod.fst : X × Y → X) :=
  isEntourageUniformContinuous_iff.mpr fun U hU ↦
    ⟨U, hU, Set.univ, h𝒱.univ_mem, fun _ hp ↦ mem_entouragePreimage.mpr hp.1⟩

/-- The second projection $\pi_2 : X \times Y \to Y$ is uniformly continuous from the product
family $\mathcal{U} \times_{\mathrm{unif}} \mathcal{V}$ to $\mathcal{V}$ whenever $\mathcal{U}$ is
a pre-uniformity on $X$. -/
theorem isEntourageUniformContinuous_snd {𝒰 : Set (Set (X × X))} (h𝒰 : IsPreUniformity 𝒰)
    (𝒱 : Set (Set (Y × Y))) :
    IsEntourageUniformContinuous (prodPreUniformity 𝒰 𝒱) 𝒱 (Prod.snd : X × Y → Y) :=
  isEntourageUniformContinuous_iff.mpr fun V hV ↦
    ⟨Set.univ, h𝒰.univ_mem, V, hV, fun _ hp ↦ mem_entouragePreimage.mpr hp.2⟩

/-- Universal property of the binary product pre-uniformity: a paired map $(f, g) : Z \to X \times
Y$ from a pre-uniformity $\mathcal{W}$ on $Z$ into $\mathcal{U} \times_{\mathrm{unif}} \mathcal{V}$
is uniformly continuous if and only if both $f$ and $g$ are uniformly continuous. -/
theorem isEntourageUniformContinuous_prodMk_iff {𝒰 : Set (Set (X × X))}
    {𝒱 : Set (Set (Y × Y))} {𝒲 : Set (Set (Z × Z))}
    (h𝒰 : IsPreUniformity 𝒰) (h𝒱 : IsPreUniformity 𝒱) (h𝒲 : IsPreUniformity 𝒲)
    {f : Z → X} {g : Z → Y} :
    IsEntourageUniformContinuous 𝒲 (prodPreUniformity 𝒰 𝒱) (fun z ↦ (f z, g z)) ↔
      IsEntourageUniformContinuous 𝒲 𝒰 f ∧ IsEntourageUniformContinuous 𝒲 𝒱 g := by
  constructor
  · intro hfg
    exact ⟨(isEntourageUniformContinuous_fst 𝒰 h𝒱).comp hfg,
      (isEntourageUniformContinuous_snd h𝒰 𝒱).comp hfg⟩
  · rintro ⟨hf, hg⟩
    refine isEntourageUniformContinuous_iff.mpr ?_
    rintro W ⟨U, hU, V, hV, hUVW⟩
    refine h𝒲.mem_of_superset (h𝒲.inter_mem
      (isEntourageUniformContinuous_iff.mp hf U hU)
      (isEntourageUniformContinuous_iff.mp hg V hV)) ?_
    rintro ⟨z₁, z₂⟩ ⟨hzU, hzV⟩
    exact mem_entouragePreimage.mpr
      (hUVW ⟨mem_entouragePreimage.mp hzU, mem_entouragePreimage.mp hzV⟩)

end QuasiUniformity

end IntersectionsJoinsAndProducts

section InducedTopologies

namespace QuasiUniformity

universe u v

variable {X : Type u} {Y : Type v}

/-- The topology $\tau(\mathcal{U})$ on $X$ induced by a pre-uniformity $\mathcal{U}$, in which a
subset $W \subseteq X$ is open if and only if for every $x \in W$ there exists $U \in \mathcal{U}$
such that $B(x; U) \subseteq W$. -/
@[instance_reducible]
def inducedTopology {𝒰 : Set (Set (X × X))} (h𝒰 : IsPreUniformity 𝒰) :
    TopologicalSpace X where
  IsOpen W := ∀ x ∈ W, ∃ U ∈ 𝒰, entouragePointBall U x ⊆ W
  isOpen_univ := fun _ _ ↦ ⟨Set.univ, h𝒰.univ_mem, Set.subset_univ _⟩
  isOpen_inter := by
    intro W₁ W₂ hW₁ hW₂ x ⟨hx₁, hx₂⟩
    rcases hW₁ x hx₁ with ⟨U₁, hU₁, hU₁W₁⟩
    rcases hW₂ x hx₂ with ⟨U₂, hU₂, hU₂W₂⟩
    refine ⟨U₁ ∩ U₂, h𝒰.inter_mem hU₁ hU₂, ?_⟩
    rw [entouragePointBall_inter]
    exact Set.inter_subset_inter hU₁W₁ hU₂W₂
  isOpen_sUnion := by
    intro S hS x ⟨W, hWS, hxW⟩
    rcases hS W hWS x hxW with ⟨U, hU, hUW⟩
    exact ⟨U, hU, Set.Subset.trans hUW (Set.subset_sUnion_of_mem hWS)⟩

/-- Characterization of open sets in the topology $\tau(\mathcal{U})$ induced by a pre-uniformity
$\mathcal{U}$ on $X$. -/
theorem isOpen_inducedTopology_iff {𝒰 : Set (Set (X × X))} (h𝒰 : IsPreUniformity 𝒰)
    {W : Set X} :
    @IsOpen X (inducedTopology h𝒰) W ↔ ∀ x ∈ W, ∃ U ∈ 𝒰, entouragePointBall U x ⊆ W := Iff.rfl

/-- For a quasi-uniformity $\mathcal{U}$ on $X$, every point $x \in X$ and entourage
$U \in \mathcal{U}$ satisfies $x \in \mathrm{int}_{\tau(\mathcal{U})}(B(x; U))$. -/
theorem _root_.IsQuasiUniformity.mem_interior_entouragePointBall_inducedTopology
    {𝒰 : Set (Set (X × X))} (h𝒰 : IsQuasiUniformity 𝒰) (x : X) {U : Set (X × X)} (hU : U ∈ 𝒰) :
    x ∈ @interior X (inducedTopology h𝒰.isPreUniformity) (entouragePointBall U x) := by
  let : TopologicalSpace X := inducedTopology h𝒰.isPreUniformity
  rw [mem_interior]
  refine ⟨{y : X | ∃ V ∈ 𝒰, entouragePointBall V y ⊆ entouragePointBall U x}, ?_, ?_, ?_⟩
  · intro y ⟨V, hV, hyV⟩
    exact hyV (self_mem_entouragePointBall (h𝒰.isPreUniformity.isEntourage hV) y)
  · intro y ⟨V, hV, hyV⟩
    rcases h𝒰.exists_comp_subset hV with ⟨W, hW, hWV⟩
    refine ⟨W, hW, fun z hzW ↦ ⟨W, hW, fun w hwW ↦ hyV ?_⟩⟩
    exact mem_entouragePointBall.mpr
      (hWV (mem_entourageComp.mpr ⟨z, mem_entouragePointBall.mp hzW,
        mem_entouragePointBall.mp hwW⟩))
  · exact ⟨U, hU, Set.Subset.rfl⟩

/-- For a quasi-uniformity $\mathcal{U}$ on $X$, the point balls $\{B(x; U) \mid U \in
\mathcal{U}\}$ form a neighborhood base at $x$ in $\tau(\mathcal{U})$: a subset $N \subseteq X$ is
a $\tau(\mathcal{U})$-neighborhood of $x$ if and only if $B(x; U) \subseteq N$ for some
$U \in \mathcal{U}$. -/
theorem _root_.IsQuasiUniformity.mem_nhds_inducedTopology_iff {𝒰 : Set (Set (X × X))}
    (h𝒰 : IsQuasiUniformity 𝒰) {x : X} {N : Set X} :
    N ∈ @nhds X (inducedTopology h𝒰.isPreUniformity) x ↔
      ∃ U ∈ 𝒰, entouragePointBall U x ⊆ N := by
  let : TopologicalSpace X := inducedTopology h𝒰.isPreUniformity
  rw [mem_nhds_iff]
  constructor
  · rintro ⟨W, hWN, hWopen, hxW⟩
    rcases hWopen x hxW with ⟨U, hU, hUW⟩
    exact ⟨U, hU, Set.Subset.trans hUW hWN⟩
  · rintro ⟨U, hU, hUN⟩
    exact ⟨interior (entouragePointBall U x),
      Set.Subset.trans interior_subset hUN,
      isOpen_interior,
      h𝒰.mem_interior_entouragePointBall_inducedTopology x hU⟩

/-- Every uniformly continuous map $f : (X, \mathcal{U}) \to (Y, \mathcal{V})$ between
pre-uniformities is continuous with respect to the induced topologies $\tau(\mathcal{U})$ and
$\tau(\mathcal{V})$. -/
theorem _root_.IsEntourageUniformContinuous.continuous_inducedTopology
    {𝒰 : Set (Set (X × X))} {𝒱 : Set (Set (Y × Y))}
    (h𝒰 : IsPreUniformity 𝒰) (h𝒱 : IsPreUniformity 𝒱) {f : X → Y}
    (hf : IsEntourageUniformContinuous 𝒰 𝒱 f) :
    @Continuous X Y (inducedTopology h𝒰) (inducedTopology h𝒱) f := by
  let : TopologicalSpace X := inducedTopology h𝒰
  let : TopologicalSpace Y := inducedTopology h𝒱
  rw [continuous_def]
  intro W hW x hx
  rcases hW (f x) hx with ⟨V, hV, hVW⟩
  refine ⟨entouragePreimage f V, isEntourageUniformContinuous_iff.mp hf V hV, ?_⟩
  intro x' hx'
  exact hVW (mem_entouragePointBall.mpr (mem_entouragePreimage.mp (mem_entouragePointBall.mp hx')))

/-- The topology induced by the discrete uniformity $\mathcal{U}_{\mathrm{disc}}(X)$ on $X$ is the
discrete topology $\bot$. -/
@[simp, grind =]
theorem inducedTopology_discreteUniformity (X : Type u) :
    inducedTopology (isPreUniformity_discreteUniformity X) = ⊥ := by
  ext W
  rw [isOpen_inducedTopology_iff]
  refine iff_of_true (fun x hx ↦ ?_) trivial
  refine ⟨Set.diagonal X, isEntourage_diagonal, ?_⟩
  rw [entouragePointBall_diagonal, Set.singleton_subset_iff]
  exact hx

/-- The topology induced by the indiscrete uniformity $\mathcal{U}_{\mathrm{indisc}}(X)$ on $X$ is
the indiscrete topology $\top$. -/
@[simp, grind =]
theorem inducedTopology_indiscreteUniformity (X : Type u) :
    inducedTopology (isPreUniformity_indiscreteUniformity X) = ⊤ := by
  ext W
  rw [isOpen_inducedTopology_iff, TopologicalSpace.isOpen_top_iff]
  constructor
  · intro hW
    by_cases hne : W.Nonempty
    · right
      rcases hne with ⟨x, hx⟩
      rcases hW x hx with ⟨U, hU, hUW⟩
      rw [mem_indiscreteUniformity.mp hU, entouragePointBall_univ] at hUW
      exact Set.eq_univ_of_univ_subset hUW
    · left
      exact Set.not_nonempty_iff_eq_empty.mp hne
  · rintro (rfl | rfl)
    · exact fun _ hx ↦ False.elim hx
    · exact fun _ _ ↦ ⟨Set.univ, Set.mem_singleton _, Set.subset_univ _⟩

/-- For any classical uniform space $X$, the topology `inducedTopology` induced by its entourage
filter `(uniformity X).sets` coincides with `UniformSpace.toTopologicalSpace`. -/
@[simp, grind =]
theorem inducedTopology_uniformity (X : Type u) [u : UniformSpace X] :
    inducedTopology (isPreUniformity_uniformity X) = u.toTopologicalSpace := by
  ext W
  rw [isOpen_inducedTopology_iff, isOpen_uniformity]
  refine forall₂_congr fun x _ ↦ ?_
  constructor
  · rintro ⟨U, hU, hUW⟩
    refine Filter.mem_of_superset hU ?_
    rintro ⟨x₁, x₂⟩ hx₁₂ rfl
    exact hUW (mem_entouragePointBall.mpr hx₁₂)
  · intro hU
    exact ⟨{p : X × X | p.1 = x → p.2 ∈ W}, hU, fun y hy ↦ (mem_entouragePointBall.mp hy) rfl⟩

end QuasiUniformity

end InducedTopologies

section NonVacuityAndSeparation

namespace QuasiUniformity

/-- On any nontrivial type $X$, the indiscrete uniformity is strictly smaller than the discrete
uniformity. -/
theorem indiscreteUniformity_ne_discreteUniformity (X : Type*) [Nontrivial X] :
    indiscreteUniformity X ≠ discreteUniformity X := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hdiag : Set.diagonal X ∈ indiscreteUniformity X := by
    rw [h, mem_discreteUniformity]
    exact isEntourage_diagonal
  have huniv : Set.diagonal X = Set.univ := mem_indiscreteUniformity.mp hdiag
  have hmem : (x, y) ∈ Set.diagonal X := huniv ▸ Set.mem_univ (x, y)
  exact hxy (Set.mem_diagonal_iff.mp hmem)

/-- The binary product of the standard metric uniformity on $\mathbb{R}$ with itself is a symmetric
uniformity on $\mathbb{R} \times \mathbb{R}$. -/
theorem isSymmetricUniformity_prodPreUniformity_real :
    IsSymmetricUniformity (prodPreUniformity (uniformity ℝ).sets (uniformity ℝ).sets) :=
  (isSymmetricUniformity_uniformity ℝ).prod (isSymmetricUniformity_uniformity ℝ)

/-- In the topology induced by the asymmetric upper-order quasi-uniformity on $\mathbb{R}$, the
upper ray $[0, \infty)$ is open. -/
theorem isOpen_Ici_inducedTopology_leFilter_real :
    @IsOpen ℝ (inducedTopology isQuasiUniformity_leFilter_real.isPreUniformity)
      (Set.Ici (0 : ℝ)) := by
  rw [isOpen_inducedTopology_iff]
  intro x hx
  refine ⟨{p : ℝ × ℝ | p.1 ≤ p.2}, fun _ _ hle ↦ hle, fun y hy ↦ ?_⟩
  exact le_trans hx (mem_entouragePointBall.mp hy)

/-- In the topology induced by the asymmetric upper-order quasi-uniformity on $\mathbb{R}$, the
lower ray $(-\infty, 0]$ is not open. -/
theorem not_isOpen_Iic_inducedTopology_leFilter_real :
    ¬ @IsOpen ℝ (inducedTopology isQuasiUniformity_leFilter_real.isPreUniformity)
        (Set.Iic (0 : ℝ)) := by
  rw [isOpen_inducedTopology_iff]
  intro h
  rcases h 0 le_rfl with ⟨U, hU, hU0⟩
  have h1 : (1 : ℝ) ∈ Set.Iic (0 : ℝ) :=
    hU0 (mem_entouragePointBall.mpr (hU 0 1 zero_le_one))
  have h1' : (1 : ℝ) ≤ 0 := h1
  norm_num at h1'

end QuasiUniformity

end NonVacuityAndSeparation
