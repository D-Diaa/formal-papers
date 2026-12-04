module

public import PaperLib.Topology.UniformSpace.Pervin
public import Mathlib.Algebra.Notation.Indicator

/-!
# Neighborhood Assignments, Universal Pre-Uniformities, and Universal Quasi-Uniformities

This module formalizes neighborhood assignments (`QuasiUniformity.IsNeighborhoodAssignment`),
topologically compatible pre-uniformities, quasi-uniformities, and symmetric uniformities
(`QuasiUniformity.IsCompatiblePreUniformity`, `QuasiUniformity.IsCompatibleQuasiUniformity`,
`QuasiUniformity.IsCompatibleUniformity`), the universal pre-uniformity
(`QuasiUniformity.universalPreUniformity`), the directed $3$-cycle counterexample
(`QuasiUniformity.fin3CyclePreUniformity`) showing the necessity of the triangle axiom for
inclusion into $p\mathcal{U}_X$, the least-upper-bound property of binary joins
(`QuasiUniformity.supPreUniformity`), and the universal quasi-uniformity
(`QuasiUniformity.universalQuasiUniformity`).

## Main declarations

- `QuasiUniformity.nhdsAssignmentEntourage`, `QuasiUniformity.IsNeighborhoodAssignment`,
  `QuasiUniformity.IsCompatiblePreUniformity`, `QuasiUniformity.IsCompatibleQuasiUniformity`,
  `QuasiUniformity.IsCompatibleUniformity`: neighborhood assignments, associated relations, and
  topological compatibility predicates.
- `QuasiUniformity.universalPreUniformity`, `QuasiUniformity.fin3CycleEntourage`,
  `QuasiUniformity.fin3CyclePreUniformity`: the universal pre-uniformity $p\mathcal{U}_X$ and a
  compatible pre-uniformity on `Fin 3` with the indiscrete topology not contained in
  $p\mathcal{U}_{\mathrm{Fin}\;3}$.
- `QuasiUniformity.subset_supPreUniformity_left`, `QuasiUniformity.subset_supPreUniformity_right`,
  `QuasiUniformity.supPreUniformity_subset`: least-upper-bound properties of binary joins.
- `QuasiUniformity.universalQuasiUniformity`,
  `QuasiUniformity.isCompatibleQuasiUniformity_universalQuasiUniformity`,
  `QuasiUniformity.IsCompatibleQuasiUniformity.subset_universalQuasiUniformity`: the universal
  quasi-uniformity $q\mathcal{U}_X$, its compatibility with the ambient topology, and its
  maximality among compatible quasi-uniformities.
-/

@[expose] public section

section AssociatedRelationAndMonotonicity

namespace QuasiUniformity

variable {X : Type*}

/-- Given a family $W : X \to \mathrm{Set}\;X$, the associated relation
$U_W = \{(x, y) \in X \times X \mid y \in W(x)\}$ whose point ball at $x$ is $W(x)$. -/
def nhdsAssignmentEntourage (W : X → Set X) : Set (X × X) :=
  {p : X × X | p.2 ∈ W p.1}

/-- Definitional unfolding of `nhdsAssignmentEntourage`. -/
lemma nhdsAssignmentEntourage_def (W : X → Set X) :
    nhdsAssignmentEntourage W = {p : X × X | p.2 ∈ W p.1} := rfl

/-- Membership in `nhdsAssignmentEntourage W`: $(x, y) \in U_W \iff y \in W(x)$. -/
@[simp, grind =]
lemma mem_nhdsAssignmentEntourage {W : X → Set X} {p : X × X} :
    p ∈ nhdsAssignmentEntourage W ↔ p.2 ∈ W p.1 := Iff.rfl

/-- The point ball of `nhdsAssignmentEntourage W` at $x$ is $W(x)$. -/
@[simp, grind =]
lemma entouragePointBall_nhdsAssignmentEntourage (W : X → Set X) (x : X) :
    entouragePointBall (nhdsAssignmentEntourage W) x = W x := rfl

/-- If $\mathcal{U} \subseteq \mathcal{V}$ are pre-uniformities on $X$, every set open in the
topology induced by $\mathcal{U}$ is open in the topology induced by $\mathcal{V}$. -/
theorem isOpen_inducedTopology_mono {𝒰 𝒱 : Set (Set (X × X))}
    (h𝒰 : IsPreUniformity 𝒰) (h𝒱 : IsPreUniformity 𝒱) (hUV : 𝒰 ⊆ 𝒱) {O : Set X}
    (hO : @IsOpen X (inducedTopology h𝒰) O) :
    @IsOpen X (inducedTopology h𝒱) O := by
  rw [isOpen_inducedTopology_iff h𝒰] at hO
  rw [isOpen_inducedTopology_iff h𝒱]
  intro x hx
  rcases hO x hx with ⟨U, hU, hUO⟩
  exact ⟨U, hUV hU, hUO⟩

/-- If $\mathcal{V}$ contains $X \times X$, then
$\mathcal{U} \subseteq \mathcal{U} \vee \mathcal{V}$. -/
theorem subset_supPreUniformity_left {𝒰 𝒱 : Set (Set (X × X))} (h𝒱 : Set.univ ∈ 𝒱) :
    𝒰 ⊆ supPreUniformity 𝒰 𝒱 :=
  fun U hU ↦ mem_supPreUniformity.mpr
    ⟨U, hU, Set.univ, h𝒱, by simp only [Set.inter_univ, Set.Subset.rfl]⟩

/-- If $\mathcal{U}$ contains $X \times X$, then
$\mathcal{V} \subseteq \mathcal{U} \vee \mathcal{V}$. -/
theorem subset_supPreUniformity_right {𝒰 𝒱 : Set (Set (X × X))} (h𝒰 : Set.univ ∈ 𝒰) :
    𝒱 ⊆ supPreUniformity 𝒰 𝒱 :=
  fun V hV ↦ mem_supPreUniformity.mpr
    ⟨Set.univ, h𝒰, V, hV, by simp only [Set.univ_inter, Set.Subset.rfl]⟩

/-- If $\mathcal{W}$ is a pre-uniformity containing both $\mathcal{U}$ and $\mathcal{V}$, then
$\mathcal{U} \vee \mathcal{V} \subseteq \mathcal{W}$. -/
theorem supPreUniformity_subset {𝒰 𝒱 𝒲 : Set (Set (X × X))} (h𝒲 : IsPreUniformity 𝒲)
    (h𝒰 : 𝒰 ⊆ 𝒲) (h𝒱 : 𝒱 ⊆ 𝒲) :
    supPreUniformity 𝒰 𝒱 ⊆ 𝒲 := by
  rintro W hW
  rcases mem_supPreUniformity.mp hW with ⟨U, hU, V, hV, hUVW⟩
  exact h𝒲.mem_of_superset (h𝒲.inter_mem (h𝒰 hU) (h𝒱 hV)) hUVW

end QuasiUniformity

end AssociatedRelationAndMonotonicity

section NeighborhoodAssignments

namespace QuasiUniformity

variable {X : Type*} [TopologicalSpace X]

/-- A binary relation $U \subseteq X \times X$ is a *neighborhood assignment* on a topological
space $X$ if for every $x \in X$ the point ball $B(x; U)$ belongs to $\mathcal{N}(x)$. -/
def IsNeighborhoodAssignment (U : Set (X × X)) : Prop :=
  ∀ x : X, entouragePointBall U x ∈ nhds x

/-- Definitional characterization of `IsNeighborhoodAssignment`. -/
@[grind =]
lemma isNeighborhoodAssignment_iff {U : Set (X × X)} :
    IsNeighborhoodAssignment U ↔ ∀ x : X, entouragePointBall U x ∈ nhds x := Iff.rfl

/-- Every neighborhood assignment on $X$ contains the diagonal $\Delta_X$ and is therefore an
entourage on $X$. -/
theorem IsNeighborhoodAssignment.isEntourage {U : Set (X × X)} (hU : IsNeighborhoodAssignment U) :
    IsEntourage U :=
  isEntourage_of_forall_refl fun x ↦
    mem_entouragePointBall.mp (mem_of_mem_nhds (isNeighborhoodAssignment_iff.mp hU x))

/-- The intersection of two neighborhood assignments is a neighborhood assignment. -/
theorem IsNeighborhoodAssignment.inter {U V : Set (X × X)} (hU : IsNeighborhoodAssignment U)
    (hV : IsNeighborhoodAssignment V) :
    IsNeighborhoodAssignment (U ∩ V) :=
  isNeighborhoodAssignment_iff.mpr fun x ↦ by
    rw [entouragePointBall_inter]
    exact Filter.inter_mem
      (isNeighborhoodAssignment_iff.mp hU x) (isNeighborhoodAssignment_iff.mp hV x)

/-- Any superset of a neighborhood assignment is a neighborhood assignment. -/
theorem IsNeighborhoodAssignment.mono {U V : Set (X × X)} (hU : IsNeighborhoodAssignment U)
    (hUV : U ⊆ V) :
    IsNeighborhoodAssignment V :=
  isNeighborhoodAssignment_iff.mpr fun x ↦
    Filter.mem_of_superset (isNeighborhoodAssignment_iff.mp hU x) (entouragePointBall_mono hUV x)

/-- The universal relation $X \times X$ is a neighborhood assignment on any topological space
$X$. -/
theorem isNeighborhoodAssignment_univ :
    IsNeighborhoodAssignment (Set.univ : Set (X × X)) :=
  isNeighborhoodAssignment_iff.mpr fun x ↦ by
    rw [entouragePointBall_univ]
    exact Filter.univ_mem

/-- On any nonempty topological space $X$, the empty relation $\emptyset$ is not a neighborhood
assignment. -/
theorem not_isNeighborhoodAssignment_empty [Nonempty X] :
    ¬ IsNeighborhoodAssignment (∅ : Set (X × X)) := by
  rcases ‹Nonempty X› with ⟨x⟩
  intro h
  exact Set.notMem_empty (x, x)
    (mem_entouragePointBall.mp (mem_of_mem_nhds (isNeighborhoodAssignment_iff.mp h x)))

/-- For any family $W : X \to \mathrm{Set}\;X$, `nhdsAssignmentEntourage W` is a neighborhood
assignment if and only if $W(x) \in \mathcal{N}(x)$ for every $x \in X$. -/
@[grind =]
theorem isNeighborhoodAssignment_nhdsAssignmentEntourage_iff {W : X → Set X} :
    IsNeighborhoodAssignment (nhdsAssignmentEntourage W) ↔ ∀ x : X, W x ∈ nhds x := Iff.rfl

/-- A family $\mathcal{U} \subseteq \mathcal{P}(X \times X)$ is a *compatible pre-uniformity* on a
topological space $X$ if $\mathcal{U}$ is a pre-uniformity whose induced topology
$\tau(\mathcal{U})$ equals the ambient topology on $X$. -/
def IsCompatiblePreUniformity (𝒰 : Set (Set (X × X))) : Prop :=
  ∃ h𝒰 : IsPreUniformity 𝒰, inducedTopology h𝒰 = ‹TopologicalSpace X›

/-- Definitional characterization of `IsCompatiblePreUniformity`. -/
@[grind =]
lemma isCompatiblePreUniformity_iff {𝒰 : Set (Set (X × X))} :
    IsCompatiblePreUniformity 𝒰 ↔
      ∃ h𝒰 : IsPreUniformity 𝒰, inducedTopology h𝒰 = ‹TopologicalSpace X› := Iff.rfl

/-- A family $\mathcal{U} \subseteq \mathcal{P}(X \times X)$ is a *compatible quasi-uniformity* on
a topological space $X$ if $\mathcal{U}$ is a quasi-uniformity whose induced topology
$\tau(\mathcal{U})$ equals the ambient topology on $X$. -/
def IsCompatibleQuasiUniformity (𝒰 : Set (Set (X × X))) : Prop :=
  ∃ h𝒰 : IsQuasiUniformity 𝒰,
    inducedTopology h𝒰.isPreUniformity = ‹TopologicalSpace X›

/-- Definitional characterization of `IsCompatibleQuasiUniformity`. -/
@[grind =]
lemma isCompatibleQuasiUniformity_iff {𝒰 : Set (Set (X × X))} :
    IsCompatibleQuasiUniformity 𝒰 ↔
      ∃ h𝒰 : IsQuasiUniformity 𝒰,
        inducedTopology h𝒰.isPreUniformity = ‹TopologicalSpace X› := Iff.rfl

/-- Every compatible quasi-uniformity is a compatible pre-uniformity. -/
lemma IsCompatibleQuasiUniformity.isCompatiblePreUniformity {𝒰 : Set (Set (X × X))}
    (h𝒰 : IsCompatibleQuasiUniformity 𝒰) :
    IsCompatiblePreUniformity 𝒰 :=
  ⟨h𝒰.1.isPreUniformity, h𝒰.2⟩

/-- A family $\mathcal{U} \subseteq \mathcal{P}(X \times X)$ is a *compatible symmetric uniformity*
on a topological space $X$ if $\mathcal{U}$ is a symmetric uniformity whose induced topology
$\tau(\mathcal{U})$ equals the ambient topology on $X$. -/
def IsCompatibleUniformity (𝒰 : Set (Set (X × X))) : Prop :=
  ∃ h𝒰 : IsSymmetricUniformity 𝒰,
    inducedTopology h𝒰.isPreUniformity = ‹TopologicalSpace X›

/-- Definitional characterization of `IsCompatibleUniformity`. -/
@[grind =]
lemma isCompatibleUniformity_iff {𝒰 : Set (Set (X × X))} :
    IsCompatibleUniformity 𝒰 ↔
      ∃ h𝒰 : IsSymmetricUniformity 𝒰,
        inducedTopology h𝒰.isPreUniformity = ‹TopologicalSpace X› := Iff.rfl

/-- Every compatible symmetric uniformity is a compatible quasi-uniformity. -/
lemma IsCompatibleUniformity.isCompatibleQuasiUniformity {𝒰 : Set (Set (X × X))}
    (h𝒰 : IsCompatibleUniformity 𝒰) :
    IsCompatibleQuasiUniformity 𝒰 :=
  ⟨h𝒰.1.isQuasiUniformity, h𝒰.2⟩

end QuasiUniformity

end NeighborhoodAssignments

section UniversalPreUniformity

namespace QuasiUniformity

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- The *universal pre-uniformity* $p\mathcal{U}_X$ on a topological space $X$, consisting of all
neighborhood assignments on $X$. -/
def universalPreUniformity : Set (Set (X × X)) :=
  {U : Set (X × X) | IsNeighborhoodAssignment U}

variable (X) in
/-- Definitional unfolding of `universalPreUniformity`. -/
lemma universalPreUniformity_def :
    universalPreUniformity X = {U : Set (X × X) | IsNeighborhoodAssignment U} := rfl

/-- Membership in `universalPreUniformity X`: $U \in p\mathcal{U}_X$ if and only if $U$ is a
neighborhood assignment on $X$. -/
@[simp, grind =]
lemma mem_universalPreUniformity_iff {U : Set (X × X)} :
    U ∈ universalPreUniformity X ↔ IsNeighborhoodAssignment U := Iff.rfl

/-- The universal pre-uniformity $p\mathcal{U}_X$ is a pre-uniformity on $X$. -/
theorem isPreUniformity_universalPreUniformity :
    IsPreUniformity (universalPreUniformity X) :=
  isPreUniformity_iff.mpr ⟨isNeighborhoodAssignment_univ,
    fun _ hU ↦ hU.isEntourage,
    fun _ hU _ hV ↦ hU.inter hV,
    fun _ hU _ hUV ↦ hU.mono hUV⟩

/-- Given a family $W : X \to \mathrm{Set}\;X$ assigning a neighborhood $W(x) \in \mathcal{N}(x)$
to every $x \in X$, the associated relation `nhdsAssignmentEntourage W` belongs to
`universalPreUniformity X`. -/
lemma nhdsAssignmentEntourage_mem_universalPreUniformity {W : X → Set X}
    (hW : ∀ x : X, W x ∈ nhds x) :
    nhdsAssignmentEntourage W ∈ universalPreUniformity X :=
  mem_universalPreUniformity_iff.mpr (isNeighborhoodAssignment_nhdsAssignmentEntourage_iff.mpr hW)

/-- For every pre-uniformity $\mathcal{U} \subseteq p\mathcal{U}_X$ on a topological space $X$,
every set open in $\tau(\mathcal{U})$ is open in the ambient topology of $X$. -/
theorem isOpen_of_isOpen_inducedTopology_of_subset_universalPreUniformity
    {𝒰 : Set (Set (X × X))} (h𝒰 : IsPreUniformity 𝒰) (hsub : 𝒰 ⊆ universalPreUniformity X)
    {W : Set X} (hW : @IsOpen X (inducedTopology h𝒰) W) :
    IsOpen W := by
  rw [isOpen_inducedTopology_iff h𝒰] at hW
  rw [isOpen_iff_mem_nhds]
  intro x hx
  rcases hW x hx with ⟨U, hU, hUW⟩
  exact Filter.mem_of_superset
    (isNeighborhoodAssignment_iff.mp (mem_universalPreUniformity_iff.mp (hsub hU)) x) hUW

/-- The universal pre-uniformity $p\mathcal{U}_X$ generates the ambient topology of $X$. -/
@[simp, grind =]
theorem inducedTopology_universalPreUniformity :
    inducedTopology (isPreUniformity_universalPreUniformity (X := X)) = ‹TopologicalSpace X› := by
  ext W
  rw [isOpen_inducedTopology_iff isPreUniformity_universalPreUniformity]
  constructor
  · intro hW
    rw [isOpen_iff_mem_nhds]
    intro x hx
    rcases hW x hx with ⟨U, hU, hUW⟩
    exact Filter.mem_of_superset
      (isNeighborhoodAssignment_iff.mp (mem_universalPreUniformity_iff.mp hU) x) hUW
  · intro hW x hx
    classical
    let U : Set (X × X) := nhdsAssignmentEntourage (fun y ↦ if y = x then W else Set.univ)
    refine ⟨U, ?_, ?_⟩
    · rw [mem_universalPreUniformity_iff, isNeighborhoodAssignment_nhdsAssignmentEntourage_iff]
      intro y
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, hW.mem_nhds hx]
      · simp only [hyx, ↓reduceIte, Filter.univ_mem]
    · rw [entouragePointBall_nhdsAssignmentEntourage]
      simp only [↓reduceIte, Set.Subset.rfl]

/-- The universal pre-uniformity $p\mathcal{U}_X$ is a compatible pre-uniformity on $X$. -/
theorem isCompatiblePreUniformity_universalPreUniformity :
    IsCompatiblePreUniformity (universalPreUniformity X) :=
  ⟨isPreUniformity_universalPreUniformity, inducedTopology_universalPreUniformity⟩

/-- Every quasi-uniformity $\mathcal{U}$ on $X$ that induces the ambient topology of $X$ is
contained in the universal pre-uniformity $p\mathcal{U}_X$. -/
theorem _root_.IsQuasiUniformity.subset_universalPreUniformity_of_inducedTopology_eq
    {𝒰 : Set (Set (X × X))} (h𝒰 : IsQuasiUniformity 𝒰)
    (htop : inducedTopology h𝒰.isPreUniformity = ‹TopologicalSpace X›) :
    𝒰 ⊆ universalPreUniformity X := by
  intro U hU
  refine mem_universalPreUniformity_iff.mpr (isNeighborhoodAssignment_iff.mpr fun x ↦ ?_)
  have hint := h𝒰.mem_interior_entouragePointBall_inducedTopology x hU
  rw [htop] at hint
  exact mem_interior_iff_mem_nhds.mp hint

/-- Every compatible quasi-uniformity on $X$ is contained in the universal pre-uniformity
$p\mathcal{U}_X$. -/
theorem IsCompatibleQuasiUniformity.subset_universalPreUniformity {𝒰 : Set (Set (X × X))}
    (h𝒰 : IsCompatibleQuasiUniformity 𝒰) :
    𝒰 ⊆ universalPreUniformity X :=
  h𝒰.1.subset_universalPreUniformity_of_inducedTopology_eq h𝒰.2

/-- The universal pre-uniformity $p\mathcal{U}_X$ equals the union of all compatible
pre-uniformities on $X$ whose entourages are neighborhood assignments. -/
theorem universalPreUniformity_eq_sUnion_compatible :
    universalPreUniformity X =
      ⋃₀ {𝒰 : Set (Set (X × X)) |
        IsCompatiblePreUniformity 𝒰 ∧ 𝒰 ⊆ universalPreUniformity X} := by
  apply Set.Subset.antisymm
  · intro U hU
    exact Set.mem_sUnion.mpr
      ⟨universalPreUniformity X,
        ⟨isCompatiblePreUniformity_universalPreUniformity, Set.Subset.rfl⟩, hU⟩
  · rintro U ⟨𝒰, ⟨_, hsub⟩, hU⟩
    exact hsub hU

end QuasiUniformity

end UniversalPreUniformity

section Fin3Counterexample

namespace QuasiUniformity

/-- The directed $3$-cycle relation $\{(x, y) \in \mathrm{Fin}\;3 \times \mathrm{Fin}\;3 \mid
y = x \vee y = x + 1\}$ on $\mathrm{Fin}\;3$. -/
def fin3CycleEntourage : Set (Fin 3 × Fin 3) :=
  {p : Fin 3 × Fin 3 | p.2 = p.1 ∨ p.2 = p.1 + 1}

/-- Definitional unfolding of `fin3CycleEntourage`. -/
lemma fin3CycleEntourage_def :
    fin3CycleEntourage = {p : Fin 3 × Fin 3 | p.2 = p.1 ∨ p.2 = p.1 + 1} := rfl

/-- Membership in `fin3CycleEntourage`: $(x, y)$ belongs to the directed $3$-cycle relation if and
only if $y = x$ or $y = x + 1$. -/
@[simp, grind =]
lemma mem_fin3CycleEntourage_iff {p : Fin 3 × Fin 3} :
    p ∈ fin3CycleEntourage ↔ p.2 = p.1 ∨ p.2 = p.1 + 1 := Iff.rfl

/-- The principal pre-uniformity on $\mathrm{Fin}\;3$ generated by `fin3CycleEntourage`. -/
def fin3CyclePreUniformity : Set (Set (Fin 3 × Fin 3)) :=
  {U : Set (Fin 3 × Fin 3) | fin3CycleEntourage ⊆ U}

/-- Definitional unfolding of `fin3CyclePreUniformity`. -/
lemma fin3CyclePreUniformity_def :
    fin3CyclePreUniformity = {U : Set (Fin 3 × Fin 3) | fin3CycleEntourage ⊆ U} := rfl

/-- Membership in `fin3CyclePreUniformity`: $U$ belongs to the principal filter if and only if
`fin3CycleEntourage` $\subseteq U$. -/
@[simp, grind =]
lemma mem_fin3CyclePreUniformity_iff {U : Set (Fin 3 × Fin 3)} :
    U ∈ fin3CyclePreUniformity ↔ fin3CycleEntourage ⊆ U := Iff.rfl

/-- `fin3CyclePreUniformity` is a pre-uniformity on $\mathrm{Fin}\;3$. -/
theorem isPreUniformity_fin3CyclePreUniformity :
    IsPreUniformity fin3CyclePreUniformity :=
  isPreUniformity_iff.mpr ⟨Set.subset_univ _,
    fun _ hU ↦ isEntourage_of_forall_refl fun _ ↦ hU (Or.inl rfl),
    fun _ hU _ hV ↦ Set.subset_inter hU hV,
    fun _ hU _ hUV ↦ hU.trans hUV⟩

/-- The topology induced by `fin3CyclePreUniformity` on $\mathrm{Fin}\;3$ is the indiscrete
topology $\top$. -/
@[simp, grind =]
theorem inducedTopology_fin3CyclePreUniformity :
    inducedTopology isPreUniformity_fin3CyclePreUniformity =
      (⊤ : TopologicalSpace (Fin 3)) := by
  ext W
  rw [isOpen_inducedTopology_iff isPreUniformity_fin3CyclePreUniformity,
    TopologicalSpace.isOpen_top_iff]
  refine ⟨fun hW ↦ ?_, ?_⟩
  · by_cases hne : W.Nonempty
    · rcases hne with ⟨x, hx⟩
      have hstep : ∀ y ∈ W, y + 1 ∈ W := fun y hy ↦ by
        rcases hW y hy with ⟨U, hU, hUW⟩
        exact hUW (mem_entouragePointBall.mpr
          ((mem_fin3CyclePreUniformity_iff.mp hU) (mem_fin3CycleEntourage_iff.mpr (Or.inr rfl))))
      have hx1 : x + 1 ∈ W := hstep x hx
      have hx2 : x + 1 + 1 ∈ W := hstep (x + 1) hx1
      have hz : ∀ a z : Fin 3, z = a ∨ z = a + 1 ∨ z = a + 1 + 1 := by decide
      refine Or.inr (Set.eq_univ_of_forall fun z ↦ ?_)
      rcases hz x z with rfl | rfl | rfl <;> assumption
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)
  · rintro (rfl | rfl)
    · exact fun _ hx ↦ False.elim hx
    · exact fun _ _ ↦ ⟨Set.univ, Set.subset_univ _, Set.subset_univ _⟩

/-- On $\mathrm{Fin}\;3$ equipped with the indiscrete topology $\top$, `fin3CyclePreUniformity`
is a compatible pre-uniformity. -/
theorem isCompatiblePreUniformity_fin3CyclePreUniformity :
    @IsCompatiblePreUniformity (Fin 3) ⊤ fin3CyclePreUniformity :=
  ⟨isPreUniformity_fin3CyclePreUniformity, inducedTopology_fin3CyclePreUniformity⟩

/-- On $\mathrm{Fin}\;3$ equipped with the indiscrete topology $\top$, `fin3CyclePreUniformity`
induces $\top$ but is not contained in `universalPreUniformity (Fin 3)`. -/
theorem not_fin3CyclePreUniformity_subset_universalPreUniformity :
    ¬ (fin3CyclePreUniformity ⊆ @universalPreUniformity (Fin 3) ⊤) := by
  intro hsub
  have hmem : fin3CycleEntourage ∈ @universalPreUniformity (Fin 3) ⊤ :=
    hsub (mem_fin3CyclePreUniformity_iff.mpr Set.Subset.rfl)
  have hnhds : entouragePointBall fin3CycleEntourage (0 : Fin 3) ∈ @nhds (Fin 3) ⊤ 0 :=
    (@isNeighborhoodAssignment_iff (Fin 3) ⊤ _).mp
      ((@mem_universalPreUniformity_iff (Fin 3) ⊤ _).mp hmem) 0
  rw [nhds_top, Filter.mem_top] at hnhds
  have h2 : (2 : Fin 3) ∈ entouragePointBall fin3CycleEntourage (0 : Fin 3) :=
    hnhds ▸ Set.mem_univ 2
  have h2' : (2 : Fin 3) = 0 ∨ (2 : Fin 3) = 0 + 1 :=
    mem_fin3CycleEntourage_iff.mp (mem_entouragePointBall.mp h2)
  exact absurd h2' (by decide)

end QuasiUniformity

end Fin3Counterexample

section UniversalQuasiUniformStructure

namespace QuasiUniformity

variable {X : Type*} [TopologicalSpace X]

/-- For any open set $O \subseteq X$, the Pervin subbasic entourage `pervinSubbasicEntourage O`
belongs to `pervinQuasiUniformity X`. -/
lemma pervinSubbasicEntourage_mem_pervinQuasiUniformity {O : Set X} (hO : IsOpen O) :
    pervinSubbasicEntourage O ∈ pervinQuasiUniformity X := by
  refine mem_pervinQuasiUniformity.mpr ⟨{O}, ?_, ?_⟩
  · intro U hU
    rw [Finset.mem_singleton.mp hU]
    exact hO
  · intro p hp
    exact mem_pervinSubbasicEntourage.mpr
      ((mem_pervinBasicEntourage.mp hp) O (Finset.mem_singleton_self O))

/-- The Pervin quasi-uniformity $\mathcal{P}_X$ is a compatible quasi-uniformity on $X$. -/
theorem isCompatibleQuasiUniformity_pervinQuasiUniformity :
    IsCompatibleQuasiUniformity (pervinQuasiUniformity X) :=
  ⟨isQuasiUniformity_pervinQuasiUniformity X, inducedTopology_pervinQuasiUniformity X⟩

variable (X) in
/-- The *universal quasi-uniformity*
$q\mathcal{U}_X = \bigcup \{\mathcal{U} \subseteq p\mathcal{U}_X \mid \mathcal{U}\text{ is a
quasi-uniformity on }X\}$ on a topological space $X$. -/
def universalQuasiUniformity : Set (Set (X × X)) :=
  {U : Set (X × X) | ∃ 𝒰 : Set (Set (X × X)),
    𝒰 ⊆ universalPreUniformity X ∧ IsQuasiUniformity 𝒰 ∧ U ∈ 𝒰}

variable (X) in
/-- Definitional unfolding of `universalQuasiUniformity`. -/
lemma universalQuasiUniformity_def :
    universalQuasiUniformity X =
      {U : Set (X × X) | ∃ 𝒰 : Set (Set (X × X)),
        𝒰 ⊆ universalPreUniformity X ∧ IsQuasiUniformity 𝒰 ∧ U ∈ 𝒰} := rfl

/-- Membership characterization for `universalQuasiUniformity X`. -/
@[grind =]
lemma mem_universalQuasiUniformity_iff {U : Set (X × X)} :
    U ∈ universalQuasiUniformity X ↔
      ∃ 𝒰 : Set (Set (X × X)),
        𝒰 ⊆ universalPreUniformity X ∧ IsQuasiUniformity 𝒰 ∧ U ∈ 𝒰 := Iff.rfl

/-- Inclusion $q\mathcal{U}_X \subseteq p\mathcal{U}_X$. -/
theorem universalQuasiUniformity_subset_universalPreUniformity :
    universalQuasiUniformity X ⊆ universalPreUniformity X := by
  rintro U ⟨𝒰, hsub, _, hU⟩
  exact hsub hU

/-- Every quasi-uniformity $\mathcal{U} \subseteq p\mathcal{U}_X$ is contained in
$q\mathcal{U}_X$. -/
theorem subset_universalQuasiUniformity {𝒰 : Set (Set (X × X))}
    (hsub : 𝒰 ⊆ universalPreUniformity X) (hq : IsQuasiUniformity 𝒰) :
    𝒰 ⊆ universalQuasiUniformity X :=
  fun _ hU ↦ ⟨𝒰, hsub, hq, hU⟩

/-- Every compatible quasi-uniformity on $X$ is contained in the universal quasi-uniformity
$q\mathcal{U}_X$. -/
theorem IsCompatibleQuasiUniformity.subset_universalQuasiUniformity {𝒰 : Set (Set (X × X))}
    (h𝒰 : IsCompatibleQuasiUniformity 𝒰) :
    𝒰 ⊆ universalQuasiUniformity X :=
  fun _ hU ↦ ⟨𝒰, h𝒰.subset_universalPreUniformity, h𝒰.1, hU⟩

/-- The Pervin quasi-uniformity $\mathcal{P}_X$ is contained in the universal quasi-uniformity
$q\mathcal{U}_X$. -/
theorem pervinQuasiUniformity_subset_universalQuasiUniformity :
    pervinQuasiUniformity X ⊆ universalQuasiUniformity X :=
  isCompatibleQuasiUniformity_pervinQuasiUniformity.subset_universalQuasiUniformity

/-- The universal quasi-uniformity $q\mathcal{U}_X$ is a pre-uniformity on $X$. -/
theorem isPreUniformity_universalQuasiUniformity :
    IsPreUniformity (universalQuasiUniformity X) := by
  refine isPreUniformity_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · exact pervinQuasiUniformity_subset_universalQuasiUniformity
      (isQuasiUniformity_pervinQuasiUniformity X).isPreUniformity.univ_mem
  · rintro U ⟨𝒰, _, hq, hU⟩
    exact hq.isPreUniformity.isEntourage hU
  · rintro U₁ ⟨𝒰₁, h₁sub, h₁q, hU₁⟩ U₂ ⟨𝒰₂, h₂sub, h₂q, hU₂⟩
    exact ⟨supPreUniformity 𝒰₁ 𝒰₂,
      supPreUniformity_subset isPreUniformity_universalPreUniformity h₁sub h₂sub,
      h₁q.sup h₂q,
      mem_supPreUniformity.mpr ⟨U₁, hU₁, U₂, hU₂, Set.Subset.rfl⟩⟩
  · rintro U ⟨𝒰, hsub, hq, hU⟩ V hUV
    exact ⟨𝒰, hsub, hq, hq.isPreUniformity.mem_of_superset hU hUV⟩

/-- The universal quasi-uniformity $q\mathcal{U}_X$ is a quasi-uniformity on $X$. -/
theorem isQuasiUniformity_universalQuasiUniformity :
    IsQuasiUniformity (universalQuasiUniformity X) := by
  refine isQuasiUniformity_iff.mpr ⟨isPreUniformity_universalQuasiUniformity, ?_⟩
  rintro U ⟨𝒰, hsub, hq, hU⟩
  rcases hq.exists_comp_subset hU with ⟨V, hV, hVV⟩
  exact ⟨V, ⟨𝒰, hsub, hq, hV⟩, hVV⟩

/-- The universal quasi-uniformity $q\mathcal{U}_X$ generates the ambient topology of $X$. -/
@[simp, grind =]
theorem inducedTopology_universalQuasiUniformity :
    inducedTopology (isPreUniformity_universalQuasiUniformity (X := X)) = ‹TopologicalSpace X› := by
  ext W
  constructor
  · exact isOpen_of_isOpen_inducedTopology_of_subset_universalPreUniformity
      isPreUniformity_universalQuasiUniformity
      universalQuasiUniformity_subset_universalPreUniformity
  · intro hW
    have hW_pervin :
        @IsOpen X (inducedTopology (isPreUniformity_pervinQuasiUniformity X)) W := by
      rwa [inducedTopology_pervinQuasiUniformity]
    exact isOpen_inducedTopology_mono
      (isPreUniformity_pervinQuasiUniformity X)
      isPreUniformity_universalQuasiUniformity
      pervinQuasiUniformity_subset_universalQuasiUniformity hW_pervin

/-- The universal quasi-uniformity $q\mathcal{U}_X$ is a compatible quasi-uniformity on $X$. -/
theorem isCompatibleQuasiUniformity_universalQuasiUniformity :
    IsCompatibleQuasiUniformity (universalQuasiUniformity X) :=
  ⟨isQuasiUniformity_universalQuasiUniformity, inducedTopology_universalQuasiUniformity⟩

end QuasiUniformity

end UniversalQuasiUniformStructure

section NonVacuityAndSeparation

namespace QuasiUniformity

/-- The open unit band $\{(x, y) \in \mathbb{R} \times \mathbb{R} \mid |x - y| < 1\}$ is a
neighborhood assignment on $\mathbb{R}$. -/
theorem isNeighborhoodAssignment_openUnitBand_real :
    IsNeighborhoodAssignment {p : ℝ × ℝ | |p.1 - p.2| < 1} :=
  isNeighborhoodAssignment_iff.mpr fun x ↦ by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds x zero_lt_one) fun y hy ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hy
    exact hy

/-- The diagonal $\Delta_{\mathbb{R}}$ is not a neighborhood assignment on $\mathbb{R}$. -/
theorem not_isNeighborhoodAssignment_diagonal_real :
    ¬ IsNeighborhoodAssignment (Set.diagonal ℝ) := by
  intro h
  rcases Metric.mem_nhds_iff.mp (isNeighborhoodAssignment_iff.mp h 0) with ⟨ε, hε, hball⟩
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hε)]
    linarith
  have heq : (0 : ℝ) = ε / 2 := hball hmem
  linarith [half_pos hε]

/-- The universal pre-uniformity on $\mathbb{R}$ is a compatible pre-uniformity. -/
theorem isCompatiblePreUniformity_universalPreUniformity_real :
    IsCompatiblePreUniformity (universalPreUniformity ℝ) :=
  isCompatiblePreUniformity_universalPreUniformity

/-- The universal quasi-uniformity on $\mathbb{R}$ is a compatible quasi-uniformity. -/
theorem isCompatibleQuasiUniformity_universalQuasiUniformity_real :
    IsCompatibleQuasiUniformity (universalQuasiUniformity ℝ) :=
  isCompatibleQuasiUniformity_universalQuasiUniformity

/-- The Euclidean uniformity on $\mathbb{R}$ is a compatible symmetric uniformity. -/
theorem isCompatibleUniformity_uniformity_real :
    IsCompatibleUniformity (uniformity ℝ).sets :=
  ⟨isSymmetricUniformity_uniformity ℝ, inducedTopology_uniformity ℝ⟩

/-- The pullback pre-uniformity along the indicator function of $[0, \infty)$ on $\mathbb{R}$ is
not compatible with the Euclidean topology on $\mathbb{R}$. -/
theorem not_isCompatiblePreUniformity_comap_indicator_Ici_real :
    ¬ IsCompatiblePreUniformity
      (comapPreUniformity (Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ)))
        (uniformity ℝ).sets) := by
  let f : ℝ → ℝ := Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ))
  rintro ⟨h𝒰, htop⟩
  have hcont : Continuous f := by
    have huc := isEntourageUniformContinuous_comapPreUniformity f (uniformity ℝ).sets
    have hc := huc.continuous_inducedTopology h𝒰 (isPreUniformity_uniformity ℝ)
    rwa [htop, inducedTopology_uniformity ℝ] at hc
  have hopen : IsOpen (f ⁻¹' Metric.ball (1 : ℝ) 1) :=
    Metric.isOpen_ball.preimage hcont
  have h0 : (0 : ℝ) ∈ f ⁻¹' Metric.ball (1 : ℝ) 1 := by simp [f]
  rcases Metric.isOpen_iff.mp hopen 0 h0 with ⟨ε, hε, hball⟩
  have hneg : -ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hmem := hball hneg
  have hnot : -ε / 2 ∉ Set.Ici (0 : ℝ) := by
    rw [Set.mem_Ici]
    linarith
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hmem
  dsimp only [f] at hmem
  rw [Set.indicator_of_notMem hnot] at hmem
  norm_num at hmem

/-- The pullback quasi-uniformity along the indicator function of $[0, \infty)$ on $\mathbb{R}$ is
not compatible with the Euclidean topology on $\mathbb{R}$. -/
theorem not_isCompatibleQuasiUniformity_comap_indicator_Ici_real :
    ¬ IsCompatibleQuasiUniformity
      (comapPreUniformity (Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ)))
        (uniformity ℝ).sets) :=
  fun h ↦ not_isCompatiblePreUniformity_comap_indicator_Ici_real h.isCompatiblePreUniformity

/-- The pullback symmetric uniformity along the indicator function of $[0, \infty)$ on
$\mathbb{R}$ is not compatible with the Euclidean topology on $\mathbb{R}$. -/
theorem not_isCompatibleUniformity_comap_indicator_Ici_real :
    ¬ IsCompatibleUniformity
      (comapPreUniformity (Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ)))
        (uniformity ℝ).sets) :=
  fun h ↦ not_isCompatibleQuasiUniformity_comap_indicator_Ici_real h.isCompatibleQuasiUniformity

end QuasiUniformity

end NonVacuityAndSeparation
