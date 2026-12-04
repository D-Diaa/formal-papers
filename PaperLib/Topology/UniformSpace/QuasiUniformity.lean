module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Entourages, Quasi-Uniformities, and Symmetrization

This module develops foundational entourage calculus, pre-uniformities, quasi-uniformities,
symmetric uniformities, conjugate quasi-uniformities, symmetrization, and entourage uniform
continuity on arbitrary types, together with bridges to `SetRel` and `UniformSpace`.

## Main declarations

- `IsEntourage`, `entouragePointBall`, `entourageSetBall`, `entourageSymm`, `entourageComp`,
  `entouragePreimage`: entourages containing the diagonal, point balls $B(x; U)$, set balls
  $B(A; U)$, converse $U^{-1}$, relational composition $U \circ V$, and pullback
  $(f \times f)^{-1}(V)$.
- `IsPreUniformity`, `IsQuasiUniformity`, `IsSymmetricUniformity`,
  `IsEntourageUniformContinuous`: pre-uniformities, quasi-uniformities, symmetric uniformities,
  and uniform continuity with respect to entourage families.
- `isEntourage_iff_isRefl`, `entouragePointBall_eq_setRelBall`,
  `entourageSetBall_eq_setRelImage`, `entourageSymm_eq_inv`, `entourageComp_eq_comp`,
  `isPreUniformity_uniformity`, `isQuasiUniformity_uniformity`,
  `isSymmetricUniformity_uniformity`, `isEntourageUniformContinuous_uniformity_iff`: bridges to
  `SetRel`, `UniformSpace`, and `UniformContinuous`.
- `isPreUniformity_image_entourageSymm_iff`, `isQuasiUniformity_image_entourageSymm_iff`,
  `isSymmetricUniformity_image_entourageSymm_iff`, `symmetrizeUniformity`,
  `isPreUniformity_symmetrizeUniformity`, `isQuasiUniformity_symmetrizeUniformity`,
  `isSymmetricUniformity_symmetrizeUniformity`, `symmetrizeUniformity_uniformity`: conjugate
  families and canonical symmetrization $\mathcal{U}^s$ of quasi-uniformities.
- `exists_isPreUniformity_and_not_isQuasiUniformity_real`,
  `exists_isQuasiUniformity_and_not_isSymmetricUniformity_real`: strict separation of
  pre-uniformities, quasi-uniformities, and symmetric uniformities on $\mathbb{R}$.
-/

@[expose] public section

section EntouragesAndUniformStructures

variable {X Y : Type*}

/-- A subset $U \subseteq X \times X$ is an *entourage* on $X$ if it contains the diagonal
$\Delta_X = \{(x, x) \mid x \in X\}$. -/
def IsEntourage (U : Set (X × X)) : Prop := Set.diagonal X ⊆ U

/-- Characterization of `IsEntourage` as containing the diagonal $\Delta_X$. -/
@[simp, grind =]
lemma isEntourage_iff {U : Set (X × X)} : IsEntourage U ↔ Set.diagonal X ⊆ U := Iff.rfl

/-- Every entourage contains $(x, x)$ for all $x \in X$. -/
lemma IsEntourage.refl {U : Set (X × X)} (hU : IsEntourage U) (x : X) : (x, x) ∈ U :=
  isEntourage_iff.mp hU (Set.mem_diagonal x)

/-- Criterion for `IsEntourage` via pointwise reflexivity $(x, x) \in U$. -/
lemma isEntourage_of_forall_refl {U : Set (X × X)} (h : ∀ x : X, (x, x) ∈ U) :
    IsEntourage U := by rintro ⟨x, y⟩ hxy; obtain rfl : x = y := hxy; exact h x

/-- The diagonal $\Delta_X$ is an entourage on $X$. -/
lemma isEntourage_diagonal : IsEntourage (Set.diagonal X) := isEntourage_iff.mpr Set.Subset.rfl

/-- The universal relation $X \times X$ is an entourage on $X$. -/
lemma isEntourage_univ : IsEntourage (Set.univ : Set (X × X)) :=
  isEntourage_iff.mpr (Set.subset_univ _)

/-- Any superset of an entourage is an entourage. -/
lemma IsEntourage.mono {U V : Set (X × X)} (hU : IsEntourage U) (hUV : U ⊆ V) : IsEntourage V :=
  isEntourage_iff.mpr ((isEntourage_iff.mp hU).trans hUV)

/-- The intersection of two entourages is an entourage. -/
lemma IsEntourage.inter {U V : Set (X × X)} (hU : IsEntourage U) (hV : IsEntourage V) :
    IsEntourage (U ∩ V) :=
  isEntourage_iff.mpr (Set.subset_inter (isEntourage_iff.mp hU) (isEntourage_iff.mp hV))

/-- The $U$-point ball $B(x; U) = \{y \in X \mid (x, y) \in U\}$ centered at $x \in X$ for a
relation $U \subseteq X \times X$. -/
def entouragePointBall (U : Set (X × X)) (x : X) : Set X := {y : X | (x, y) ∈ U}

/-- Definitional unfolding of `entouragePointBall`. -/
lemma entouragePointBall_def (U : Set (X × X)) (x : X) :
    entouragePointBall U x = {y : X | (x, y) ∈ U} := rfl

/-- Membership in `entouragePointBall U x`: $y \in B(x; U) \iff (x, y) \in U$. -/
@[simp, grind =]
lemma mem_entouragePointBall {U : Set (X × X)} {x y : X} :
    y ∈ entouragePointBall U x ↔ (x, y) ∈ U := Iff.rfl

/-- The point ball of the diagonal at $x$ is the singleton $\{x\}$. -/
@[simp, grind =]
lemma entouragePointBall_diagonal (x : X) : entouragePointBall (Set.diagonal X) x = {x} := by
  ext; simp [eq_comm]

/-- The point ball of $X \times X$ at $x$ is $X$. -/
@[simp, grind =]
lemma entouragePointBall_univ (x : X) :
    entouragePointBall (Set.univ : Set (X × X)) x = Set.univ := rfl

/-- The point ball of the empty relation at $x$ is empty. -/
@[simp, grind =]
lemma entouragePointBall_empty (x : X) : entouragePointBall (∅ : Set (X × X)) x = ∅ := rfl

/-- The $U$-set ball $B(A; U) = \bigcup_{a \in A} B(a; U) = \{y \in X \mid \exists a \in A,\
(a, y) \in U\}$ around $A \subseteq X$ with respect to $U \subseteq X \times X$. -/
def entourageSetBall (U : Set (X × X)) (A : Set X) : Set X := ⋃ a ∈ A, entouragePointBall U a

/-- Definitional unfolding of `entourageSetBall` as a union of point balls. -/
lemma entourageSetBall_def (U : Set (X × X)) (A : Set X) :
    entourageSetBall U A = ⋃ a ∈ A, entouragePointBall U a := rfl

/-- Membership in `entourageSetBall U A`: $y \in B(A; U) \iff \exists a \in A,\ (a, y) \in U$. -/
@[grind =]
lemma mem_entourageSetBall {U : Set (X × X)} {A : Set X} {y : X} :
    y ∈ entourageSetBall U A ↔ ∃ a ∈ A, (a, y) ∈ U := by simp [entourageSetBall]

/-- The set ball around a singleton $\{x\}$ coincides with the point ball at $x$. -/
@[simp, grind =]
lemma entourageSetBall_singleton (U : Set (X × X)) (x : X) :
    entourageSetBall U {x} = entouragePointBall U x := by ext y; simp [mem_entourageSetBall]

/-- The set ball around the empty set is empty. -/
@[simp, grind =]
lemma entourageSetBall_empty (U : Set (X × X)) :
    entourageSetBall U (∅ : Set X) = ∅ := by ext; simp [mem_entourageSetBall]

/-- The set ball of the empty relation around any set $A$ is empty. -/
@[simp, grind =]
lemma entourageSetBall_empty_left (A : Set X) :
    entourageSetBall (∅ : Set (X × X)) A = ∅ := by ext; simp [mem_entourageSetBall]

/-- The set ball of the diagonal $\Delta_X$ around $A$ is $A$ itself. -/
@[simp, grind =]
lemma entourageSetBall_diagonal (A : Set X) :
    entourageSetBall (Set.diagonal X) A = A := by ext; simp [mem_entourageSetBall, eq_comm]

/-- The converse (symmetric inverse) relation
$U^{-1} = \{(x, y) \in X \times X \mid (y, x) \in U\}$. -/
def entourageSymm (U : Set (X × X)) : Set (X × X) := Prod.swap ⁻¹' U

/-- Definitional unfolding of `entourageSymm` as the preimage under `Prod.swap`. -/
lemma entourageSymm_def (U : Set (X × X)) : entourageSymm U = Prod.swap ⁻¹' U := rfl

/-- Membership in `entourageSymm U`: $(x, y) \in U^{-1} \iff (y, x) \in U$. -/
@[simp, grind =]
lemma mem_entourageSymm {U : Set (X × X)} {p : X × X} :
    p ∈ entourageSymm U ↔ (p.2, p.1) ∈ U := Iff.rfl

/-- Taking `entourageSymm` twice is the identity on relations. -/
@[simp, grind =]
lemma entourageSymm_symm (U : Set (X × X)) : entourageSymm (entourageSymm U) = U := rfl

/-- The diagonal $\Delta_X$ is invariant under `entourageSymm`. -/
@[simp, grind =]
lemma entourageSymm_diagonal : entourageSymm (Set.diagonal X) = Set.diagonal X := by
  ext ⟨_, _⟩; simp [eq_comm]

/-- The universal relation $X \times X$ is invariant under `entourageSymm`. -/
@[simp, grind =]
lemma entourageSymm_univ : entourageSymm (Set.univ : Set (X × X)) = Set.univ := rfl

/-- The empty relation is invariant under `entourageSymm`. -/
@[simp, grind =]
lemma entourageSymm_empty : entourageSymm (∅ : Set (X × X)) = ∅ := rfl

/-- The relational composition
$U \circ V = \{(x, z) \in X \times X \mid \exists y \in X,\ (x, y) \in U \wedge (y, z) \in V\}$
of two relations $U, V \subseteq X \times X$. -/
def entourageComp (U V : Set (X × X)) : Set (X × X) :=
  {p : X × X | ∃ y : X, (p.1, y) ∈ U ∧ (y, p.2) ∈ V}

/-- Definitional unfolding of relational composition `entourageComp`. -/
lemma entourageComp_def (U V : Set (X × X)) :
    entourageComp U V = {p : X × X | ∃ y : X, (p.1, y) ∈ U ∧ (y, p.2) ∈ V} := rfl

/-- Membership in `entourageComp U V`:
$(x, z) \in U \circ V \iff \exists y \in X,\ (x, y) \in U \wedge (y, z) \in V$. -/
@[grind =]
lemma mem_entourageComp {U V : Set (X × X)} {p : X × X} :
    p ∈ entourageComp U V ↔ ∃ y : X, (p.1, y) ∈ U ∧ (y, p.2) ∈ V := Iff.rfl

/-- Left composition with the diagonal $\Delta_X$ is the identity. -/
@[simp, grind =]
lemma entourageComp_diagonal_left (U : Set (X × X)) :
    entourageComp (Set.diagonal X) U = U := by ext ⟨_, _⟩; simp [mem_entourageComp]

/-- Right composition with the diagonal $\Delta_X$ is the identity. -/
@[simp, grind =]
lemma entourageComp_diagonal_right (U : Set (X × X)) :
    entourageComp U (Set.diagonal X) = U := by ext ⟨_, _⟩; simp [mem_entourageComp]

/-- Left composition with the empty relation is empty. -/
@[simp, grind =]
lemma entourageComp_empty_left (U : Set (X × X)) :
    entourageComp (∅ : Set (X × X)) U = ∅ := by ext ⟨_, _⟩; simp [mem_entourageComp]

/-- Right composition with the empty relation is empty. -/
@[simp, grind =]
lemma entourageComp_empty_right (U : Set (X × X)) :
    entourageComp U (∅ : Set (X × X)) = ∅ := by ext ⟨_, _⟩; simp [mem_entourageComp]

/-- A family $\mathcal{U}$ of subsets of $X \times X$ is a *pre-uniformity* on $X$ if it is a
filter of entourages: $X \times X \in \mathcal{U}$, every $U \in \mathcal{U}$ contains $\Delta_X$,
and $\mathcal{U}$ is closed under binary intersections and supersets. -/
def IsPreUniformity (𝒰 : Set (Set (X × X))) : Prop :=
  Set.univ ∈ 𝒰 ∧ (∀ U ∈ 𝒰, IsEntourage U) ∧ (∀ U ∈ 𝒰, ∀ V ∈ 𝒰, U ∩ V ∈ 𝒰) ∧
    (∀ U ∈ 𝒰, ∀ V : Set (X × X), U ⊆ V → V ∈ 𝒰)

/-- Definitional characterization of `IsPreUniformity`. -/
@[grind =]
lemma isPreUniformity_iff {𝒰 : Set (Set (X × X))} :
    IsPreUniformity 𝒰 ↔ Set.univ ∈ 𝒰 ∧ (∀ U ∈ 𝒰, IsEntourage U) ∧
      (∀ U ∈ 𝒰, ∀ V ∈ 𝒰, U ∩ V ∈ 𝒰) ∧ (∀ U ∈ 𝒰, ∀ V : Set (X × X), U ⊆ V → V ∈ 𝒰) := Iff.rfl

/-- The universal relation belongs to any pre-uniformity. -/
lemma IsPreUniformity.univ_mem {𝒰 : Set (Set (X × X))} (h𝒰 : IsPreUniformity 𝒰) :
    Set.univ ∈ 𝒰 := (isPreUniformity_iff.mp h𝒰).1

/-- Every member of a pre-uniformity is an entourage. -/
lemma IsPreUniformity.isEntourage {𝒰 : Set (Set (X × X))} (h𝒰 : IsPreUniformity 𝒰)
    {U : Set (X × X)} (hU : U ∈ 𝒰) : IsEntourage U := (isPreUniformity_iff.mp h𝒰).2.1 U hU

/-- Every member of a pre-uniformity contains $(x, x)$ for all $x \in X$. -/
lemma IsPreUniformity.refl_of_mem {𝒰 : Set (Set (X × X))} (h𝒰 : IsPreUniformity 𝒰)
    {U : Set (X × X)} (hU : U ∈ 𝒰) (x : X) : (x, x) ∈ U := (h𝒰.isEntourage hU).refl x

/-- A pre-uniformity is closed under binary intersections. -/
lemma IsPreUniformity.inter_mem {𝒰 : Set (Set (X × X))} (h𝒰 : IsPreUniformity 𝒰)
    {U V : Set (X × X)} (hU : U ∈ 𝒰) (hV : V ∈ 𝒰) : U ∩ V ∈ 𝒰 :=
  (isPreUniformity_iff.mp h𝒰).2.2.1 U hU V hV

/-- A pre-uniformity is upward closed under subset inclusion. -/
lemma IsPreUniformity.mem_of_superset {𝒰 : Set (Set (X × X))} (h𝒰 : IsPreUniformity 𝒰)
    {U V : Set (X × X)} (hU : U ∈ 𝒰) (hUV : U ⊆ V) : V ∈ 𝒰 :=
  (isPreUniformity_iff.mp h𝒰).2.2.2 U hU V hUV

/-- Every pre-uniformity is a nonempty collection of relations. -/
lemma IsPreUniformity.nonempty {𝒰 : Set (Set (X × X))} (h𝒰 : IsPreUniformity 𝒰) :
    𝒰.Nonempty := ⟨Set.univ, h𝒰.univ_mem⟩

/-- A family $\mathcal{U}$ of subsets of $X \times X$ is a *quasi-uniformity* on $X$ if it is a
pre-uniformity satisfying the triangle axiom: for every $U \in \mathcal{U}$ there exists
$V \in \mathcal{U}$ such that $V \circ V \subseteq U$. -/
def IsQuasiUniformity (𝒰 : Set (Set (X × X))) : Prop :=
  IsPreUniformity 𝒰 ∧ ∀ U ∈ 𝒰, ∃ V ∈ 𝒰, entourageComp V V ⊆ U

/-- Definitional characterization of `IsQuasiUniformity`. -/
@[grind =]
lemma isQuasiUniformity_iff {𝒰 : Set (Set (X × X))} :
    IsQuasiUniformity 𝒰 ↔ IsPreUniformity 𝒰 ∧ ∀ U ∈ 𝒰, ∃ V ∈ 𝒰, entourageComp V V ⊆ U := Iff.rfl

/-- Every quasi-uniformity is a pre-uniformity. -/
lemma IsQuasiUniformity.isPreUniformity {𝒰 : Set (Set (X × X))} (h𝒰 : IsQuasiUniformity 𝒰) :
    IsPreUniformity 𝒰 := (isQuasiUniformity_iff.mp h𝒰).1

/-- In a quasi-uniformity, every entourage $U \in \mathcal{U}$ admits $V \in \mathcal{U}$ with
$V \circ V \subseteq U$. -/
lemma IsQuasiUniformity.exists_comp_subset {𝒰 : Set (Set (X × X))} (h𝒰 : IsQuasiUniformity 𝒰)
    {U : Set (X × X)} (hU : U ∈ 𝒰) : ∃ V ∈ 𝒰, entourageComp V V ⊆ U :=
  (isQuasiUniformity_iff.mp h𝒰).2 U hU

/-- A family $\mathcal{U}$ of subsets of $X \times X$ is a *symmetric uniformity* (or *uniformity*)
on $X$ if it is a quasi-uniformity satisfying the symmetry axiom: for every $U \in \mathcal{U}$
there exists $V \in \mathcal{U}$ such that $V^{-1} \subseteq U$. -/
def IsSymmetricUniformity (𝒰 : Set (Set (X × X))) : Prop :=
  IsQuasiUniformity 𝒰 ∧ ∀ U ∈ 𝒰, ∃ V ∈ 𝒰, entourageSymm V ⊆ U

/-- Definitional characterization of `IsSymmetricUniformity`. -/
@[grind =]
lemma isSymmetricUniformity_iff {𝒰 : Set (Set (X × X))} :
    IsSymmetricUniformity 𝒰 ↔ IsQuasiUniformity 𝒰 ∧ ∀ U ∈ 𝒰, ∃ V ∈ 𝒰, entourageSymm V ⊆ U :=
  Iff.rfl

/-- Every symmetric uniformity is a quasi-uniformity. -/
lemma IsSymmetricUniformity.isQuasiUniformity {𝒰 : Set (Set (X × X))}
    (h𝒰 : IsSymmetricUniformity 𝒰) : IsQuasiUniformity 𝒰 := (isSymmetricUniformity_iff.mp h𝒰).1

/-- Every symmetric uniformity is a pre-uniformity. -/
lemma IsSymmetricUniformity.isPreUniformity {𝒰 : Set (Set (X × X))}
    (h𝒰 : IsSymmetricUniformity 𝒰) : IsPreUniformity 𝒰 := h𝒰.isQuasiUniformity.isPreUniformity

/-- In a symmetric uniformity, every entourage $U \in \mathcal{U}$ admits $V \in \mathcal{U}$ with
$V^{-1} \subseteq U$. -/
lemma IsSymmetricUniformity.exists_symm_subset {𝒰 : Set (Set (X × X))}
    (h𝒰 : IsSymmetricUniformity 𝒰) {U : Set (X × X)} (hU : U ∈ 𝒰) :
    ∃ V ∈ 𝒰, entourageSymm V ⊆ U := (isSymmetricUniformity_iff.mp h𝒰).2 U hU

/-- The pullback $(f \times f)^{-1}(V) = \{(x_1, x_2) \in X \times X \mid (f(x_1), f(x_2)) \in V\}$
of a relation $V \subseteq Y \times Y$ along a map $f : X \to Y$. -/
def entouragePreimage (f : X → Y) (V : Set (Y × Y)) : Set (X × X) := Prod.map f f ⁻¹' V

/-- Definitional unfolding of `entouragePreimage` as the preimage under `Prod.map f f`. -/
lemma entouragePreimage_def (f : X → Y) (V : Set (Y × Y)) :
    entouragePreimage f V = Prod.map f f ⁻¹' V := rfl

/-- Membership in `entouragePreimage f V`:
$(x_1, x_2) \in (f \times f)^{-1}(V) \iff (f(x_1), f(x_2)) \in V$. -/
@[simp, grind =]
lemma mem_entouragePreimage {f : X → Y} {V : Set (Y × Y)} {p : X × X} :
    p ∈ entouragePreimage f V ↔ (f p.1, f p.2) ∈ V := Iff.rfl

/-- A map $f : X \to Y$ is *uniformly continuous* with respect to entourage families
$\mathcal{U}$ on $X$ and $\mathcal{V}$ on $Y$ if $(f \times f)^{-1}(V) \in \mathcal{U}$ for every
$V \in \mathcal{V}$. -/
def IsEntourageUniformContinuous (𝒰 : Set (Set (X × X))) (𝒱 : Set (Set (Y × Y)))
    (f : X → Y) : Prop := ∀ V ∈ 𝒱, entouragePreimage f V ∈ 𝒰

/-- Definitional characterization of `IsEntourageUniformContinuous`. -/
@[grind =]
lemma isEntourageUniformContinuous_iff {𝒰 : Set (Set (X × X))} {𝒱 : Set (Set (Y × Y))}
    {f : X → Y} : IsEntourageUniformContinuous 𝒰 𝒱 f ↔ ∀ V ∈ 𝒱, entouragePreimage f V ∈ 𝒰 :=
  Iff.rfl

/-- On any type $X$, a binary relation $U \subseteq X \times X$ is an entourage if and only if it
is reflexive (`SetRel.IsRefl`). -/
theorem isEntourage_iff_isRefl {U : Set (X × X)} : IsEntourage U ↔ SetRel.IsRefl U :=
  ⟨fun h ↦ ⟨h.refl⟩, fun h ↦ isEntourage_of_forall_refl h.refl⟩

/-- For any relation $U \subseteq X \times X$ and $x \in X$, `entouragePointBall U x` agrees with
`SetRel.ball U.inv x`. -/
theorem entouragePointBall_eq_setRelBall (U : SetRel X X) (x : X) :
    entouragePointBall U x = SetRel.ball U.inv x := rfl

/-- For any relation $U \subseteq X \times X$ and $A \subseteq X$, `entourageSetBall U A` agrees
with relational image `SetRel.image U A`. -/
theorem entourageSetBall_eq_setRelImage (U : Set (X × X)) (A : Set X) :
    entourageSetBall U A = SetRel.image U A := by
  ext; simp [mem_entourageSetBall, SetRel.image]

/-- For any relation $U \subseteq X \times X$, `entourageSymm` agrees with relational inversion
`SetRel.inv`. -/
theorem entourageSymm_eq_inv (U : Set (X × X)) : entourageSymm U = SetRel.inv U := rfl

/-- For any relations $U, V \subseteq X \times X$, `entourageComp` agrees with relational
composition `SetRel.comp`. -/
theorem entourageComp_eq_comp (U V : Set (X × X)) : entourageComp U V = SetRel.comp U V := rfl

variable (X) in
/-- For any uniform space $X$, the carrier of entourages of `uniformity` on $X$ forms a
pre-uniformity on $X$. -/
theorem isPreUniformity_uniformity [UniformSpace X] : IsPreUniformity (uniformity X).sets :=
  isPreUniformity_iff.mpr ⟨Filter.univ_mem,
    fun _ hU ↦ isEntourage_of_forall_refl fun _ ↦ refl_mem_uniformity hU,
    fun _ hU _ hV ↦ Filter.inter_mem hU hV,
    fun _ hU _ hUV ↦ Filter.mem_of_superset hU hUV⟩

variable (X) in
/-- For any uniform space $X$, the carrier of entourages of `uniformity` on $X$ forms a
quasi-uniformity on $X$. -/
theorem isQuasiUniformity_uniformity [UniformSpace X] : IsQuasiUniformity (uniformity X).sets := by
  rw [isQuasiUniformity_iff]
  refine ⟨isPreUniformity_uniformity X, fun U hU ↦ ?_⟩
  simpa [entourageComp_eq_comp] using comp_mem_uniformity_sets hU

variable (X) in
/-- For any uniform space $X$, the carrier of entourages of `uniformity` on $X$ forms a
symmetric uniformity on $X$. -/
theorem isSymmetricUniformity_uniformity [UniformSpace X] :
    IsSymmetricUniformity (uniformity X).sets :=
  isSymmetricUniformity_iff.mpr ⟨isQuasiUniformity_uniformity X,
    fun U hU ↦ ⟨Prod.swap ⁻¹' U, symm_le_uniformity hU, fun _ h ↦ mem_entourageSymm.mp h⟩⟩

/-- A map $f : X \to Y$ between uniform spaces is entourage uniformly continuous with respect to
the carriers of `uniformity` on $X$ and $Y$ if and only if it is `UniformContinuous`. -/
theorem isEntourageUniformContinuous_uniformity_iff [UniformSpace X] [UniformSpace Y]
    {f : X → Y} :
    IsEntourageUniformContinuous (uniformity X).sets (uniformity Y).sets f ↔
      UniformContinuous f := by
  exact uniformContinuous_def.symm

end EntouragesAndUniformStructures

section EntourageBallCalculus

variable {X : Type*}

/-- If $U \subseteq X \times X$ is an entourage on $X$, then its converse $U^{-1}$ is also an
entourage on $X$. -/
lemma isEntourage_entourageSymm {U : Set (X × X)} (hU : IsEntourage U) :
    IsEntourage (entourageSymm U) := isEntourage_of_forall_refl fun x ↦ hU.refl x

/-- The converse $U^{-1}$ of a relation $U \subseteq X \times X$ is an entourage if and only if $U$
is an entourage. -/
lemma isEntourage_entourageSymm_iff {U : Set (X × X)} :
    IsEntourage (entourageSymm U) ↔ IsEntourage U :=
  ⟨fun h ↦ entourageSymm_symm U ▸ isEntourage_entourageSymm h, isEntourage_entourageSymm⟩

/-- Monotonicity of `entourageSymm` with respect to subset inclusion. -/
lemma entourageSymm_mono {U V : Set (X × X)} (hUV : U ⊆ V) :
    entourageSymm U ⊆ entourageSymm V := fun _ hp ↦ hUV hp

/-- Taking converses preserves and reflects subset inclusion:
$U^{-1} \subseteq V^{-1} \iff U \subseteq V$. -/
@[simp, grind =]
lemma entourageSymm_subset_entourageSymm_iff {U V : Set (X × X)} :
    entourageSymm U ⊆ entourageSymm V ↔ U ⊆ V :=
  ⟨fun h ↦ entourageSymm_symm U ▸ entourageSymm_symm V ▸ entourageSymm_mono h, entourageSymm_mono⟩

/-- The converse of a binary intersection of relations is the intersection of their converses. -/
@[simp, grind =]
lemma entourageSymm_inter (U V : Set (X × X)) :
    entourageSymm (U ∩ V) = entourageSymm U ∩ entourageSymm V := rfl

/-- The converse of a binary union of relations is the union of their converses. -/
@[simp, grind =]
lemma entourageSymm_union (U V : Set (X × X)) :
    entourageSymm (U ∪ V) = entourageSymm U ∪ entourageSymm V := rfl

/-- Relational composition of binary relations on $X$ is associative:
$(U \circ V) \circ W = U \circ (V \circ W)$. -/
lemma entourageComp_assoc (U V W : Set (X × X)) :
    entourageComp (entourageComp U V) W = entourageComp U (entourageComp V W) := by
  ext ⟨x, z⟩
  simp only [mem_entourageComp]
  exact ⟨fun ⟨w, ⟨y, hxy, hyw⟩, hwz⟩ ↦ ⟨y, hxy, w, hyw, hwz⟩,
    fun ⟨y, hxy, w, hyw, hwz⟩ ↦ ⟨w, ⟨y, hxy, hyw⟩, hwz⟩⟩

/-- The relational composition of two entourages on $X$ is an entourage on $X$. -/
lemma isEntourage_entourageComp {U V : Set (X × X)} (hU : IsEntourage U) (hV : IsEntourage V) :
    IsEntourage (entourageComp U V) := isEntourage_of_forall_refl fun x ↦ ⟨x, hU.refl x, hV.refl x⟩

/-- If $V$ is an entourage on $X$, then $U \subseteq U \circ V$ for any relation $U$ on $X$. -/
lemma subset_entourageComp_left {U V : Set (X × X)} (hV : IsEntourage V) :
    U ⊆ entourageComp U V := fun ⟨_, y⟩ hxy ↦ ⟨y, hxy, hV.refl y⟩

/-- If $U$ is an entourage on $X$, then $V \subseteq U \circ V$ for any relation $V$ on $X$. -/
lemma subset_entourageComp_right {U V : Set (X × X)} (hU : IsEntourage U) :
    V ⊆ entourageComp U V := fun ⟨x, _⟩ hxy ↦ ⟨x, hU.refl x, hxy⟩

/-- Monotonicity of relational composition `entourageComp` in both arguments. -/
lemma entourageComp_mono {U₁ U₂ V₁ V₂ : Set (X × X)} (hU : U₁ ⊆ U₂) (hV : V₁ ⊆ V₂) :
    entourageComp U₁ V₁ ⊆ entourageComp U₂ V₂ := fun ⟨_, _⟩ ⟨y, hxy, hyz⟩ ↦ ⟨y, hU hxy, hV hyz⟩

/-- The converse of a relational composition reverses the order of the factors:
$(U \circ V)^{-1} = V^{-1} \circ U^{-1}$. -/
@[simp, grind =]
lemma entourageSymm_entourageComp (U V : Set (X × X)) :
    entourageSymm (entourageComp U V) = entourageComp (entourageSymm V) (entourageSymm U) := by
  ext ⟨x, z⟩; simp only [mem_entourageSymm, mem_entourageComp, and_comm]

/-- Every point $x \in X$ belongs to its own point ball $B(x; U)$ whenever $U$ is an entourage on
$X$. -/
lemma self_mem_entouragePointBall {U : Set (X × X)} (hU : IsEntourage U) (x : X) :
    x ∈ entouragePointBall U x := hU.refl x

/-- Monotonicity of `entouragePointBall` in the relation argument: if $U \subseteq V$, then
$B(x; U) \subseteq B(x; V)$. -/
lemma entouragePointBall_mono {U V : Set (X × X)} (hUV : U ⊆ V) (x : X) :
    entouragePointBall U x ⊆ entouragePointBall V x := fun _ hy ↦ hUV hy

/-- The point ball of an intersection of relations is the intersection of their point balls. -/
@[simp, grind =]
lemma entouragePointBall_inter (U V : Set (X × X)) (x : X) :
    entouragePointBall (U ∩ V) x = entouragePointBall U x ∩ entouragePointBall V x := rfl

/-- The point ball of a union of relations is the union of their point balls. -/
@[simp, grind =]
lemma entouragePointBall_union (U V : Set (X × X)) (x : X) :
    entouragePointBall (U ∪ V) x = entouragePointBall U x ∪ entouragePointBall V x := rfl

/-- The point ball of an arbitrary intersection $\bigcap \mathcal{S}$ of relations is the
intersection of the point balls $B(x; U)$ for $U \in \mathcal{S}$. -/
@[simp, grind =]
lemma entouragePointBall_sInter (𝒮 : Set (Set (X × X))) (x : X) :
    entouragePointBall (⋂₀ 𝒮) x = ⋂ U ∈ 𝒮, entouragePointBall U x := by
  ext y; simp only [mem_entouragePointBall, Set.mem_sInter, Set.mem_iInter]

/-- Symmetry characterization of point balls under the converse relation:
$y \in B(x; U^{-1}) \iff x \in B(y; U)$. -/
lemma mem_entouragePointBall_entourageSymm {U : Set (X × X)} {x y : X} :
    y ∈ entouragePointBall (entourageSymm U) x ↔ x ∈ entouragePointBall U y := Iff.rfl

/-- For any entourage $U$ on $X$ and subset $A \subseteq X$, $A$ is contained in its $U$-set ball
$B(A; U)$. -/
lemma subset_entourageSetBall {U : Set (X × X)} (hU : IsEntourage U) (A : Set X) :
    A ⊆ entourageSetBall U A := fun a ha ↦ mem_entourageSetBall.mpr ⟨a, ha, hU.refl a⟩

/-- For any $x \in A$ and relation $U \subseteq X \times X$, the point ball $B(x; U)$ is contained
in the set ball $B(A; U)$. -/
lemma entouragePointBall_subset_entourageSetBall (U : Set (X × X)) {A : Set X} {x : X}
    (hx : x ∈ A) : entouragePointBall U x ⊆ entourageSetBall U A :=
  fun _ hy ↦ mem_entourageSetBall.mpr ⟨x, hx, hy⟩

/-- Monotonicity of `entourageSetBall` in the entourage argument: if $U \subseteq V$, then
$B(A; U) \subseteq B(A; V)$. -/
lemma entourageSetBall_mono_left {U V : Set (X × X)} (hUV : U ⊆ V) (A : Set X) :
    entourageSetBall U A ⊆ entourageSetBall V A := fun _ hy ↦ by
  rcases mem_entourageSetBall.mp hy with ⟨a, ha, hay⟩
  exact mem_entourageSetBall.mpr ⟨a, ha, hUV hay⟩

/-- Monotonicity of `entourageSetBall` in the subset argument: if $A \subseteq B$, then
$B(A; U) \subseteq B(B; U)$. -/
lemma entourageSetBall_mono_right (U : Set (X × X)) {A B : Set X} (hAB : A ⊆ B) :
    entourageSetBall U A ⊆ entourageSetBall U B := fun _ hy ↦ by
  rcases mem_entourageSetBall.mp hy with ⟨a, ha, hay⟩
  exact mem_entourageSetBall.mpr ⟨a, hAB ha, hay⟩

/-- Joint monotonicity of `entourageSetBall` in both the relation and subset arguments. -/
lemma entourageSetBall_mono {U V : Set (X × X)} {A B : Set X} (hUV : U ⊆ V) (hAB : A ⊆ B) :
    entourageSetBall U A ⊆ entourageSetBall V B :=
  Set.Subset.trans (entourageSetBall_mono_left hUV A) (entourageSetBall_mono_right V hAB)

/-- The set ball around a binary union of sets is the union of the set balls:
$B(A \cup B; U) = B(A; U) \cup B(B; U)$. -/
@[simp, grind =]
lemma entourageSetBall_union_right (U : Set (X × X)) (A B : Set X) :
    entourageSetBall U (A ∪ B) = entourageSetBall U A ∪ entourageSetBall U B := by
  ext y; simp [mem_entourageSetBall, or_and_right, exists_or]

/-- The set ball with respect to a binary union of relations is the union of the set balls:
$B(A; U \cup V) = B(A; U) \cup B(A; V)$. -/
@[simp, grind =]
lemma entourageSetBall_union_left (U V : Set (X × X)) (A : Set X) :
    entourageSetBall (U ∪ V) A = entourageSetBall U A ∪ entourageSetBall V A := by
  ext y; simp [mem_entourageSetBall, and_or_left, exists_or]

/-- Subdistributivity of `entourageSetBall` over binary set intersections:
$B(A \cap B; U) \subseteq B(A; U) \cap B(B; U)$. -/
lemma entourageSetBall_inter_subset_right (U : Set (X × X)) (A B : Set X) :
    entourageSetBall U (A ∩ B) ⊆ entourageSetBall U A ∩ entourageSetBall U B :=
  Set.subset_inter (entourageSetBall_mono_right U Set.inter_subset_left)
    (entourageSetBall_mono_right U Set.inter_subset_right)

/-- Subdistributivity of `entourageSetBall` over binary entourage intersections:
$B(A; U \cap V) \subseteq B(A; U) \cap B(A; V)$. -/
lemma entourageSetBall_inter_subset_left (U V : Set (X × X)) (A : Set X) :
    entourageSetBall (U ∩ V) A ⊆ entourageSetBall U A ∩ entourageSetBall V A :=
  Set.subset_inter (entourageSetBall_mono_left Set.inter_subset_left A)
    (entourageSetBall_mono_left Set.inter_subset_right A)

/-- The set ball with respect to a composite relation $U \circ V$ equals the nested set ball
$B(B(A; U); V)$. -/
@[simp, grind =]
lemma entourageSetBall_entourageComp (U V : Set (X × X)) (A : Set X) :
    entourageSetBall (entourageComp U V) A = entourageSetBall V (entourageSetBall U A) := by
  ext z
  simp only [mem_entourageSetBall, mem_entourageComp]
  exact ⟨fun ⟨a, ha, y, hay, hyz⟩ ↦ ⟨y, ⟨a, ha, hay⟩, hyz⟩,
    fun ⟨y, ⟨a, ha, hay⟩, hyz⟩ ↦ ⟨a, ha, y, hay, hyz⟩⟩

/-- The point ball at $x$ with respect to a composite relation $U \circ V$ equals the $V$-set ball
around the $U$-point ball $B(x; U)$. -/
@[simp, grind =]
lemma entouragePointBall_entourageComp (U V : Set (X × X)) (x : X) :
    entouragePointBall (entourageComp U V) x = entourageSetBall V (entouragePointBall U x) := by
  rw [← entourageSetBall_singleton, entourageSetBall_entourageComp, entourageSetBall_singleton]

end EntourageBallCalculus

section ConjugateUniformitiesAndContinuity

variable {X Y Z : Type*}

/-- Membership in the conjugate entourage family under `entourageSymm`: a relation $U$ belongs to
$\mathcal{U}^{-1}$ if and only if $U^{-1} \in \mathcal{U}$. -/
lemma mem_image_entourageSymm_iff {𝒰 : Set (Set (X × X))} {U : Set (X × X)} :
    U ∈ entourageSymm '' 𝒰 ↔ entourageSymm U ∈ 𝒰 := by
  refine ⟨?_, fun hU ↦ ⟨entourageSymm U, hU, entourageSymm_symm U⟩⟩
  rintro ⟨V, hV, rfl⟩
  simpa using hV

/-- Taking the conjugate entourage family twice recovers the original family $\mathcal{U}$. -/
@[simp, grind =]
lemma image_entourageSymm_image_entourageSymm (𝒰 : Set (Set (X × X))) :
    entourageSymm '' (entourageSymm '' 𝒰) = 𝒰 := by
  ext U; rw [mem_image_entourageSymm_iff, mem_image_entourageSymm_iff, entourageSymm_symm]

/-- If $\mathcal{U}$ is a pre-uniformity on $X$, then the conjugate family $\mathcal{U}^{-1}$
under `entourageSymm` is also a pre-uniformity on $X$. -/
lemma isPreUniformity_image_entourageSymm {𝒰 : Set (Set (X × X))} (h𝒰 : IsPreUniformity 𝒰) :
    IsPreUniformity (entourageSymm '' 𝒰) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_image_entourageSymm_iff, entourageSymm_univ]
    exact h𝒰.univ_mem
  · intro U hU
    exact isEntourage_entourageSymm_iff.mp (h𝒰.isEntourage (mem_image_entourageSymm_iff.mp hU))
  · intro U hU V hV
    rw [mem_image_entourageSymm_iff, entourageSymm_inter]
    exact h𝒰.inter_mem (mem_image_entourageSymm_iff.mp hU) (mem_image_entourageSymm_iff.mp hV)
  · intro U hU V hUV
    rw [mem_image_entourageSymm_iff]
    exact h𝒰.mem_of_superset (mem_image_entourageSymm_iff.mp hU) (entourageSymm_mono hUV)

/-- The conjugate family $\mathcal{U}^{-1}$ under `entourageSymm` is a pre-uniformity on $X$ if and
only if $\mathcal{U}$ is a pre-uniformity on $X$. -/
lemma isPreUniformity_image_entourageSymm_iff {𝒰 : Set (Set (X × X))} :
    IsPreUniformity (entourageSymm '' 𝒰) ↔ IsPreUniformity 𝒰 :=
  ⟨fun h ↦ image_entourageSymm_image_entourageSymm 𝒰 ▸ isPreUniformity_image_entourageSymm h,
    isPreUniformity_image_entourageSymm⟩

/-- If $\mathcal{U}$ is a quasi-uniformity on $X$, then the conjugate family $\mathcal{U}^{-1}$
under `entourageSymm` is also a quasi-uniformity on $X$. -/
lemma isQuasiUniformity_image_entourageSymm {𝒰 : Set (Set (X × X))} (h𝒰 : IsQuasiUniformity 𝒰) :
    IsQuasiUniformity (entourageSymm '' 𝒰) := by
  refine ⟨isPreUniformity_image_entourageSymm h𝒰.isPreUniformity, fun U hU ↦ ?_⟩
  obtain ⟨V, hV, hVV⟩ := h𝒰.exists_comp_subset (mem_image_entourageSymm_iff.mp hU)
  refine ⟨entourageSymm V, mem_image_entourageSymm_iff.mpr (by simpa using hV), ?_⟩
  rw [← entourageSymm_entourageComp]
  simpa using entourageSymm_mono hVV

/-- The conjugate family $\mathcal{U}^{-1}$ under `entourageSymm` is a quasi-uniformity on $X$ if
and only if $\mathcal{U}$ is a quasi-uniformity on $X$. -/
lemma isQuasiUniformity_image_entourageSymm_iff {𝒰 : Set (Set (X × X))} :
    IsQuasiUniformity (entourageSymm '' 𝒰) ↔ IsQuasiUniformity 𝒰 :=
  ⟨fun h ↦ image_entourageSymm_image_entourageSymm 𝒰 ▸ isQuasiUniformity_image_entourageSymm h,
    isQuasiUniformity_image_entourageSymm⟩

/-- In a symmetric uniformity $\mathcal{U}$, the converse $U^{-1}$ of every $U \in \mathcal{U}$
belongs to $\mathcal{U}$. -/
lemma entourageSymm_mem_of_isSymmetricUniformity {𝒰 : Set (Set (X × X))}
    (h𝒰 : IsSymmetricUniformity 𝒰) {U : Set (X × X)} (hU : U ∈ 𝒰) :
    entourageSymm U ∈ 𝒰 := by
  obtain ⟨V, hV, hVU⟩ := h𝒰.exists_symm_subset hU
  exact h𝒰.isPreUniformity.mem_of_superset hV (by simpa using entourageSymm_mono hVU)

/-- Every symmetric uniformity $\mathcal{U}$ is invariant under taking the conjugate entourage
family ($\mathcal{U}^{-1} = \mathcal{U}$ under `entourageSymm`). -/
lemma image_entourageSymm_eq_of_isSymmetricUniformity {𝒰 : Set (Set (X × X))}
    (h𝒰 : IsSymmetricUniformity 𝒰) : entourageSymm '' 𝒰 = 𝒰 := by
  ext U
  rw [mem_image_entourageSymm_iff]
  refine ⟨fun h ↦ ?_, entourageSymm_mem_of_isSymmetricUniformity h𝒰⟩
  simpa using entourageSymm_mem_of_isSymmetricUniformity h𝒰 h

/-- If $\mathcal{U}$ is a symmetric uniformity on $X$, then the conjugate family $\mathcal{U}^{-1}$
under `entourageSymm` is also a symmetric uniformity on $X$. -/
lemma isSymmetricUniformity_image_entourageSymm {𝒰 : Set (Set (X × X))}
    (h𝒰 : IsSymmetricUniformity 𝒰) : IsSymmetricUniformity (entourageSymm '' 𝒰) := by
  rwa [image_entourageSymm_eq_of_isSymmetricUniformity h𝒰]

/-- The conjugate family $\mathcal{U}^{-1}$ under `entourageSymm` is a symmetric uniformity on $X$
if and only if $\mathcal{U}$ is a symmetric uniformity on $X$. -/
lemma isSymmetricUniformity_image_entourageSymm_iff {𝒰 : Set (Set (X × X))} :
    IsSymmetricUniformity (entourageSymm '' 𝒰) ↔ IsSymmetricUniformity 𝒰 :=
  ⟨fun h ↦ image_entourageSymm_image_entourageSymm 𝒰 ▸ isSymmetricUniformity_image_entourageSymm h,
    isSymmetricUniformity_image_entourageSymm⟩

/-- The symmetrized entourage family $\mathcal{U}^s = \{W \subseteq X \times X \mid \exists U \in
\mathcal{U},\ U \cap U^{-1} \subseteq W\}$ generated by $\mathcal{U}$. -/
def symmetrizeUniformity (𝒰 : Set (Set (X × X))) : Set (Set (X × X)) :=
  {W : Set (X × X) | ∃ U ∈ 𝒰, U ∩ entourageSymm U ⊆ W}

/-- Definitional unfolding of `symmetrizeUniformity`. -/
lemma symmetrizeUniformity_def (𝒰 : Set (Set (X × X))) :
    symmetrizeUniformity 𝒰 = {W : Set (X × X) | ∃ U ∈ 𝒰, U ∩ entourageSymm U ⊆ W} := rfl

/-- Membership in `symmetrizeUniformity 𝒰`: $W \in \mathcal{U}^s \iff \exists U \in \mathcal{U},\
U \cap U^{-1} \subseteq W$. -/
@[grind =]
lemma mem_symmetrizeUniformity_iff {𝒰 : Set (Set (X × X))} {W : Set (X × X)} :
    W ∈ symmetrizeUniformity 𝒰 ↔ ∃ U ∈ 𝒰, U ∩ entourageSymm U ⊆ W := Iff.rfl

/-- Bridge from `symmetrizeUniformity` to `SetRel.inv`: a relation $W$ belongs to $\mathcal{U}^s$
if and only if $U \cap U^{-1} \subseteq W$ for some $U \in \mathcal{U}$. -/
theorem mem_symmetrizeUniformity_iff_setRelInv {𝒰 : Set (Set (X × X))} {W : Set (X × X)} :
    W ∈ symmetrizeUniformity 𝒰 ↔ ∃ U ∈ 𝒰, U ∩ SetRel.inv U ⊆ W := by
  simp [mem_symmetrizeUniformity_iff, entourageSymm_eq_inv]

/-- Every entourage family $\mathcal{U}$ is contained in its symmetrization $\mathcal{U}^s$
(`symmetrizeUniformity`). -/
lemma subset_symmetrizeUniformity (𝒰 : Set (Set (X × X))) :
    𝒰 ⊆ symmetrizeUniformity 𝒰 := fun U hU ↦ ⟨U, hU, Set.inter_subset_left⟩

/-- Symmetrizing an entourage family is idempotent: $(\mathcal{U}^s)^s = \mathcal{U}^s$. -/
@[simp, grind =]
theorem symmetrizeUniformity_symmetrizeUniformity (𝒰 : Set (Set (X × X))) :
    symmetrizeUniformity (symmetrizeUniformity 𝒰) = symmetrizeUniformity 𝒰 := by
  refine Set.Subset.antisymm ?_ (subset_symmetrizeUniformity _)
  rintro W ⟨V, ⟨U, hU, hUV⟩, hVW⟩
  refine ⟨U, hU, Set.Subset.trans (Set.subset_inter hUV ?_) hVW⟩
  have hsymm : entourageSymm (U ∩ entourageSymm U) ⊆ entourageSymm V := entourageSymm_mono hUV
  rwa [entourageSymm_inter, entourageSymm_symm, Set.inter_comm] at hsymm

/-- If $\mathcal{U}$ is a pre-uniformity on $X$, then its symmetrization $\mathcal{U}^s$ under
`symmetrizeUniformity` is a pre-uniformity on $X$. -/
lemma isPreUniformity_symmetrizeUniformity {𝒰 : Set (Set (X × X))} (h𝒰 : IsPreUniformity 𝒰) :
    IsPreUniformity (symmetrizeUniformity 𝒰) := by
  refine ⟨subset_symmetrizeUniformity 𝒰 h𝒰.univ_mem, ?_, ?_, ?_⟩
  · rintro W ⟨U, hU, hUW⟩
    have hU_ent : IsEntourage U := h𝒰.isEntourage hU
    exact (hU_ent.inter (isEntourage_entourageSymm hU_ent)).mono hUW
  · rintro W₁ ⟨U₁, hU₁, hW₁⟩ W₂ ⟨U₂, hU₂, hW₂⟩
    refine ⟨U₁ ∩ U₂, h𝒰.inter_mem hU₁ hU₂, ?_⟩
    rintro p ⟨⟨hp1, hp2⟩, hp1s, hp2s⟩
    exact ⟨hW₁ ⟨hp1, hp1s⟩, hW₂ ⟨hp2, hp2s⟩⟩
  · rintro W ⟨U, hU, hUW⟩ V hWV
    exact ⟨U, hU, Set.Subset.trans hUW hWV⟩

/-- If $\mathcal{U}$ is a quasi-uniformity on $X$, then its symmetrization $\mathcal{U}^s$ under
`symmetrizeUniformity` is a quasi-uniformity on $X$. -/
lemma isQuasiUniformity_symmetrizeUniformity {𝒰 : Set (Set (X × X))} (h𝒰 : IsQuasiUniformity 𝒰) :
    IsQuasiUniformity (symmetrizeUniformity 𝒰) := by
  refine ⟨isPreUniformity_symmetrizeUniformity h𝒰.isPreUniformity, ?_⟩
  rintro W ⟨U, hU, hUW⟩
  obtain ⟨V, hV, hVV⟩ := h𝒰.exists_comp_subset hU
  refine ⟨V ∩ entourageSymm V, ⟨V, hV, Set.Subset.rfl⟩, ?_⟩
  refine Set.Subset.trans (Set.subset_inter ?_ ?_) hUW
  · exact Set.Subset.trans (entourageComp_mono Set.inter_subset_left Set.inter_subset_left) hVV
  · have hsymm : entourageComp (entourageSymm V) (entourageSymm V) ⊆ entourageSymm U := by
      rw [← entourageSymm_entourageComp]
      exact entourageSymm_mono hVV
    exact Set.Subset.trans (entourageComp_mono Set.inter_subset_right Set.inter_subset_right) hsymm

/-- If $\mathcal{U}$ is a quasi-uniformity on $X$, then its symmetrization $\mathcal{U}^s$ under
`symmetrizeUniformity` is a symmetric uniformity on $X$. -/
theorem isSymmetricUniformity_symmetrizeUniformity {𝒰 : Set (Set (X × X))}
    (h𝒰 : IsQuasiUniformity 𝒰) : IsSymmetricUniformity (symmetrizeUniformity 𝒰) := by
  refine ⟨isQuasiUniformity_symmetrizeUniformity h𝒰, ?_⟩
  rintro W ⟨U, hU, hUW⟩
  refine ⟨U ∩ entourageSymm U, ⟨U, hU, Set.Subset.rfl⟩, Set.Subset.trans ?_ hUW⟩
  rw [entourageSymm_inter, entourageSymm_symm, Set.inter_comm]

/-- Every symmetric uniformity $\mathcal{U}$ is fixed by `symmetrizeUniformity`. -/
theorem symmetrizeUniformity_eq_of_isSymmetricUniformity {𝒰 : Set (Set (X × X))}
    (h𝒰 : IsSymmetricUniformity 𝒰) : symmetrizeUniformity 𝒰 = 𝒰 := by
  refine Set.Subset.antisymm ?_ (subset_symmetrizeUniformity 𝒰)
  rintro W ⟨U, hU, hUW⟩
  exact h𝒰.isPreUniformity.mem_of_superset
    (h𝒰.isPreUniformity.inter_mem hU (entourageSymm_mem_of_isSymmetricUniformity h𝒰 hU)) hUW

variable (X) in
/-- For any uniform space $X$, `symmetrizeUniformity` leaves `(uniformity X).sets` unchanged. -/
@[simp, grind =]
theorem symmetrizeUniformity_uniformity [UniformSpace X] :
    symmetrizeUniformity (uniformity X).sets = (uniformity X).sets :=
  symmetrizeUniformity_eq_of_isSymmetricUniformity (isSymmetricUniformity_uniformity X)

/-- Pulling back a relation along the identity map leaves the relation unchanged. -/
@[simp, grind =]
lemma entouragePreimage_id (U : Set (X × X)) : entouragePreimage id U = U := rfl

/-- Pulling back a relation along a composite map $g \circ f$ equals the iterated pullback along $g$
and then $f$. -/
@[simp, grind =]
lemma entouragePreimage_comp (f : X → Y) (g : Y → Z) (W : Set (Z × Z)) :
    entouragePreimage (g ∘ f) W = entouragePreimage f (entouragePreimage g W) := rfl

/-- The pullback of the universal relation $Y \times Y$ along any map $f : X \to Y$ is
$X \times X$. -/
@[simp, grind =]
lemma entouragePreimage_univ (f : X → Y) : entouragePreimage f Set.univ = Set.univ := rfl

/-- `entouragePreimage` commutes with binary intersections of relations. -/
@[simp, grind =]
lemma entouragePreimage_inter (f : X → Y) (U V : Set (Y × Y)) :
    entouragePreimage f (U ∩ V) = entouragePreimage f U ∩ entouragePreimage f V := rfl

/-- Monotonicity of `entouragePreimage` in the relation argument. -/
lemma entouragePreimage_mono (f : X → Y) {U V : Set (Y × Y)} (hUV : U ⊆ V) :
    entouragePreimage f U ⊆ entouragePreimage f V := fun _ hp ↦ hUV hp

/-- `entourageSymm` commutes with `entouragePreimage`:
$((f \times f)^{-1}(V))^{-1} = (f \times f)^{-1}(V^{-1})$. -/
@[simp, grind =]
lemma entourageSymm_entouragePreimage (f : X → Y) (V : Set (Y × Y)) :
    entourageSymm (entouragePreimage f V) = entouragePreimage f (entourageSymm V) := rfl

/-- Submultiplicativity of `entouragePreimage` under relational composition:
$(f \times f)^{-1}(U) \circ (f \times f)^{-1}(V) \subseteq (f \times f)^{-1}(U \circ V)$. -/
lemma entourageComp_entouragePreimage_subset (f : X → Y) (U V : Set (Y × Y)) :
    entourageComp (entouragePreimage f U) (entouragePreimage f V) ⊆
      entouragePreimage f (entourageComp U V) := fun ⟨_, _⟩ ⟨x₂, hx₁₂, hx₂₃⟩ ↦ ⟨f x₂, hx₁₂, hx₂₃⟩

/-- The identity map on $X$ is entourage uniformly continuous with respect to any entourage family
$\mathcal{U}$. -/
lemma isEntourageUniformContinuous_id (𝒰 : Set (Set (X × X))) :
    IsEntourageUniformContinuous 𝒰 𝒰 id := fun _ hU ↦ by simpa using hU

/-- The composition of two entourage uniformly continuous maps is entourage uniformly continuous. -/
lemma IsEntourageUniformContinuous.comp {𝒰 : Set (Set (X × X))} {𝒱 : Set (Set (Y × Y))}
    {𝒲 : Set (Set (Z × Z))} {f : X → Y} {g : Y → Z}
    (hg : IsEntourageUniformContinuous 𝒱 𝒲 g) (hf : IsEntourageUniformContinuous 𝒰 𝒱 f) :
    IsEntourageUniformContinuous 𝒰 𝒲 (g ∘ f) := fun W hW ↦ by
  rw [entouragePreimage_comp]
  exact hf (entouragePreimage g W) (hg W hW)

end ConjugateUniformitiesAndContinuity

section NonVacuityAndSeparation

/-- The unit-band relation $\{(x, y) \in \mathbb{R} \times \mathbb{R} \mid |x - y| \le 1\}$ is an
entourage on $\mathbb{R}$. -/
theorem isEntourage_unitBand_real : IsEntourage {p : ℝ × ℝ | |p.1 - p.2| ≤ 1} :=
  isEntourage_of_forall_refl fun _ ↦ by simp

/-- The shifted band $\{(x, y) \in \mathbb{R} \times \mathbb{R} \mid |x - 1| \le 1 / 2\}$ is not an
entourage on $\mathbb{R}$. -/
theorem not_isEntourage_shiftedHalfBand_real :
    ¬ IsEntourage {p : ℝ × ℝ | |p.1 - 1| ≤ 1 / 2} := fun h ↦ by
  have h0 := h.refl 0
  norm_num at h0

/-- The two-element family $\{\Delta_{\mathbb{R}}, \mathbb{R} \times \mathbb{R}\}$ fails superset
closure and is not a pre-uniformity on $\mathbb{R}$. -/
theorem not_isPreUniformity_pair_diagonal_univ_real :
    ¬ IsPreUniformity ({Set.diagonal ℝ, Set.univ} : Set (Set (ℝ × ℝ))) := by
  intro h
  have hsub : Set.diagonal ℝ ⊆ {p : ℝ × ℝ | p.1 ≤ p.2} :=
    isEntourage_iff.mp (isEntourage_of_forall_refl fun _ ↦ by simp)
  rcases h.mem_of_superset (Or.inl rfl) hsub with hdiag | huniv
  · have h01 := Set.ext_iff.mp hdiag (0, 1)
    norm_num at h01
  · have h10 := Set.ext_iff.mp huniv (1, 0)
    norm_num at h10

/-- The principal filter on $\mathbb{R} \times \mathbb{R}$ generated by the unit band
$\{(x, y) \mid |x - y| \le 1\}$ is a pre-uniformity on $\mathbb{R}$. -/
theorem isPreUniformity_unitBandFilter_real :
    IsPreUniformity {U : Set (ℝ × ℝ) | {p : ℝ × ℝ | |p.1 - p.2| ≤ 1} ⊆ U} :=
  isPreUniformity_iff.mpr ⟨Set.subset_univ _,
    fun _ hU ↦ isEntourage_unitBand_real.mono hU,
    fun _ hU _ hV ↦ Set.subset_inter hU hV,
    fun _ hU _ hUV ↦ Set.Subset.trans hU hUV⟩

/-- The principal pre-uniformity generated by $\{(x, y) \mid |x - y| \le 1\}$ on $\mathbb{R}$ fails
the composition-halving axiom and is not a quasi-uniformity. -/
theorem not_isQuasiUniformity_unitBandFilter_real :
    ¬ IsQuasiUniformity {U : Set (ℝ × ℝ) | {p : ℝ × ℝ | |p.1 - p.2| ≤ 1} ⊆ U} := by
  intro h
  obtain ⟨V, hV, hVV⟩ := h.exists_comp_subset (U := {p : ℝ × ℝ | |p.1 - p.2| ≤ 1}) .rfl
  have h02 : ((0 : ℝ), (2 : ℝ)) ∈ {p : ℝ × ℝ | |p.1 - p.2| ≤ 1} :=
    hVV (mem_entourageComp.mpr ⟨1, hV (by norm_num), hV (by norm_num)⟩)
  norm_num at h02

/-- Strict separation between `IsPreUniformity` and `IsQuasiUniformity` on $\mathbb{R}$. -/
theorem exists_isPreUniformity_and_not_isQuasiUniformity_real :
    ∃ 𝒰 : Set (Set (ℝ × ℝ)), IsPreUniformity 𝒰 ∧ ¬ IsQuasiUniformity 𝒰 :=
  ⟨_, isPreUniformity_unitBandFilter_real, not_isQuasiUniformity_unitBandFilter_real⟩

/-- The asymmetric upper-order filter $\{U \subseteq \mathbb{R} \times \mathbb{R} \mid \forall x \le
y,\ (x, y) \in U\}$ is a quasi-uniformity on $\mathbb{R}$. -/
theorem isQuasiUniformity_leFilter_real :
    IsQuasiUniformity {U : Set (ℝ × ℝ) | ∀ x y : ℝ, x ≤ y → (x, y) ∈ U} := by
  rw [isQuasiUniformity_iff, isPreUniformity_iff]
  refine ⟨⟨fun _ _ _ ↦ trivial,
    fun _ hU ↦ isEntourage_of_forall_refl fun x ↦ hU x x le_rfl,
    fun _ hU _ hV x y hxy ↦ ⟨hU x y hxy, hV x y hxy⟩,
    fun _ hU _ hUV x y hxy ↦ hUV (hU x y hxy)⟩, fun U hU ↦ ?_⟩
  refine ⟨{p : ℝ × ℝ | p.1 ≤ p.2}, fun _ _ hxy ↦ hxy, fun _ hp ↦ ?_⟩
  obtain ⟨y, hxy, hyz⟩ := mem_entourageComp.mp hp
  exact hU _ _ (le_trans hxy hyz)

/-- The asymmetric upper-order quasi-uniformity on $\mathbb{R}$ is not a symmetric uniformity. -/
theorem not_isSymmetricUniformity_leFilter_real :
    ¬ IsSymmetricUniformity {U : Set (ℝ × ℝ) | ∀ x y : ℝ, x ≤ y → (x, y) ∈ U} := by
  intro h
  obtain ⟨V, hV, hVU⟩ :=
    h.exists_symm_subset (U := {p : ℝ × ℝ | p.1 ≤ p.2}) (fun _ _ hxy ↦ hxy)
  have h10 : ((1 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | p.1 ≤ p.2} :=
    hVU (mem_entourageSymm.mpr (hV 0 1 zero_le_one))
  norm_num at h10

/-- Strict separation between `IsQuasiUniformity` and `IsSymmetricUniformity` on $\mathbb{R}$. -/
theorem exists_isQuasiUniformity_and_not_isSymmetricUniformity_real :
    ∃ 𝒰 : Set (Set (ℝ × ℝ)), IsQuasiUniformity 𝒰 ∧ ¬ IsSymmetricUniformity 𝒰 :=
  ⟨_, isQuasiUniformity_leFilter_real, not_isSymmetricUniformity_leFilter_real⟩

/-- Symmetrizing the asymmetric upper-order quasi-uniformity on $\mathbb{R}$ produces a symmetric
uniformity. -/
theorem isSymmetricUniformity_symmetrize_leFilter_real :
    IsSymmetricUniformity
      (symmetrizeUniformity {U : Set (ℝ × ℝ) | ∀ x y : ℝ, x ≤ y → (x, y) ∈ U}) :=
  isSymmetricUniformity_symmetrizeUniformity isQuasiUniformity_leFilter_real

/-- Symmetrizing the unit-band pre-uniformity on $\mathbb{R}$ does not yield a symmetric uniformity
because the triangle axiom fails. -/
theorem not_isSymmetricUniformity_symmetrize_unitBandFilter_real :
    ¬ IsSymmetricUniformity
      (symmetrizeUniformity {U : Set (ℝ × ℝ) | {p : ℝ × ℝ | |p.1 - p.2| ≤ 1} ⊆ U}) := by
  intro h
  let U₀ : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1 - p.2| ≤ 1}
  have hmem : U₀ ∈ symmetrizeUniformity {U : Set (ℝ × ℝ) | U₀ ⊆ U} :=
    subset_symmetrizeUniformity _ Set.Subset.rfl
  rcases h.isQuasiUniformity.exists_comp_subset hmem with ⟨V, ⟨U, hU, hUV⟩, hVV⟩
  have h01 : ((0 : ℝ), (1 : ℝ)) ∈ V := hUV ⟨hU (by norm_num), hU (by norm_num)⟩
  have h12 : ((1 : ℝ), (2 : ℝ)) ∈ V := hUV ⟨hU (by norm_num), hU (by norm_num)⟩
  have h02 : ((0 : ℝ), (2 : ℝ)) ∈ U₀ := hVV (mem_entourageComp.mpr ⟨1, h01, h12⟩)
  have h02' := Set.mem_ofPred_eq.mp h02
  norm_num at h02'

/-- Linear scaling $x \mapsto 2 x$ on $\mathbb{R}$ is entourage uniformly continuous with respect to
the standard metric uniformity. -/
theorem isEntourageUniformContinuous_two_mul_real :
    IsEntourageUniformContinuous (uniformity ℝ).sets (uniformity ℝ).sets
      (fun x : ℝ ↦ 2 * x) := by
  rw [isEntourageUniformContinuous_uniformity_iff, Metric.uniformContinuous_iff]
  refine fun ε hε ↦ ⟨ε / 2, half_pos hε, fun {a b} hab ↦ ?_⟩
  rw [Real.dist_eq] at hab ⊢
  rw [← mul_sub, abs_mul, abs_of_pos zero_lt_two]
  linarith

/-- Squaring $x \mapsto x^2$ on $\mathbb{R}$ is not entourage uniformly continuous with respect to
the standard metric uniformity. -/
theorem not_isEntourageUniformContinuous_sq_real :
    ¬ IsEntourageUniformContinuous (uniformity ℝ).sets (uniformity ℝ).sets
      (fun x : ℝ ↦ x ^ 2) := by
  rw [isEntourageUniformContinuous_uniformity_iff, Metric.uniformContinuous_iff]
  intro h
  obtain ⟨δ, hδ, hdist⟩ := h 1 zero_lt_one
  have hxy : dist (1 / δ + δ / 2) (1 / δ) < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    linarith
  have hsq := hdist hxy
  rw [Real.dist_eq] at hsq
  have hcalc : (1 / δ + δ / 2) ^ 2 - (1 / δ) ^ 2 = 1 + δ ^ 2 / 4 := by field_simp; ring
  linarith [le_abs_self ((1 / δ + δ / 2) ^ 2 - (1 / δ) ^ 2), sq_nonneg δ]

end NonVacuityAndSeparation
