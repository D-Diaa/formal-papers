module

public import PaperLib.AlgebraicGeometry.Singularity.SchemeStratification.Frontier

/-!
# Semicontinuous Poset Maps and Poset-Indexed Frontier Stratifications

This module develops specialization-closed poset stratifications, Grothendieck--Katz upper-closed
poset maps, and exact poset stratifications satisfying the closure-order property on arbitrary
topological spaces and preorders or partial orders. It unifies the opposite-order conventions of
Ekedahl--Oort Bruhat stratifications (where downward intervals are closed) and Grothendieck--Katz
Newton polygon stratifications (where upward polygon intervals are closed), bridges exact poset
stratifications to `PaperLib.TopologicalSpace.IsFrontierStratification` and
`PaperLib.TopologicalSpace.IsConstructibleRel`, establishes locally closed, closed
minimal/maximal, and open/dense generic stratum properties over finite posets, proves continuous
pullback and monotone poset pushforward stability, and constructs concrete `[Nontrivial]` Euclidean
separating witnesses.

## Main declarations

* `PaperLib.TopologicalSpace.posetStratum`, `PaperLib.TopologicalSpace.posetSublevel`,
  `PaperLib.TopologicalSpace.posetStrictSublevel`, `PaperLib.TopologicalSpace.posetSuperlevel`,
  `PaperLib.TopologicalSpace.posetStrictSuperlevel`: fiber strata, closed-direction sublevel and
  superlevel loci, and strict boundary sublevel and superlevel loci of a poset-valued map
  $\tau : X \to P$.
* `PaperLib.TopologicalSpace.IsSublevelClosed`,
  `PaperLib.TopologicalSpace.IsGrothendieckKatzUpperClosed`,
  `PaperLib.TopologicalSpace.IsExactPosetStratification`,
  `PaperLib.TopologicalSpace.HasClosureOrderProperty`: specialization lower-semicontinuity,
  Grothendieck--Katz upper-closedness, `OrderDual` equivalence
  `PaperLib.TopologicalSpace.isGrothendieckKatzUpperClosed_iff_orderDual`, exact closure
  stratifications, and the nonempty closure-order property.
* `PaperLib.TopologicalSpace.isClosed_posetStrictSublevel`,
  `PaperLib.TopologicalSpace.isLocallyClosed_posetStratum`,
  `PaperLib.TopologicalSpace.isClosed_posetStratum_of_isMin`,
  `PaperLib.TopologicalSpace.isOpen_posetStratum_of_isTop`,
  `PaperLib.TopologicalSpace.isLocallyClosed_posetStratum_of_upperClosed`,
  `PaperLib.TopologicalSpace.isClosed_posetStratum_of_isMax`,
  `PaperLib.TopologicalSpace.isOpen_posetStratum_of_isBot`: locally closed strata, closed
  minimal/maximal strata, and open extremal strata over finite posets.
* `PaperLib.TopologicalSpace.IsExactPosetStratification.isFrontierStratification`,
  `PaperLib.TopologicalSpace.HasClosureOrderProperty.isFrontierStratification`,
  `PaperLib.TopologicalSpace.IsExactPosetStratification.closure_incidence_tfae`,
  `PaperLib.TopologicalSpace.IsExactPosetStratification.dense_posetStratum_of_isTop`: frontier
  stratification bridge, three-way closure-incidence equivalence, and density of the generic
  stratum.
* `PaperLib.TopologicalSpace.IsSublevelClosed.comp_continuous`,
  `PaperLib.TopologicalSpace.isConstructibleRel_posetStratum_comp`,
  `PaperLib.TopologicalSpace.posetSublevel_comp_eq_biUnion`,
  `PaperLib.TopologicalSpace.IsSublevelClosed.map_of_finite`,
  `PaperLib.TopologicalSpace.IsGrothendieckKatzUpperClosed.map_of_finite`: continuous pullback,
  relative constructibility of pushforward fibers, and monotone pushforward semicontinuity over
  finite posets.
* `PaperLib.TopologicalSpace.planeFlagMap`,
  `PaperLib.TopologicalSpace.instIsExactPosetStratificationPlaneFlagMap`,
  `PaperLib.TopologicalSpace.realConstZeroFinTwo`,
  `PaperLib.TopologicalSpace.realPosStepFinTwo`: three-stratum Euclidean flag stratification on
  $\mathbb{R}^2$ and separating real witnesses for `IsSublevelClosed` versus
  `IsExactPosetStratification`.
-/

public section

open Function OrderDual Set

namespace PaperLib.TopologicalSpace

/-! ### Fibers, sublevel/superlevel loci, and semicontinuity classes -/

section LociDefs

variable {X P : Type*}

section SetFibers

/-- For a map $\tau : X \to P$ and $b \in P$, the fiber stratum
$X_b(\tau) = \{x \in X \mid \tau(x) = b\}$. -/
@[expose]
def posetStratum (τ : X → P) (b : P) : Set X := {x | τ x = b}

/-- Definitional unfolding of `PaperLib.TopologicalSpace.posetStratum`. -/
theorem posetStratum_def (τ : X → P) (b : P) : posetStratum τ b = {x | τ x = b} := rfl

/-- Membership characterization for `PaperLib.TopologicalSpace.posetStratum`. -/
@[simp, grind =] theorem mem_posetStratum_iff {τ : X → P} {b : P} {x : X} :
    x ∈ posetStratum τ b ↔ τ x = b := Iff.rfl

/-- Each stratum `posetStratum τ b` is the singleton preimage $\tau^{-1}(\{b\})$. -/
theorem posetStratum_eq_preimage (τ : X → P) (b : P) :
    posetStratum τ b = τ ⁻¹' {b} := rfl

/-- Distinct indices in $P$ have disjoint fiber strata in $X$. -/
theorem pairwise_disjoint_posetStratum (τ : X → P) :
    Pairwise (Disjoint on posetStratum τ) := fun _ _ hne ↦
  disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)

/-- The fiber strata `(posetStratum τ b)_{b : P}` partition `Set.univ`. -/
@[simp]
theorem iUnion_posetStratum (τ : X → P) :
    (⋃ b, posetStratum τ b) = univ :=
  eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨τ x, rfl⟩

/-- Pulling back a fiber stratum along $f : Y \to X$ yields the stratum of $\tau \circ f$. -/
theorem preimage_posetStratum {Y : Type*} (f : Y → X) (τ : X → P) (b : P) :
    f ⁻¹' posetStratum τ b = posetStratum (τ ∘ f) b := rfl

/-- Fiber strata are invariant under passing to the opposite type $P^{\mathrm{op}}$. -/
@[simp]
theorem posetStratum_toDual_comp (τ : X → P) (b : P) :
    posetStratum (toDual ∘ τ) (toDual b) = posetStratum τ b :=
  Set.ext fun _ ↦ toDual.injective.eq_iff

end SetFibers

section PreorderLoci

variable [Preorder P]

/-- For $\tau : X \to P$ into a preorder and $b \in P$, the downward sublevel locus
$X_{\le b}(\tau) = \{x \in X \mid \tau(x) \le b\}$. -/
@[expose]
def posetSublevel (τ : X → P) (b : P) : Set X := {x | τ x ≤ b}

/-- Definitional unfolding of `PaperLib.TopologicalSpace.posetSublevel`. -/
theorem posetSublevel_def (τ : X → P) (b : P) : posetSublevel τ b = {x | τ x ≤ b} := rfl

/-- Membership characterization for `PaperLib.TopologicalSpace.posetSublevel`. -/
@[simp, grind =] theorem mem_posetSublevel_iff {τ : X → P} {b : P} {x : X} :
    x ∈ posetSublevel τ b ↔ τ x ≤ b := Iff.rfl

/-- `posetSublevel τ b` is the preimage $\tau^{-1}(Iic\,b)$. -/
theorem posetSublevel_eq_preimage (τ : X → P) (b : P) :
    posetSublevel τ b = τ ⁻¹' Iic b := rfl

/-- The assignment $b \mapsto X_{\le b}(\tau)$ is monotone in $b \in P$. -/
theorem posetSublevel_mono (τ : X → P) : Monotone (posetSublevel τ) :=
  fun _ _ hab _ hx ↦ le_trans hx hab

/-- Every fiber stratum $X_b(\tau)$ is contained in its sublevel locus $X_{\le b}(\tau)$. -/
theorem posetStratum_subset_posetSublevel (τ : X → P) (b : P) :
    posetStratum τ b ⊆ posetSublevel τ b :=
  fun _ hx ↦ le_of_eq hx

/-- For $\tau : X \to P$ into a preorder and $b \in P$, the strict boundary sublevel locus
$X_{< b}(\tau) = \{x \in X \mid \tau(x) < b\}$. -/
@[expose]
def posetStrictSublevel (τ : X → P) (b : P) : Set X := {x | τ x < b}

/-- Definitional unfolding of `PaperLib.TopologicalSpace.posetStrictSublevel`. -/
theorem posetStrictSublevel_def (τ : X → P) (b : P) :
    posetStrictSublevel τ b = {x | τ x < b} := rfl

/-- Membership characterization for `PaperLib.TopologicalSpace.posetStrictSublevel`. -/
@[simp, grind =] theorem mem_posetStrictSublevel_iff {τ : X → P} {b : P} {x : X} :
    x ∈ posetStrictSublevel τ b ↔ τ x < b := Iff.rfl

/-- `posetStrictSublevel τ b` is the preimage $\tau^{-1}(Iio\,b)$. -/
theorem posetStrictSublevel_eq_preimage (τ : X → P) (b : P) :
    posetStrictSublevel τ b = τ ⁻¹' Iio b := rfl

/-- Every strict sublevel locus $X_{< b}(\tau)$ is contained in $X_{\le b}(\tau)$. -/
theorem posetStrictSublevel_subset_posetSublevel (τ : X → P) (b : P) :
    posetStrictSublevel τ b ⊆ posetSublevel τ b :=
  fun _ hx ↦ le_of_lt hx

/-- For $\tau : X \to P$ into a preorder and $b \in P$, the upward superlevel locus
$X_{\ge b}(\tau) = \{x \in X \mid b \le \tau(x)\}$. -/
@[expose]
def posetSuperlevel (τ : X → P) (b : P) : Set X := {x | b ≤ τ x}

/-- Definitional unfolding of `PaperLib.TopologicalSpace.posetSuperlevel`. -/
theorem posetSuperlevel_def (τ : X → P) (b : P) : posetSuperlevel τ b = {x | b ≤ τ x} := rfl

/-- Membership characterization for `PaperLib.TopologicalSpace.posetSuperlevel`. -/
@[simp, grind =] theorem mem_posetSuperlevel_iff {τ : X → P} {b : P} {x : X} :
    x ∈ posetSuperlevel τ b ↔ b ≤ τ x := Iff.rfl

/-- `posetSuperlevel τ b` is the preimage $\tau^{-1}(Ici\,b)$. -/
theorem posetSuperlevel_eq_preimage (τ : X → P) (b : P) :
    posetSuperlevel τ b = τ ⁻¹' Ici b := rfl

/-- The assignment $b \mapsto X_{\ge b}(\tau)$ is antitone in $b \in P$. -/
theorem posetSuperlevel_anti (τ : X → P) : Antitone (posetSuperlevel τ) :=
  fun _ _ hab _ hx ↦ le_trans hab hx

/-- Every fiber stratum $X_b(\tau)$ is contained in its superlevel locus $X_{\ge b}(\tau)$. -/
theorem posetStratum_subset_posetSuperlevel (τ : X → P) (b : P) :
    posetStratum τ b ⊆ posetSuperlevel τ b :=
  fun _ hx ↦ ge_of_eq hx

/-- For $\tau : X \to P$ into a preorder and $b \in P$, the strict superlevel locus
$X_{> b}(\tau) = \{x \in X \mid b < \tau(x)\}$. -/
@[expose]
def posetStrictSuperlevel (τ : X → P) (b : P) : Set X := {x | b < τ x}

/-- Definitional unfolding of `PaperLib.TopologicalSpace.posetStrictSuperlevel`. -/
theorem posetStrictSuperlevel_def (τ : X → P) (b : P) :
    posetStrictSuperlevel τ b = {x | b < τ x} := rfl

/-- Membership characterization for `PaperLib.TopologicalSpace.posetStrictSuperlevel`. -/
@[simp, grind =] theorem mem_posetStrictSuperlevel_iff {τ : X → P} {b : P} {x : X} :
    x ∈ posetStrictSuperlevel τ b ↔ b < τ x := Iff.rfl

/-- `posetStrictSuperlevel τ b` is the preimage $\tau^{-1}(Ioi\,b)$. -/
theorem posetStrictSuperlevel_eq_preimage (τ : X → P) (b : P) :
    posetStrictSuperlevel τ b = τ ⁻¹' Ioi b := rfl

/-- Every strict superlevel locus $X_{> b}(\tau)$ is contained in $X_{\ge b}(\tau)$. -/
theorem posetStrictSuperlevel_subset_posetSuperlevel (τ : X → P) (b : P) :
    posetStrictSuperlevel τ b ⊆ posetSuperlevel τ b :=
  fun _ hx ↦ le_of_lt hx

/-- Sublevel loci in $P^{\mathrm{op}}$ coincide with superlevel loci in $P$. -/
@[simp]
theorem posetSublevel_toDual_comp (τ : X → P) (b : P) :
    posetSublevel (toDual ∘ τ) (toDual b) = posetSuperlevel τ b := rfl

/-- Superlevel loci in $P^{\mathrm{op}}$ coincide with sublevel loci in $P$. -/
@[simp]
theorem posetSuperlevel_toDual_comp (τ : X → P) (b : P) :
    posetSuperlevel (toDual ∘ τ) (toDual b) = posetSublevel τ b := rfl

/-- Strict sublevel loci in $P^{\mathrm{op}}$ coincide with strict superlevel loci in $P$. -/
@[simp]
theorem posetStrictSublevel_toDual_comp (τ : X → P) (b : P) :
    posetStrictSublevel (toDual ∘ τ) (toDual b) = posetStrictSuperlevel τ b := rfl

/-- Strict superlevel loci in $P^{\mathrm{op}}$ coincide with strict sublevel loci in $P$. -/
@[simp]
theorem posetStrictSuperlevel_toDual_comp (τ : X → P) (b : P) :
    posetStrictSuperlevel (toDual ∘ τ) (toDual b) = posetStrictSublevel τ b := rfl

/-- Pulling back a sublevel locus along $f : Y \to X$ yields the sublevel locus of
$\tau \circ f$. -/
theorem preimage_posetSublevel {Y : Type*} (f : Y → X) (τ : X → P) (b : P) :
    f ⁻¹' posetSublevel τ b = posetSublevel (τ ∘ f) b := rfl

/-- Pulling back a superlevel locus along $f : Y \to X$ yields the superlevel locus of
$\tau \circ f$. -/
theorem preimage_posetSuperlevel {Y : Type*} (f : Y → X) (τ : X → P) (b : P) :
    f ⁻¹' posetSuperlevel τ b = posetSuperlevel (τ ∘ f) b := rfl

end PreorderLoci

end LociDefs

section SemicontinuityClasses

/-- A map $\tau : X \to P$ from a topological space into a preorder is specialization
lower-semicontinuous (or sublevel-closed) if every sublevel locus $X_{\le b}(\tau)$ is closed in
$X$. -/
class IsSublevelClosed {X P : Type*} [TopologicalSpace X] [Preorder P] (τ : X → P) : Prop where
  /-- Every downward sublevel locus $X_{\le b}(\tau)$ is closed in $X$. -/
  isClosed_posetSublevel : ∀ b : P, IsClosed (posetSublevel τ b)

/-- Characterization of `PaperLib.TopologicalSpace.IsSublevelClosed` by closedness of every
downward sublevel locus. -/
@[grind =]
theorem isSublevelClosed_iff {X P : Type*} [TopologicalSpace X] [Preorder P] {τ : X → P} :
    IsSublevelClosed τ ↔ ∀ b : P, IsClosed (posetSublevel τ b) :=
  ⟨fun h ↦ h.isClosed_posetSublevel, fun h ↦ ⟨h⟩⟩

/-- Dually, a map $\tau : X \to P$ from a topological space into a preorder is Grothendieck--Katz
upper-closed if every superlevel locus $X_{\ge b}(\tau)$ is closed in $X$. -/
class IsGrothendieckKatzUpperClosed {X P : Type*} [TopologicalSpace X] [Preorder P]
    (τ : X → P) : Prop where
  /-- Every upward superlevel locus $X_{\ge b}(\tau)$ is closed in $X$. -/
  isClosed_posetSuperlevel : ∀ b : P, IsClosed (posetSuperlevel τ b)

/-- Characterization of `PaperLib.TopologicalSpace.IsGrothendieckKatzUpperClosed` by closedness
of every upward superlevel locus. -/
@[grind =]
theorem isGrothendieckKatzUpperClosed_iff {X P : Type*} [TopologicalSpace X] [Preorder P]
    {τ : X → P} :
    IsGrothendieckKatzUpperClosed τ ↔ ∀ b : P, IsClosed (posetSuperlevel τ b) :=
  ⟨fun h ↦ h.isClosed_posetSuperlevel, fun h ↦ ⟨h⟩⟩

/-- Grothendieck--Katz upper-closedness of $\tau : X \to P$ is equivalent to sublevel-closedness
of the dualized map $\mathrm{toDual} \circ \tau : X \to P^{\mathrm{op}}$. -/
theorem isGrothendieckKatzUpperClosed_iff_orderDual {X P : Type*} [TopologicalSpace X] [Preorder P]
    {τ : X → P} :
    IsGrothendieckKatzUpperClosed τ ↔ IsSublevelClosed (toDual ∘ τ) := by
  rw [isGrothendieckKatzUpperClosed_iff, isSublevelClosed_iff]
  exact ⟨fun h b ↦ h (ofDual b), fun h b ↦ h (toDual b)⟩

/-- Sublevel-closedness of $\tau : X \to P$ is equivalent to Grothendieck--Katz upper-closedness
of $\mathrm{toDual} \circ \tau : X \to P^{\mathrm{op}}$. -/
theorem isSublevelClosed_iff_orderDual {X P : Type*} [TopologicalSpace X] [Preorder P]
    {τ : X → P} :
    IsSublevelClosed τ ↔ IsGrothendieckKatzUpperClosed (toDual ∘ τ) := by
  rw [isSublevelClosed_iff, isGrothendieckKatzUpperClosed_iff]
  exact ⟨fun h b ↦ h (ofDual b), fun h b ↦ h (toDual b)⟩

/-- Transporting `IsGrothendieckKatzUpperClosed τ` to `IsSublevelClosed (toDual ∘ τ)`. -/
theorem IsGrothendieckKatzUpperClosed.toDual_comp {X P : Type*} [TopologicalSpace X] [Preorder P]
    {τ : X → P} (h : IsGrothendieckKatzUpperClosed τ) : IsSublevelClosed (toDual ∘ τ) :=
  isGrothendieckKatzUpperClosed_iff_orderDual.mp h

/-- Transporting `IsSublevelClosed τ` to `IsGrothendieckKatzUpperClosed (toDual ∘ τ)`. -/
theorem IsSublevelClosed.toDual_comp {X P : Type*} [TopologicalSpace X] [Preorder P]
    {τ : X → P} (h : IsSublevelClosed τ) : IsGrothendieckKatzUpperClosed (toDual ∘ τ) :=
  isSublevelClosed_iff_orderDual.mp h

/-- A map $\tau : X \to P$ into a partial order is an exact poset stratification if the closure of
every stratum $X_b(\tau)$ equals the downward sublevel locus $X_{\le b}(\tau)$. -/
class IsExactPosetStratification {X P : Type*} [TopologicalSpace X] [PartialOrder P]
    (τ : X → P) : Prop where
  /-- Every stratum closure coincides with its downward sublevel locus:
  $\overline{X_b(\tau)} = X_{\le b}(\tau)$. -/
  closure_posetStratum_eq : ∀ b : P, closure (posetStratum τ b) = posetSublevel τ b

/-- Characterization of `PaperLib.TopologicalSpace.IsExactPosetStratification` by
$\overline{X_b(\tau)} = X_{\le b}(\tau)$ for all $b \in P$. -/
@[grind =]
theorem isExactPosetStratification_iff {X P : Type*} [TopologicalSpace X] [PartialOrder P]
    {τ : X → P} :
    IsExactPosetStratification τ ↔ ∀ b : P, closure (posetStratum τ b) = posetSublevel τ b :=
  ⟨fun h ↦ h.closure_posetStratum_eq, fun h ↦ ⟨h⟩⟩

/-- A map $\tau : X \to P$ into a partial order satisfies the closure-order property on nonempty
strata if $\overline{X_b(\tau)} = X_{\le b}(\tau)$ whenever $X_b(\tau)$ is nonempty. -/
@[expose]
def HasClosureOrderProperty {X P : Type*} [TopologicalSpace X] [PartialOrder P]
    (τ : X → P) : Prop :=
  ∀ b : P, (posetStratum τ b).Nonempty → closure (posetStratum τ b) = posetSublevel τ b

/-- Propositional unfolding of `PaperLib.TopologicalSpace.HasClosureOrderProperty`. -/
theorem hasClosureOrderProperty_def {X P : Type*} [TopologicalSpace X] [PartialOrder P]
    (τ : X → P) :
    HasClosureOrderProperty τ =
      ∀ b : P, (posetStratum τ b).Nonempty → closure (posetStratum τ b) = posetSublevel τ b :=
  rfl

/-- Characterization of `PaperLib.TopologicalSpace.HasClosureOrderProperty` by
$\overline{X_b(\tau)} = X_{\le b}(\tau)$ on every nonempty stratum $X_b(\tau)$. -/
@[grind =]
theorem hasClosureOrderProperty_iff {X P : Type*} [TopologicalSpace X] [PartialOrder P]
    {τ : X → P} :
    HasClosureOrderProperty τ ↔
      ∀ b : P, (posetStratum τ b).Nonempty → closure (posetStratum τ b) = posetSublevel τ b :=
  Iff.rfl

end SemicontinuityClasses

/-! ### Part (1): Sublevel-closed poset maps, locally closed strata, and extremal strata -/

section SublevelClosedProperties

section PreorderDecompositions

variable {X P : Type*} [Preorder P]

/-- In any preorder $P$, the strict boundary locus $X_{< b}(\tau)$ equals the union of sublevel
loci $\bigcup_{a < b} X_{\le a}(\tau)$. -/
theorem posetStrictSublevel_eq_biUnion (τ : X → P) (b : P) :
    posetStrictSublevel τ b = ⋃ (a : P) (_ : a < b), posetSublevel τ a := by
  ext x
  simp only [mem_posetStrictSublevel_iff, mem_iUnion, mem_posetSublevel_iff, exists_prop]
  exact ⟨fun hx ↦ ⟨τ x, hx, le_rfl⟩, fun ⟨_, hab, hxa⟩ ↦ lt_of_le_of_lt hxa hab⟩

/-- In any preorder $P$, the sublevel locus $X_{\le b}(\tau)$ decomposes as the union of strata
$\bigcup_{a \le b} X_a(\tau)$. -/
theorem posetSublevel_eq_biUnion_posetStratum (τ : X → P) (b : P) :
    posetSublevel τ b = ⋃ (a : P) (_ : a ≤ b), posetStratum τ a := by
  ext x
  simp only [mem_posetSublevel_iff, mem_iUnion, mem_posetStratum_iff, exists_prop]
  exact ⟨fun hx ↦ ⟨τ x, hx, rfl⟩, fun ⟨_, hab, hxa⟩ ↦ hxa ▸ hab⟩

/-- If $b \in P$ is greatest (`IsTop b`), then $X_{\le b}(\tau) = X$. -/
theorem posetSublevel_eq_univ_of_isTop (τ : X → P) {b : P} (hb : IsTop b) :
    posetSublevel τ b = univ :=
  eq_univ_of_forall fun x ↦ hb (τ x)

/-- If $P$ has a top element $\top$, then $X_{\le \top}(\tau) = X$. -/
@[simp]
theorem posetSublevel_top [OrderTop P] (τ : X → P) :
    posetSublevel τ ⊤ = univ :=
  posetSublevel_eq_univ_of_isTop τ isTop_top

end PreorderDecompositions

section PartialOrderDecompositions

variable {X P : Type*} [PartialOrder P]

/-- In any partial order $P$, each stratum is the set difference
$X_b(\tau) = X_{\le b}(\tau) \setminus X_{< b}(\tau)$. -/
theorem posetStratum_eq_sdiff (τ : X → P) (b : P) :
    posetStratum τ b = posetSublevel τ b \ posetStrictSublevel τ b := by
  ext x
  simp only [mem_posetStratum_iff, mem_sdiff, mem_posetSublevel_iff, mem_posetStrictSublevel_iff,
    lt_iff_le_not_ge, not_and, Classical.not_not]
  exact ⟨fun h ↦ ⟨le_of_eq h, fun _ ↦ ge_of_eq h⟩, fun ⟨h₁, h₂⟩ ↦ le_antisymm h₁ (h₂ h₁)⟩

/-- If $b \in P$ is minimal in a partial order $P$, then $X_{< b}(\tau) = \emptyset$. -/
theorem posetStrictSublevel_eq_empty_of_isMin (τ : X → P) {b : P} (hb : IsMin b) :
    posetStrictSublevel τ b = ∅ :=
  eq_empty_of_forall_notMem fun _ hx ↦ hb.not_lt hx

/-- If $b \in P$ is minimal in a partial order $P$, then the stratum $X_b(\tau)$ coincides with
its sublevel locus $X_{\le b}(\tau)$. -/
theorem posetStratum_eq_posetSublevel_of_isMin (τ : X → P) {b : P} (hb : IsMin b) :
    posetStratum τ b = posetSublevel τ b := by
  rw [posetStratum_eq_sdiff, posetStrictSublevel_eq_empty_of_isMin τ hb, sdiff_empty]

/-- If $b_0 \in P$ is greatest in a partial order $P$, then
$X_{b_0}(\tau) = X \setminus X_{< b_0}(\tau)$. -/
theorem posetStratum_eq_compl_posetStrictSublevel_of_isTop (τ : X → P) {b₀ : P} (hb₀ : IsTop b₀) :
    posetStratum τ b₀ = (posetStrictSublevel τ b₀)ᶜ := by
  rw [posetStratum_eq_sdiff, posetSublevel_eq_univ_of_isTop τ hb₀, ← compl_eq_univ_sdiff]

end PartialOrderDecompositions

section TopologicalSublevelClosed

variable {X P : Type*} [TopologicalSpace X]

/-- For a sublevel-closed map $\tau : X \to P$ into a preorder, every stratum closure satisfies
$\overline{X_b(\tau)} \subseteq X_{\le b}(\tau)$. -/
theorem closure_posetStratum_subset [Preorder P] (τ : X → P) [IsSublevelClosed τ] (b : P) :
    closure (posetStratum τ b) ⊆ posetSublevel τ b :=
  (IsSublevelClosed.isClosed_posetSublevel b).closure_subset_iff.mpr
    (posetStratum_subset_posetSublevel τ b)

/-- For a sublevel-closed map $\tau : X \to P$ into a partial order, the stratum of any minimal
element $b \in P$ is closed in $X$. -/
theorem isClosed_posetStratum_of_isMin [PartialOrder P] (τ : X → P) [IsSublevelClosed τ]
    {b : P} (hb : IsMin b) :
    IsClosed (posetStratum τ b) := by
  rw [posetStratum_eq_posetSublevel_of_isMin τ hb]
  exact IsSublevelClosed.isClosed_posetSublevel b

/-- For a sublevel-closed map $\tau : X \to P$ into a partial order with $\bot$, the bottom
stratum $X_\bot(\tau)$ is closed in $X$. -/
theorem isClosed_posetStratum_bot [PartialOrder P] [OrderBot P] (τ : X → P) [IsSublevelClosed τ] :
    IsClosed (posetStratum τ ⊥) :=
  isClosed_posetStratum_of_isMin τ isBot_bot.isMin

/-- Over a finite preorder $P$, if $\tau : X \to P$ is sublevel-closed, then every strict boundary
locus $X_{< b}(\tau)$ is closed in $X$. -/
theorem isClosed_posetStrictSublevel [Preorder P] [Finite P] (τ : X → P) [IsSublevelClosed τ]
    (b : P) :
    IsClosed (posetStrictSublevel τ b) := by
  rw [posetStrictSublevel_eq_biUnion]
  exact (toFinite {a : P | a < b}).isClosed_biUnion fun a _ ↦
    IsSublevelClosed.isClosed_posetSublevel a

/-- Over a finite partial order $P$, if $\tau : X \to P$ is sublevel-closed, then every stratum
$X_b(\tau)$ is locally closed in $X$. -/
theorem isLocallyClosed_posetStratum [PartialOrder P] [Finite P] (τ : X → P) [IsSublevelClosed τ]
    (b : P) :
    IsLocallyClosed (posetStratum τ b) := by
  rw [posetStratum_eq_sdiff, sdiff_eq_compl_inter]
  exact ⟨(posetStrictSublevel τ b)ᶜ, posetSublevel τ b,
    (isClosed_posetStrictSublevel τ b).isOpen_compl,
    IsSublevelClosed.isClosed_posetSublevel b, rfl⟩

/-- Over a finite partial order $P$, if $\tau : X \to P$ is sublevel-closed, then every stratum
$X_b(\tau)$ is open in the subspace $X_{\le b}(\tau)$. -/
theorem isOpen_subtype_posetSublevel_posetStratum [PartialOrder P] [Finite P] (τ : X → P)
    [IsSublevelClosed τ] (b : P) :
    IsOpen ((↑) ⁻¹' posetStratum τ b : Set (posetSublevel τ b)) := by
  refine isOpen_induced_iff.mpr ⟨(posetStrictSublevel τ b)ᶜ,
    (isClosed_posetStrictSublevel τ b).isOpen_compl, ?_⟩
  ext ⟨x, hx⟩
  simp only [mem_preimage, mem_compl_iff]
  rw [posetStratum_eq_sdiff, mem_sdiff]
  exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩

/-- Over a finite partial order $P$, if $\tau : X \to P$ is sublevel-closed and $b_0 \in P$ is
greatest (`IsTop b₀`), then the generic stratum $X_{b_0}(\tau)$ is open in $X$. -/
theorem isOpen_posetStratum_of_isTop [PartialOrder P] [Finite P] (τ : X → P) [IsSublevelClosed τ]
    {b₀ : P} (hb₀ : IsTop b₀) :
    IsOpen (posetStratum τ b₀) := by
  rw [posetStratum_eq_compl_posetStrictSublevel_of_isTop τ hb₀]
  exact (isClosed_posetStrictSublevel τ b₀).isOpen_compl

/-- Over a finite partial order $P$ with top element $\top$, if $\tau : X \to P$ is
sublevel-closed, then the top generic stratum $X_\top(\tau)$ is open in $X$. -/
theorem isOpen_posetStratum_top [PartialOrder P] [OrderTop P] [Finite P] (τ : X → P)
    [IsSublevelClosed τ] :
    IsOpen (posetStratum τ ⊤) :=
  isOpen_posetStratum_of_isTop τ isTop_top

end TopologicalSublevelClosed

end SublevelClosedProperties

/-! ### Part (2): Grothendieck--Katz upper-closed poset maps via `OrderDual` -/

section UpperClosedProperties

section DualDecompositions

variable {X P : Type*}

/-- In any preorder $P$, the strict superlevel locus $X_{> b}(\tau)$ equals the union of
superlevel loci $\bigcup_{a > b} X_{\ge a}(\tau)$. -/
theorem posetStrictSuperlevel_eq_biUnion [Preorder P] (τ : X → P) (b : P) :
    posetStrictSuperlevel τ b = ⋃ (a : P) (_ : b < a), posetSuperlevel τ a := by
  ext x
  simp only [mem_posetStrictSuperlevel_iff, mem_iUnion, mem_posetSuperlevel_iff, exists_prop]
  exact ⟨fun hx ↦ ⟨τ x, hx, le_rfl⟩, fun ⟨_, hba, hxa⟩ ↦ lt_of_lt_of_le hba hxa⟩

/-- In any preorder $P$, the superlevel locus $X_{\ge b}(\tau)$ decomposes as the union of strata
$\bigcup_{b \le a} X_a(\tau)$. -/
theorem posetSuperlevel_eq_biUnion_posetStratum [Preorder P] (τ : X → P) (b : P) :
    posetSuperlevel τ b = ⋃ (a : P) (_ : b ≤ a), posetStratum τ a := by
  ext x
  simp only [mem_posetSuperlevel_iff, mem_iUnion, mem_posetStratum_iff, exists_prop]
  exact ⟨fun hx ↦ ⟨τ x, hx, rfl⟩, fun ⟨_, hba, hxa⟩ ↦ hxa ▸ hba⟩

/-- In any partial order $P$, each stratum is the set difference
$X_b(\tau) = X_{\ge b}(\tau) \setminus X_{> b}(\tau)$. -/
theorem posetStratum_eq_posetSuperlevel_sdiff [PartialOrder P] (τ : X → P) (b : P) :
    posetStratum τ b = posetSuperlevel τ b \ posetStrictSuperlevel τ b := by
  rw [← posetStratum_toDual_comp, posetStratum_eq_sdiff]
  rfl

/-- If $b \in P$ is maximal in a partial order $P$, then $X_b(\tau) = X_{\ge b}(\tau)$. -/
theorem posetStratum_eq_posetSuperlevel_of_isMax [PartialOrder P] (τ : X → P) {b : P}
    (hb : IsMax b) :
    posetStratum τ b = posetSuperlevel τ b := by
  rw [← posetStratum_toDual_comp, posetStratum_eq_posetSublevel_of_isMin (toDual ∘ τ) hb.toDual]
  rfl

end DualDecompositions

section TopologicalUpperClosed

variable {X P : Type*} [TopologicalSpace X]

/-- For a Grothendieck--Katz upper-closed map $\tau : X \to P$ into a preorder, every stratum
closure satisfies $\overline{X_b(\tau)} \subseteq X_{\ge b}(\tau)$. -/
theorem closure_posetStratum_subset_posetSuperlevel [Preorder P] (τ : X → P)
    [h : IsGrothendieckKatzUpperClosed τ] (b : P) :
    closure (posetStratum τ b) ⊆ posetSuperlevel τ b := by
  have hdual : IsSublevelClosed (toDual ∘ τ) := h.toDual_comp
  rw [← posetStratum_toDual_comp, ← posetSublevel_toDual_comp]
  exact closure_posetStratum_subset (toDual ∘ τ) (toDual b)

/-- For a Grothendieck--Katz upper-closed map $\tau : X \to P$ into a partial order, the stratum
of any maximal element $b \in P$ is closed in $X$. -/
theorem isClosed_posetStratum_of_isMax [PartialOrder P] (τ : X → P)
    [h : IsGrothendieckKatzUpperClosed τ] {b : P} (hb : IsMax b) :
    IsClosed (posetStratum τ b) := by
  have hdual : IsSublevelClosed (toDual ∘ τ) := h.toDual_comp
  rw [← posetStratum_toDual_comp]
  exact isClosed_posetStratum_of_isMin (toDual ∘ τ) hb.toDual

/-- For a Grothendieck--Katz upper-closed map $\tau : X \to P$ into a partial order with $\top$,
the top (basic) stratum $X_\top(\tau)$ is closed in $X$. -/
theorem isClosed_posetStratum_top [PartialOrder P] [OrderTop P] (τ : X → P)
    [IsGrothendieckKatzUpperClosed τ] :
    IsClosed (posetStratum τ ⊤) :=
  isClosed_posetStratum_of_isMax τ isTop_top.isMax

/-- Over a finite preorder $P$, if $\tau : X \to P$ is Grothendieck--Katz upper-closed, then every
strict superlevel locus $X_{> b}(\tau)$ is closed in $X$. -/
theorem isClosed_posetStrictSuperlevel [Preorder P] [Finite P] (τ : X → P)
    [h : IsGrothendieckKatzUpperClosed τ] (b : P) :
    IsClosed (posetStrictSuperlevel τ b) := by
  have hdual : IsSublevelClosed (toDual ∘ τ) := h.toDual_comp
  exact isClosed_posetStrictSublevel (toDual ∘ τ) (toDual b)

/-- Over a finite partial order $P$, if $\tau : X \to P$ is Grothendieck--Katz upper-closed, then
every stratum $X_b(\tau)$ is locally closed in $X$. -/
theorem isLocallyClosed_posetStratum_of_upperClosed [PartialOrder P] [Finite P] (τ : X → P)
    [h : IsGrothendieckKatzUpperClosed τ] (b : P) :
    IsLocallyClosed (posetStratum τ b) := by
  have hdual : IsSublevelClosed (toDual ∘ τ) := h.toDual_comp
  rw [← posetStratum_toDual_comp]
  exact isLocallyClosed_posetStratum (toDual ∘ τ) (toDual b)

/-- Over a finite partial order $P$, if $\tau : X \to P$ is Grothendieck--Katz upper-closed and
$b \in P$ is least (`IsBot b`), then the generic (ordinary) stratum $X_b(\tau)$ is open in $X$. -/
theorem isOpen_posetStratum_of_isBot [PartialOrder P] [Finite P] (τ : X → P)
    [h : IsGrothendieckKatzUpperClosed τ] {b : P} (hb : IsBot b) :
    IsOpen (posetStratum τ b) := by
  have hdual : IsSublevelClosed (toDual ∘ τ) := h.toDual_comp
  rw [← posetStratum_toDual_comp]
  exact isOpen_posetStratum_of_isTop (toDual ∘ τ) hb.toDual

/-- Over a finite partial order $P$ with bottom element $\bot$, if $\tau : X \to P$ is
Grothendieck--Katz upper-closed, then the bottom (ordinary) stratum $X_\bot(\tau)$ is open in
$X$. -/
theorem isOpen_posetStratum_bot [PartialOrder P] [OrderBot P] [Finite P] (τ : X → P)
    [IsGrothendieckKatzUpperClosed τ] :
    IsOpen (posetStratum τ ⊥) :=
  isOpen_posetStratum_of_isBot τ isBot_bot

end TopologicalUpperClosed

end UpperClosedProperties

/-! ### Part (3): Exact poset stratifications, frontier stratifications, and closure incidence -/

section ExactStratificationProperties

variable {X P : Type*} [TopologicalSpace X] [PartialOrder P]

/-- Every exact poset stratification $\tau : X \to P$ is sublevel-closed, since each sublevel
locus $X_{\le b}(\tau) = \overline{X_b(\tau)}$ is a closure. -/
@[expose]
instance IsExactPosetStratification.toIsSublevelClosed (τ : X → P)
    [h : IsExactPosetStratification τ] : IsSublevelClosed τ where
  isClosed_posetSublevel b := h.closure_posetStratum_eq b ▸ isClosed_closure

/-- Every exact poset stratification satisfies `HasClosureOrderProperty`. -/
theorem IsExactPosetStratification.hasClosureOrderProperty {τ : X → P}
    (h : IsExactPosetStratification τ) : HasClosureOrderProperty τ :=
  fun b _ ↦ h.closure_posetStratum_eq b

/-- Any map $\tau : X \to P$ satisfying `HasClosureOrderProperty` induces a topological frontier
stratification `PaperLib.TopologicalSpace.IsFrontierStratification Set.univ (posetStratum τ)` of
$X$. -/
theorem HasClosureOrderProperty.isFrontierStratification {τ : X → P}
    (h : HasClosureOrderProperty τ) :
    IsFrontierStratification univ (posetStratum τ) := by
  rw [isFrontierStratification_iff]
  refine ⟨iUnion_posetStratum τ, pairwise_disjoint_posetStratum τ, fun b ↦ ?_⟩
  rcases (posetStratum τ b).eq_empty_or_nonempty with hempty | hne
  · exact ⟨∅, by simp [hempty]⟩
  · exact ⟨{a | a ≤ b},
      (inter_univ _).trans ((h b hne).trans (posetSublevel_eq_biUnion_posetStratum τ b))⟩

/-- Every exact poset stratification $\tau : X \to P$ induces a topological frontier stratification
`PaperLib.TopologicalSpace.IsFrontierStratification Set.univ (posetStratum τ)` of $X$. -/
theorem IsExactPosetStratification.isFrontierStratification (τ : X → P)
    [h : IsExactPosetStratification τ] :
    IsFrontierStratification univ (posetStratum τ) :=
  h.hasClosureOrderProperty.isFrontierStratification

/-- Under `IsExactPosetStratification τ`, $a \le b$ implies
$X_a(\tau) \subseteq \overline{X_b(\tau)}$ even when $X_a(\tau)$ is empty. -/
theorem IsExactPosetStratification.posetStratum_subset_closure_of_le (τ : X → P)
    [IsExactPosetStratification τ] {a b : P} (hab : a ≤ b) :
    posetStratum τ a ⊆ closure (posetStratum τ b) := by
  rw [IsExactPosetStratification.closure_posetStratum_eq (τ := τ) b]
  intro x hx
  rw [mem_posetSublevel_iff, mem_posetStratum_iff.mp hx]
  exact hab

/-- Under `IsExactPosetStratification τ`, nonempty intersection
$X_a(\tau) \cap \overline{X_b(\tau)} \neq \emptyset$ forces $a \le b$. -/
theorem IsExactPosetStratification.le_of_posetStratum_inter_closure_nonempty (τ : X → P)
    [IsExactPosetStratification τ] {a b : P}
    (hinter : (posetStratum τ a ∩ closure (posetStratum τ b)).Nonempty) :
    a ≤ b := by
  rcases hinter with ⟨x, hxa, hxb⟩
  rw [IsExactPosetStratification.closure_posetStratum_eq (τ := τ) b] at hxb
  exact hxa ▸ hxb

/-- Three-way closure-incidence equivalence for an exact poset stratification $\tau : X \to P$:
whenever $X_a(\tau)$ is nonempty, the following are equivalent:
1. $a \le b$ in $P$;
2. $X_a(\tau) \subseteq \overline{X_b(\tau)}$;
3. $(X_a(\tau) \cap \overline{X_b(\tau)})$ is nonempty. -/
theorem IsExactPosetStratification.closure_incidence_tfae (τ : X → P)
    [IsExactPosetStratification τ] {a b : P} (ha : (posetStratum τ a).Nonempty) :
    List.TFAE
      [a ≤ b,
       posetStratum τ a ⊆ closure (posetStratum τ b),
       (posetStratum τ a ∩ closure (posetStratum τ b)).Nonempty] := by
  tfae_have 1 → 2 := fun hab ↦
    IsExactPosetStratification.posetStratum_subset_closure_of_le τ hab
  tfae_have 2 → 3 := fun hsub ↦ by
    rcases ha with ⟨x, hx⟩
    exact ⟨x, hx, hsub hx⟩
  tfae_have 3 → 1 := fun hinter ↦
    IsExactPosetStratification.le_of_posetStratum_inter_closure_nonempty τ hinter
  tfae_finish

/-- Explicit equivalence $a \le b \iff X_a(\tau) \subseteq \overline{X_b(\tau)}$ for nonempty
strata $X_a(\tau)$ of an exact poset stratification. -/
theorem IsExactPosetStratification.le_iff_posetStratum_subset_closure (τ : X → P)
    [IsExactPosetStratification τ] {a b : P} (ha : (posetStratum τ a).Nonempty) :
    a ≤ b ↔ posetStratum τ a ⊆ closure (posetStratum τ b) :=
  (IsExactPosetStratification.closure_incidence_tfae (b := b) τ ha).out 1 2

/-- Explicit equivalence $a \le b \iff (X_a(\tau) \cap \overline{X_b(\tau)}).\mathrm{Nonempty}$
for nonempty strata $X_a(\tau)$ of an exact poset stratification. -/
theorem IsExactPosetStratification.le_iff_posetStratum_inter_closure_nonempty (τ : X → P)
    [IsExactPosetStratification τ] {a b : P} (ha : (posetStratum τ a).Nonempty) :
    a ≤ b ↔ (posetStratum τ a ∩ closure (posetStratum τ b)).Nonempty :=
  (IsExactPosetStratification.closure_incidence_tfae (b := b) τ ha).out 1 3

/-- Explicit frontier-incidence equivalence
$X_a(\tau) \subseteq \overline{X_b(\tau)} \iff
(X_a(\tau) \cap \overline{X_b(\tau)}).\mathrm{Nonempty}$ for nonempty strata $X_a(\tau)$ of an
exact poset stratification. -/
theorem IsExactPosetStratification.posetStratum_subset_closure_iff_inter_nonempty (τ : X → P)
    [IsExactPosetStratification τ] {a b : P} (ha : (posetStratum τ a).Nonempty) :
    posetStratum τ a ⊆ closure (posetStratum τ b) ↔
      (posetStratum τ a ∩ closure (posetStratum τ b)).Nonempty :=
  (IsExactPosetStratification.closure_incidence_tfae (b := b) τ ha).out 2 3

/-- For an exact poset stratification $\tau : X \to P$ and a greatest element $b_0 \in P$
(`IsTop b₀`), the closure of the generic stratum satisfies $\overline{X_{b_0}(\tau)} = X$. -/
theorem IsExactPosetStratification.closure_posetStratum_eq_univ_of_isTop (τ : X → P)
    [IsExactPosetStratification τ] {b₀ : P} (hb₀ : IsTop b₀) :
    closure (posetStratum τ b₀) = univ :=
  (IsExactPosetStratification.closure_posetStratum_eq (τ := τ) b₀).trans
    (posetSublevel_eq_univ_of_isTop τ hb₀)

/-- For an exact poset stratification $\tau : X \to P$ and a greatest element $b_0 \in P$
(`IsTop b₀`), the generic stratum $X_{b_0}(\tau)$ is dense in $X$. -/
theorem IsExactPosetStratification.dense_posetStratum_of_isTop (τ : X → P)
    [IsExactPosetStratification τ] {b₀ : P} (hb₀ : IsTop b₀) :
    Dense (posetStratum τ b₀) :=
  dense_iff_closure_eq.mpr
    (IsExactPosetStratification.closure_posetStratum_eq_univ_of_isTop τ hb₀)

/-- For an exact poset stratification $\tau : X \to P$ into a partial order with top element
$\top$, the generic stratum $X_\top(\tau)$ has closure `Set.univ`. -/
@[simp]
theorem IsExactPosetStratification.closure_posetStratum_top [OrderTop P] (τ : X → P)
    [IsExactPosetStratification τ] :
    closure (posetStratum τ ⊤) = univ :=
  IsExactPosetStratification.closure_posetStratum_eq_univ_of_isTop τ isTop_top

/-- For an exact poset stratification $\tau : X \to P$ into a partial order with top element
$\top$, the generic stratum $X_\top(\tau)$ is dense in $X$. -/
theorem IsExactPosetStratification.dense_posetStratum_top [OrderTop P] (τ : X → P)
    [IsExactPosetStratification τ] :
    Dense (posetStratum τ ⊤) :=
  IsExactPosetStratification.dense_posetStratum_of_isTop τ isTop_top

end ExactStratificationProperties

/-! ### Part (4): Continuous pullback and monotone poset pushforward -/

section Functoriality

/-- Continuous precomposition preserves specialization lower-semicontinuity: if $\tau : X \to P$
is sublevel-closed and $f : Y \to X$ is continuous, then $\tau \circ f : Y \to P$ is
sublevel-closed. -/
theorem IsSublevelClosed.comp_continuous {X Y P : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Preorder P] {τ : X → P} (hτ : IsSublevelClosed τ) {f : Y → X} (hf : Continuous f) :
    IsSublevelClosed (τ ∘ f) :=
  ⟨fun b ↦ (hτ.isClosed_posetSublevel b).preimage hf⟩

/-- Continuous precomposition preserves Grothendieck--Katz upper-closedness: if $\tau : X \to P$
is Grothendieck--Katz upper-closed and $f : Y \to X$ is continuous, then $\tau \circ f : Y \to P$
is Grothendieck--Katz upper-closed. -/
theorem IsGrothendieckKatzUpperClosed.comp_continuous {X Y P : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Preorder P] {τ : X → P} (hτ : IsGrothendieckKatzUpperClosed τ)
    {f : Y → X} (hf : Continuous f) :
    IsGrothendieckKatzUpperClosed (τ ∘ f) :=
  ⟨fun b ↦ (hτ.isClosed_posetSuperlevel b).preimage hf⟩

/-- Every fiber of a composite $\pi \circ \tau : X \to Q$ decomposes as the union of strata
$\bigcup_{\pi(b) = q} X_b(\tau)$. -/
theorem posetStratum_comp_eq_biUnion {X P Q : Type*} (τ : X → P) (π : P → Q) (q : Q) :
    posetStratum (π ∘ τ) q = ⋃ (b : P) (_ : π b = q), posetStratum τ b := by
  ext x
  simp only [mem_posetStratum_iff, comp_apply, mem_iUnion, exists_prop]
  exact ⟨fun hx ↦ ⟨τ x, hx, rfl⟩, fun ⟨_, hb, hxb⟩ ↦ hxb ▸ hb⟩

/-- For any map $\pi : P \to Q$, every fiber stratum of $\pi \circ \tau : X \to Q$ is
constructible relative to `(posetStratum τ b)_{b : P}`. -/
theorem isConstructibleRel_posetStratum_comp {X P Q : Type*} (τ : X → P) (π : P → Q) (q : Q) :
    IsConstructibleRel (posetStratum τ) (posetStratum (π ∘ τ) q) := by
  rw [isConstructibleRel_iff]
  exact ⟨{b : P | π b = q}, posetStratum_comp_eq_biUnion τ π q⟩

/-- For any monotone map $\pi : P \to Q$ between preorders and any $q \in Q$, the sublevel locus
of $\pi \circ \tau$ decomposes as
$X_{\le q}(\pi \circ \tau) = \bigcup_{\pi(b) \le q} X_{\le b}(\tau)$. -/
theorem posetSublevel_comp_eq_biUnion {X P Q : Type*} [Preorder P] [Preorder Q] (τ : X → P)
    {π : P → Q} (hπ : Monotone π) (q : Q) :
    posetSublevel (π ∘ τ) q = ⋃ (b : P) (_ : π b ≤ q), posetSublevel τ b := by
  ext x
  simp only [mem_posetSublevel_iff, comp_apply, mem_iUnion, exists_prop]
  exact ⟨fun hx ↦ ⟨τ x, hx, le_rfl⟩, fun ⟨_, hbq, hxb⟩ ↦ le_trans (hπ hxb) hbq⟩

/-- Dually, for any monotone map $\pi : P \to Q$ between preorders and any $q \in Q$, the
superlevel locus of $\pi \circ \tau$ decomposes as
$X_{\ge q}(\pi \circ \tau) = \bigcup_{q \le \pi(b)} X_{\ge b}(\tau)$. -/
theorem posetSuperlevel_comp_eq_biUnion {X P Q : Type*} [Preorder P] [Preorder Q] (τ : X → P)
    {π : P → Q} (hπ : Monotone π) (q : Q) :
    posetSuperlevel (π ∘ τ) q = ⋃ (b : P) (_ : q ≤ π b), posetSuperlevel τ b := by
  ext x
  simp only [mem_posetSuperlevel_iff, comp_apply, mem_iUnion, exists_prop]
  exact ⟨fun hx ↦ ⟨τ x, hx, le_rfl⟩, fun ⟨_, hqb, hxb⟩ ↦ le_trans hqb (hπ hxb)⟩

/-- Monotone pushforward over a finite source preorder $P$ preserves sublevel-closedness: if $P$
is finite, $\tau : X \to P$ is sublevel-closed, and $\pi : P \to Q$ is monotone, then
$\pi \circ \tau : X \to Q$ is sublevel-closed. -/
theorem IsSublevelClosed.map_of_finite {X P Q : Type*} [TopologicalSpace X] [Preorder P]
    [Preorder Q] [Finite P] {τ : X → P} [IsSublevelClosed τ] {π : P → Q} (hπ : Monotone π) :
    IsSublevelClosed (π ∘ τ) := by
  refine ⟨fun q ↦ ?_⟩
  rw [posetSublevel_comp_eq_biUnion τ hπ q]
  exact (toFinite {b : P | π b ≤ q}).isClosed_biUnion fun b _ ↦
    IsSublevelClosed.isClosed_posetSublevel b

/-- Monotone pushforward over a finite source preorder $P$ preserves Grothendieck--Katz
upper-closedness: if $P$ is finite, $\tau : X \to P$ is Grothendieck--Katz upper-closed, and
$\pi : P \to Q$ is monotone, then $\pi \circ \tau : X \to Q$ is Grothendieck--Katz
upper-closed. -/
theorem IsGrothendieckKatzUpperClosed.map_of_finite {X P Q : Type*} [TopologicalSpace X]
    [Preorder P] [Preorder Q] [Finite P] {τ : X → P} [hτ : IsGrothendieckKatzUpperClosed τ]
    {π : P → Q} (hπ : Monotone π) :
    IsGrothendieckKatzUpperClosed (π ∘ τ) := by
  have hdual : IsSublevelClosed (toDual ∘ τ) := hτ.toDual_comp
  rw [isGrothendieckKatzUpperClosed_iff_orderDual]
  exact IsSublevelClosed.map_of_finite (τ := toDual ∘ τ) hπ.dual

end Functoriality

/-! ### Domain-authentic `[Nontrivial]` Euclidean separating witnesses -/

section Witnesses

/-- Three-stratum Euclidean flag map $\mathbb{R} \times \mathbb{R} \to \mathrm{Fin}\,3$ modelling
a closed point $\{(0, 0)\}$ (stratum $0$, supersingular locus) inside a punctured line
$\{(x, 0) \mid x \neq 0\}$ (stratum $1$, intermediate Klingen locus) inside the open complement
$\{(x, y) \mid y \neq 0\}$ (stratum $2$, generic ordinary locus). -/
@[expose]
noncomputable def planeFlagMap (p : ℝ × ℝ) : Fin 3 :=
  if p.1 = 0 ∧ p.2 = 0 then 0 else if p.2 = 0 then 1 else 2

/-- Definitional unfolding of `PaperLib.TopologicalSpace.planeFlagMap`. -/
theorem planeFlagMap_def (p : ℝ × ℝ) :
    planeFlagMap p = if p.1 = 0 ∧ p.2 = 0 then 0 else if p.2 = 0 then 1 else 2 := rfl

/-- `planeFlagMap` sends the origin `(0, 0)` to stratum `0`. -/
@[simp, grind =]
theorem planeFlagMap_zero_zero : planeFlagMap (0, 0) = 0 := by
  simp [planeFlagMap]

/-- `planeFlagMap` sends any nonzero point `(x, 0)` on the horizontal axis to stratum `1`. -/
theorem planeFlagMap_of_ne_zero_zero {x : ℝ} (hx : x ≠ 0) :
    planeFlagMap (x, 0) = 1 := by
  simp [planeFlagMap, hx]

/-- `planeFlagMap` sends any point `(x, y)` off the horizontal axis (`y ≠ 0`) to stratum `2`. -/
theorem planeFlagMap_of_snd_ne_zero {x y : ℝ} (hy : y ≠ 0) :
    planeFlagMap (x, y) = 2 := by
  simp [planeFlagMap, hy]

/-- Explicit description of stratum $0$ of `planeFlagMap` as the origin $\{(0, 0)\}$. -/
theorem posetStratum_planeFlagMap_zero :
    posetStratum planeFlagMap 0 = {(0, 0)} := by
  classical
  ext ⟨x, y⟩
  simp only [mem_posetStratum_iff, planeFlagMap, mem_singleton_iff, Prod.mk.injEq]
  split_ifs with h0 hy
  · simp [h0]
  · simp [h0]
  · simp [hy]

/-- Explicit description of sublevel $0$ of `planeFlagMap` as $\{(0, 0)\}$. -/
theorem posetSublevel_planeFlagMap_zero :
    posetSublevel planeFlagMap 0 = {(0, 0)} := by
  classical
  ext ⟨x, y⟩
  simp only [mem_posetSublevel_iff, planeFlagMap, mem_singleton_iff, Prod.mk.injEq]
  split_ifs with h0 hy
  · simp [h0]
  · simp [h0]
  · simp [hy]

/-- Explicit description of sublevel $1$ of `planeFlagMap` as the horizontal axis
$\{(x, y) \mid y = 0\}$. -/
theorem posetSublevel_planeFlagMap_one :
    posetSublevel planeFlagMap 1 = {p : ℝ × ℝ | p.2 = 0} := by
  classical
  ext ⟨x, y⟩
  simp only [mem_posetSublevel_iff, planeFlagMap, mem_ofPred]
  split_ifs with h0 hy
  · exact ⟨fun _ ↦ h0.2, fun _ ↦ by decide⟩
  · exact ⟨fun _ ↦ hy, fun _ ↦ le_rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hy⟩

/-- Every fiber stratum of `planeFlagMap` on $\mathbb{R} \times \mathbb{R}$ is nonempty. -/
theorem nonempty_posetStratum_planeFlagMap (b : Fin 3) :
    (posetStratum planeFlagMap b).Nonempty := by
  fin_cases b
  · exact ⟨(0, 0), planeFlagMap_zero_zero⟩
  · exact ⟨(1, 0), planeFlagMap_of_ne_zero_zero one_ne_zero⟩
  · exact ⟨(0, 1), planeFlagMap_of_snd_ne_zero one_ne_zero⟩

/-- The three-stratum flag map `planeFlagMap : ℝ × ℝ → Fin 3` is an exact poset stratification
satisfying $\overline{X_b} = X_{\le b}$ for all $b \in \mathrm{Fin}\,3$. -/
@[expose]
scoped instance instIsExactPosetStratificationPlaneFlagMap :
    IsExactPosetStratification planeFlagMap where
  closure_posetStratum_eq b := by
    fin_cases b
    · rw [Fin.zero_eta, posetStratum_planeFlagMap_zero, posetSublevel_planeFlagMap_zero,
        closure_singleton]
    · rw [Fin.mk_one, posetSublevel_planeFlagMap_one]
      have hcl : IsClosed {p : ℝ × ℝ | p.2 = 0} :=
        isClosed_eq continuous_snd continuous_const
      refine Subset.antisymm (hcl.closure_subset_iff.mpr fun ⟨x, y⟩ hp ↦ ?_) ?_
      · have hle : planeFlagMap (x, y) ≤ 1 := hp ▸ le_rfl
        rwa [← mem_posetSublevel_iff, posetSublevel_planeFlagMap_one] at hle
      · rintro ⟨x, y⟩ hp
        rw [mem_ofPred] at hp
        subst hp
        by_cases hx : x = 0
        · subst hx
          rw [Metric.mem_closure_iff]
          intro ε hε
          refine ⟨(ε / 2, 0), planeFlagMap_of_ne_zero_zero (by linarith), ?_⟩
          rw [dist_comm, Prod.dist_eq]
          simp only [Real.dist_eq, sub_zero, max_lt_iff, abs_zero]
          exact ⟨by rw [abs_of_pos (half_pos hε)]; exact half_lt_self hε, hε⟩
        · exact subset_closure (planeFlagMap_of_ne_zero_zero hx)
    · have htop : (⟨2, by omega⟩ : Fin 3) = ⊤ := rfl
      rw [htop, posetSublevel_top]
      refine Subset.antisymm (subset_univ _) fun ⟨x, y⟩ _ ↦ ?_
      by_cases hy : y = 0
      · subst hy
        rw [Metric.mem_closure_iff]
        intro ε hε
        refine ⟨(x, ε / 2), planeFlagMap_of_snd_ne_zero (by linarith), ?_⟩
        rw [dist_comm, Prod.dist_eq]
        simp only [dist_self, Real.dist_eq, sub_zero, max_lt_iff]
        exact ⟨hε, by rw [abs_of_pos (half_pos hε)]; exact half_lt_self hε⟩
      · exact subset_closure (planeFlagMap_of_snd_ne_zero hy)

/-- Negative witness for `IsGrothendieckKatzUpperClosed`: `planeFlagMap` fails
Grothendieck--Katz upper-closedness on $\mathbb{R} \times \mathbb{R}$ because its top superlevel
locus $\{(x, y) \mid y \neq 0\}$ is dense yet misses $(0, 0)$. -/
theorem not_isGrothendieckKatzUpperClosed_planeFlagMap :
    ¬ IsGrothendieckKatzUpperClosed planeFlagMap := fun h ↦ by
  have hcl : IsClosed (posetSuperlevel planeFlagMap 2) := h.isClosed_posetSuperlevel 2
  have htop : (2 : Fin 3) = ⊤ := rfl
  have hsub : posetStratum planeFlagMap ⊤ ⊆ posetSuperlevel planeFlagMap 2 := by
    simpa [htop] using posetStratum_subset_posetSuperlevel planeFlagMap 2
  have huniv : posetSuperlevel planeFlagMap 2 = univ :=
    Subset.antisymm (subset_univ _) <| by
      rw [← IsExactPosetStratification.closure_posetStratum_top planeFlagMap]
      exact hcl.closure_subset_iff.mpr hsub
  have h0 : ((0, 0) : ℝ × ℝ) ∈ posetSuperlevel planeFlagMap 2 := huniv ▸ mem_univ _
  rw [mem_posetSuperlevel_iff, planeFlagMap_zero_zero] at h0
  exact absurd h0 (by decide)

/-- Constant map $\mathbb{R} \to \mathrm{Fin}\,2$ with value $0$: sublevel-closed, yet not an
exact poset stratification because stratum $1$ is empty while $X_{\le 1} = \mathbb{R}$. -/
@[expose]
def realConstZeroFinTwo : ℝ → Fin 2 := fun _ ↦ 0

/-- Definitional unfolding of `PaperLib.TopologicalSpace.realConstZeroFinTwo`. -/
theorem realConstZeroFinTwo_def : realConstZeroFinTwo = fun _ : ℝ ↦ (0 : Fin 2) := rfl

/-- Evaluation of `PaperLib.TopologicalSpace.realConstZeroFinTwo` at any real point `x`. -/
@[simp, grind =]
theorem realConstZeroFinTwo_apply (x : ℝ) : realConstZeroFinTwo x = 0 := rfl

/-- `realConstZeroFinTwo` is sublevel-closed on $\mathbb{R}$. -/
@[expose]
scoped instance instIsSublevelClosedRealConstZeroFinTwo :
    IsSublevelClosed realConstZeroFinTwo where
  isClosed_posetSublevel b := by
    have hb : posetSublevel realConstZeroFinTwo b = univ :=
      eq_univ_of_forall fun _ ↦ by simp
    rw [hb]
    exact isClosed_univ

/-- Positive separating witness for `HasClosureOrderProperty`: `realConstZeroFinTwo` satisfies
`HasClosureOrderProperty` on $\mathbb{R}$ while failing `IsExactPosetStratification`. -/
theorem hasClosureOrderProperty_realConstZeroFinTwo :
    HasClosureOrderProperty realConstZeroFinTwo := by
  intro b hb
  fin_cases b
  · have hs : posetStratum realConstZeroFinTwo 0 = univ :=
      eq_univ_of_forall fun _ ↦ rfl
    have hsub : posetSublevel realConstZeroFinTwo 0 = univ :=
      eq_univ_of_forall fun _ ↦ by simp
    dsimp only
    rw [Fin.zero_eta, hs, hsub, closure_univ]
  · rcases hb with ⟨x, hx⟩
    simp at hx

/-- `realConstZeroFinTwo` is not an exact poset stratification on $\mathbb{R}$ because its top
stratum is empty whereas `Set.univ` is nonempty. -/
theorem not_isExactPosetStratification_realConstZeroFinTwo :
    ¬ IsExactPosetStratification realConstZeroFinTwo := fun h ↦ by
  have hempty : posetStratum realConstZeroFinTwo 1 = ∅ :=
    eq_empty_of_forall_notMem fun _ hx ↦ by simp at hx
  have huniv : posetSublevel realConstZeroFinTwo 1 = univ :=
    eq_univ_of_forall fun _ ↦ by simp
  have hcl := h.closure_posetStratum_eq 1
  rw [hempty, closure_empty, huniv] at hcl
  exact univ_nonempty.ne_empty hcl.symm

/-- Step map $\mathbb{R} \to \mathrm{Fin}\,2$ sending $(0, \infty)$ to $0$ and $(-\infty, 0]$ to
$1$, whose sublevel locus at $0$ is the non-closed open ray $(0, \infty)$. -/
@[expose]
noncomputable def realPosStepFinTwo (x : ℝ) : Fin 2 :=
  if 0 < x then 0 else 1

/-- Definitional unfolding of `PaperLib.TopologicalSpace.realPosStepFinTwo`. -/
theorem realPosStepFinTwo_def (x : ℝ) :
    realPosStepFinTwo x = if 0 < x then 0 else 1 := rfl

/-- The sublevel locus of `realPosStepFinTwo` at `0` is the open ray `Set.Ioi 0`. -/
@[simp]
theorem posetSublevel_realPosStepFinTwo_zero :
    posetSublevel realPosStepFinTwo 0 = Ioi 0 := by
  ext x
  simp only [mem_posetSublevel_iff, realPosStepFinTwo, mem_Ioi]
  split_ifs with hx
  · exact ⟨fun _ ↦ hx, fun _ ↦ le_rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hx⟩

/-- Positive witness for `IsGrothendieckKatzUpperClosed`: `realPosStepFinTwo` is
Grothendieck--Katz upper-closed on $\mathbb{R}$ (with closed superlevels $\mathbb{R}$ and
$(-\infty, 0]$) while failing `IsSublevelClosed`. -/
theorem isGrothendieckKatzUpperClosed_realPosStepFinTwo :
    IsGrothendieckKatzUpperClosed realPosStepFinTwo := by
  refine ⟨fun b ↦ ?_⟩
  fin_cases b
  · have h0 : posetSuperlevel realPosStepFinTwo 0 = univ :=
      eq_univ_of_forall fun _ ↦ Fin.zero_le _
    dsimp only
    rw [Fin.zero_eta, h0]
    exact isClosed_univ
  · have h1 : posetSuperlevel realPosStepFinTwo 1 = Iic 0 := by
      ext x
      simp only [mem_posetSuperlevel_iff, realPosStepFinTwo, mem_Iic]
      split_ifs with hx
      · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd hx (not_lt.mpr h)⟩
      · exact ⟨fun _ ↦ not_lt.mp hx, fun _ ↦ le_rfl⟩
    dsimp only
    rw [Fin.mk_one, h1]
    exact isClosed_Iic

/-- `realPosStepFinTwo` fails `IsSublevelClosed` on $\mathbb{R}$ because $0 \in \overline{(0,
\infty)} \setminus (0, \infty)$. -/
theorem not_isSublevelClosed_realPosStepFinTwo :
    ¬ IsSublevelClosed realPosStepFinTwo := fun h ↦ by
  have hcl := h.isClosed_posetSublevel 0
  rw [posetSublevel_realPosStepFinTwo_zero] at hcl
  have h0 : (0 : ℝ) ∈ Ioi (0 : ℝ) := by
    rw [← hcl.closure_eq, closure_Ioi]
    exact self_mem_Ici
  exact lt_irrefl 0 h0

/-- Negative witness for `HasClosureOrderProperty`: `realPosStepFinTwo` fails
`HasClosureOrderProperty` on $\mathbb{R}$ because stratum `0` is nonempty (`(0, ∞)`), yet its
closure `[0, ∞)` strictly contains `posetSublevel realPosStepFinTwo 0 = (0, ∞)`. -/
theorem not_hasClosureOrderProperty_realPosStepFinTwo :
    ¬ HasClosureOrderProperty realPosStepFinTwo := fun h ↦ by
  have hmin : IsMin (0 : Fin 2) := (isBot_bot : IsBot (0 : Fin 2)).isMin
  have h0_eq : posetStratum realPosStepFinTwo 0 = Ioi 0 := by
    rw [posetStratum_eq_posetSublevel_of_isMin realPosStepFinTwo hmin,
      posetSublevel_realPosStepFinTwo_zero]
  have hne : (posetStratum realPosStepFinTwo 0).Nonempty := by
    rw [h0_eq]
    exact ⟨1, zero_lt_one⟩
  have hcl := h 0 hne
  rw [h0_eq, posetSublevel_realPosStepFinTwo_zero, closure_Ioi] at hcl
  have hmem : (0 : ℝ) ∈ Ioi (0 : ℝ) := hcl ▸ self_mem_Ici
  exact lt_irrefl 0 hmem

/-- Non-vacuity and strict-hierarchy witness: `planeFlagMap` realizes a `[Nontrivial]` 3-stratum
exact poset stratification on $\mathbb{R}^2$ with all strata nonempty, `realConstZeroFinTwo` is
`IsSublevelClosed` without being `IsExactPosetStratification`, and `realPosStepFinTwo` is not
`IsSublevelClosed`. -/
theorem exists_exactPosetStratification_and_strict_hierarchy :
    (∃ τ : ℝ × ℝ → Fin 3, IsExactPosetStratification τ ∧ ∀ b, (posetStratum τ b).Nonempty) ∧
      (∃ τ : ℝ → Fin 2, IsSublevelClosed τ ∧ ¬ IsExactPosetStratification τ) ∧
      (∃ τ : ℝ → Fin 2, ¬ IsSublevelClosed τ) :=
  ⟨⟨planeFlagMap, inferInstance, nonempty_posetStratum_planeFlagMap⟩,
    ⟨realConstZeroFinTwo, inferInstance, not_isExactPosetStratification_realConstZeroFinTwo⟩,
    ⟨realPosStepFinTwo, not_isSublevelClosed_realPosStepFinTwo⟩⟩

end Witnesses

end PaperLib.TopologicalSpace
