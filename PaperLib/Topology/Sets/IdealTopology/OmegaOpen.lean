module

public import PaperLib.Topology.Cardinal.Tightness
public import PaperLib.Topology.Sets.IdealTopology.LocalFunction
public import PaperLib.Topology.Sets.IdealTopology.ThetaOpen

/-!
# Omega-Open and Theta-Omega-Open Sets

This module develops Hdeib's $\omega$-accumulation points, $\omega$-closed and $\omega$-open
sets, the topology `PaperLib.TopologicalSpace.omegaTopology` ($\tau_\omega$), and
Al Ghour--Irshedat's $\theta_\omega$-closure `PaperLib.TopologicalSpace.thetaOmegaClosure` and
topology `PaperLib.TopologicalSpace.thetaOmegaTopology` ($\tau_{\theta_\omega}$):

1. **$\omega$-accumulation points and $\omega$-open sets (`IsOmegaAccPt`, `IsOmegaClosed`,
   `IsOmegaOpen`, `omegaTopology`)**: defines $\omega$-accumulation points via uncountable open
   intersections, characterizes $\omega$-openness by Hdeib's countable-difference criterion
   $\forall x \in A,\, \exists U \in \tau(x),\, (U \setminus A).\mathrm{Countable}$ (and the
   cardinal equivalent $\lvert U \setminus A \rvert \le \aleph_0$), bridges directly to
   `PaperLib.TopologicalSpace.localFunction (PaperLib.Order.Ideal.countable X)`, constructs
   `omegaTopology X` ($\tau_\omega$), proves $\tau_\omega \le \tau$ ($\tau \subseteq \tau_\omega$),
   and proves that every countable set is $\omega$-closed.
2. **$\theta_\omega$-closure and $\theta_\omega$-open sets (`thetaOmegaClosure`,
   `IsThetaOmegaClosed`, `IsThetaOmegaOpen`, `thetaOmegaTopology`)**: defines
   $\mathrm{Cl}_{\theta_\omega}(A) = \{x \in X \mid \forall U \in \tau(x),\,
   (\overline{U}^\omega \cap A).\mathrm{Nonempty}\}$, proves $\mathrm{Cl}_{\theta_\omega}(A)$ is
   $\tau$-closed with $\overline{A} \subseteq \mathrm{Cl}_{\theta_\omega}(A) \subseteq
   \mathrm{Cl}_\theta(A)$, constructs `thetaOmegaTopology X` ($\tau_{\theta_\omega}$), proves the
   inclusion chain $\tau_\theta \subseteq \tau_{\theta_\omega} \subseteq \tau \subseteq
   \tau_\omega$, proves that every countable $\tau$-open set is $\theta_\omega$-open, and proves
   equality $\tau_\theta = \tau_{\theta_\omega} = \tau$ for regular spaces.
3. **Separation witnesses**: exhibits Euclidean $\mathbb{R}$, cocountable $\mathbb{R}$ (reusing
   `TopologicalSpace.cocountableTopology`), and the pointed cocountable real line separating all
   four topologies $\tau_\theta \subsetneq \tau_{\theta_\omega} \subsetneq \tau_0 \subsetneq
   \tau_\omega$.

## Main declarations

- `PaperLib.TopologicalSpace.IsOmegaAccPt`, `PaperLib.TopologicalSpace.isOmegaAccPt_def`,
  `PaperLib.TopologicalSpace.isOmegaAccPt_iff`,
  `PaperLib.TopologicalSpace.setOf_isOmegaAccPt_eq_localFunction`.
- `PaperLib.TopologicalSpace.IsOmegaClosed`, `PaperLib.TopologicalSpace.isOmegaClosed_def`,
  `PaperLib.TopologicalSpace.isOmegaClosed_iff`, `PaperLib.TopologicalSpace.IsOmegaOpen`,
  `PaperLib.TopologicalSpace.isOmegaOpen_def`, `PaperLib.TopologicalSpace.isOmegaOpen_iff`,
  `PaperLib.TopologicalSpace.isOmegaOpen_iff_exists_open_countable_diff`,
  `PaperLib.TopologicalSpace.isOmegaOpen_iff_exists_open_card_le_aleph0`,
  `PaperLib.TopologicalSpace.isOmegaOpen_empty`, `PaperLib.TopologicalSpace.isOmegaOpen_univ`,
  `PaperLib.TopologicalSpace.IsOmegaOpen.inter`, `PaperLib.TopologicalSpace.isOmegaOpen_sUnion`,
  `PaperLib.TopologicalSpace.IsOpen.isOmegaOpen`,
  `PaperLib.TopologicalSpace.isOmegaClosed_of_countable`,
  `PaperLib.TopologicalSpace.isOmegaOpen_compl_of_countable`.
- `PaperLib.TopologicalSpace.omegaTopology`, `PaperLib.TopologicalSpace.omegaTopology_def`,
  `PaperLib.TopologicalSpace.isOpen_omegaTopology_iff`,
  `PaperLib.TopologicalSpace.isClosed_omegaTopology_iff`,
  `PaperLib.TopologicalSpace.omegaTopology_le`,
  `PaperLib.TopologicalSpace.closure_omegaTopology_subset_closure`,
  `PaperLib.TopologicalSpace.closure_omegaTopology_eq_self_of_countable`.
- `PaperLib.TopologicalSpace.thetaOmegaClosure`,
  `PaperLib.TopologicalSpace.thetaOmegaClosure_def`,
  `PaperLib.TopologicalSpace.mem_thetaOmegaClosure_iff`,
  `PaperLib.TopologicalSpace.IsThetaOmegaClosed`,
  `PaperLib.TopologicalSpace.isThetaOmegaClosed_def`,
  `PaperLib.TopologicalSpace.isThetaOmegaClosed_iff`,
  `PaperLib.TopologicalSpace.IsThetaOmegaOpen`, `PaperLib.TopologicalSpace.isThetaOmegaOpen_def`,
  `PaperLib.TopologicalSpace.isThetaOmegaOpen_iff`,
  `PaperLib.TopologicalSpace.isThetaOmegaOpen_iff_exists_open_closure_subset`,
  `PaperLib.TopologicalSpace.isThetaOmegaOpen_empty`,
  `PaperLib.TopologicalSpace.isThetaOmegaOpen_univ`,
  `PaperLib.TopologicalSpace.IsThetaOmegaOpen.inter`,
  `PaperLib.TopologicalSpace.isThetaOmegaOpen_sUnion`,
  `PaperLib.TopologicalSpace.closure_subset_thetaOmegaClosure`,
  `PaperLib.TopologicalSpace.thetaOmegaClosure_subset_thetaClosure`,
  `PaperLib.TopologicalSpace.isClosed_thetaOmegaClosure`,
  `PaperLib.TopologicalSpace.thetaOmegaClosure_empty`,
  `PaperLib.TopologicalSpace.thetaOmegaClosure_mono`,
  `PaperLib.TopologicalSpace.thetaOmegaClosure_union`.
- `PaperLib.TopologicalSpace.thetaOmegaTopology`,
  `PaperLib.TopologicalSpace.thetaOmegaTopology_def`,
  `PaperLib.TopologicalSpace.isOpen_thetaOmegaTopology_iff`,
  `PaperLib.TopologicalSpace.isClosed_thetaOmegaTopology_iff`,
  `PaperLib.TopologicalSpace.le_thetaOmegaTopology`,
  `PaperLib.TopologicalSpace.thetaOmegaTopology_le_thetaTopology`,
  `PaperLib.TopologicalSpace.IsOpen.isThetaOmegaOpen_of_countable`,
  `PaperLib.TopologicalSpace.thetaOmegaTopology_eq_self`.
- `PaperLib.TopologicalSpace.omegaTopology_cocountable_eq`,
  `PaperLib.TopologicalSpace.thetaOmegaTopology_cocountable_ne_cocountable`,
  `PaperLib.TopologicalSpace.pointedCocountableRealTopology`,
  `PaperLib.TopologicalSpace.isOpen_pointedCocountableRealTopology_iff`,
  `PaperLib.TopologicalSpace.pointedCocountableReal_strict_chain`.

## References

- H. Z. Hdeib, *$\omega$-Closed mappings*, Rev. Colombiana Mat. **16** (1982), 65–78.
- S. Al Ghour and B. Irshedat, *The topology of $\theta_\omega$-open sets*, Filomat **31** (2017),
  no. 16, 5369–5377, `doi:10.2298/fil1716369a`.
- D. Janković and T. R. Hamlett, *New Topologies from Old via Ideals*, Amer. Math. Monthly
  **97** (1990), no. 4, 295–310, `doi:10.2307/2324512`.
- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989,
  ISBN `3-88538-006-4`.
-/

public section

open Set

namespace PaperLib

namespace TopologicalSpace

section OmegaOpen

variable {X : Type*} [_root_.TopologicalSpace X]

/-- A point $x \in X$ is an **$\omega$-accumulation point** of $A \subseteq X$ if $A \cap U$ is
uncountable for every open neighborhood $U$ of $x$. -/
def IsOmegaAccPt (x : X) (A : Set X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U → ¬ (A ∩ U).Countable

/-- Definitional equality unfolding `PaperLib.TopologicalSpace.IsOmegaAccPt`. -/
lemma isOmegaAccPt_def (x : X) (A : Set X) :
    IsOmegaAccPt x A = (∀ U : Set X, IsOpen U → x ∈ U → ¬ (A ∩ U).Countable) := by
  rfl

/-- Characterization of `PaperLib.TopologicalSpace.IsOmegaAccPt`. -/
@[grind =]
lemma isOmegaAccPt_iff {x : X} {A : Set X} :
    IsOmegaAccPt x A ↔ ∀ U : Set X, IsOpen U → x ∈ U → ¬ (A ∩ U).Countable :=
  Iff.rfl

/-- The set of $\omega$-accumulation points of $A$ coincides with
`PaperLib.TopologicalSpace.localFunction (PaperLib.Order.Ideal.countable X) A`. -/
theorem setOf_isOmegaAccPt_eq_localFunction (A : Set X) :
    {x : X | IsOmegaAccPt x A} = localFunction (Order.Ideal.countable X) A := by
  ext x
  rw [Set.mem_ofPred_eq, isOmegaAccPt_iff, mem_localFunction_iff]
  simp only [Order.Ideal.mem_countable]

/-- A subset $F \subseteq X$ is **$\omega$-closed** if it contains all of its
$\omega$-accumulation points. -/
def IsOmegaClosed (F : Set X) : Prop :=
  ∀ x : X, IsOmegaAccPt x F → x ∈ F

/-- Definitional equality unfolding `PaperLib.TopologicalSpace.IsOmegaClosed`. -/
lemma isOmegaClosed_def (F : Set X) :
    IsOmegaClosed F = (∀ x : X, IsOmegaAccPt x F → x ∈ F) := by
  rfl

/-- Characterization of `PaperLib.TopologicalSpace.IsOmegaClosed`. -/
@[grind =]
lemma isOmegaClosed_iff {F : Set X} :
    IsOmegaClosed F ↔ ∀ x : X, IsOmegaAccPt x F → x ∈ F :=
  Iff.rfl

/-- A subset $A \subseteq X$ is **$\omega$-open** if its complement $A^c$ is $\omega$-closed. -/
def IsOmegaOpen (A : Set X) : Prop :=
  IsOmegaClosed Aᶜ

/-- Definitional equality unfolding `PaperLib.TopologicalSpace.IsOmegaOpen`. -/
lemma isOmegaOpen_def (A : Set X) :
    IsOmegaOpen A = IsOmegaClosed Aᶜ := by
  rfl

/-- Characterization of `PaperLib.TopologicalSpace.IsOmegaOpen`. -/
@[grind =]
lemma isOmegaOpen_iff {A : Set X} : IsOmegaOpen A ↔ IsOmegaClosed Aᶜ :=
  Iff.rfl

/-- **Hdeib's characterization** of $\omega$-open sets: $A$ is $\omega$-open iff every $x \in A$
has an open neighborhood $U$ such that $U \setminus A$ is countable. -/
theorem isOmegaOpen_iff_exists_open_countable_diff {A : Set X} :
    IsOmegaOpen A ↔ ∀ x ∈ A, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (U \ A).Countable := by
  rw [isOmegaOpen_iff, isOmegaClosed_iff]
  constructor
  · intro h x hxA
    by_contra hnot
    push Not at hnot
    have hacc : IsOmegaAccPt x Aᶜ := fun U hU hxU hcnt ↦
      hnot U hU hxU (by rwa [Set.sdiff_eq, Set.inter_comm])
    exact h x hacc hxA
  · intro h x hacc hxA
    obtain ⟨U, hU, hxU, hcnt⟩ := h x hxA
    exact hacc U hU hxU (by rwa [Set.inter_comm, ← Set.sdiff_eq])

/-- Cardinal form of Hdeib's characterization: $A$ is $\omega$-open iff every $x \in A$ has an
open neighborhood $U$ with $\lvert U \setminus A \rvert \le \aleph_0$. -/
theorem isOmegaOpen_iff_exists_open_card_le_aleph0 {A : Set X} :
    IsOmegaOpen A ↔
      ∀ x ∈ A, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Cardinal.mk ↥(U \ A) ≤ Cardinal.aleph0 := by
  rw [isOmegaOpen_iff_exists_open_countable_diff]
  simp only [Cardinal.le_aleph0_iff_set_countable]

/-- The empty set is $\omega$-open. -/
@[simp]
theorem isOmegaOpen_empty : IsOmegaOpen (∅ : Set X) :=
  isOmegaOpen_iff_exists_open_countable_diff.mpr fun _ hx ↦ False.elim hx

/-- The whole space `Set.univ` is $\omega$-open. -/
@[simp]
theorem isOmegaOpen_univ : IsOmegaOpen (Set.univ : Set X) :=
  isOmegaOpen_iff_exists_open_countable_diff.mpr fun _ _ ↦
    ⟨Set.univ, isOpen_univ, trivial, by simp⟩

/-- The intersection of two $\omega$-open subsets is $\omega$-open. -/
theorem IsOmegaOpen.inter {A B : Set X} (hA : IsOmegaOpen A) (hB : IsOmegaOpen B) :
    IsOmegaOpen (A ∩ B) := by
  rw [isOmegaOpen_iff_exists_open_countable_diff] at hA hB ⊢
  intro x ⟨hxA, hxB⟩
  obtain ⟨U, hU, hxU, hUA⟩ := hA x hxA
  obtain ⟨V, hV, hxV, hVB⟩ := hB x hxB
  refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, ?_⟩
  have hsub : (U ∩ V) \ (A ∩ B) ⊆ (U \ A) ∪ (V \ B) := by
    rintro y ⟨⟨hyU, hyV⟩, hyAB⟩
    by_cases hyA : y ∈ A
    · exact Or.inr ⟨hyV, fun hyB ↦ hyAB ⟨hyA, hyB⟩⟩
    · exact Or.inl ⟨hyU, hyA⟩
  exact (hUA.union hVB).mono hsub

/-- An arbitrary union of $\omega$-open subsets is $\omega$-open. -/
theorem isOmegaOpen_sUnion {S : Set (Set X)} (hS : ∀ A ∈ S, IsOmegaOpen A) :
    IsOmegaOpen (⋃₀ S) := by
  rw [isOmegaOpen_iff_exists_open_countable_diff]
  intro x ⟨A, hAS, hxA⟩
  obtain ⟨U, hU, hxU, hUA⟩ := isOmegaOpen_iff_exists_open_countable_diff.mp (hS A hAS) x hxA
  exact ⟨U, hU, hxU, hUA.mono (Set.sdiff_subset_sdiff_right (Set.subset_sUnion_of_mem hAS))⟩

/-- Every $\tau$-open subset is $\omega$-open. -/
theorem IsOpen.isOmegaOpen {U : Set X} (hU : IsOpen U) : IsOmegaOpen U :=
  isOmegaOpen_iff_exists_open_countable_diff.mpr fun _ hxU ↦
    ⟨U, hU, hxU, by simp⟩

/-- Every countable subset is $\omega$-closed. -/
theorem isOmegaClosed_of_countable {K : Set X} (hK : K.Countable) : IsOmegaClosed K := by
  intro x hacc
  exact False.elim (hacc Set.univ isOpen_univ trivial (hK.mono Set.inter_subset_left))

/-- The complement of every countable subset is $\omega$-open. -/
theorem isOmegaOpen_compl_of_countable {K : Set X} (hK : K.Countable) :
    IsOmegaOpen Kᶜ := by
  rw [isOmegaOpen_iff, compl_compl]
  exact isOmegaClosed_of_countable hK

end OmegaOpen

section OmegaTopology

/-- Hdeib's **$\omega$-open topology** $\tau_\omega$ on a topological space $X$. -/
@[instance_reducible]
def omegaTopology (X : Type*) [_root_.TopologicalSpace X] : _root_.TopologicalSpace X where
  IsOpen := IsOmegaOpen
  isOpen_univ := isOmegaOpen_univ
  isOpen_inter _ _ hA hB := hA.inter hB
  isOpen_sUnion _ hS := isOmegaOpen_sUnion hS

/-- Definitional equality unfolding `PaperLib.TopologicalSpace.omegaTopology`. -/
lemma omegaTopology_def (X : Type*) [t : _root_.TopologicalSpace X] :
    @omegaTopology X t =
      { IsOpen := IsOmegaOpen
        isOpen_univ := isOmegaOpen_univ
        isOpen_inter := fun _ _ hA hB ↦ hA.inter hB
        isOpen_sUnion := fun _ hS ↦ isOmegaOpen_sUnion hS } := by
  rfl

/-- A subset $A \subseteq X$ is open in `omegaTopology X` iff it is $\omega$-open. -/
@[grind =]
theorem isOpen_omegaTopology_iff {X : Type*} [_root_.TopologicalSpace X] {A : Set X} :
    @IsOpen X (omegaTopology X) A ↔ IsOmegaOpen A :=
  Iff.rfl

/-- A subset $F \subseteq X$ is closed in `omegaTopology X` iff it is $\omega$-closed. -/
@[grind =]
theorem isClosed_omegaTopology_iff {X : Type*} [_root_.TopologicalSpace X] {F : Set X} :
    @IsClosed X (omegaTopology X) F ↔ IsOmegaClosed F := by
  rw [← @isOpen_compl_iff X F (omegaTopology X), isOpen_omegaTopology_iff, isOmegaOpen_iff,
    compl_compl]

/-- The $\omega$-open topology $\tau_\omega$ is finer than $\tau$ (`omegaTopology X ≤ t`, i.e.
$\tau \subseteq \tau_\omega$). -/
theorem omegaTopology_le (X : Type*) [t : _root_.TopologicalSpace X] :
    @omegaTopology X t ≤ t :=
  fun _ hU ↦ IsOpen.isOmegaOpen hU

/-- Closure in $\tau_\omega$ is contained in closure in $\tau$:
$\overline{A}^\omega \subseteq \overline{A}$. -/
theorem closure_omegaTopology_subset_closure {X : Type*} [_root_.TopologicalSpace X] (A : Set X) :
    @closure X (omegaTopology X) A ⊆ closure A :=
  @closure_minimal X (omegaTopology X) A (closure A) subset_closure
    ((@isOpen_compl_iff X (closure A) (omegaTopology X)).mp
      (IsOpen.isOmegaOpen isClosed_closure.isOpen_compl))

/-- Every countable subset is closed in $\tau_\omega$ and hence equals its $\omega$-closure. -/
theorem closure_omegaTopology_eq_self_of_countable {X : Type*} [_root_.TopologicalSpace X]
    {K : Set X} (hK : K.Countable) :
    @closure X (omegaTopology X) K = K :=
  @IsClosed.closure_eq X (omegaTopology X) K
    (isClosed_omegaTopology_iff.mpr (isOmegaClosed_of_countable hK))

end OmegaTopology

section ThetaOmegaOpen

variable {X : Type*} [_root_.TopologicalSpace X]

/-- Al Ghour--Irshedat's **$\theta_\omega$-closure** $\mathrm{Cl}_{\theta_\omega}(A)$:
points $x \in X$ such that $\overline{U}^\omega \cap A \neq \emptyset$ for every
$U \in \tau(x)$. -/
def thetaOmegaClosure (A : Set X) : Set X :=
  {x : X | ∀ U : Set X, IsOpen U → x ∈ U → (@closure X (omegaTopology X) U ∩ A).Nonempty}

/-- Definitional equality unfolding `PaperLib.TopologicalSpace.thetaOmegaClosure`. -/
lemma thetaOmegaClosure_def (A : Set X) :
    thetaOmegaClosure A =
      {x : X | ∀ U : Set X, IsOpen U → x ∈ U → (@closure X (omegaTopology X) U ∩ A).Nonempty} := by
  rfl

/-- Membership characterization of `PaperLib.TopologicalSpace.thetaOmegaClosure`. -/
@[grind =]
lemma mem_thetaOmegaClosure_iff {A : Set X} {x : X} :
    x ∈ thetaOmegaClosure A ↔
      ∀ U : Set X, IsOpen U → x ∈ U → (@closure X (omegaTopology X) U ∩ A).Nonempty :=
  Iff.rfl

/-- A subset $F \subseteq X$ is **$\theta_\omega$-closed** if
$\mathrm{Cl}_{\theta_\omega}(F) = F$. -/
def IsThetaOmegaClosed (F : Set X) : Prop :=
  thetaOmegaClosure F = F

/-- Definitional equality unfolding `PaperLib.TopologicalSpace.IsThetaOmegaClosed`. -/
lemma isThetaOmegaClosed_def (F : Set X) :
    IsThetaOmegaClosed F = (thetaOmegaClosure F = F) := by
  rfl

/-- Characterization of `PaperLib.TopologicalSpace.IsThetaOmegaClosed`. -/
@[grind =]
lemma isThetaOmegaClosed_iff {F : Set X} :
    IsThetaOmegaClosed F ↔ thetaOmegaClosure F = F :=
  Iff.rfl

/-- A subset $W \subseteq X$ is **$\theta_\omega$-open** if its complement $W^c$ is
$\theta_\omega$-closed. -/
def IsThetaOmegaOpen (W : Set X) : Prop :=
  IsThetaOmegaClosed Wᶜ

/-- Definitional equality unfolding `PaperLib.TopologicalSpace.IsThetaOmegaOpen`. -/
lemma isThetaOmegaOpen_def (W : Set X) :
    IsThetaOmegaOpen W = IsThetaOmegaClosed Wᶜ := by
  rfl

/-- Characterization of `PaperLib.TopologicalSpace.IsThetaOmegaOpen`. -/
@[grind =]
lemma isThetaOmegaOpen_iff {W : Set X} :
    IsThetaOmegaOpen W ↔ IsThetaOmegaClosed Wᶜ :=
  Iff.rfl

/-- Topological closure is contained in $\theta_\omega$-closure:
$\overline{A} \subseteq \mathrm{Cl}_{\theta_\omega}(A)$. -/
theorem closure_subset_thetaOmegaClosure (A : Set X) :
    closure A ⊆ thetaOmegaClosure A := by
  intro x hx U hU hxU
  obtain ⟨y, hyU, hyA⟩ := mem_closure_iff.mp hx U hU hxU
  exact ⟨y, @subset_closure X (omegaTopology X) U y hyU, hyA⟩

/-- Every subset is contained in its $\theta_\omega$-closure. -/
theorem subset_thetaOmegaClosure (A : Set X) : A ⊆ thetaOmegaClosure A :=
  subset_closure.trans (closure_subset_thetaOmegaClosure A)

/-- $\theta_\omega$-closure is contained in $\theta$-closure:
$\mathrm{Cl}_{\theta_\omega}(A) \subseteq \mathrm{Cl}_\theta(A)$. -/
theorem thetaOmegaClosure_subset_thetaClosure (A : Set X) :
    thetaOmegaClosure A ⊆ thetaClosure A := by
  intro x hx
  rw [mem_thetaClosure_iff]
  intro U hU hxU
  exact (hx U hU hxU).mono (Set.inter_subset_inter_left _ (closure_omegaTopology_subset_closure U))

/-- The $\theta_\omega$-closure of any subset is $\tau$-closed. -/
theorem isClosed_thetaOmegaClosure (A : Set X) : IsClosed (thetaOmegaClosure A) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  simp only [Set.mem_compl_iff, mem_thetaOmegaClosure_iff, not_forall,
    Set.not_nonempty_iff_eq_empty] at hx
  obtain ⟨U, hU, hxU, hUA⟩ := hx
  refine ⟨U, fun y hyU hyTOC ↦ ?_, hU, hxU⟩
  obtain ⟨z, hz⟩ := hyTOC U hU hyU
  exact Set.eq_empty_iff_forall_notMem.mp hUA z hz

/-- The $\theta_\omega$-closure of $\emptyset$ is $\emptyset$. -/
@[simp]
theorem thetaOmegaClosure_empty : thetaOmegaClosure (∅ : Set X) = ∅ := by
  ext x
  simp only [mem_thetaOmegaClosure_iff, Set.inter_empty, Set.not_nonempty_empty,
    Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨Set.univ, isOpen_univ, trivial, id⟩

/-- Monotonicity of `PaperLib.TopologicalSpace.thetaOmegaClosure`. -/
theorem thetaOmegaClosure_mono {A B : Set X} (hAB : A ⊆ B) :
    thetaOmegaClosure A ⊆ thetaOmegaClosure B :=
  fun _ hx U hU hxU ↦ (hx U hU hxU).mono (Set.inter_subset_inter_right _ hAB)

/-- Finite-union additivity of `PaperLib.TopologicalSpace.thetaOmegaClosure`. -/
@[simp]
theorem thetaOmegaClosure_union (A B : Set X) :
    thetaOmegaClosure (A ∪ B) = thetaOmegaClosure A ∪ thetaOmegaClosure B := by
  refine Set.Subset.antisymm ?_
    (Set.union_subset (thetaOmegaClosure_mono Set.subset_union_left)
      (thetaOmegaClosure_mono Set.subset_union_right))
  intro x hx
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  simp only [mem_thetaOmegaClosure_iff, not_forall, Set.not_nonempty_iff_eq_empty] at hnot
  obtain ⟨U, hU, hxU, hUA⟩ := hnot.1
  obtain ⟨V, hV, hxV, hVB⟩ := hnot.2
  obtain ⟨y, hyW, hyAB⟩ := hx (U ∩ V) (hU.inter hV) ⟨hxU, hxV⟩
  have hW_cl : @closure X (omegaTopology X) (U ∩ V) ⊆
      @closure X (omegaTopology X) U ∩ @closure X (omegaTopology X) V :=
    @closure_inter_subset_inter_closure X (omegaTopology X) U V
  rcases hyAB with hyA | hyB
  · exact Set.eq_empty_iff_forall_notMem.mp hUA y ⟨(hW_cl hyW).1, hyA⟩
  · exact Set.eq_empty_iff_forall_notMem.mp hVB y ⟨(hW_cl hyW).2, hyB⟩

/-- Neighborhood characterization of $\theta_\omega$-open sets (Al Ghour--Irshedat, Thm. 2.23):
$W$ is $\theta_\omega$-open iff every $x \in W$ admits $V \in \tau(x)$ with
$\overline{V}^\omega \subseteq W$. -/
theorem isThetaOmegaOpen_iff_exists_open_closure_subset {W : Set X} :
    IsThetaOmegaOpen W ↔
      ∀ x ∈ W, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ @closure X (omegaTopology X) V ⊆ W := by
  rw [isThetaOmegaOpen_iff, isThetaOmegaClosed_iff]
  constructor
  · intro h x hxW
    have hx_not : x ∉ thetaOmegaClosure Wᶜ := by rw [h]; exact fun hxc ↦ hxc hxW
    simp only [mem_thetaOmegaClosure_iff, not_forall, Set.not_nonempty_iff_eq_empty] at hx_not
    obtain ⟨V, hV, hxV, hVW⟩ := hx_not
    exact ⟨V, hV, hxV, fun y hyV ↦ by
      by_contra hyW
      exact Set.eq_empty_iff_forall_notMem.mp hVW y ⟨hyV, hyW⟩⟩
  · intro h
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (subset_thetaOmegaClosure Wᶜ)
    by_contra hxW
    have hxW' : x ∈ W := by simpa using hxW
    obtain ⟨V, hV, hxV, hVW⟩ := h x hxW'
    obtain ⟨y, hyV, hyWc⟩ := hx V hV hxV
    exact hyWc (hVW hyV)

/-- The empty set is $\theta_\omega$-open. -/
@[simp]
theorem isThetaOmegaOpen_empty : IsThetaOmegaOpen (∅ : Set X) :=
  isThetaOmegaOpen_iff_exists_open_closure_subset.mpr fun _ hx ↦ False.elim hx

/-- The whole space `Set.univ` is $\theta_\omega$-open. -/
@[simp]
theorem isThetaOmegaOpen_univ : IsThetaOmegaOpen (Set.univ : Set X) :=
  isThetaOmegaOpen_iff_exists_open_closure_subset.mpr fun _ _ ↦
    ⟨Set.univ, isOpen_univ, trivial, Set.subset_univ _⟩

/-- The intersection of two $\theta_\omega$-open sets is $\theta_\omega$-open. -/
theorem IsThetaOmegaOpen.inter {W₁ W₂ : Set X} (h₁ : IsThetaOmegaOpen W₁)
    (h₂ : IsThetaOmegaOpen W₂) : IsThetaOmegaOpen (W₁ ∩ W₂) := by
  rw [isThetaOmegaOpen_iff_exists_open_closure_subset] at h₁ h₂ ⊢
  intro x ⟨hx₁, hx₂⟩
  obtain ⟨V₁, hV₁, hxV₁, hcl₁⟩ := h₁ x hx₁
  obtain ⟨V₂, hV₂, hxV₂, hcl₂⟩ := h₂ x hx₂
  refine ⟨V₁ ∩ V₂, hV₁.inter hV₂, ⟨hxV₁, hxV₂⟩, ?_⟩
  have hsub := @closure_inter_subset_inter_closure X (omegaTopology X) V₁ V₂
  exact hsub.trans (Set.inter_subset_inter hcl₁ hcl₂)

/-- An arbitrary union of $\theta_\omega$-open sets is $\theta_\omega$-open. -/
theorem isThetaOmegaOpen_sUnion {S : Set (Set X)} (hS : ∀ W ∈ S, IsThetaOmegaOpen W) :
    IsThetaOmegaOpen (⋃₀ S) := by
  rw [isThetaOmegaOpen_iff_exists_open_closure_subset]
  intro x ⟨W, hWS, hxW⟩
  obtain ⟨V, hV, hxV, hcl⟩ :=
    isThetaOmegaOpen_iff_exists_open_closure_subset.mp (hS W hWS) x hxW
  exact ⟨V, hV, hxV, hcl.trans (Set.subset_sUnion_of_mem hWS)⟩

/-- Every $\theta_\omega$-open subset is open in $\tau$. -/
theorem IsThetaOmegaOpen.isOpen {W : Set X} (hW : IsThetaOmegaOpen W) : IsOpen W := by
  rw [isOpen_iff_forall_mem_open]
  intro x hxW
  obtain ⟨V, hV, hxV, hcl⟩ := isThetaOmegaOpen_iff_exists_open_closure_subset.mp hW x hxW
  exact ⟨V, (@subset_closure X (omegaTopology X) V).trans hcl, hV, hxV⟩

/-- Every $\theta$-open subset is $\theta_\omega$-open. -/
theorem IsThetaOpen.isThetaOmegaOpen {W : Set X} (hW : IsThetaOpen W) : IsThetaOmegaOpen W := by
  rw [isThetaOmegaOpen_iff_exists_open_closure_subset]
  intro x hxW
  obtain ⟨V, hV, hxV, hcl⟩ := (isThetaOpen_iff.mp hW) x hxW
  exact ⟨V, hV, hxV, (closure_omegaTopology_subset_closure V).trans hcl⟩

/-- Every countable $\tau$-open subset is $\theta_\omega$-open. -/
theorem IsOpen.isThetaOmegaOpen_of_countable {U : Set X} (hU : IsOpen U)
    (hcnt : U.Countable) : IsThetaOmegaOpen U := by
  rw [isThetaOmegaOpen_iff_exists_open_closure_subset]
  intro x hxU
  exact ⟨U, hU, hxU, (closure_omegaTopology_eq_self_of_countable hcnt).le⟩

end ThetaOmegaOpen

section ThetaOmegaTopology

/-- The **$\theta_\omega$-open topology** $\tau_{\theta_\omega}$ on a topological space $X$. -/
@[instance_reducible]
def thetaOmegaTopology (X : Type*) [_root_.TopologicalSpace X] : _root_.TopologicalSpace X where
  IsOpen := IsThetaOmegaOpen
  isOpen_univ := isThetaOmegaOpen_univ
  isOpen_inter _ _ h₁ h₂ := h₁.inter h₂
  isOpen_sUnion _ hS := isThetaOmegaOpen_sUnion hS

/-- Definitional equality unfolding `PaperLib.TopologicalSpace.thetaOmegaTopology`. -/
lemma thetaOmegaTopology_def (X : Type*) [t : _root_.TopologicalSpace X] :
    @thetaOmegaTopology X t =
      { IsOpen := IsThetaOmegaOpen
        isOpen_univ := isThetaOmegaOpen_univ
        isOpen_inter := fun _ _ h₁ h₂ ↦ h₁.inter h₂
        isOpen_sUnion := fun _ hS ↦ isThetaOmegaOpen_sUnion hS } := by
  rfl

/-- A subset $W \subseteq X$ is open in `thetaOmegaTopology X` iff it is $\theta_\omega$-open. -/
@[grind =]
theorem isOpen_thetaOmegaTopology_iff {X : Type*} [_root_.TopologicalSpace X] {W : Set X} :
    @IsOpen X (thetaOmegaTopology X) W ↔ IsThetaOmegaOpen W :=
  Iff.rfl

/-- A subset $F \subseteq X$ is closed in `thetaOmegaTopology X` iff it is
$\theta_\omega$-closed. -/
@[grind =]
theorem isClosed_thetaOmegaTopology_iff {X : Type*} [_root_.TopologicalSpace X] {F : Set X} :
    @IsClosed X (thetaOmegaTopology X) F ↔ IsThetaOmegaClosed F := by
  rw [← @isOpen_compl_iff X F (thetaOmegaTopology X), isOpen_thetaOmegaTopology_iff,
    isThetaOmegaOpen_iff, compl_compl]

/-- $\tau_{\theta_\omega}$ is coarser than $\tau$ (`t ≤ thetaOmegaTopology X`, i.e.
$\tau_{\theta_\omega} \subseteq \tau$). -/
theorem le_thetaOmegaTopology (X : Type*) [t : _root_.TopologicalSpace X] :
    t ≤ @thetaOmegaTopology X t :=
  fun _ hW ↦ IsThetaOmegaOpen.isOpen hW

/-- $\tau_{\theta_\omega}$ refines $\tau_\theta$ (`thetaOmegaTopology X ≤ thetaTopology X`, i.e.
$\tau_\theta \subseteq \tau_{\theta_\omega}$). -/
theorem thetaOmegaTopology_le_thetaTopology (X : Type*) [t : _root_.TopologicalSpace X] :
    @thetaOmegaTopology X t ≤ @thetaTopology X t :=
  fun _ hW ↦ IsThetaOpen.isThetaOmegaOpen (isOpen_thetaTopology_iff.mp hW)

/-- On any regular space, $\tau_{\theta_\omega} = \tau$. -/
theorem thetaOmegaTopology_eq_self (X : Type*) [t : _root_.TopologicalSpace X] [RegularSpace X] :
    @thetaOmegaTopology X t = t :=
  le_antisymm
    ((thetaOmegaTopology_le_thetaTopology X).trans_eq (thetaTopology_eq_self X))
    (le_thetaOmegaTopology X)

end ThetaOmegaTopology

section Witnesses

/-- On any type $\alpha$ equipped with `TopologicalSpace.cocountableTopology α`, $\tau_\omega$
coincides with `TopologicalSpace.cocountableTopology α`. -/
theorem omegaTopology_cocountable_eq (α : Type*) :
    @omegaTopology α (_root_.TopologicalSpace.cocountableTopology α) =
      _root_.TopologicalSpace.cocountableTopology α := by
  refine le_antisymm (@omegaTopology_le α (_root_.TopologicalSpace.cocountableTopology α)) ?_
  intro W hW
  rcases Set.eq_empty_or_nonempty W with rfl | ⟨x, hxW⟩
  · exact @isOpen_empty α (_root_.TopologicalSpace.cocountableTopology α)
  · obtain ⟨U, hU, hxU, hUW⟩ :=
      (@isOmegaOpen_iff_exists_open_countable_diff α
        (_root_.TopologicalSpace.cocountableTopology α) W).mp hW x hxW
    rcases _root_.TopologicalSpace.isOpen_cocountableTopology_iff.mp hU with rfl | hUc
    · cases hxU
    · rw [_root_.TopologicalSpace.isOpen_cocountableTopology_iff]
      refine Or.inr ((hUc.union hUW).mono fun y hy ↦ ?_)
      by_cases hyU : y ∈ U
      · exact Or.inr ⟨hyU, hy⟩
      · exact Or.inl hyU

/-- On any uncountable type $\alpha$ with `TopologicalSpace.cocountableTopology α`,
$\tau_{\theta_\omega}$ equals the indiscrete topology `⊤` and is strictly coarser than
`TopologicalSpace.cocountableTopology α`. -/
theorem thetaOmegaTopology_cocountable_ne_cocountable (α : Type*) [Uncountable α] :
    @thetaOmegaTopology α (_root_.TopologicalSpace.cocountableTopology α) ≠
      _root_.TopologicalSpace.cocountableTopology α := by
  classical
  intro heq
  obtain ⟨x⟩ := (inferInstance : Nonempty α)
  have hopen : @IsOpen α (_root_.TopologicalSpace.cocountableTopology α) ({x}ᶜ : Set α) :=
    _root_.TopologicalSpace.isOpen_cocountableTopology_iff.mpr (Or.inr (by simp))
  rw [← heq, @isOpen_thetaOmegaTopology_iff α (_root_.TopologicalSpace.cocountableTopology α),
    @isThetaOmegaOpen_iff_exists_open_closure_subset α
      (_root_.TopologicalSpace.cocountableTopology α)] at hopen
  obtain ⟨z, hz⟩ := exists_ne x
  obtain ⟨V, hV, hzV, hcl⟩ := hopen z hz
  rcases _root_.TopologicalSpace.isOpen_cocountableTopology_iff.mp hV with rfl | hVc
  · cases hzV
  · have hx_cl :
        x ∈ @closure α (@omegaTopology α (_root_.TopologicalSpace.cocountableTopology α)) V := by
      rw [@mem_closure_iff α (@omegaTopology α (_root_.TopologicalSpace.cocountableTopology α))]
      intro O hO hxO
      rw [omegaTopology_cocountable_eq α] at hO
      rcases _root_.TopologicalSpace.isOpen_cocountableTopology_iff.mp hO with rfl | hOc
      · cases hxO
      · by_contra hdisj
        have huniv : (Set.univ : Set α) ⊆ Oᶜ ∪ Vᶜ := fun w _ ↦
          if hwO : w ∈ O then Or.inr fun hwV ↦ hdisj ⟨w, hwO, hwV⟩ else Or.inl hwO
        exact Set.not_countable_univ ((hOc.union hVc).mono huniv)
    exact hcl hx_cl rfl

/-- The **pointed cocountable topology** $\tau_0$ on $\mathbb{R}$, in which $U \subseteq
\mathbb{R}$ is open iff $U = \emptyset$, $U = \{0\}$, or $0 \in U$ and $U^c$ is countable. -/
@[instance_reducible]
def pointedCocountableRealTopology : _root_.TopologicalSpace ℝ where
  IsOpen U := U = ∅ ∨ U = {0} ∨ ((0 : ℝ) ∈ U ∧ Uᶜ.Countable)
  isOpen_univ := Or.inr (Or.inr ⟨trivial, by simp⟩)
  isOpen_inter U V := by
    rintro (rfl | rfl | ⟨h0U, hUc⟩) (rfl | rfl | ⟨h0V, hVc⟩)
    · exact Or.inl (Set.empty_inter _)
    · exact Or.inl (Set.empty_inter _)
    · exact Or.inl (Set.empty_inter _)
    · exact Or.inl (Set.inter_empty _)
    · exact Or.inr (Or.inl (Set.inter_self _))
    · exact Or.inr (Or.inl (by ext x; simp [h0V]))
    · exact Or.inl (Set.inter_empty _)
    · exact Or.inr (Or.inl (by ext x; simp [h0U]))
    · rw [Set.compl_inter]
      exact Or.inr (Or.inr ⟨⟨h0U, h0V⟩, hUc.union hVc⟩)
  isOpen_sUnion S hS := by
    by_cases hem : ⋃₀ S = ∅
    · exact Or.inl hem
    · by_cases heq0 : ⋃₀ S = {0}
      · exact Or.inr (Or.inl heq0)
      · have hex_ne : ∃ t ∈ S, t ≠ ∅ ∧ t ≠ {0} := by
          by_contra hnone
          have hsub : ⋃₀ S ⊆ {0} := Set.sUnion_subset fun t ht ↦ by
            by_cases hte : t = ∅
            · rw [hte]; exact Set.empty_subset _
            · by_cases ht0 : t = {0}
              · rw [ht0]
              · exact False.elim (hnone ⟨t, ht, hte, ht0⟩)
          have h0mem : (0 : ℝ) ∈ ⋃₀ S := by
            obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hem
            have hy0 : y = 0 := Set.mem_singleton_iff.mp (hsub hy)
            exact hy0 ▸ hy
          exact heq0 (Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr h0mem))
        obtain ⟨t, htS, hte, ht0⟩ := hex_ne
        rcases hS t htS with rfl | rfl | ⟨h0t, htc⟩
        · exact absurd rfl hte
        · exact absurd rfl ht0
        · exact Or.inr (Or.inr ⟨Set.mem_sUnion_of_mem h0t htS,
            htc.mono (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem htS))⟩)

/-- Characterization of open sets in
`PaperLib.TopologicalSpace.pointedCocountableRealTopology`. -/
@[grind =]
lemma isOpen_pointedCocountableRealTopology_iff {U : Set ℝ} :
    @IsOpen ℝ pointedCocountableRealTopology U ↔
      U = ∅ ∨ U = {0} ∨ ((0 : ℝ) ∈ U ∧ Uᶜ.Countable) :=
  Iff.rfl

/-- On $\mathbb{R}$ equipped with `pointedCocountableRealTopology`, all four topologies
$\tau_\theta < \tau_{\theta_\omega} < \tau_0 < \tau_\omega$ are pairwise strictly separated
(in reverse-inclusion order: $\tau_\omega < \tau_0 < \tau_{\theta_\omega} < \tau_\theta$). -/
theorem pointedCocountableReal_strict_chain :
    let t := pointedCocountableRealTopology
    @omegaTopology ℝ t < t ∧
      t < @thetaOmegaTopology ℝ t ∧
      @thetaOmegaTopology ℝ t < @thetaTopology ℝ t := by
  classical
  let t := pointedCocountableRealTopology
  have h1 : @omegaTopology ℝ t < t := by
    refine lt_of_le_of_ne (@omegaTopology_le ℝ t) fun heq ↦ ?_
    have hopen : @IsOpen ℝ (@omegaTopology ℝ t) ({0}ᶜ : Set ℝ) :=
      @isOmegaOpen_compl_of_countable ℝ t {0} (Set.countable_singleton (0 : ℝ))
    rw [heq, isOpen_pointedCocountableRealTopology_iff] at hopen
    rcases hopen with h0 | h01 | ⟨h0mem, _⟩
    · have h1mem : (1 : ℝ) ∈ ({0}ᶜ : Set ℝ) := one_ne_zero
      rw [h0] at h1mem
      exact h1mem
    · have h1mem : (1 : ℝ) ∈ ({0}ᶜ : Set ℝ) := one_ne_zero
      rw [h01] at h1mem
      exact one_ne_zero h1mem
    · exact h0mem rfl
  have h2 : t < @thetaOmegaTopology ℝ t := by
    refine lt_of_le_of_ne (@le_thetaOmegaTopology ℝ t) fun heq ↦ ?_
    have hopen : @IsOpen ℝ t ({1}ᶜ : Set ℝ) :=
      isOpen_pointedCocountableRealTopology_iff.mpr (Or.inr (Or.inr ⟨zero_ne_one, by simp⟩))
    rw [heq, @isOpen_thetaOmegaTopology_iff ℝ t,
      @isThetaOmegaOpen_iff_exists_open_closure_subset ℝ t] at hopen
    obtain ⟨U, hU, h2U, hcl⟩ := hopen 2 (by norm_num)
    rcases isOpen_pointedCocountableRealTopology_iff.mp hU with rfl | rfl | ⟨_, hUc⟩
    · cases h2U
    · norm_num at h2U
    · have h1_cl : (1 : ℝ) ∈ @closure ℝ (@omegaTopology ℝ t) U := by
        rw [@mem_closure_iff ℝ (@omegaTopology ℝ t)]
        intro O hO h1O
        obtain ⟨V, hV, h1V, hVO⟩ :=
          (@isOmegaOpen_iff_exists_open_countable_diff ℝ t O).mp hO 1 h1O
        rcases isOpen_pointedCocountableRealTopology_iff.mp hV with rfl | rfl | ⟨_, hVc⟩
        · cases h1V
        · norm_num at h1V
        · by_contra hdisj
          have huniv : (Set.univ : Set ℝ) ⊆ (V \ O) ∪ Vᶜ ∪ Uᶜ := fun y _ ↦
            if hyV : y ∈ V then
              if hyO : y ∈ O then Or.inr fun hyU ↦ hdisj ⟨y, hyO, hyU⟩
              else Or.inl (Or.inl ⟨hyV, hyO⟩)
            else Or.inl (Or.inr hyV)
          exact Set.not_countable_univ (((hVO.union hVc).union hUc).mono huniv)
      exact hcl h1_cl rfl
  have h3 : @thetaOmegaTopology ℝ t < @thetaTopology ℝ t := by
    refine lt_of_le_of_ne (@thetaOmegaTopology_le_thetaTopology ℝ t) fun heq ↦ ?_
    have hopen : @IsOpen ℝ (@thetaOmegaTopology ℝ t) ({0} : Set ℝ) :=
      @IsOpen.isThetaOmegaOpen_of_countable ℝ t {0}
        (isOpen_pointedCocountableRealTopology_iff.mpr (Or.inr (Or.inl rfl)))
        (Set.countable_singleton 0)
    rw [heq, @isOpen_thetaTopology_iff ℝ t] at hopen
    obtain ⟨V, _hV, h0V, hcl⟩ := (@isThetaOpen_iff ℝ t {0}).mp hopen 0 rfl
    have h1_cl : (1 : ℝ) ∈ @closure ℝ t V := by
      rw [@mem_closure_iff ℝ t]
      intro W hW h1W
      rcases isOpen_pointedCocountableRealTopology_iff.mp hW with rfl | rfl | ⟨h0W, _⟩
      · cases h1W
      · norm_num at h1W
      · exact ⟨0, h0W, h0V⟩
    have h10 := hcl h1_cl
    norm_num at h10
  exact ⟨h1, h2, h3⟩

end Witnesses

end TopologicalSpace

end PaperLib
