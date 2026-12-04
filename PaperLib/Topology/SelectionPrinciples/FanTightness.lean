module

public import PaperLib.Topology.SelectionPrinciples.Basic
public import PaperLib.Topology.Cardinal.Tightness

/-!
# Strong Countable Fan Tightness and Countable Fan Tightness

Foundational theory of countable fan tightness (Arhangel'skii) and strong countable fan tightness
(Sakai) at a point and globally on topological spaces, together with their selection-principle
characterizations on point-closure families, cardinal-tightness bounds, structural stability, and
separating witnesses under standard Lean axioms:

- **Point-closure families** (`Topology.closureFamiliesAt`): for $x \in X$, the grill
  $\Omega_x := \{A \subseteq X \mid x \in \overline{A}\}$ of subsets accumulating at $x$, closed
  under supersets, continuous images, and finite-union splitting.
- **Strong countable fan tightness and countable fan tightness**
  (`Topology.HasStrongCountableFanTightnessAt`, `Topology.HasCountableFanTightnessAt`,
  `Topology.HasStrongCountableFanTightness`, `Topology.HasCountableFanTightness`): local and global
  definitions, `Finset`-valued and nonempty-finite characterizations, countable-subset reductions,
  and Sakai--Scheepers equivalences with $S_1(\Omega_x, \Omega_x)$ and
  $S_{\mathrm{fin}}(\Omega_x, \Omega_x)$.
- **Hierarchy and cardinal bounds**: strong countable fan tightness implies countable fan tightness,
  countable fan tightness at $x$ bounds local tightness by $t(x, X) \le \aleph_0$
  (`HasCountableFanTightnessAt.pointTightness_le_aleph0`), global countable fan tightness implies
  `TopologicalSpace.IsCountablyTight X` and $t(X) \le \aleph_0$, and countably generated
  neighborhood filters (hence first-countable, second-countable, and discrete spaces) satisfy
  strong countable fan tightness.
- **Structural stability and witnesses**: heredity along `Topology.IsInducing` maps and subspaces,
  forward transfer along continuous open maps, invariance under open embeddings, homeomorphisms,
  disjoint sums, and topological sigma types, positive witnesses on `Empty`, $\mathbb{N}$,
  $[0, 1]$, and $\mathbb{R}$, and negative witnesses for `TopologicalSpace.cocountableTopology`
  on uncountable types and on $\mathbb{R}$.

## Main declarations

- `Topology.closureFamiliesAt`, `Topology.mem_closureFamiliesAt_iff`,
  `Topology.mem_closureFamiliesAt_union_iff`, `Topology.ContinuousAt.image_mem_closureFamiliesAt`,
  `Topology.IsInducing.mem_closureFamiliesAt_iff`.
- `Topology.HasStrongCountableFanTightnessAt`, `Topology.HasCountableFanTightnessAt`,
  `Topology.HasStrongCountableFanTightness`, `Topology.HasCountableFanTightness`,
  `Topology.hasCountableFanTightnessAt_iff_finset`, `Topology.hasCountableFanTightness_iff_finset`,
  `Topology.hasStrongCountableFanTightnessAt_iff_hasSingleSelection`,
  `Topology.hasCountableFanTightnessAt_iff_hasFinSelection`,
  `Topology.hasStrongCountableFanTightnessAt_iff_countable`,
  `Topology.hasCountableFanTightnessAt_iff_countable`.
- `Topology.HasStrongCountableFanTightnessAt.hasCountableFanTightnessAt`,
  `Topology.HasStrongCountableFanTightness.hasCountableFanTightness`,
  `Topology.HasCountableFanTightnessAt.exists_countable_subset_closure`,
  `Topology.HasCountableFanTightnessAt.pointTightness_le_aleph0`,
  `Topology.HasCountableFanTightness.isCountablyTight`,
  `Topology.HasCountableFanTightness.topologicalTightness_le_aleph0`,
  `Topology.hasStrongCountableFanTightnessAt_of_isCountablyGenerated`,
  `Topology.hasStrongCountableFanTightness_of_firstCountableTopology`.
- `Topology.IsInducing.hasStrongCountableFanTightnessAt`,
  `Topology.IsInducing.hasCountableFanTightnessAt`,
  `Topology.IsInducing.hasStrongCountableFanTightness`,
  `Topology.IsInducing.hasCountableFanTightness`,
  `Topology.HasStrongCountableFanTightness.subtype`,
  `Topology.HasCountableFanTightness.subtype`,
  `Topology.HasStrongCountableFanTightness.of_continuous_isOpenMap_surjective`,
  `Topology.HasCountableFanTightness.of_continuous_isOpenMap_surjective`,
  `Topology.Homeomorph.hasStrongCountableFanTightness_iff`,
  `Topology.Homeomorph.hasCountableFanTightness_iff`,
  `Topology.HasStrongCountableFanTightness.sum`,
  `Topology.HasCountableFanTightness.sum`,
  `Topology.hasStrongCountableFanTightness_sigma_iff`,
  `Topology.hasCountableFanTightness_sigma_iff`.
- `Topology.hasStrongCountableFanTightness_real`, `Topology.hasCountableFanTightness_real`,
  `Topology.not_hasCountableFanTightness_cocountableTopology`,
  `Topology.not_hasStrongCountableFanTightness_cocountableTopology`,
  `Topology.not_hasCountableFanTightness_cocountableTopology_real`,
  `Topology.not_hasStrongCountableFanTightness_cocountableTopology_real`.

## Formalization notes

None.
-/

public section

universe u

namespace Topology

/-! ### Point-closure families $\Omega_x = \{A \subseteq X \mid x \in \overline{A}\}$ -/

section ClosureFamilies

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The family $\Omega_x = \{A \subseteq X \mid x \in \overline{A}\}$ of all subsets of $X$ whose
closure contains $x$. -/
def closureFamiliesAt (x : X) : Set (Set X) :=
  {A : Set X | x ∈ closure A}

theorem closureFamiliesAt_def (x : X) :
    closureFamiliesAt x = {A : Set X | x ∈ closure A} := by rfl

@[simp, grind =]
theorem mem_closureFamiliesAt_iff {x : X} {A : Set X} :
    A ∈ closureFamiliesAt x ↔ x ∈ closure A := by rfl

/-- The singleton `{x}` belongs to `closureFamiliesAt x`. -/
theorem singleton_mem_closureFamiliesAt (x : X) :
    ({x} : Set X) ∈ closureFamiliesAt x :=
  mem_closureFamiliesAt_iff.mpr (subset_closure (Set.mem_singleton x))

/-- The ambient set `Set.univ` belongs to `closureFamiliesAt x`. -/
theorem univ_mem_closureFamiliesAt (x : X) :
    (Set.univ : Set X) ∈ closureFamiliesAt x := by simp

/-- The empty set never belongs to `closureFamiliesAt x`. -/
theorem empty_not_mem_closureFamiliesAt (x : X) :
    (∅ : Set X) ∉ closureFamiliesAt x := by simp

/-- `closureFamiliesAt x` is nonempty at every point $x \in X$. -/
theorem closureFamiliesAt_nonempty (x : X) :
    (closureFamiliesAt x).Nonempty := ⟨{x}, singleton_mem_closureFamiliesAt x⟩

/-- Every set in `closureFamiliesAt x` is nonempty. -/
theorem nonempty_of_mem_closureFamiliesAt {x : X} {A : Set X} (hA : A ∈ closureFamiliesAt x) :
    A.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  exact empty_not_mem_closureFamiliesAt x (h ▸ hA)

/-- Upward closure of `closureFamiliesAt x` under set inclusion. -/
theorem mem_closureFamiliesAt_mono {x : X} {A B : Set X} (hA : A ∈ closureFamiliesAt x)
    (hAB : A ⊆ B) : B ∈ closureFamiliesAt x :=
  mem_closureFamiliesAt_iff.mpr (closure_mono hAB (mem_closureFamiliesAt_iff.mp hA))

/-- Grill property of `closureFamiliesAt x`: a binary union belongs to $\Omega_x$ if and only if at
least one summand belongs to $\Omega_x$. -/
theorem mem_closureFamiliesAt_union_iff {x : X} {A B : Set X} :
    A ∪ B ∈ closureFamiliesAt x ↔ A ∈ closureFamiliesAt x ∨ B ∈ closureFamiliesAt x := by
  simp only [mem_closureFamiliesAt_iff, closure_union, Set.mem_union]

/-- Continuous maps send `closureFamiliesAt x` into `closureFamiliesAt (f x)` by forward image. -/
theorem ContinuousAt.image_mem_closureFamiliesAt {f : X → Y} {x : X} (hf : ContinuousAt f x)
    {A : Set X} (hA : A ∈ closureFamiliesAt x) : f '' A ∈ closureFamiliesAt (f x) :=
  mem_closureFamiliesAt_iff.mpr (mem_closure_image hf (mem_closureFamiliesAt_iff.mp hA))

/-- Along an inducing map $g : X \to Y$, $A \in \Omega_x$ if and only if $g(A) \in \Omega_{g(x)}$.
-/
theorem IsInducing.mem_closureFamiliesAt_iff {g : X → Y} (hg : IsInducing g) {x : X}
    {A : Set X} : A ∈ closureFamiliesAt x ↔ g '' A ∈ closureFamiliesAt (g x) := by
  simp only [Topology.mem_closureFamiliesAt_iff, hg.closure_eq_preimage_closure_image,
    Set.mem_preimage]

end ClosureFamilies

/-! ### Strong countable fan tightness and countable fan tightness -/

section DefinitionsAndEquivalences

/-- A topological space $X$ has **strong countable fan tightness at $x$** (Sakai) if for every
sequence $\langle A_n \rangle_{n \in \mathbb{N}}$ of subsets of $X$ with $x \in \overline{A_n}$ for
all $n$, there exist points $f(n) \in A_n$ such that $x \in \overline{\{f(n) : n \in \mathbb{N}\}}$.
-/
def HasStrongCountableFanTightnessAt (X : Type*) [TopologicalSpace X] (x : X) : Prop :=
  ∀ A : ℕ → Set X, (∀ n, x ∈ closure (A n)) →
    ∃ f : ℕ → X, (∀ n, f n ∈ A n) ∧ x ∈ closure (Set.range f)

theorem hasStrongCountableFanTightnessAt_def (X : Type*) [TopologicalSpace X] (x : X) :
    HasStrongCountableFanTightnessAt X x =
      (∀ A : ℕ → Set X, (∀ n, x ∈ closure (A n)) →
        ∃ f : ℕ → X, (∀ n, f n ∈ A n) ∧ x ∈ closure (Set.range f)) := by rfl

@[simp, grind =]
theorem hasStrongCountableFanTightnessAt_iff {X : Type*} [TopologicalSpace X] {x : X} :
    HasStrongCountableFanTightnessAt X x ↔
      ∀ A : ℕ → Set X, (∀ n, x ∈ closure (A n)) →
        ∃ f : ℕ → X, (∀ n, f n ∈ A n) ∧ x ∈ closure (Set.range f) := by rfl

/-- A topological space $X$ has **countable fan tightness at $x$** (Arhangel'skii; $\mathrm{vet}(x,
X) \le \aleph_0$) if for every sequence $\langle A_n \rangle_{n \in \mathbb{N}}$ of subsets of $X$
with $x \in \overline{A_n}$ for all $n$, there exist finite subsets $F_n \subseteq A_n$ such that
$x \in \overline{\bigcup_{n \in \mathbb{N}} F_n}$. -/
def HasCountableFanTightnessAt (X : Type*) [TopologicalSpace X] (x : X) : Prop :=
  ∀ A : ℕ → Set X, (∀ n, x ∈ closure (A n)) →
    ∃ F : ℕ → Set X, (∀ n, F n ⊆ A n ∧ (F n).Finite) ∧ x ∈ closure (⋃ n, F n)

theorem hasCountableFanTightnessAt_def (X : Type*) [TopologicalSpace X] (x : X) :
    HasCountableFanTightnessAt X x =
      (∀ A : ℕ → Set X, (∀ n, x ∈ closure (A n)) →
        ∃ F : ℕ → Set X, (∀ n, F n ⊆ A n ∧ (F n).Finite) ∧ x ∈ closure (⋃ n, F n)) := by rfl

@[simp, grind =]
theorem hasCountableFanTightnessAt_iff {X : Type*} [TopologicalSpace X] {x : X} :
    HasCountableFanTightnessAt X x ↔
      ∀ A : ℕ → Set X, (∀ n, x ∈ closure (A n)) →
        ∃ F : ℕ → Set X, (∀ n, F n ⊆ A n ∧ (F n).Finite) ∧ x ∈ closure (⋃ n, F n) := by rfl

/-- `Finset`-indexed characterization of `Topology.HasCountableFanTightnessAt`. -/
theorem hasCountableFanTightnessAt_iff_finset {X : Type*} [TopologicalSpace X] {x : X} :
    HasCountableFanTightnessAt X x ↔
      ∀ A : ℕ → Set X, (∀ n, x ∈ closure (A n)) →
        ∃ F : ℕ → Finset X, (∀ n, (F n : Set X) ⊆ A n) ∧ x ∈ closure (⋃ n, (F n : Set X)) := by
  classical
  rw [hasCountableFanTightnessAt_iff]
  constructor
  · intro h A hA
    obtain ⟨F, hF, hx⟩ := h A hA
    refine ⟨fun n ↦ (hF n).2.toFinset, fun n y hy ↦ ?_, ?_⟩
    · exact (hF n).1 ((hF n).2.mem_toFinset.mp (Finset.mem_coe.mp hy))
    · simpa only [Set.Finite.coe_toFinset] using hx
  · intro h A hA
    obtain ⟨F, hF, hx⟩ := h A hA
    exact ⟨fun n ↦ (F n : Set X), fun n ↦ ⟨hF n, (F n).finite_toSet⟩, hx⟩

/-- A topological space $X$ has **strong countable fan tightness** if it has strong countable fan
tightness at every point $x \in X$. -/
def HasStrongCountableFanTightness (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, HasStrongCountableFanTightnessAt X x

theorem hasStrongCountableFanTightness_def (X : Type*) [TopologicalSpace X] :
    HasStrongCountableFanTightness X = ∀ x : X, HasStrongCountableFanTightnessAt X x := by rfl

@[simp, grind =]
theorem hasStrongCountableFanTightness_iff {X : Type*} [TopologicalSpace X] :
    HasStrongCountableFanTightness X ↔ ∀ x : X, HasStrongCountableFanTightnessAt X x := by rfl

/-- A topological space $X$ has **countable fan tightness** if it has countable fan tightness at
every point $x \in X$. -/
def HasCountableFanTightness (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, HasCountableFanTightnessAt X x

theorem hasCountableFanTightness_def (X : Type*) [TopologicalSpace X] :
    HasCountableFanTightness X = ∀ x : X, HasCountableFanTightnessAt X x := by rfl

@[simp, grind =]
theorem hasCountableFanTightness_iff {X : Type*} [TopologicalSpace X] :
    HasCountableFanTightness X ↔ ∀ x : X, HasCountableFanTightnessAt X x := by rfl

/-- Global `Finset`-indexed characterization of `Topology.HasCountableFanTightness`. -/
theorem hasCountableFanTightness_iff_finset {X : Type*} [TopologicalSpace X] :
    HasCountableFanTightness X ↔
      ∀ (x : X) (A : ℕ → Set X), (∀ n, x ∈ closure (A n)) →
        ∃ F : ℕ → Finset X, (∀ n, (F n : Set X) ⊆ A n) ∧ x ∈ closure (⋃ n, (F n : Set X)) := by
  simp only [hasCountableFanTightness_iff, hasCountableFanTightnessAt_iff_finset]

/-- Sakai--Scheepers characterization: `HasStrongCountableFanTightnessAt X x` holds if and only if
the single-selection principle $S_1(\Omega_x, \Omega_x)$ holds on `closureFamiliesAt x`. -/
theorem hasStrongCountableFanTightnessAt_iff_hasSingleSelection {X : Type*} [TopologicalSpace X]
    {x : X} :
    HasStrongCountableFanTightnessAt X x ↔
      HasSingleSelection (closureFamiliesAt x) (closureFamiliesAt x) := by
  simp only [hasStrongCountableFanTightnessAt_iff, hasSingleSelection_iff,
    mem_closureFamiliesAt_iff]

/-- Sakai--Scheepers characterization: `HasCountableFanTightnessAt X x` holds if and only if the
finite-selection principle $S_{\mathrm{fin}}(\Omega_x, \Omega_x)$ holds on `closureFamiliesAt x`. -/
theorem hasCountableFanTightnessAt_iff_hasFinSelection {X : Type*} [TopologicalSpace X] {x : X} :
    HasCountableFanTightnessAt X x ↔
      HasFinSelection (closureFamiliesAt x) (closureFamiliesAt x) := by
  simp only [hasCountableFanTightnessAt_iff, hasFinSelection_iff, mem_closureFamiliesAt_iff]

/-- Global selection-principle characterization of `Topology.HasStrongCountableFanTightness`. -/
theorem hasStrongCountableFanTightness_iff_forall_hasSingleSelection {X : Type*}
    [TopologicalSpace X] :
    HasStrongCountableFanTightness X ↔
      ∀ x : X, HasSingleSelection (closureFamiliesAt x) (closureFamiliesAt x) := by
  simp only [hasStrongCountableFanTightness_iff,
    hasStrongCountableFanTightnessAt_iff_hasSingleSelection]

/-- Global selection-principle characterization of `Topology.HasCountableFanTightness`. -/
theorem hasCountableFanTightness_iff_forall_hasFinSelection {X : Type*} [TopologicalSpace X] :
    HasCountableFanTightness X ↔
      ∀ x : X, HasFinSelection (closureFamiliesAt x) (closureFamiliesAt x) := by
  simp only [hasCountableFanTightness_iff, hasCountableFanTightnessAt_iff_hasFinSelection]

end DefinitionsAndEquivalences

/-! ### Hierarchy, cardinal tightness bounds, and first-countability -/

section Hierarchy

/-- Strong countable fan tightness at $x$ implies countable fan tightness at $x$. -/
theorem HasStrongCountableFanTightnessAt.hasCountableFanTightnessAt {X : Type*}
    [TopologicalSpace X] {x : X} (h : HasStrongCountableFanTightnessAt X x) :
    HasCountableFanTightnessAt X x :=
  hasCountableFanTightnessAt_iff_hasFinSelection.mpr
    (hasStrongCountableFanTightnessAt_iff_hasSingleSelection.mp h).hasFinSelection

/-- Strong countable fan tightness on $X$ implies countable fan tightness on $X$. -/
theorem HasStrongCountableFanTightness.hasCountableFanTightness {X : Type*} [TopologicalSpace X]
    (h : HasStrongCountableFanTightness X) : HasCountableFanTightness X :=
  hasCountableFanTightness_iff.mpr fun x ↦
    (hasStrongCountableFanTightness_iff.mp h x).hasCountableFanTightnessAt

/-- If $X$ has countable fan tightness at $x$, then every subset $A \subseteq X$ with
$x \in \overline{A}$ contains a countable subset $B \subseteq A$ with $x \in \overline{B}$. -/
theorem HasCountableFanTightnessAt.exists_countable_subset_closure {X : Type*} [TopologicalSpace X]
    {x : X} (h : HasCountableFanTightnessAt X x) {A : Set X} (hx : x ∈ closure A) :
    ∃ B : Set X, B ⊆ A ∧ B.Countable ∧ x ∈ closure B := by
  obtain ⟨F, hF, hxF⟩ := hasCountableFanTightnessAt_iff.mp h (fun _ ↦ A) (fun _ ↦ hx)
  exact ⟨⋃ n, F n, Set.iUnion_subset fun n ↦ (hF n).1,
    Set.countable_iUnion fun n ↦ (hF n).2.countable, hxF⟩

/-- Countable fan tightness at $x$ bounds the local cardinal tightness by $\aleph_0$:
$t(x, X) \le \aleph_0$. -/
theorem HasCountableFanTightnessAt.pointTightness_le_aleph0 {X : Type u} [TopologicalSpace X]
    {x : X} (h : HasCountableFanTightnessAt X x) :
    TopologicalSpace.pointTightness x ≤ Cardinal.aleph0 := by
  rw [TopologicalSpace.pointTightness_le_iff]
  intro A hx
  obtain ⟨B, hBA, hBcnt, hxB⟩ := h.exists_countable_subset_closure hx
  exact ⟨B, hBA, Cardinal.mk_le_aleph0_iff.mpr hBcnt, hxB⟩

/-- Every space with countable fan tightness has countable tightness
(`TopologicalSpace.IsCountablyTight X`). -/
theorem HasCountableFanTightness.isCountablyTight {X : Type*} [TopologicalSpace X]
    (h : HasCountableFanTightness X) : TopologicalSpace.IsCountablyTight X :=
  TopologicalSpace.isCountablyTight_iff.mpr fun {_ x} hx ↦
    (hasCountableFanTightness_iff.mp h x).exists_countable_subset_closure hx

/-- Every space with countable fan tightness satisfies $t(X) \le \aleph_0$. -/
theorem HasCountableFanTightness.topologicalTightness_le_aleph0 {X : Type u} [TopologicalSpace X]
    (h : HasCountableFanTightness X) :
    TopologicalSpace.topologicalTightness X ≤ Cardinal.aleph0 :=
  (TopologicalSpace.isCountablyTight_iff_topologicalTightness_le_aleph0 X).mp h.isCountablyTight

/-- Reduction of `HasStrongCountableFanTightnessAt` to countable subsets: $X$ has strong countable
fan tightness at $x$ iff $t(x, X) \le \aleph_0$ (expressed via countable subsets) and single
selection holds for sequences of countable subsets accumulating at $x$. -/
theorem hasStrongCountableFanTightnessAt_iff_countable {X : Type*} [TopologicalSpace X] {x : X} :
    HasStrongCountableFanTightnessAt X x ↔
      (∀ ⦃B : Set X⦄, x ∈ closure B → ∃ C : Set X, C ⊆ B ∧ C.Countable ∧ x ∈ closure C) ∧
      ∀ A : ℕ → Set X, (∀ n, (A n).Countable ∧ x ∈ closure (A n)) →
        ∃ f : ℕ → X, (∀ n, f n ∈ A n) ∧ x ∈ closure (Set.range f) := by
  constructor
  · intro h
    refine ⟨fun B hx ↦ h.hasCountableFanTightnessAt.exists_countable_subset_closure hx,
      fun A hA ↦ hasStrongCountableFanTightnessAt_iff.mp h A fun n ↦ (hA n).2⟩
  · rintro ⟨htight, hcnt⟩
    rw [hasStrongCountableFanTightnessAt_iff]
    intro A hA
    choose C hCA hCcnt hxC using fun n ↦ htight (hA n)
    obtain ⟨f, hfC, hxf⟩ := hcnt C fun n ↦ ⟨hCcnt n, hxC n⟩
    exact ⟨f, fun n ↦ hCA n (hfC n), hxf⟩

/-- Reduction of `HasCountableFanTightnessAt` to countable subsets: $X$ has countable fan tightness
at $x$ iff every subset accumulating at $x$ contains a countable subset accumulating at $x$ and
finite selection holds for sequences of countable subsets accumulating at $x$. -/
theorem hasCountableFanTightnessAt_iff_countable {X : Type*} [TopologicalSpace X] {x : X} :
    HasCountableFanTightnessAt X x ↔
      (∀ ⦃B : Set X⦄, x ∈ closure B → ∃ C : Set X, C ⊆ B ∧ C.Countable ∧ x ∈ closure C) ∧
      ∀ A : ℕ → Set X, (∀ n, (A n).Countable ∧ x ∈ closure (A n)) →
        ∃ F : ℕ → Set X, (∀ n, F n ⊆ A n ∧ (F n).Finite) ∧ x ∈ closure (⋃ n, F n) := by
  constructor
  · intro h
    refine ⟨fun B hx ↦ h.exists_countable_subset_closure hx,
      fun A hA ↦ hasCountableFanTightnessAt_iff.mp h A fun n ↦ (hA n).2⟩
  · rintro ⟨htight, hcnt⟩
    rw [hasCountableFanTightnessAt_iff]
    intro A hA
    choose C hCA hCcnt hxC using fun n ↦ htight (hA n)
    obtain ⟨F, hFC, hxf⟩ := hcnt C fun n ↦ ⟨hCcnt n, hxC n⟩
    exact ⟨F, fun n ↦ ⟨(hFC n).1.trans (hCA n), (hFC n).2⟩, hxf⟩

/-- If the neighborhood filter `nhds x` is countably generated, then $X$ has strong countable fan
tightness at $x$. -/
theorem hasStrongCountableFanTightnessAt_of_isCountablyGenerated {X : Type*} [TopologicalSpace X]
    (x : X) [(nhds x).IsCountablyGenerated] : HasStrongCountableFanTightnessAt X x := by
  rw [hasStrongCountableFanTightnessAt_iff]
  intro A hA
  obtain ⟨B, hB⟩ := (nhds x).exists_antitone_basis
  have hne : ∀ n, (B n ∩ A n).Nonempty := fun n ↦
    mem_closure_iff_nhds.mp (hA n) (B n) (hB.toHasBasis.mem_of_mem trivial)
  choose f hfB hfA using hne
  refine ⟨f, hfA, mem_closure_iff_nhds.mpr fun U hU ↦ ?_⟩
  obtain ⟨n, -, hnU⟩ := hB.toHasBasis.mem_iff.mp hU
  exact ⟨f n, hnU (hfB n), n, rfl⟩

/-- If `nhds x` is countably generated, then $X$ has countable fan tightness at $x$. -/
theorem hasCountableFanTightnessAt_of_isCountablyGenerated {X : Type*} [TopologicalSpace X] (x : X)
    [(nhds x).IsCountablyGenerated] : HasCountableFanTightnessAt X x :=
  (hasStrongCountableFanTightnessAt_of_isCountablyGenerated x).hasCountableFanTightnessAt

/-- Every first-countable topological space has strong countable fan tightness. -/
theorem hasStrongCountableFanTightness_of_firstCountableTopology (X : Type*) [TopologicalSpace X]
    [FirstCountableTopology X] : HasStrongCountableFanTightness X :=
  hasStrongCountableFanTightness_iff.mpr fun x ↦
    hasStrongCountableFanTightnessAt_of_isCountablyGenerated x

/-- Every first-countable topological space has countable fan tightness. -/
theorem hasCountableFanTightness_of_firstCountableTopology (X : Type*) [TopologicalSpace X]
    [FirstCountableTopology X] : HasCountableFanTightness X :=
  (hasStrongCountableFanTightness_of_firstCountableTopology X).hasCountableFanTightness

/-- Every second-countable topological space has strong countable fan tightness. -/
theorem hasStrongCountableFanTightness_of_secondCountableTopology (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] : HasStrongCountableFanTightness X :=
  hasStrongCountableFanTightness_of_firstCountableTopology X

/-- Every discrete topological space has strong countable fan tightness. -/
theorem hasStrongCountableFanTightness_of_discreteTopology (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] : HasStrongCountableFanTightness X :=
  hasStrongCountableFanTightness_of_firstCountableTopology X

/-- Every empty topological space has strong countable fan tightness. -/
theorem hasStrongCountableFanTightness_of_isEmpty (X : Type*) [TopologicalSpace X] [IsEmpty X] :
    HasStrongCountableFanTightness X :=
  hasStrongCountableFanTightness_iff.mpr fun x ↦ IsEmpty.elim ‹IsEmpty X› x

end Hierarchy

/-! ### Stability under inducing maps, subspaces, continuous open maps, and sums -/

section Stability

/-- Strong countable fan tightness at a point pulls back along any topological inducing map. -/
theorem IsInducing.hasStrongCountableFanTightnessAt {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {g : X → Y} (hg : IsInducing g) {x : X}
    (hy : HasStrongCountableFanTightnessAt Y (g x)) : HasStrongCountableFanTightnessAt X x := by
  rw [hasStrongCountableFanTightnessAt_iff]
  intro A hA
  have hAg : ∀ n, g x ∈ closure (g '' A n) := fun n ↦ by
    simpa [hg.closure_eq_preimage_closure_image] using hA n
  obtain ⟨fY, hfY_mem, hgx_cl⟩ := hasStrongCountableFanTightnessAt_iff.mp hy (fun n ↦ g '' A n) hAg
  choose fX hfX_mem hfX_eq using hfY_mem
  refine ⟨fX, hfX_mem, ?_⟩
  have himg : g '' Set.range fX = Set.range fY := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext hfX_eq)
  rw [hg.closure_eq_preimage_closure_image, Set.mem_preimage, himg]
  exact hgx_cl

/-- Countable fan tightness at a point pulls back along any topological inducing map. -/
theorem IsInducing.hasCountableFanTightnessAt {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {g : X → Y} (hg : IsInducing g) {x : X}
    (hy : HasCountableFanTightnessAt Y (g x)) : HasCountableFanTightnessAt X x := by
  rw [hasCountableFanTightnessAt_iff]
  intro A hA
  have hAg : ∀ n, g x ∈ closure (g '' A n) := fun n ↦ by
    simpa [hg.closure_eq_preimage_closure_image] using hA n
  obtain ⟨FY, hFY_sub, hgx_cl⟩ :=
    hasCountableFanTightnessAt_iff_finset.mp hy (fun n ↦ g '' A n) hAg
  have hex : ∀ (n : ℕ) (y : FY n), ∃ z ∈ A n, g z = y.1 := fun n y ↦ hFY_sub n y.2
  choose pick hpick_mem hpick_eq using hex
  let FX : ℕ → Set X := fun n ↦ Set.range (pick n)
  refine ⟨FX, fun n ↦ ⟨?_, Set.finite_range (pick n)⟩, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact hpick_mem n y
  · have hsub : (⋃ n, (FY n : Set Y)) ⊆ g '' (⋃ n, FX n) := by
      refine Set.iUnion_subset fun n y hy ↦ ?_
      exact ⟨pick n ⟨y, hy⟩, Set.mem_iUnion.mpr ⟨n, ⟨y, hy⟩, rfl⟩, hpick_eq n ⟨y, hy⟩⟩
    rw [hg.closure_eq_preimage_closure_image, Set.mem_preimage]
    exact closure_mono hsub hgx_cl

/-- Global strong countable fan tightness pulls back along any topological inducing map. -/
theorem IsInducing.hasStrongCountableFanTightness {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {g : X → Y} (hg : IsInducing g) (hY : HasStrongCountableFanTightness Y) :
    HasStrongCountableFanTightness X :=
  hasStrongCountableFanTightness_iff.mpr fun x ↦
    hg.hasStrongCountableFanTightnessAt (hasStrongCountableFanTightness_iff.mp hY (g x))

/-- Global countable fan tightness pulls back along any topological inducing map. -/
theorem IsInducing.hasCountableFanTightness {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : X → Y} (hg : IsInducing g) (hY : HasCountableFanTightness Y) :
    HasCountableFanTightness X :=
  hasCountableFanTightness_iff.mpr fun x ↦
    hg.hasCountableFanTightnessAt (hasCountableFanTightness_iff.mp hY (g x))

/-- Pointwise subspace heredity for `Topology.HasStrongCountableFanTightnessAt`. -/
theorem HasStrongCountableFanTightnessAt.subtype {X : Type*} [TopologicalSpace X] {S : Set X}
    {x : S} (h : HasStrongCountableFanTightnessAt X x.1) : HasStrongCountableFanTightnessAt S x :=
  IsInducing.subtypeVal.hasStrongCountableFanTightnessAt h

/-- Pointwise subspace heredity for `Topology.HasCountableFanTightnessAt`. -/
theorem HasCountableFanTightnessAt.subtype {X : Type*} [TopologicalSpace X] {S : Set X} {x : S}
    (h : HasCountableFanTightnessAt X x.1) : HasCountableFanTightnessAt S x :=
  IsInducing.subtypeVal.hasCountableFanTightnessAt h

/-- Every subspace of a space with strong countable fan tightness has strong countable fan
tightness. -/
theorem HasStrongCountableFanTightness.subtype {X : Type*} [TopologicalSpace X]
    (hX : HasStrongCountableFanTightness X) (S : Set X) : HasStrongCountableFanTightness S :=
  IsInducing.subtypeVal.hasStrongCountableFanTightness hX

/-- Every subspace of a space with countable fan tightness has countable fan tightness. -/
theorem HasCountableFanTightness.subtype {X : Type*} [TopologicalSpace X]
    (hX : HasCountableFanTightness X) (S : Set X) : HasCountableFanTightness S :=
  IsInducing.subtypeVal.hasCountableFanTightness hX

private theorem mem_closure_preimage_of_isOpenMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf_open : IsOpenMap f) {x : X} {B : Set Y}
    (hfx : f x ∈ closure B) : x ∈ closure (f ⁻¹' B) := by
  rw [mem_closure_iff] at hfx ⊢
  intro U hUo hxU
  obtain ⟨y, ⟨z, hzU, rfl⟩, hyB⟩ := hfx (f '' U) (hf_open U hUo) ⟨x, hxU, rfl⟩
  exact ⟨z, hzU, hyB⟩

/-- Continuous open maps push forward `HasStrongCountableFanTightnessAt` from $x$ to $f(x)$. -/
theorem IsOpenMap.hasStrongCountableFanTightnessAt {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf_open : IsOpenMap f) (hf_cont : Continuous f) {x : X}
    (hx : HasStrongCountableFanTightnessAt X x) : HasStrongCountableFanTightnessAt Y (f x) := by
  rw [hasStrongCountableFanTightnessAt_iff]
  intro A hA
  obtain ⟨g, hg_mem, hx_cl⟩ := hasStrongCountableFanTightnessAt_iff.mp hx (fun n ↦ f ⁻¹' A n)
    fun n ↦ mem_closure_preimage_of_isOpenMap hf_open (hA n)
  refine ⟨f ∘ g, hg_mem, ?_⟩
  rw [Set.range_comp]
  exact mem_closure_image hf_cont.continuousAt hx_cl

/-- Continuous open maps push forward `HasCountableFanTightnessAt` from $x$ to $f(x)$. -/
theorem IsOpenMap.hasCountableFanTightnessAt {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf_open : IsOpenMap f) (hf_cont : Continuous f) {x : X}
    (hx : HasCountableFanTightnessAt X x) : HasCountableFanTightnessAt Y (f x) := by
  rw [hasCountableFanTightnessAt_iff]
  intro A hA
  obtain ⟨F, hF, hx_cl⟩ := hasCountableFanTightnessAt_iff.mp hx (fun n ↦ f ⁻¹' A n)
    fun n ↦ mem_closure_preimage_of_isOpenMap hf_open (hA n)
  refine ⟨fun n ↦ f '' F n,
    fun n ↦ ⟨Set.image_subset_iff.mpr (hF n).1, (hF n).2.image f⟩, ?_⟩
  rw [← Set.image_iUnion]
  exact mem_closure_image hf_cont.continuousAt hx_cl

/-- Continuous open surjective images preserve `Topology.HasStrongCountableFanTightness`. -/
theorem HasStrongCountableFanTightness.of_continuous_isOpenMap_surjective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (hX : HasStrongCountableFanTightness X) {f : X → Y}
    (hf_cont : Continuous f) (hf_open : IsOpenMap f) (hf_surj : Function.Surjective f) :
    HasStrongCountableFanTightness Y := by
  rw [hasStrongCountableFanTightness_iff]
  intro y
  obtain ⟨x, rfl⟩ := hf_surj y
  exact IsOpenMap.hasStrongCountableFanTightnessAt hf_open hf_cont
    (hasStrongCountableFanTightness_iff.mp hX x)

/-- Continuous open surjective images preserve `Topology.HasCountableFanTightness`. -/
theorem HasCountableFanTightness.of_continuous_isOpenMap_surjective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (hX : HasCountableFanTightness X) {f : X → Y}
    (hf_cont : Continuous f) (hf_open : IsOpenMap f) (hf_surj : Function.Surjective f) :
    HasCountableFanTightness Y := by
  rw [hasCountableFanTightness_iff]
  intro y
  obtain ⟨x, rfl⟩ := hf_surj y
  exact IsOpenMap.hasCountableFanTightnessAt hf_open hf_cont
    (hasCountableFanTightness_iff.mp hX x)

/-- Along an open embedding $f : X \to Y$, strong countable fan tightness at $x$ is equivalent to
strong countable fan tightness at $f(x)$. -/
theorem IsOpenEmbedding.hasStrongCountableFanTightnessAt_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsOpenEmbedding f) {x : X} :
    HasStrongCountableFanTightnessAt X x ↔ HasStrongCountableFanTightnessAt Y (f x) :=
  ⟨IsOpenMap.hasStrongCountableFanTightnessAt hf.isOpenMap hf.continuous,
    hf.isInducing.hasStrongCountableFanTightnessAt⟩

/-- Along an open embedding $f : X \to Y$, countable fan tightness at $x$ is equivalent to
countable fan tightness at $f(x)$. -/
theorem IsOpenEmbedding.hasCountableFanTightnessAt_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsOpenEmbedding f) {x : X} :
    HasCountableFanTightnessAt X x ↔ HasCountableFanTightnessAt Y (f x) :=
  ⟨IsOpenMap.hasCountableFanTightnessAt hf.isOpenMap hf.continuous,
    hf.isInducing.hasCountableFanTightnessAt⟩

/-- Homeomorphisms preserve `HasStrongCountableFanTightnessAt` pointwise. -/
theorem Homeomorph.hasStrongCountableFanTightnessAt_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {x : X} :
    HasStrongCountableFanTightnessAt X x ↔ HasStrongCountableFanTightnessAt Y (e x) :=
  e.isOpenEmbedding.hasStrongCountableFanTightnessAt_iff

/-- Homeomorphisms preserve `HasCountableFanTightnessAt` pointwise. -/
theorem Homeomorph.hasCountableFanTightnessAt_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {x : X} :
    HasCountableFanTightnessAt X x ↔ HasCountableFanTightnessAt Y (e x) :=
  e.isOpenEmbedding.hasCountableFanTightnessAt_iff

/-- Homeomorphic topological spaces simultaneously satisfy or fail
`Topology.HasStrongCountableFanTightness`. -/
theorem Homeomorph.hasStrongCountableFanTightness_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    HasStrongCountableFanTightness X ↔ HasStrongCountableFanTightness Y :=
  ⟨e.symm.isInducing.hasStrongCountableFanTightness, e.isInducing.hasStrongCountableFanTightness⟩

/-- Homeomorphic topological spaces simultaneously satisfy or fail
`Topology.HasCountableFanTightness`. -/
theorem Homeomorph.hasCountableFanTightness_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    HasCountableFanTightness X ↔ HasCountableFanTightness Y :=
  ⟨e.symm.isInducing.hasCountableFanTightness, e.isInducing.hasCountableFanTightness⟩

/-- The topological disjoint sum of two spaces with strong countable fan tightness has strong
countable fan tightness. -/
theorem HasStrongCountableFanTightness.sum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : HasStrongCountableFanTightness X) (hY : HasStrongCountableFanTightness Y) :
    HasStrongCountableFanTightness (X ⊕ Y) := by
  rw [hasStrongCountableFanTightness_iff]
  rintro (x | y)
  · exact IsOpenEmbedding.inl.hasStrongCountableFanTightnessAt_iff.mp
      (hasStrongCountableFanTightness_iff.mp hX x)
  · exact IsOpenEmbedding.inr.hasStrongCountableFanTightnessAt_iff.mp
      (hasStrongCountableFanTightness_iff.mp hY y)

/-- The topological disjoint sum of two spaces with countable fan tightness has countable fan
tightness. -/
theorem HasCountableFanTightness.sum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : HasCountableFanTightness X) (hY : HasCountableFanTightness Y) :
    HasCountableFanTightness (X ⊕ Y) := by
  rw [hasCountableFanTightness_iff]
  rintro (x | y)
  · exact IsOpenEmbedding.inl.hasCountableFanTightnessAt_iff.mp
      (hasCountableFanTightness_iff.mp hX x)
  · exact IsOpenEmbedding.inr.hasCountableFanTightnessAt_iff.mp
      (hasCountableFanTightness_iff.mp hY y)

/-- A topological sigma type $\bigsqcup_{i \in \iota} X_i$ (over an arbitrary index type $\iota$)
has strong countable fan tightness if and only if every summand $X_i$ has strong countable fan
tightness. -/
theorem hasStrongCountableFanTightness_sigma_iff {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] :
    HasStrongCountableFanTightness (Σ i, X i) ↔ ∀ i, HasStrongCountableFanTightness (X i) := by
  simp only [hasStrongCountableFanTightness_iff]
  exact ⟨fun h i x ↦ (IsOpenEmbedding.sigmaMk (σ := X)).hasStrongCountableFanTightnessAt_iff.mpr
      (h ⟨i, x⟩),
    fun h ⟨i, x⟩ ↦ (IsOpenEmbedding.sigmaMk (σ := X)).hasStrongCountableFanTightnessAt_iff.mp
      (h i x)⟩

/-- A topological sigma type $\bigsqcup_{i \in \iota} X_i$ (over an arbitrary index type $\iota$)
has countable fan tightness if and only if every summand $X_i$ has countable fan tightness. -/
theorem hasCountableFanTightness_sigma_iff {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] :
    HasCountableFanTightness (Σ i, X i) ↔ ∀ i, HasCountableFanTightness (X i) := by
  simp only [hasCountableFanTightness_iff]
  exact ⟨fun h i x ↦ (IsOpenEmbedding.sigmaMk (σ := X)).hasCountableFanTightnessAt_iff.mpr
      (h ⟨i, x⟩),
    fun h ⟨i, x⟩ ↦ (IsOpenEmbedding.sigmaMk (σ := X)).hasCountableFanTightnessAt_iff.mp
      (h i x)⟩

end Stability

/-! ### Concrete witnesses -/

section Witnesses

/-- The empty space `Empty` has strong countable fan tightness. -/
theorem hasStrongCountableFanTightness_empty : HasStrongCountableFanTightness Empty :=
  hasStrongCountableFanTightness_of_isEmpty Empty

/-- The discrete space $\mathbb{N}$ has strong countable fan tightness. -/
theorem hasStrongCountableFanTightness_nat : HasStrongCountableFanTightness ℕ :=
  hasStrongCountableFanTightness_of_firstCountableTopology ℕ

/-- The compact unit interval $[0, 1]$ has strong countable fan tightness. -/
theorem hasStrongCountableFanTightness_Icc_zero_one :
    HasStrongCountableFanTightness (Set.Icc (0 : ℝ) 1) :=
  hasStrongCountableFanTightness_of_firstCountableTopology (Set.Icc (0 : ℝ) 1)

/-- The real line $\mathbb{R}$ has strong countable fan tightness. -/
theorem hasStrongCountableFanTightness_real : HasStrongCountableFanTightness ℝ :=
  hasStrongCountableFanTightness_of_firstCountableTopology ℝ

/-- The real line $\mathbb{R}$ has countable fan tightness. -/
theorem hasCountableFanTightness_real : HasCountableFanTightness ℝ :=
  hasStrongCountableFanTightness_real.hasCountableFanTightness

/-- On any uncountable type $\alpha$, `TopologicalSpace.cocountableTopology α` fails countable fan
tightness at every point $x \in \alpha$. -/
theorem not_hasCountableFanTightnessAt_cocountableTopology (α : Type*) [Uncountable α] (x : α) :
    ¬ @HasCountableFanTightnessAt α (TopologicalSpace.cocountableTopology α) x := by
  let : TopologicalSpace α := TopologicalSpace.cocountableTopology α
  intro h
  have hmem : x ∈ closure ({x}ᶜ) := by
    rw [mem_closure_iff]
    intro U hU hxU
    rcases TopologicalSpace.isOpen_cocountableTopology_iff.mp hU with rfl | hUc
    · exact (Set.nonempty_iff_ne_empty.mp ⟨x, hxU⟩ rfl).elim
    · by_contra h_disj
      have h_univ : (Set.univ : Set α) ⊆ {x} ∪ Uᶜ := fun y _ ↦
        (Classical.em (y = x)).imp Set.mem_singleton_iff.mpr fun hyx hyU ↦ h_disj ⟨y, hyU, hyx⟩
      exact Set.not_countable_univ (((Set.countable_singleton x).union hUc).mono h_univ)
  obtain ⟨B, hB_sub, hB_cnt, hxB⟩ := h.exists_countable_subset_closure hmem
  have hB_cl : closure B = B :=
    (TopologicalSpace.isClosed_cocountableTopology_iff.mpr (Or.inr hB_cnt)).closure_eq
  rw [hB_cl] at hxB
  exact hB_sub hxB (Set.mem_singleton x)

/-- On any uncountable type $\alpha$, `TopologicalSpace.cocountableTopology α` fails countable fan
tightness. -/
theorem not_hasCountableFanTightness_cocountableTopology (α : Type*) [Uncountable α] :
    ¬ @HasCountableFanTightness α (TopologicalSpace.cocountableTopology α) := by
  let : TopologicalSpace α := TopologicalSpace.cocountableTopology α
  intro h
  exact TopologicalSpace.not_isCountablyTightFor_cocountableTopology α h.isCountablyTight

/-- On any uncountable type $\alpha$, `TopologicalSpace.cocountableTopology α` fails strong
countable fan tightness. -/
theorem not_hasStrongCountableFanTightness_cocountableTopology (α : Type*) [Uncountable α] :
    ¬ @HasStrongCountableFanTightness α (TopologicalSpace.cocountableTopology α) := by
  let : TopologicalSpace α := TopologicalSpace.cocountableTopology α
  intro h
  exact not_hasCountableFanTightness_cocountableTopology α h.hasCountableFanTightness

/-- The cocountable topology on $\mathbb{R}$ fails countable fan tightness. -/
theorem not_hasCountableFanTightness_cocountableTopology_real :
    ¬ @HasCountableFanTightness ℝ (TopologicalSpace.cocountableTopology ℝ) := by
  let : TopologicalSpace ℝ := TopologicalSpace.cocountableTopology ℝ
  intro h
  exact TopologicalSpace.not_isCountablyTightFor_cocountableTopology_real h.isCountablyTight

/-- The cocountable topology on $\mathbb{R}$ fails strong countable fan tightness. -/
theorem not_hasStrongCountableFanTightness_cocountableTopology_real :
    ¬ @HasStrongCountableFanTightness ℝ (TopologicalSpace.cocountableTopology ℝ) := by
  let : TopologicalSpace ℝ := TopologicalSpace.cocountableTopology ℝ
  intro h
  exact not_hasCountableFanTightness_cocountableTopology_real h.hasCountableFanTightness

end Witnesses

end Topology

end
