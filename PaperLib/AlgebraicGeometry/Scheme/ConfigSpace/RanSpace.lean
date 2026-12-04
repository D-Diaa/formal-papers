module

public import PaperLib.CategoryTheory.Limits.SurjectionQuotient
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Set.Finite.Range

/-!
# Set-Theoretic Configuration Strata and the Ran Space

This module develops the Beilinson--Drinfeld Ran space $\mathrm{Ran}(X)$ of nonempty finite subsets
of a type $X$ together with configuration diagonals, collision-free and fiber-disjoint loci, exact
partition stratifications indexed by `CategoryTheory.SurjectionQuotient`, and the universal colimit
characterization of $\mathrm{Ran}(X)$ over `CategoryTheory.FinSetSurj`.

## Main definitions

- `PaperLib.AlgebraicGeometry.RanSpace`: the Beilinson--Drinfeld Ran space of nonempty finite
  subsets of $X$, equipped with `SetLike`, subset-inclusion `SemilatticeSup`, `RanSpace.singleton`,
  `RanSpace.card`, `RanSpace.union`, and covariant pushforward `RanSpace.map`.
- `PaperLib.AlgebraicGeometry.configDiag`, `PaperLib.AlgebraicGeometry.closedConfigDiag`,
  `PaperLib.AlgebraicGeometry.regularConfigLocus`,
  `PaperLib.AlgebraicGeometry.fiberDisjointConfigLocus`,
  `PaperLib.AlgebraicGeometry.disjointPairLocus`, `PaperLib.AlgebraicGeometry.openConfigStratum`,
  `PaperLib.AlgebraicGeometry.configRegularFactor`, `PaperLib.AlgebraicGeometry.cardLeConfigLocus`:
  diagonal pullbacks $\Delta^{(\phi)} : X^J \to X^I$, closed diagonals $X^q$, regular and
  fiber-disjoint configuration loci, open configuration strata, and cardinality-bounded strata.
- `PaperLib.AlgebraicGeometry.configToRan`, `PaperLib.AlgebraicGeometry.RanSpace.desc`: the
  canonical projection $X^I \to \mathrm{Ran}(X)$ for nonempty finite $I$ and the universal colimit
  descent $\mathrm{Ran}(X) \to Z$ over `CategoryTheory.FinSetSurj`.

## Main results

- `PaperLib.AlgebraicGeometry.RanSpace.ext`,
  `PaperLib.AlgebraicGeometry.RanSpace.injective_singleton`,
  `PaperLib.AlgebraicGeometry.RanSpace.one_le_card`,
  `PaperLib.AlgebraicGeometry.RanSpace.card_eq_one_iff`,
  `PaperLib.AlgebraicGeometry.RanSpace.map_id`, `PaperLib.AlgebraicGeometry.RanSpace.map_comp`,
  `PaperLib.AlgebraicGeometry.RanSpace.map_singleton`,
  `PaperLib.AlgebraicGeometry.RanSpace.map_sup`, `PaperLib.AlgebraicGeometry.RanSpace.map_mono`,
  `PaperLib.AlgebraicGeometry.RanSpace.card_map_le`,
  `PaperLib.AlgebraicGeometry.RanSpace.card_map_eq_iff`,
  `PaperLib.AlgebraicGeometry.RanSpace.card_map_of_injOn`: order, functoriality, and cardinality
  filtration of the Ran space.
- `PaperLib.AlgebraicGeometry.injective_configDiag_iff`,
  `PaperLib.AlgebraicGeometry.range_configDiag_of_surjective`,
  `PaperLib.AlgebraicGeometry.mem_closedConfigDiag_iff`,
  `PaperLib.AlgebraicGeometry.closedConfigDiag_subset_iff`,
  `PaperLib.AlgebraicGeometry.closedConfigDiag_inf`,
  `PaperLib.AlgebraicGeometry.closedConfigDiag_top`: lattice-theoretic laws for closed
  configuration diagonals.
- `PaperLib.AlgebraicGeometry.mem_fiberDisjointConfigLocus_iff_ofMap_le`,
  `PaperLib.AlgebraicGeometry.fiberDisjointConfigLocus_inter_range_configDiag_eq_empty`,
  `PaperLib.AlgebraicGeometry.preimage_configDiag_fiberDisjointConfigLocus`,
  `PaperLib.AlgebraicGeometry.fiberDisjointConfigLocus_inter`,
  `PaperLib.AlgebraicGeometry.existsUnique_regular_factor`,
  `PaperLib.AlgebraicGeometry.pairwiseDisjoint_openConfigStratum`,
  `PaperLib.AlgebraicGeometry.iUnion_openConfigStratum`,
  `PaperLib.AlgebraicGeometry.closedConfigDiag_eq_biUnion_openConfigStratum`,
  `PaperLib.AlgebraicGeometry.cardLeConfigLocus_eq_biUnion_openConfigStratum`,
  `PaperLib.AlgebraicGeometry.cardLeConfigLocus_sdiff_pred_eq_biUnion`: exact stratification of
  $X^I$, $X^q$, $X^I_{\le k}$, and $X^I_{\le k} \setminus X^I_{\le k - 1}$ by open configuration
  strata.
- `PaperLib.AlgebraicGeometry.configToRan_configDiag`,
  `PaperLib.AlgebraicGeometry.configToRan_sumElim`, `PaperLib.AlgebraicGeometry.map_configToRan`,
  `PaperLib.AlgebraicGeometry.exists_configToRan_eq`,
  `PaperLib.AlgebraicGeometry.RanSpace.desc_configToRan`,
  `PaperLib.AlgebraicGeometry.RanSpace.existsUnique_desc`: invariance under surjective diagonal
  pullbacks, compatibility with unions and pushforwards, and the universal colimit property of
  $\mathrm{Ran}(X)$ over `CategoryTheory.FinSetSurj`.

## References

* A. Beilinson and V. Drinfeld, *Chiral Algebras*, American Mathematical Society (2004),
  `doi:10.1090/coll/051`.
* W. Fulton and R. MacPherson, *A Compactification of Configuration Spaces*,
  Annals of Mathematics (1994), `doi:10.2307/2946631`.
-/

public section

namespace PaperLib.AlgebraicGeometry

open CategoryTheory

section RanSpaceFoundation

/-- The Beilinson--Drinfeld Ran space $\mathrm{Ran}(X)$ consisting of nonempty finite subsets of
$X$. -/
structure RanSpace (X : Type*) where
  /-- The underlying finite subset of $X$. -/
  toFinset : Finset X
  /-- Nonemptiness of the underlying finite subset. -/
  nonempty' : toFinset.Nonempty

namespace RanSpace

section Basic

variable {X : Type*}

/-- Coercion and membership interface viewing `RanSpace` elements as subsets of $X$. -/
instance instSetLike (X : Type*) : SetLike (RanSpace X) X where
  coe S := (S.toFinset : Set X)
  coe_injective S₁ S₂ h := by
    cases S₁; cases S₂; congr; exact Finset.coe_inj.mp h

/-- Extensionality for elements of `RanSpace`: two nonempty finite subsets are equal if and only if
they have the same members. -/
@[ext]
theorem ext {S₁ S₂ : RanSpace X} (h : ∀ a, a ∈ S₁ ↔ a ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h

/-- Membership in `S.toFinset` coincides with `SetLike` membership in `S`. -/
@[simp, grind =]
lemma mem_toFinset {S : RanSpace X} {a : X} : a ∈ S.toFinset ↔ a ∈ S :=
  Finset.mem_coe.symm

/-- Coercing `S.toFinset` to `Set X` coincides with the `SetLike` coercion of `S`. -/
@[simp]
lemma coe_toFinset (S : RanSpace X) : (S.toFinset : Set X) = (S : Set X) := rfl

/-- The underlying set of any point in `RanSpace` is nonempty. -/
lemma coe_nonempty (S : RanSpace X) : (S : Set X).Nonempty :=
  Finset.coe_nonempty.mpr S.nonempty'

/-- Canonical diagonal embedding $X \hookrightarrow \mathrm{Ran}(X)$ sending $a \in X$ to
$\{a\}$. -/
@[expose] def singleton (a : X) : RanSpace X :=
  ⟨{a}, Finset.singleton_nonempty a⟩

/-- Definitional unfolding of `RanSpace.singleton`. -/
lemma singleton_def (a : X) : singleton a = ⟨{a}, Finset.singleton_nonempty a⟩ := rfl

/-- Membership characterization for `RanSpace.singleton`: $x \in \{a\}$ if and only if $x = a$. -/
@[simp, grind =]
lemma mem_singleton_iff {a x : X} : x ∈ singleton a ↔ x = a := by
  change x ∈ (({a} : Finset X) : Set X) ↔ x = a
  simp

/-- The underlying set of `RanSpace.singleton a` is `{a}`. -/
@[simp]
lemma coe_singleton (a : X) : (singleton a : Set X) = {a} := by
  ext x; simp

/-- The singleton embedding $X \to \mathrm{Ran}(X)$ is injective. -/
theorem injective_singleton : Function.Injective (singleton : X → RanSpace X) := by
  intro a b h
  have ha : a ∈ singleton b := h ▸ mem_singleton_iff.mpr rfl
  exact mem_singleton_iff.mp ha

/-- `RanSpace` is nonempty whenever the underlying type $X$ is nonempty. -/
@[expose] instance instNonempty [Nonempty X] : Nonempty (RanSpace X) :=
  let ⟨a⟩ := ‹Nonempty X›
  ⟨singleton a⟩

/-- `RanSpace` is nontrivial whenever the underlying type $X$ is nontrivial. -/
@[expose] instance instNontrivial [Nontrivial X] : Nontrivial (RanSpace X) :=
  injective_singleton.nontrivial

/-- Cardinality of a nonempty finite subset in `RanSpace`. -/
@[expose] def card (S : RanSpace X) : ℕ := S.toFinset.card

/-- Definitional unfolding of `RanSpace.card`. -/
lemma card_def (S : RanSpace X) : S.card = S.toFinset.card := rfl

/-- Every point of `RanSpace` has cardinality at least $1$. -/
theorem one_le_card (S : RanSpace X) : 1 ≤ S.card :=
  Finset.Nonempty.card_pos S.nonempty'

/-- Every singleton point in `RanSpace` has cardinality $1$. -/
@[simp, grind =]
lemma card_singleton (a : X) : (singleton a).card = 1 :=
  Finset.card_singleton a

/-- A point of `RanSpace` has cardinality $1$ if and only if it is a singleton $\{a\}$. -/
theorem card_eq_one_iff {S : RanSpace X} : S.card = 1 ↔ ∃ a, S = singleton a := by
  rw [card_def, Finset.card_eq_one]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩, ?_⟩
  · ext x; rw [← mem_toFinset, ha, Finset.mem_singleton, mem_singleton_iff]
  · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩

/-- Binary union of two nonempty finite subsets in `RanSpace`. -/
@[expose] noncomputable def union (S₁ S₂ : RanSpace X) : RanSpace X :=
  let := Classical.decEq X
  ⟨S₁.toFinset ∪ S₂.toFinset, S₁.nonempty'.mono Finset.subset_union_left⟩

/-- Membership characterization for `RanSpace.union`. -/
lemma mem_union_iff {S₁ S₂ : RanSpace X} {a : X} :
    a ∈ S₁.union S₂ ↔ a ∈ S₁ ∨ a ∈ S₂ := by
  classical
  change a ∈ ((S₁.toFinset ∪ S₂.toFinset : Finset X) : Set X) ↔ a ∈ S₁ ∨ a ∈ S₂
  rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe, mem_toFinset, mem_toFinset]

/-- Partial order on `RanSpace` given by subset inclusion. -/
instance instPartialOrder (X : Type*) : PartialOrder (RanSpace X) :=
  .ofSetLike (RanSpace X)

/-- Supremum semilattice structure on `RanSpace` ordered by subset inclusion with binary union as
supremum. -/
noncomputable instance instSemilatticeSup (X : Type*) : SemilatticeSup (RanSpace X) where
  __ := instPartialOrder X
  sup := union
  le_sup_left _ _ _ ha := mem_union_iff.mpr (Or.inl ha)
  le_sup_right _ _ _ ha := mem_union_iff.mpr (Or.inr ha)
  sup_le _ _ _ h₁ h₂ _ ha := (mem_union_iff.mp ha).elim (fun h ↦ h₁ h) (fun h ↦ h₂ h)

/-- Order characterization on `RanSpace`: $S_1 \le S_2$ if and only if $S_1 \subseteq S_2$ as
subsets of $X$. -/
lemma le_iff_subset {S₁ S₂ : RanSpace X} :
    S₁ ≤ S₂ ↔ (S₁ : Set X) ⊆ (S₂ : Set X) :=
  Iff.rfl

/-- `RanSpace.union` coincides definitionally with the semilattice supremum `⊔`. -/
lemma union_eq_sup (S₁ S₂ : RanSpace X) : S₁.union S₂ = S₁ ⊔ S₂ := rfl

/-- Membership characterization for the binary supremum `S₁ ⊔ S₂` in `RanSpace`. -/
@[simp, grind =]
lemma mem_sup_iff {S₁ S₂ : RanSpace X} {a : X} :
    a ∈ S₁ ⊔ S₂ ↔ a ∈ S₁ ∨ a ∈ S₂ :=
  mem_union_iff

/-- The underlying set of `S₁ ⊔ S₂` in `RanSpace` is the union of the underlying sets. -/
@[simp]
lemma coe_sup (S₁ S₂ : RanSpace X) :
    ((S₁ ⊔ S₂ : RanSpace X) : Set X) = (S₁ : Set X) ∪ (S₂ : Set X) := by
  ext a; simp

end Basic

section Functoriality

variable {X Y W : Type*}

/-- Covariant functoriality $\mathrm{Ran}(\varphi) : \mathrm{Ran}(X) \to \mathrm{Ran}(Y)$ sending a
nonempty finite subset $S \subseteq X$ to its image $\varphi(S) \subseteq Y$. -/
@[expose] noncomputable def map (φ : X → Y) (S : RanSpace X) : RanSpace Y :=
  let := Classical.decEq Y
  ⟨S.toFinset.image φ, S.nonempty'.image φ⟩

/-- Definitional unfolding of `RanSpace.map`. -/
lemma map_def (φ : X → Y) (S : RanSpace X) :
    S.map φ = (let := Classical.decEq Y; ⟨S.toFinset.image φ, S.nonempty'.image φ⟩) := rfl

/-- Membership characterization for the pushforward `S.map φ` in `RanSpace`. -/
@[grind =]
lemma mem_map_iff {φ : X → Y} {S : RanSpace X} {b : Y} :
    b ∈ S.map φ ↔ ∃ a ∈ S, φ a = b := by
  classical
  change b ∈ ((S.toFinset.image φ : Finset Y) : Set Y) ↔ ∃ a ∈ S, φ a = b
  simp

/-- The underlying set of `S.map φ` is the direct image `φ '' (S : Set X)`. -/
@[simp]
lemma coe_map (φ : X → Y) (S : RanSpace X) :
    (S.map φ : Set Y) = φ '' (S : Set X) := by
  ext b; simp [mem_map_iff]

/-- `RanSpace.map` preserves the identity map. -/
@[simp]
theorem map_id (S : RanSpace X) : S.map id = S := by
  ext a; simp [mem_map_iff]

/-- `RanSpace.map` is covariant under function composition. -/
theorem map_comp (ψ : Y → W) (φ : X → Y) (S : RanSpace X) :
    S.map (ψ ∘ φ) = (S.map φ).map ψ := by
  ext c; simp [mem_map_iff]

/-- `RanSpace.map` carries a singleton $\{a\}$ to $\{\varphi(a)\}$. -/
@[simp]
theorem map_singleton (φ : X → Y) (a : X) :
    (singleton a).map φ = singleton (φ a) := by
  ext b; simp [mem_map_iff, eq_comm]

/-- `RanSpace.map` is a supremum semilattice homomorphism with respect to binary union. -/
@[simp]
theorem map_sup (φ : X → Y) (S₁ S₂ : RanSpace X) :
    (S₁ ⊔ S₂).map φ = S₁.map φ ⊔ S₂.map φ := by
  ext b; simp [mem_map_iff, or_and_right, exists_or]

/-- `RanSpace.map` is monotone with respect to subset inclusion. -/
theorem map_mono (φ : X → Y) {S₁ S₂ : RanSpace X} (h : S₁ ≤ S₂) :
    S₁.map φ ≤ S₂.map φ := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := mem_map_iff.mp hb
  exact mem_map_iff.mpr ⟨a, h ha, rfl⟩

/-- Pushing forward along any map $\varphi : X \to Y$ does not increase cardinality. -/
theorem card_map_le (φ : X → Y) (S : RanSpace X) : (S.map φ).card ≤ S.card := by
  classical
  exact Finset.card_image_le

/-- Pushing forward along $\varphi : X \to Y$ preserves cardinality if and only if $\varphi$ is
injective on $S$. -/
theorem card_map_eq_iff {φ : X → Y} {S : RanSpace X} :
    (S.map φ).card = S.card ↔ Set.InjOn φ (S : Set X) := by
  classical
  exact Finset.card_image_iff

/-- Pushing forward along a map $\varphi$ injective on $S$ preserves cardinality. -/
theorem card_map_of_injOn {φ : X → Y} {S : RanSpace X} (h : Set.InjOn φ (S : Set X)) :
    (S.map φ).card = S.card :=
  card_map_eq_iff.mpr h

end Functoriality

end RanSpace

end RanSpaceFoundation

section ConfigStrata

/-- Diagonal pullback $\Delta^{(\phi)} : X^J \to X^I$ sending a $J$-indexed configuration
$x : J \to X$ to $i \mapsto x(\phi(i))$. -/
@[expose] def configDiag {X I J : Type*} (ϕ : I → J) (x : J → X) : I → X := fun i ↦ x (ϕ i)

/-- Definitional unfolding of `configDiag`. -/
lemma configDiag_def {X I J : Type*} (ϕ : I → J) (x : J → X) :
    configDiag ϕ x = fun i ↦ x (ϕ i) := rfl

/-- Evaluation of `configDiag ϕ x` at an index `i : I`. -/
@[simp, grind =]
lemma configDiag_apply {X I J : Type*} (ϕ : I → J) (x : J → X) (i : I) :
    configDiag ϕ x i = x (ϕ i) := rfl

/-- Diagonal pullback along `id : I → I` is the identity map on `I → X`. -/
@[simp]
lemma configDiag_id (X I : Type*) :
    (configDiag (id : I → I) : (I → X) → (I → X)) = id := rfl

/-- Contravariant functoriality of `configDiag` under composition of index maps. -/
lemma configDiag_comp (X : Type*) {I J K : Type*} (ψ : J → K) (ϕ : I → J) :
    (configDiag (ψ ∘ ϕ) : (K → X) → (I → X)) = configDiag ϕ ∘ configDiag ψ := rfl

/-- Diagonal pullback `configDiag` is injective whenever $\phi : I \to J$ is surjective. -/
theorem injective_configDiag_of_surjective {X I J : Type*} {ϕ : I → J}
    (hϕ : Function.Surjective ϕ) :
    Function.Injective (configDiag ϕ : (J → X) → (I → X)) := by
  intro x₁ x₂ h; ext j; obtain ⟨i, rfl⟩ := hϕ j; exact congrFun h i

/-- Conversely, over a nontrivial target $X$, injectivity of `configDiag` along $\phi : I \to J$
forces $\phi$ to be surjective. -/
theorem surjective_of_injective_configDiag {X I J : Type*} [Nontrivial X] {ϕ : I → J}
    (h : Function.Injective (configDiag ϕ : (J → X) → (I → X))) :
    Function.Surjective ϕ := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  intro j₀
  by_contra hj₀
  have heq : (configDiag ϕ (fun _ : J ↦ a)) =
      configDiag ϕ (fun j : J ↦ if j = j₀ then b else a) := by
    ext i
    have hne : ϕ i ≠ j₀ := fun hi ↦ hj₀ ⟨i, hi⟩
    simp [configDiag, hne]
  have hfun := congrFun (h heq) j₀
  simp [hab] at hfun

/-- Over a nontrivial target $X$, `configDiag` along $\phi$ is injective if and only if $\phi$ is
surjective. -/
theorem injective_configDiag_iff {X I J : Type*} [Nontrivial X] (ϕ : I → J) :
    Function.Injective (configDiag ϕ : (J → X) → (I → X)) ↔ Function.Surjective ϕ :=
  ⟨surjective_of_injective_configDiag, injective_configDiag_of_surjective⟩

/-- For any surjective map $\phi : I \to J$, the range of `configDiag` along $\phi$ is the locus of
configurations constant along the fibers of $\phi$. -/
theorem range_configDiag_of_surjective {X I J : Type*} {ϕ : I → J}
    (hϕ : Function.Surjective ϕ) :
    Set.range (configDiag ϕ : (J → X) → (I → X)) =
      {x : I → X | ∀ i₁ i₂ : I, ϕ i₁ = ϕ i₂ → x i₁ = x i₂} := by
  ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, rfl⟩ _ _ h; exact congrArg y h
  · intro hx
    by_cases hI : Nonempty I
    · exact ⟨fun j ↦ x (Function.surjInv hϕ j),
        funext fun i ↦ hx _ _ (Function.surjInv_eq hϕ (ϕ i))⟩
    · have hJ : IsEmpty J := ⟨fun j ↦ let ⟨i, _⟩ := hϕ j; hI ⟨i⟩⟩
      exact ⟨isEmptyElim, funext fun i ↦ (hI ⟨i⟩).elim⟩

/-- Closed diagonal subset $X^q \subseteq X^I$ associated to a class in `SurjectionQuotient`,
defined as the range of `configDiag` along `SurjectionQuotient.proj`. -/
@[expose] def closedConfigDiag (X : Type*) {I : Type*} (q : SurjectionQuotient I) : Set (I → X) :=
  Set.range (configDiag q.proj : (q.Carrier → X) → (I → X))

/-- Definitional unfolding of `closedConfigDiag`. -/
lemma closedConfigDiag_def (X : Type*) {I : Type*} (q : SurjectionQuotient I) :
    closedConfigDiag X q = Set.range (configDiag q.proj : (q.Carrier → X) → (I → X)) := rfl

/-- A configuration $x : I \to X$ lies in `closedConfigDiag` at $q$ if and only if
`SurjectionQuotient.ofMap` on $x$ is at most $q$. -/
@[simp, grind =]
theorem mem_closedConfigDiag_iff {X I : Type*} {q : SurjectionQuotient I} {x : I → X} :
    x ∈ closedConfigDiag X q ↔ SurjectionQuotient.ofMap x ≤ q := by
  rw [closedConfigDiag, range_configDiag_of_surjective q.surjective_proj, Set.mem_ofPred_eq,
    SurjectionQuotient.le_iff_toSetoid_le, SurjectionQuotient.toSetoid_ofMap, Setoid.le_def]
  exact ⟨fun h i₁ i₂ hrel ↦ h i₁ i₂ (q.proj_eq_iff.mpr hrel),
    fun h i₁ i₂ hproj ↦ h (q.proj_eq_iff.mp hproj)⟩

/-- Order-preserving inclusion of `closedConfigDiag`: $q_2 \le q_1$ implies
$X^{q_2} \subseteq X^{q_1}$. -/
theorem closedConfigDiag_mono {X I : Type*} {q₁ q₂ : SurjectionQuotient I} (h : q₂ ≤ q₁) :
    closedConfigDiag X q₂ ⊆ closedConfigDiag X q₁ :=
  fun _ hx ↦ mem_closedConfigDiag_iff.mpr ((mem_closedConfigDiag_iff.mp hx).trans h)

/-- Over a nontrivial target $X$, inclusion of `closedConfigDiag` characterizes the partial order
on `SurjectionQuotient`. -/
theorem closedConfigDiag_subset_iff {X I : Type*} [Nontrivial X]
    {q₁ q₂ : SurjectionQuotient I} :
    closedConfigDiag X q₂ ⊆ closedConfigDiag X q₁ ↔ q₂ ≤ q₁ := by
  refine ⟨fun hsub ↦ ?_, closedConfigDiag_mono⟩
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  by_contra hnot
  rw [SurjectionQuotient.le_iff_toSetoid_le, Setoid.le_def] at hnot
  push Not at hnot
  obtain ⟨i₁, i₂, h₁, h₂⟩ := hnot
  let x : I → X := fun i ↦ if q₂.toSetoid i i₁ then a else b
  have hx₂ : x ∈ closedConfigDiag X q₂ := by
    rw [mem_closedConfigDiag_iff, SurjectionQuotient.le_iff_toSetoid_le,
      SurjectionQuotient.toSetoid_ofMap, Setoid.le_def]
    intro u v huv
    have hiff : q₂.toSetoid u i₁ ↔ q₂.toSetoid v i₁ :=
      ⟨fun hu ↦ q₂.toSetoid.trans' (q₂.toSetoid.symm' huv) hu,
        fun hv ↦ q₂.toSetoid.trans' huv hv⟩
    simp only [Setoid.ker_def, x, hiff]
  have hx₁ : x ∈ closedConfigDiag X q₁ := hsub hx₂
  rw [mem_closedConfigDiag_iff, SurjectionQuotient.le_iff_toSetoid_le,
    SurjectionQuotient.toSetoid_ofMap, Setoid.le_def] at hx₁
  have heq : x i₁ = x i₂ := hx₁ h₁
  have hi₁ : q₂.toSetoid i₁ i₁ := q₂.toSetoid.refl' i₁
  have hi₂ : ¬ q₂.toSetoid i₂ i₁ := fun h ↦ h₂ (q₂.toSetoid.symm' h)
  simp only [x, hi₁, hi₂, ↓reduceIte] at heq
  exact hab heq

/-- Infimum intersection law for closed diagonals: $X^{q_1 \sqcap q_2} = X^{q_1} \cap X^{q_2}$. -/
@[simp]
theorem closedConfigDiag_inf (X : Type*) {I : Type*} (q₁ q₂ : SurjectionQuotient I) :
    closedConfigDiag X (q₁ ⊓ q₂) = closedConfigDiag X q₁ ∩ closedConfigDiag X q₂ := by
  ext x; simp [mem_closedConfigDiag_iff]

/-- The closed diagonal associated to the top class $\top \in Q(I)$ is the entire configuration
power $X^I$. -/
@[simp]
theorem closedConfigDiag_top (X I : Type*) :
    closedConfigDiag X (⊤ : SurjectionQuotient I) = Set.univ := by
  ext x; simp [mem_closedConfigDiag_iff]

/-- Regular (collision-free) configuration locus $\mathring{X}^I$ of injective tuples $I \to X$. -/
@[expose] def regularConfigLocus (X I : Type*) : Set (I → X) :=
  {x : I → X | Function.Injective x}

/-- Definitional unfolding of `regularConfigLocus`. -/
lemma regularConfigLocus_def (X I : Type*) :
    regularConfigLocus X I = {x : I → X | Function.Injective x} := rfl

/-- Membership characterization for `regularConfigLocus`: a tuple lies in $\mathring{X}^I$ if and
only if it is injective. -/
@[simp, grind =]
lemma mem_regularConfigLocus_iff {X I : Type*} {x : I → X} :
    x ∈ regularConfigLocus X I ↔ Function.Injective x := Iff.rfl

/-- A configuration $x : I \to X$ lies in `regularConfigLocus` if and only if
`SurjectionQuotient.ofMap x = ⊤`. -/
lemma mem_regularConfigLocus_iff_ofMap_eq_top {X I : Type*} {x : I → X} :
    x ∈ regularConfigLocus X I ↔ SurjectionQuotient.ofMap x = ⊤ :=
  (SurjectionQuotient.ofMap_eq_top_iff x).symm

/-- Relative fiber-disjoint locus $X^I_{\phi, d}$ consisting of tuples $x : I \to X$ that separate
distinct fibers of $\phi : I \to J$. -/
@[expose] def fiberDisjointConfigLocus (X : Type*) {I J : Type*} (ϕ : I → J) : Set (I → X) :=
  {x : I → X | ∀ i₁ i₂ : I, ϕ i₁ ≠ ϕ i₂ → x i₁ ≠ x i₂}

/-- Definitional unfolding of `fiberDisjointConfigLocus`. -/
lemma fiberDisjointConfigLocus_def (X : Type*) {I J : Type*} (ϕ : I → J) :
    fiberDisjointConfigLocus X ϕ = {x : I → X | ∀ i₁ i₂ : I, ϕ i₁ ≠ ϕ i₂ → x i₁ ≠ x i₂} := rfl

/-- Membership characterization for `fiberDisjointConfigLocus`. -/
@[grind =]
lemma mem_fiberDisjointConfigLocus_iff {X I J : Type*} {ϕ : I → J} {x : I → X} :
    x ∈ fiberDisjointConfigLocus X ϕ ↔ ∀ i₁ i₂ : I, ϕ i₁ ≠ ϕ i₂ → x i₁ ≠ x i₂ := Iff.rfl

/-- A configuration $x : I \to X$ lies in `fiberDisjointConfigLocus` along $\phi$ if and only if
`SurjectionQuotient.ofMap` satisfies $[\phi] \le [x]$. -/
theorem mem_fiberDisjointConfigLocus_iff_ofMap_le {X I J : Type*} {ϕ : I → J} {x : I → X} :
    x ∈ fiberDisjointConfigLocus X ϕ ↔
      SurjectionQuotient.ofMap ϕ ≤ SurjectionQuotient.ofMap x := by
  rw [mem_fiberDisjointConfigLocus_iff, SurjectionQuotient.ofMap_le_ofMap_iff_imp]
  exact forall₂_congr fun _ _ ↦ not_imp_not

/-- The fiber-disjoint locus relative to `id : I → I` is `regularConfigLocus X I`. -/
@[simp]
lemma fiberDisjointConfigLocus_id (X I : Type*) :
    fiberDisjointConfigLocus X (id : I → I) = regularConfigLocus X I := by
  ext x
  rw [mem_fiberDisjointConfigLocus_iff_ofMap_le, SurjectionQuotient.ofMap_id, top_le_iff,
    ← mem_regularConfigLocus_iff_ofMap_eq_top]

/-- Empty intersection criterion: if $\phi : I \to J$ does not factor through $p : I \to K$, then
`fiberDisjointConfigLocus` of $\phi$ is disjoint from the range of `configDiag` along $p$. -/
theorem fiberDisjointConfigLocus_inter_range_configDiag_eq_empty (X : Type*) {I J K : Type*}
    (ϕ : I → J) (p : I → K)
    (h : ¬ (SurjectionQuotient.ofMap ϕ ≤ SurjectionQuotient.ofMap p)) :
    fiberDisjointConfigLocus X ϕ ∩ Set.range (configDiag p) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hx₁, y, rfl⟩
  rw [mem_fiberDisjointConfigLocus_iff_ofMap_le] at hx₁
  have hxp : SurjectionQuotient.ofMap (configDiag p y) ≤ SurjectionQuotient.ofMap p := by
    rw [SurjectionQuotient.ofMap_le_ofMap_iff_imp]; intro _ _ hp; exact congrArg y hp
  exact h (hx₁.trans hxp)

/-- Pullback of `fiberDisjointConfigLocus` along a surjection $p : I \to K$ through which
$\phi = \phi' \circ p$ factors. -/
theorem preimage_configDiag_fiberDisjointConfigLocus (X : Type*) {I J K : Type*}
    {p : I → K} (hp : Function.Surjective p) (ϕ' : K → J) :
    configDiag p ⁻¹' fiberDisjointConfigLocus X (ϕ' ∘ p) = fiberDisjointConfigLocus X ϕ' := by
  ext y
  simp only [Set.mem_preimage, mem_fiberDisjointConfigLocus_iff, Function.comp_apply, configDiag]
  refine ⟨fun h k₁ k₂ hk ↦ ?_, fun h i₁ i₂ hi ↦ h (p i₁) (p i₂) hi⟩
  obtain ⟨i₁, rfl⟩ := hp k₁; obtain ⟨i₂, rfl⟩ := hp k₂; exact h i₁ i₂ hk

/-- Intersection of two `fiberDisjointConfigLocus` subsets corresponds to the supremum in
`SurjectionQuotient`. -/
theorem fiberDisjointConfigLocus_inter (X : Type*) {I J₁ J₂ : Type*}
    (p : I → J₁) (ϕ : I → J₂) :
    fiberDisjointConfigLocus X p ∩ fiberDisjointConfigLocus X ϕ =
      fiberDisjointConfigLocus X
        (SurjectionQuotient.ofMap p ⊔ SurjectionQuotient.ofMap ϕ).proj := by
  ext x
  rw [Set.mem_inter_iff, mem_fiberDisjointConfigLocus_iff_ofMap_le,
    mem_fiberDisjointConfigLocus_iff_ofMap_le, mem_fiberDisjointConfigLocus_iff_ofMap_le,
    SurjectionQuotient.ofMap_proj, sup_le_iff]

/-- Pairwise disjoint configuration locus $(X^{I_1} \times X^{I_2})_{\mathrm{disj}}$ of pairs of
configurations with disjoint images. -/
@[expose] def disjointPairLocus (X I₁ I₂ : Type*) : Set ((I₁ → X) × (I₂ → X)) :=
  {p : (I₁ → X) × (I₂ → X) | ∀ (i₁ : I₁) (i₂ : I₂), p.1 i₁ ≠ p.2 i₂}

/-- Definitional unfolding of `disjointPairLocus`. -/
lemma disjointPairLocus_def (X I₁ I₂ : Type*) :
    disjointPairLocus X I₁ I₂ =
      {p : (I₁ → X) × (I₂ → X) | ∀ (i₁ : I₁) (i₂ : I₂), p.1 i₁ ≠ p.2 i₂} := rfl

/-- Membership characterization for `disjointPairLocus`. -/
@[grind =]
lemma mem_disjointPairLocus_iff {X I₁ I₂ : Type*} {p : (I₁ → X) × (I₂ → X)} :
    p ∈ disjointPairLocus X I₁ I₂ ↔ ∀ (i₁ : I₁) (i₂ : I₂), p.1 i₁ ≠ p.2 i₂ := Iff.rfl

/-- A pair `(x₁, x₂)` belongs to `disjointPairLocus` if and only if `Set.range x₁` and
`Set.range x₂` are disjoint. -/
lemma mem_disjointPairLocus_iff_disjoint_range {X I₁ I₂ : Type*}
    {x₁ : I₁ → X} {x₂ : I₂ → X} :
    (x₁, x₂) ∈ disjointPairLocus X I₁ I₂ ↔ Disjoint (Set.range x₁) (Set.range x₂) := by
  constructor
  · intro h
    rw [Set.disjoint_left]
    rintro _ ⟨i₁, rfl⟩ ⟨i₂, hi₂⟩
    exact h i₁ i₂ hi₂.symm
  · intro h i₁ i₂ heq
    exact Set.disjoint_left.mp h ⟨i₁, rfl⟩ ⟨i₂, heq.symm⟩

/-- Open configuration stratum $\mathring{X}^I_q = \Delta^{(\pi_q)}(\mathring{X}^{I / {\sim_q}})$
associated to a class $q$ in `SurjectionQuotient`. -/
@[expose] def openConfigStratum (X : Type*) {I : Type*} (q : SurjectionQuotient I) :
    Set (I → X) :=
  configDiag q.proj '' regularConfigLocus X q.Carrier

/-- Definitional unfolding of `openConfigStratum`. -/
lemma openConfigStratum_def (X : Type*) {I : Type*} (q : SurjectionQuotient I) :
    openConfigStratum X q = configDiag q.proj '' regularConfigLocus X q.Carrier := rfl

/-- Canonical injective quotient lift on `SurjectionQuotient.Carrier` of a configuration
$x : I \to X$. -/
@[expose] def configRegularFactor {X I : Type*} (x : I → X) :
    (SurjectionQuotient.ofMap x).Carrier → X :=
  Quotient.lift x (fun i₁ i₂ h ↦ (SurjectionQuotient.toSetoid_ofMap_rel x i₁ i₂).mp h)

/-- Definitional unfolding of `configRegularFactor`. -/
lemma configRegularFactor_def {X I : Type*} (x : I → X) :
    configRegularFactor x =
      Quotient.lift x (fun i₁ i₂ h ↦ (SurjectionQuotient.toSetoid_ofMap_rel x i₁ i₂).mp h) := rfl

/-- The canonical quotient lift `configRegularFactor x` is injective. -/
lemma injective_configRegularFactor {X I : Type*} (x : I → X) :
    Function.Injective (configRegularFactor x) := by
  rintro ⟨i₁⟩ ⟨i₂⟩ h
  exact Quotient.sound ((SurjectionQuotient.toSetoid_ofMap_rel x i₁ i₂).mpr h)

/-- Pulling back `configRegularFactor x` along `(SurjectionQuotient.ofMap x).proj` recovers `x`. -/
@[simp]
lemma configDiag_proj_configRegularFactor {X I : Type*} (x : I → X) :
    configDiag (SurjectionQuotient.ofMap x).proj (configRegularFactor x) = x := by
  ext i; rfl

/-- Exact membership characterization of `openConfigStratum`: a configuration $x : I \to X$
belongs to the stratum of $q$ if and only if `SurjectionQuotient.ofMap` on $x$ equals $q$. -/
@[simp, grind =]
theorem mem_openConfigStratum_iff {X I : Type*} {q : SurjectionQuotient I} {x : I → X} :
    x ∈ openConfigStratum X q ↔ SurjectionQuotient.ofMap x = q := by
  simp only [openConfigStratum, Set.mem_image, mem_regularConfigLocus_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    apply SurjectionQuotient.ext
    ext i₁ i₂
    simp only [SurjectionQuotient.toSetoid_ofMap_rel, configDiag_apply, hy.eq_iff, q.proj_eq_iff]
  · rintro rfl
    exact ⟨configRegularFactor x, injective_configRegularFactor x,
      configDiag_proj_configRegularFactor x⟩

/-- Unique factorization of every configuration $x : I \to X$ into `SurjectionQuotient.proj`
followed by a unique collision-free configuration in `regularConfigLocus`. -/
theorem existsUnique_regular_factor {X I : Type*} (x : I → X) :
    ∃! y : (SurjectionQuotient.ofMap x).Carrier → X,
      y ∈ regularConfigLocus X (SurjectionQuotient.ofMap x).Carrier ∧
        configDiag (SurjectionQuotient.ofMap x).proj y = x := by
  refine ⟨configRegularFactor x,
    ⟨injective_configRegularFactor x, configDiag_proj_configRegularFactor x⟩, ?_⟩
  rintro y ⟨-, hy⟩
  exact injective_configDiag_of_surjective (SurjectionQuotient.ofMap x).surjective_proj
    (hy.trans (configDiag_proj_configRegularFactor x).symm)

/-- Distinct classes in `SurjectionQuotient` determine pairwise disjoint `openConfigStratum`
subsets in $X^I$. -/
theorem pairwiseDisjoint_openConfigStratum (X I : Type*) :
    (Set.univ : Set (SurjectionQuotient I)).PairwiseDisjoint (openConfigStratum X) := by
  intro q₁ _ q₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_openConfigStratum_iff] at hx₁ hx₂
  exact hne (hx₁.symm.trans hx₂)

/-- The `openConfigStratum` subsets indexed by `SurjectionQuotient` cover the entire configuration
power $X^I$. -/
theorem iUnion_openConfigStratum (X I : Type*) :
    (⋃ q : SurjectionQuotient I, openConfigStratum X q) = Set.univ := by
  ext x; simp [mem_openConfigStratum_iff]

/-- Every `closedConfigDiag` subset $X^q$ decomposes as the union of `openConfigStratum` over all
coarser classes $q' \le q$. -/
theorem closedConfigDiag_eq_biUnion_openConfigStratum (X : Type*) {I : Type*}
    (q : SurjectionQuotient I) :
    closedConfigDiag X q = ⋃ (q' : SurjectionQuotient I) (_ : q' ≤ q), openConfigStratum X q' := by
  ext x; simp [mem_closedConfigDiag_iff, mem_openConfigStratum_iff]

/-- Configuration locus $X^I_{\le k}$ of tuples indexed by a finite set $I$ taking at most $k$
distinct values in $X$. -/
@[expose] def cardLeConfigLocus (X I : Type*) [Finite I] (k : ℕ) : Set (I → X) :=
  {x : I → X | (Set.finite_range x).toFinset.card ≤ k}

/-- Definitional unfolding of `cardLeConfigLocus`. -/
lemma cardLeConfigLocus_def (X I : Type*) [Finite I] (k : ℕ) :
    cardLeConfigLocus X I k = {x : I → X | (Set.finite_range x).toFinset.card ≤ k} := rfl

private lemma toFinset_card_range_eq_natCard {X I : Type*} [Finite I] (x : I → X) :
    (Set.finite_range x).toFinset.card = Nat.card (Set.range x) := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Set.equivOfEq (Set.finite_range x).coe_toFinset)

/-- Membership characterization for `cardLeConfigLocus` in terms of `Nat.card (Set.range x)`. -/
@[simp, grind =]
lemma mem_cardLeConfigLocus_iff {X I : Type*} [Finite I] {k : ℕ} {x : I → X} :
    x ∈ cardLeConfigLocus X I k ↔ Nat.card (Set.range x) ≤ k := by
  rw [cardLeConfigLocus_def, Set.mem_ofPred_eq, toFinset_card_range_eq_natCard]

/-- Monotonicity of `cardLeConfigLocus` in the cardinality bound `k`. -/
lemma cardLeConfigLocus_mono {X I : Type*} [Finite I] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    cardLeConfigLocus X I k₁ ⊆ cardLeConfigLocus X I k₂ :=
  fun _ hx ↦ hx.trans hk

/-- For any index type $I$, the `Nat.card` of `Set.range` of any configuration $x : I \to X$
equals `SurjectionQuotient.card` of `SurjectionQuotient.ofMap` at $x$. -/
theorem natCard_range_eq_ofMap_card {X I : Type*} (x : I → X) :
    Nat.card (Set.range x) = (SurjectionQuotient.ofMap x).card :=
  (SurjectionQuotient.card_ofMap_eq_natCard_range x).symm

/-- Decomposition of `cardLeConfigLocus` on a finite index set $I$ into `openConfigStratum` subsets
of block count at most $k$. -/
theorem cardLeConfigLocus_eq_biUnion_openConfigStratum (X I : Type*) [Finite I] (k : ℕ) :
    cardLeConfigLocus X I k =
      ⋃ (q : SurjectionQuotient I) (_ : q.card ≤ k), openConfigStratum X q := by
  ext x
  rw [mem_cardLeConfigLocus_iff, natCard_range_eq_ofMap_card]
  simp [mem_openConfigStratum_iff]

/-- Over a nonempty finite index set `I`, no configuration takes at most `0` distinct values. -/
@[simp]
lemma cardLeConfigLocus_zero_eq_empty (X I : Type*) [Nonempty I] [Finite I] :
    cardLeConfigLocus X I 0 = ∅ := by
  ext x
  rw [mem_cardLeConfigLocus_iff, natCard_range_eq_ofMap_card]
  simp only [Nat.le_zero, Set.mem_empty_iff_false, iff_false]
  exact ((SurjectionQuotient.ofMap x).card_pos).ne'

/-- Exact stratification of $X^I_{\le k} \setminus X^I_{\le k - 1}$ for finite $I$ and $1 \le k$
as the union of `openConfigStratum` over classes in `SurjectionQuotient` of block count $k$. -/
theorem cardLeConfigLocus_sdiff_pred_eq_biUnion (X I : Type*) [Finite I]
    {k : ℕ} (hk : 1 ≤ k) :
    cardLeConfigLocus X I k \ cardLeConfigLocus X I (k - 1) =
      ⋃ (q : SurjectionQuotient I) (_ : q.card = k), openConfigStratum X q := by
  ext x
  rw [Set.mem_sdiff, mem_cardLeConfigLocus_iff, mem_cardLeConfigLocus_iff,
    natCard_range_eq_ofMap_card]
  simp only [Set.mem_iUnion, mem_openConfigStratum_iff, exists_prop]
  refine ⟨fun ⟨hle, hnot⟩ ↦ ⟨SurjectionQuotient.ofMap x, ?_, rfl⟩, fun ⟨q, hq, hxq⟩ ↦ ?_⟩
  · exact le_antisymm hle (not_lt.mp fun hlt ↦ hnot (Nat.le_sub_one_of_lt hlt))
  · rw [hxq, hq]
    exact ⟨le_rfl, not_le_of_gt (Nat.sub_lt hk Nat.zero_lt_one)⟩

end ConfigStrata

section RanProjectionAndColimit

universe u

/-- Canonical projection $X^I \to \mathrm{Ran}(X)$ sending a configuration $x : I \to X$ indexed by
a nonempty finite set $I$ to its nonempty finite image subset $\{x(i) \mid i \in I\}$. -/
@[expose] noncomputable def configToRan {X I : Type*} [Nonempty I] [Finite I] (x : I → X) :
    RanSpace X :=
  ⟨(Set.finite_range x).toFinset,
    (Set.finite_range x).toFinset_nonempty.mpr (Set.range_nonempty x)⟩

/-- Definitional unfolding of `configToRan`. -/
lemma configToRan_def {X I : Type*} [Nonempty I] [Finite I] (x : I → X) :
    configToRan x =
      ⟨(Set.finite_range x).toFinset,
        (Set.finite_range x).toFinset_nonempty.mpr (Set.range_nonempty x)⟩ := rfl

/-- Membership characterization for `configToRan x`: $a \in \mathrm{ran}_I(x)$ if and only if
$a \in \mathrm{im}(x)$. -/
@[simp, grind =]
lemma mem_configToRan_iff {X I : Type*} [Nonempty I] [Finite I] {x : I → X} {a : X} :
    a ∈ configToRan x ↔ a ∈ Set.range x := by
  rw [← RanSpace.mem_toFinset, configToRan_def, Set.Finite.mem_toFinset]

/-- The underlying set of `configToRan x` is `Set.range x`. -/
@[simp]
lemma coe_configToRan {X I : Type*} [Nonempty I] [Finite I] (x : I → X) :
    (configToRan x : Set X) = Set.range x := by
  ext a; simp

/-- The cardinality of `configToRan x` equals `Nat.card (Set.range x)`. -/
@[simp]
lemma card_configToRan {X I : Type*} [Nonempty I] [Finite I] (x : I → X) :
    (configToRan x).card = Nat.card (Set.range x) :=
  toFinset_card_range_eq_natCard x

/-- The constant configuration `fun _ : I ↦ a` projects under `configToRan` to
`RanSpace.singleton a`. -/
@[simp]
lemma configToRan_const {X I : Type*} [Nonempty I] [Finite I] (a : X) :
    configToRan (fun _ : I ↦ a) = RanSpace.singleton a := by
  ext y; simp

/-- Invariance of `configToRan` under diagonal pullbacks along surjections
$\phi : I \twoheadrightarrow J$. -/
theorem configToRan_configDiag {X I J : Type*} [Nonempty I] [Finite I] [Nonempty J] [Finite J]
    {ϕ : I → J} (hϕ : Function.Surjective ϕ) (x : J → X) :
    configToRan (configDiag ϕ x) = configToRan x := by
  ext a
  simp only [mem_configToRan_iff, Set.mem_range, configDiag_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨ϕ i, hi⟩, fun ⟨j, hj⟩ ↦ let ⟨i, hi⟩ := hϕ j; ⟨i, hi.symm ▸ hj⟩⟩

/-- Compatibility of `configToRan` with disjoint-union configurations via `Sum.elim` and supremum
in `RanSpace`. -/
theorem configToRan_sumElim {X I₁ I₂ : Type*}
    [Nonempty I₁] [Finite I₁] [Nonempty I₂] [Finite I₂]
    (x₁ : I₁ → X) (x₂ : I₂ → X) :
    configToRan (Sum.elim x₁ x₂) = configToRan x₁ ⊔ configToRan x₂ := by
  ext a
  simp only [mem_configToRan_iff, RanSpace.mem_sup_iff, Set.mem_range]
  constructor
  · rintro ⟨i | i, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr i, rfl⟩

/-- Naturality of `configToRan` under `RanSpace.map` along any function $\varphi : X \to Y$. -/
theorem map_configToRan {X Y I : Type*} [Nonempty I] [Finite I]
    (φ : X → Y) (x : I → X) :
    (configToRan x).map φ = configToRan (φ ∘ x) := by
  ext y
  simp only [RanSpace.mem_map_iff, mem_configToRan_iff, Set.mem_range, Function.comp_apply]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, hy⟩ ↦ ⟨i, hy⟩, fun ⟨i, hy⟩ ↦ ⟨x i, ⟨i, rfl⟩, hy⟩⟩

/-- Every point of `RanSpace` arises as `configToRan` of a configuration indexed by a nonempty
finite set in the same universe as $X$. -/
theorem exists_configToRan_eq {X : Type u} (S : RanSpace X) :
    ∃ (I : FinSetSurj.{u}) (x : I → X), configToRan x = S := by
  have : Nonempty (S : Set X) := S.coe_nonempty.to_subtype
  have : Finite (S : Set X) := S.toFinset.finite_toSet
  refine ⟨FinSetSurj.of (S : Set X), Subtype.val, ?_⟩
  ext a
  simp

namespace RanSpace

/-- Universal colimit descent $\mathrm{Ran}(X) \to Z$ evaluating a family of maps
$\beta_I : (I \to X) \to Z$ over `FinSetSurj` at the canonical inclusion of each nonempty finite
subset $S \subseteq X$. -/
@[expose] noncomputable def desc {X : Type u} {Z : Type*}
    (β : ∀ (I : FinSetSurj.{u}), (I → X) → Z) (S : RanSpace X) : Z :=
  have : Nonempty (S : Set X) := S.coe_nonempty.to_subtype
  have : Finite (S : Set X) := S.toFinset.finite_toSet
  β (FinSetSurj.of (S : Set X)) Subtype.val

/-- Definitional unfolding of `RanSpace.desc`. -/
lemma desc_def {X : Type u} {Z : Type*}
    (β : ∀ (I : FinSetSurj.{u}), (I → X) → Z) (S : RanSpace X) :
    desc β S =
      (have : Nonempty (S : Set X) := S.coe_nonempty.to_subtype
       have : Finite (S : Set X) := S.toFinset.finite_toSet
       β (FinSetSurj.of (S : Set X)) Subtype.val) := rfl

/-- When $\beta$ is invariant under surjective diagonal pullbacks, `RanSpace.desc` evaluates on
`configToRan` of any $I$-indexed configuration $x : I \to X$ to $\beta_I(x)$. -/
@[simp]
theorem desc_configToRan {X : Type u} {Z : Type*}
    {β : ∀ (I : FinSetSurj.{u}), (I → X) → Z}
    (hβ : ∀ {I J : FinSetSurj.{u}} (ϕ : I ⟶ J) (x : J → X), β I (configDiag ϕ x) = β J x)
    (I : FinSetSurj.{u}) (x : I → X) :
    desc β (configToRan x) = β I x := by
  let S : RanSpace X := configToRan x
  have : Nonempty (S : Set X) := S.coe_nonempty.to_subtype
  have : Finite (S : Set X) := S.toFinset.finite_toSet
  let J : FinSetSurj.{u} := FinSetSurj.of (S : Set X)
  let ϕ : I ⟶ J := FinSetSurj.homMk (fun i ↦ ⟨x i, mem_configToRan_iff.mpr ⟨i, rfl⟩⟩) (by
    rintro ⟨a, ha⟩
    obtain ⟨i, rfl⟩ := mem_configToRan_iff.mp ha
    exact ⟨i, rfl⟩)
  change β J Subtype.val = β I x
  exact (hβ ϕ Subtype.val).symm

/-- Universal colimit property of `RanSpace` over `FinSetSurj`: any family of maps
$\beta_I : (I \to X) \to Z$ invariant under surjective diagonal pullbacks factors uniquely through
`configToRan`. -/
theorem existsUnique_desc {X : Type u} {Z : Type*}
    (β : ∀ (I : FinSetSurj.{u}), (I → X) → Z)
    (hβ : ∀ {I J : FinSetSurj.{u}} (ϕ : I ⟶ J) (x : J → X), β I (configDiag ϕ x) = β J x) :
    ∃! g : RanSpace X → Z, ∀ (I : FinSetSurj.{u}) (x : I → X), g (configToRan x) = β I x := by
  refine ⟨desc β, desc_configToRan hβ, fun g hg ↦ ?_⟩
  funext S
  obtain ⟨I, x, rfl⟩ := exists_configToRan_eq S
  exact (hg I x).trans (desc_configToRan hβ I x).symm

end RanSpace

end RanProjectionAndColimit

section ConcreteWitnesses

/-- Concrete `RanSpace` witness on $\mathbb{N}$: the singleton $\{0\}$ is strictly contained in the
pair $\{0\} \sqcup \{1\}$ of cardinality $2$. -/
theorem RanSpace.singleton_zero_lt_sup_one :
    RanSpace.singleton (0 : ℕ) < RanSpace.singleton 0 ⊔ RanSpace.singleton 1 ∧
      (RanSpace.singleton (0 : ℕ) ⊔ RanSpace.singleton 1).card = 2 := by
  refine ⟨lt_of_le_of_ne le_sup_left fun h ↦ ?_, ?_⟩
  · have hmem : (1 : ℕ) ∈ RanSpace.singleton (0 : ℕ) :=
      h ▸ RanSpace.mem_sup_iff.mpr (Or.inr (RanSpace.mem_singleton_iff.mpr rfl))
    simp at hmem
  · have heq : (RanSpace.singleton (0 : ℕ) ⊔ RanSpace.singleton 1).toFinset = {0, 1} := by
      ext n; simp
    rw [RanSpace.card_def, heq]
    decide

/-- Nontrivial positive witness for `regularConfigLocus`: $(0, 1, 2)$ is collision-free. -/
theorem mem_regularConfigLocus_fin_three :
    (![0, 1, 2] : Fin 3 → ℕ) ∈ regularConfigLocus ℕ (Fin 3) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Nontrivial negative witness for `regularConfigLocus`: $(0, 0, 1)$ has a collision at indices
$0$ and $1$. -/
theorem not_mem_regularConfigLocus_fin_three :
    (![0, 0, 1] : Fin 3 → ℕ) ∉ regularConfigLocus ℕ (Fin 3) := by
  intro hinj
  have h01 : (0 : Fin 3) = 1 := hinj (by simp)
  omega

/-- Concrete stratum witness: $(0, 0, 1)$ lies in `openConfigStratum` for
`fin3TwoBlockQuotient`. -/
theorem mem_openConfigStratum_fin3TwoBlockQuotient :
    (![0, 0, 1] : Fin 3 → ℕ) ∈ openConfigStratum ℕ fin3TwoBlockQuotient := by
  rw [mem_openConfigStratum_iff, fin3TwoBlockQuotient_def]
  apply SurjectionQuotient.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Concrete cardinality-stratum witness: $(0, 0, 1)$ lies in the difference of
`cardLeConfigLocus` at bounds $2$ and $1$. -/
theorem mem_cardLeConfigLocus_two_sdiff_one_fin_three :
    (![0, 0, 1] : Fin 3 → ℕ) ∈
      cardLeConfigLocus ℕ (Fin 3) 2 \ cardLeConfigLocus ℕ (Fin 3) 1 := by
  rw [cardLeConfigLocus_sdiff_pred_eq_biUnion ℕ (Fin 3) (by omega)]
  refine Set.mem_iUnion₂.mpr ⟨fin3TwoBlockQuotient, ?_, mem_openConfigStratum_fin3TwoBlockQuotient⟩
  rw [fin3TwoBlockQuotient_def, SurjectionQuotient.card_ofMap_eq_natCard_range,
    Set.range_eq_univ.mpr surjective_fin3TwoBlockMap, Nat.card_congr (Equiv.Set.univ (Fin 2))]
  simp

/-- Nontrivial positive witness for `disjointPairLocus` on $\mathrm{Fin}\,2$. -/
theorem mem_disjointPairLocus_fin_two :
    ((![0, 1] : Fin 2 → ℕ), (![2, 3] : Fin 2 → ℕ)) ∈ disjointPairLocus ℕ (Fin 2) (Fin 2) := by
  intro i₁ i₂; fin_cases i₁ <;> fin_cases i₂ <;> decide

/-- Nontrivial negative witness for `disjointPairLocus` on $\mathrm{Fin}\,2$. -/
theorem not_mem_disjointPairLocus_fin_two :
    ((![0, 1] : Fin 2 → ℕ), (![1, 2] : Fin 2 → ℕ)) ∉ disjointPairLocus ℕ (Fin 2) (Fin 2) :=
  fun h ↦ h 1 0 rfl

end ConcreteWitnesses

end PaperLib.AlgebraicGeometry
