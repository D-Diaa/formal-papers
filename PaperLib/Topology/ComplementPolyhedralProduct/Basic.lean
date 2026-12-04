module

public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Tactic.FinCases

/-!
# Polyhedral Products, Complement Polyhedral Products, and Point-Set Topology

Given an index type $\iota$, a family of types $(X_i)_{i \in \iota}$, subsets $A_i \subseteq X_i$,
and a lower set $F \in \mathrm{LowerSet}(\mathcal{P}(\iota))$, this module develops the
set-theoretic, order-theoretic, and point-set topological API for polyhedral products and
complement polyhedral products inside $\prod_{i \in \iota} X_i$:

- Outside-$A$ support `TopologicalSpace.polyhedralSupport` ($\{i \in \iota \mid x_i \notin A_i\}$),
  elementary face blocks `TopologicalSpace.polyhedralFace` ($\mathrm{Set.pi}\,S^c\,A$), polyhedral
  products `TopologicalSpace.polyhedralProduct` ($\bigcup_{S \in F} \mathrm{polyhedralFace}\,A\,S$),
  and complement polyhedral products `TopologicalSpace.complementPolyhedralProduct`.
- Support membership criteria, boundary evaluations, monotonicity/antitonicity in $F$ and $A$, and
  complete-lattice homomorphism and De Morgan identities for $\sqcup$, $\sqcap$, $\bigsqcup$, and
  $\bigsqcap$.
- Point-set topology in Tychonoff products $\prod_{i \in \iota} X_i$: closedness, openness,
  compactness, closure commutation, and density criteria.
- Concrete nontrivial witnesses over $\mathrm{Fin}\,2$: $(\mathbb{R}, \{0\})^{\partial \Delta^1}$
  in $\mathbb{R}^2$ and the compact real moment-angle square
  $([-1, 1], \{-1, 1\})^{\partial \Delta^1}$ in $[-1, 1]^2$.

## Main declarations

- `TopologicalSpace.polyhedralSupport`, `TopologicalSpace.polyhedralFace`,
  `TopologicalSpace.polyhedralProduct`, `TopologicalSpace.complementPolyhedralProduct`: core
  set-theoretic constructions and pointwise support characterizations
  `TopologicalSpace.mem_polyhedralProduct_iff` and
  `TopologicalSpace.mem_complementPolyhedralProduct_iff`.
- `TopologicalSpace.polyhedralProduct_iSup`, `TopologicalSpace.polyhedralProduct_iInf`,
  `TopologicalSpace.complementPolyhedralProduct_iSup`,
  `TopologicalSpace.complementPolyhedralProduct_iInf`: complete-lattice homomorphism and De Morgan
  laws in the indexing lower set.
- `TopologicalSpace.isClosed_polyhedralProduct_of_finite`,
  `TopologicalSpace.isOpen_complementPolyhedralProduct_of_finite`,
  `TopologicalSpace.isOpen_polyhedralProduct`,
  `TopologicalSpace.isClosed_complementPolyhedralProduct`,
  `TopologicalSpace.isCompact_polyhedralProduct_of_finite`,
  `TopologicalSpace.closure_polyhedralProduct_of_finite`,
  `TopologicalSpace.dense_polyhedralProduct_of_ne_bot`,
  `TopologicalSpace.dense_complementPolyhedralProduct_of_ne_top`: point-set topology in product
  spaces.
- `TopologicalSpace.simplexOneBoundary`, `TopologicalSpace.unitIntervalBoundary`,
  `TopologicalSpace.realMomentAngleSquare`: concrete nontrivial witnesses over $\mathrm{Fin}\,2$.

## Source correspondence

- Section `\label{sec:complement_polyhedral_product}` and Subsection
  `\label{subsec:polyhedral_and_complement_defs}`: module overview of polyhedral products and
  complement polyhedral products.
- Definition `\label{def:polyhedral_and_complement_product}`:
  `TopologicalSpace.polyhedralSupport`, `TopologicalSpace.polyhedralSupport_def`,
  `TopologicalSpace.mem_polyhedralSupport_iff`, `TopologicalSpace.notMem_polyhedralSupport_iff`,
  `TopologicalSpace.polyhedralFace`, `TopologicalSpace.polyhedralFace_def`,
  `TopologicalSpace.mem_polyhedralFace_iff`, `TopologicalSpace.polyhedralFace_eq_pi`,
  `TopologicalSpace.polyhedralProduct`, `TopologicalSpace.polyhedralProduct_def`,
  `TopologicalSpace.mem_polyhedralProduct_iff_exists`,
  `TopologicalSpace.complementPolyhedralProduct`,
  `TopologicalSpace.complementPolyhedralProduct_def`,
  `TopologicalSpace.compl_polyhedralProduct`,
  `TopologicalSpace.compl_complementPolyhedralProduct`,
  `TopologicalSpace.disjoint_polyhedralProduct_complementPolyhedralProduct`,
  `TopologicalSpace.polyhedralProduct_union_complementPolyhedralProduct`.
- Proposition `\label{prop:polyhedral_support_and_monotonicity}`:
  `TopologicalSpace.polyhedralSupport_compl`, `TopologicalSpace.polyhedralSupport_univ`,
  `TopologicalSpace.polyhedralSupport_empty`, `TopologicalSpace.polyhedralSupport_anti`,
  `TopologicalSpace.mem_polyhedralFace_iff_support_subset`,
  `TopologicalSpace.polyhedralFace_empty`, `TopologicalSpace.polyhedralFace_univ`,
  `TopologicalSpace.polyhedralFace_mono_set`, `TopologicalSpace.polyhedralFace_mono_pair`,
  `TopologicalSpace.polyhedralFace_inter`, `TopologicalSpace.mem_polyhedralProduct_iff`,
  `TopologicalSpace.mem_complementPolyhedralProduct_iff`,
  `TopologicalSpace.mem_complementPolyhedralProduct_iff_forall`,
  `TopologicalSpace.polyhedralProduct_bot`, `TopologicalSpace.complementPolyhedralProduct_bot`,
  `TopologicalSpace.polyhedralProduct_top`, `TopologicalSpace.complementPolyhedralProduct_top`,
  `TopologicalSpace.polyhedralProduct_iic`, `TopologicalSpace.polyhedralProduct_iic_empty`,
  `TopologicalSpace.complementPolyhedralProduct_iic_empty`,
  `TopologicalSpace.polyhedralProduct_mono_ideal`,
  `TopologicalSpace.complementPolyhedralProduct_anti_ideal`,
  `TopologicalSpace.polyhedralProduct_mono_pair`,
  `TopologicalSpace.complementPolyhedralProduct_anti_pair`,
  `TopologicalSpace.polyhedralProduct_sup`, `TopologicalSpace.polyhedralProduct_inf`,
  `TopologicalSpace.complementPolyhedralProduct_sup`,
  `TopologicalSpace.complementPolyhedralProduct_inf`,
  `TopologicalSpace.polyhedralProduct_iSup`, `TopologicalSpace.polyhedralProduct_iInf`,
  `TopologicalSpace.complementPolyhedralProduct_iSup`,
  `TopologicalSpace.complementPolyhedralProduct_iInf`,
  `TopologicalSpace.polyhedralProduct_univ_pair`,
  `TopologicalSpace.complementPolyhedralProduct_univ_pair`.
- Subsection `\label{subsec:topology_and_functoriality}` and Proposition
  `\label{prop:point_set_topology}`:
  `TopologicalSpace.isClosed_polyhedralFace`, `TopologicalSpace.isOpen_polyhedralFace`,
  `TopologicalSpace.isCompact_polyhedralFace_of_isCompact_univ`,
  `TopologicalSpace.isCompact_polyhedralFace`, `TopologicalSpace.closure_polyhedralFace`,
  `TopologicalSpace.dense_polyhedralFace`,
  `TopologicalSpace.isClosed_polyhedralProduct_of_finite`,
  `TopologicalSpace.isOpen_complementPolyhedralProduct_of_finite`,
  `TopologicalSpace.isClosed_polyhedralProduct`,
  `TopologicalSpace.isOpen_complementPolyhedralProduct`,
  `TopologicalSpace.isOpen_polyhedralProduct`,
  `TopologicalSpace.isClosed_complementPolyhedralProduct`,
  `TopologicalSpace.isCompact_polyhedralProduct_of_finite`,
  `TopologicalSpace.isCompact_polyhedralProduct`,
  `TopologicalSpace.closure_polyhedralProduct_of_finite`,
  `TopologicalSpace.closure_polyhedralProduct`,
  `TopologicalSpace.dense_polyhedralProduct_of_ne_bot`,
  `TopologicalSpace.dense_complementPolyhedralProduct_of_ne_top`.
- Proposition `\label{prop:concrete_witnesses}`:
  `TopologicalSpace.simplexOneBoundary`, `TopologicalSpace.simplexOneBoundary_def`,
  `TopologicalSpace.mem_simplexOneBoundary_iff`, `TopologicalSpace.simplexOneBoundary_ne_bot`,
  `TopologicalSpace.simplexOneBoundary_ne_top`,
  `TopologicalSpace.polyhedralProduct_zeroSingleton_simplexOneBoundary_eq`,
  `TopologicalSpace.complementPolyhedralProduct_zeroSingleton_simplexOneBoundary_eq`,
  `TopologicalSpace.mem_polyhedralProduct_zeroSingleton_simplexOneBoundary`,
  `TopologicalSpace.mem_complementPolyhedralProduct_zeroSingleton_simplexOneBoundary`,
  `TopologicalSpace.notMem_polyhedralProduct_zeroSingleton_simplexOneBoundary`,
  `TopologicalSpace.isClosed_polyhedralProduct_zeroSingleton_simplexOneBoundary`,
  `TopologicalSpace.isOpen_complementPolyhedralProduct_zeroSingleton_simplexOneBoundary`,
  `TopologicalSpace.dense_complementPolyhedralProduct_zeroSingleton_simplexOneBoundary`,
  `TopologicalSpace.unitIntervalBoundary`, `TopologicalSpace.unitIntervalBoundary_def`,
  `TopologicalSpace.mem_unitIntervalBoundary_iff`,
  `TopologicalSpace.isClosed_unitIntervalBoundary`,
  `TopologicalSpace.isCompact_unitIntervalBoundary`,
  `TopologicalSpace.dense_compl_unitIntervalBoundary`,
  `TopologicalSpace.realMomentAngleSquare`, `TopologicalSpace.realMomentAngleSquare_def`,
  `TopologicalSpace.mem_realMomentAngleSquare_iff`,
  `TopologicalSpace.mem_complement_realMomentAngleSquare_iff`,
  `TopologicalSpace.mem_realMomentAngleSquare_edgePoint`,
  `TopologicalSpace.mem_complement_realMomentAngleSquare_origin`,
  `TopologicalSpace.notMem_realMomentAngleSquare_origin`,
  `TopologicalSpace.isClosed_realMomentAngleSquare`,
  `TopologicalSpace.isCompact_realMomentAngleSquare`,
  `TopologicalSpace.isOpen_complement_realMomentAngleSquare`,
  `TopologicalSpace.dense_complement_realMomentAngleSquare`.
-/

@[expose] public section

namespace TopologicalSpace

/-! ### Set-theoretic definitions, coordinate support, and complete-lattice laws -/

section SetTheory

variable {ι : Type*} {X : ι → Type*}

/-- The *outside-$A$ coordinate support* $\{i \in \iota \mid x_i \notin A_i\}$ of a tuple
$x \in \prod_{i \in \iota} X_i$ with respect to subsets $A_i \subseteq X_i$. -/
def polyhedralSupport (A : ∀ i, Set (X i)) (x : ∀ i, X i) : Set ι := {i : ι | x i ∉ A i}

/-- Definitional unfolding of `TopologicalSpace.polyhedralSupport`. -/
lemma polyhedralSupport_def (A : ∀ i, Set (X i)) (x : ∀ i, X i) :
    polyhedralSupport A x = {i : ι | x i ∉ A i} := rfl

/-- An index $i$ belongs to `polyhedralSupport A x` if and only if $x_i \notin A_i$. -/
@[simp, grind =]
lemma mem_polyhedralSupport_iff {A : ∀ i, Set (X i)} {x : ∀ i, X i} {i : ι} :
    i ∈ polyhedralSupport A x ↔ x i ∉ A i := Iff.rfl

/-- An index $i$ does not belong to `polyhedralSupport A x` if and only if $x_i \in A_i$. -/
lemma notMem_polyhedralSupport_iff {A : ∀ i, Set (X i)} {x : ∀ i, X i} {i : ι} :
    i ∉ polyhedralSupport A x ↔ x i ∈ A i := not_not

/-- Replacing each $A_i$ by $A_i^c$ complements the outside-$A$ support of every tuple. -/
@[simp]
theorem polyhedralSupport_compl (A : ∀ i, Set (X i)) (x : ∀ i, X i) :
    polyhedralSupport (fun i ↦ (A i)ᶜ) x = (polyhedralSupport A x)ᶜ := by ext i; simp

/-- When $A_i = X_i$ for every $i \in \iota$, the outside-$A$ support of any tuple is empty. -/
@[simp]
theorem polyhedralSupport_univ (X : ι → Type*) (x : ∀ i, X i) :
    polyhedralSupport (fun i ↦ (Set.univ : Set (X i))) x = ∅ := by ext i; simp

/-- When $A_i = \emptyset$ for every $i \in \iota$, the outside-$A$ support of any tuple is
$\iota$. -/
@[simp]
theorem polyhedralSupport_empty (X : ι → Type*) (x : ∀ i, X i) :
    polyhedralSupport (fun i ↦ (∅ : Set (X i))) x = Set.univ := by ext i; simp

/-- Coordinatewise inclusion $A_i \subseteq B_i$ reverses inclusion of outside-$A$ supports. -/
theorem polyhedralSupport_anti {A B : ∀ i, Set (X i)} (hAB : ∀ i, A i ⊆ B i) (x : ∀ i, X i) :
    polyhedralSupport B x ⊆ polyhedralSupport A x :=
  fun i hi hxA ↦ hi (hAB i hxA)

/-- The *elementary face block* $\{x \in \prod_{i \in \iota} X_i \mid \forall i \notin S,\,
x_i \in A_i\}$ associated to subsets $A_i \subseteq X_i$ and $S \subseteq \iota$. -/
def polyhedralFace (A : ∀ i, Set (X i)) (S : Set ι) : Set (∀ i, X i) :=
  {x : ∀ i, X i | ∀ i, i ∉ S → x i ∈ A i}

/-- Definitional unfolding of `TopologicalSpace.polyhedralFace`. -/
lemma polyhedralFace_def (A : ∀ i, Set (X i)) (S : Set ι) :
    polyhedralFace A S = {x : ∀ i, X i | ∀ i, i ∉ S → x i ∈ A i} := rfl

/-- A tuple $x$ belongs to `polyhedralFace A S` iff $x_i \in A_i$ for every $i \notin S$. -/
@[simp, grind =]
lemma mem_polyhedralFace_iff {A : ∀ i, Set (X i)} {S : Set ι} {x : ∀ i, X i} :
    x ∈ polyhedralFace A S ↔ ∀ i, i ∉ S → x i ∈ A i := Iff.rfl

/-- A tuple $x$ belongs to `polyhedralFace A S` iff its outside-$A$ support is contained in $S$. -/
theorem mem_polyhedralFace_iff_support_subset {A : ∀ i, Set (X i)} {S : Set ι} {x : ∀ i, X i} :
    x ∈ polyhedralFace A S ↔ polyhedralSupport A x ⊆ S :=
  ⟨fun h _ hi ↦ by_contra fun hiS ↦ hi (h _ hiS),
   fun h _ hiS ↦ by_contra fun hiA ↦ hiS (h hiA)⟩

/-- Identification of `polyhedralFace A S` with the coordinate cylinder `Set.pi Sᶜ A`. -/
theorem polyhedralFace_eq_pi (A : ∀ i, Set (X i)) (S : Set ι) :
    polyhedralFace A S = Set.pi Sᶜ A := by ext x; simp [Set.mem_pi]

/-- At $S = \emptyset$, the elementary face block is $\prod_{i \in \iota} A_i$. -/
@[simp]
theorem polyhedralFace_empty (A : ∀ i, Set (X i)) :
    polyhedralFace A ∅ = Set.pi Set.univ A := by rw [polyhedralFace_eq_pi, Set.compl_empty]

/-- At $S = \iota$, the elementary face block is the ambient product $\prod_{i \in \iota} X_i$. -/
@[simp]
theorem polyhedralFace_univ (A : ∀ i, Set (X i)) :
    polyhedralFace A Set.univ = Set.univ := by
  rw [polyhedralFace_eq_pi, Set.compl_univ, Set.empty_pi]

/-- Monotonicity of `polyhedralFace A S` in $S \subseteq T$. -/
theorem polyhedralFace_mono_set {A : ∀ i, Set (X i)} {S T : Set ι} (hST : S ⊆ T) :
    polyhedralFace A S ⊆ polyhedralFace A T :=
  fun _ hx i hiT ↦ hx i fun hiS ↦ hiT (hST hiS)

/-- Coordinatewise monotonicity of `polyhedralFace A S` in $A_i \subseteq B_i$. -/
theorem polyhedralFace_mono_pair {A B : ∀ i, Set (X i)} (hAB : ∀ i, A i ⊆ B i) (S : Set ι) :
    polyhedralFace A S ⊆ polyhedralFace B S :=
  fun _ hx i hiS ↦ hAB i (hx i hiS)

/-- Elementary face blocks preserve binary intersections of index sets. -/
@[simp]
theorem polyhedralFace_inter (A : ∀ i, Set (X i)) (S T : Set ι) :
    polyhedralFace A (S ∩ T) = polyhedralFace A S ∩ polyhedralFace A T := by
  ext x
  simp only [Set.mem_inter_iff, mem_polyhedralFace_iff_support_subset, Set.subset_inter_iff]

/-- The *polyhedral product* $(\underline{X}, \underline{A})^F =
\bigcup_{S \in F} \mathrm{polyhedralFace}\,A\,S$ over $F \in \mathrm{LowerSet}(\mathcal{P}(\iota))$.
-/
def polyhedralProduct (A : ∀ i, Set (X i)) (F : LowerSet (Set ι)) : Set (∀ i, X i) :=
  ⋃ S ∈ F, polyhedralFace A S

/-- Definitional unfolding of `TopologicalSpace.polyhedralProduct`. -/
lemma polyhedralProduct_def (A : ∀ i, Set (X i)) (F : LowerSet (Set ι)) :
    polyhedralProduct A F = ⋃ S ∈ F, polyhedralFace A S := rfl

/-- Existential membership characterization of `polyhedralProduct A F` via faces $S \in F$. -/
theorem mem_polyhedralProduct_iff_exists {A : ∀ i, Set (X i)} {F : LowerSet (Set ι)}
    {x : ∀ i, X i} :
    x ∈ polyhedralProduct A F ↔ ∃ S ∈ F, x ∈ polyhedralFace A S := by
  simp [polyhedralProduct]

/-- Support characterization: $x \in \mathrm{polyhedralProduct}\,A\,F$ iff
$\mathrm{polyhedralSupport}\,A\,x \in F$. -/
@[simp, grind =]
theorem mem_polyhedralProduct_iff {A : ∀ i, Set (X i)} {F : LowerSet (Set ι)} {x : ∀ i, X i} :
    x ∈ polyhedralProduct A F ↔ polyhedralSupport A x ∈ F := by
  simp only [polyhedralProduct, Set.mem_iUnion, mem_polyhedralFace_iff_support_subset]
  exact ⟨fun ⟨S, hSF, hxS⟩ ↦ F.lower hxS hSF, fun hxF ↦ ⟨_, hxF, Set.Subset.rfl⟩⟩

/-- The *complement polyhedral product* $\prod_{i \in \iota} X_i \setminus
(\underline{X}, \underline{A})^F$ over $F \in \mathrm{LowerSet}(\mathcal{P}(\iota))$. -/
def complementPolyhedralProduct (A : ∀ i, Set (X i)) (F : LowerSet (Set ι)) : Set (∀ i, X i) :=
  (polyhedralProduct A F)ᶜ

/-- Definitional unfolding of `TopologicalSpace.complementPolyhedralProduct`. -/
lemma complementPolyhedralProduct_def (A : ∀ i, Set (X i)) (F : LowerSet (Set ι)) :
    complementPolyhedralProduct A F = (polyhedralProduct A F)ᶜ := rfl

/-- The set-theoretic complement of `polyhedralProduct A F` is `complementPolyhedralProduct A F`. -/
@[simp]
theorem compl_polyhedralProduct (A : ∀ i, Set (X i)) (F : LowerSet (Set ι)) :
    (polyhedralProduct A F)ᶜ = complementPolyhedralProduct A F := rfl

/-- The set-theoretic complement of `complementPolyhedralProduct A F` is `polyhedralProduct A F`. -/
@[simp]
theorem compl_complementPolyhedralProduct (A : ∀ i, Set (X i)) (F : LowerSet (Set ι)) :
    (complementPolyhedralProduct A F)ᶜ = polyhedralProduct A F := compl_compl _

/-- Support characterization: $x \in \mathrm{complementPolyhedralProduct}\,A\,F$ iff
$\mathrm{polyhedralSupport}\,A\,x \notin F$. -/
@[simp, grind =]
theorem mem_complementPolyhedralProduct_iff {A : ∀ i, Set (X i)} {F : LowerSet (Set ι)}
    {x : ∀ i, X i} :
    x ∈ complementPolyhedralProduct A F ↔ polyhedralSupport A x ∉ F := by
  rw [complementPolyhedralProduct_def, Set.mem_compl_iff, mem_polyhedralProduct_iff]

/-- Quantifier characterization: $x \in \mathrm{complementPolyhedralProduct}\,A\,F$ iff for every
$S \in F$ there exists $i \notin S$ with $x_i \notin A_i$. -/
theorem mem_complementPolyhedralProduct_iff_forall {A : ∀ i, Set (X i)} {F : LowerSet (Set ι)}
    {x : ∀ i, X i} :
    x ∈ complementPolyhedralProduct A F ↔ ∀ S ∈ F, ∃ i ∉ S, x i ∉ A i := by
  rw [complementPolyhedralProduct_def, Set.mem_compl_iff, mem_polyhedralProduct_iff_exists]
  simp only [mem_polyhedralFace_iff]
  push Not
  rfl

/-- `polyhedralProduct A F` and `complementPolyhedralProduct A F` are disjoint. -/
theorem disjoint_polyhedralProduct_complementPolyhedralProduct (A : ∀ i, Set (X i))
    (F : LowerSet (Set ι)) :
    Disjoint (polyhedralProduct A F) (complementPolyhedralProduct A F) := disjoint_compl_right

/-- `polyhedralProduct A F` and `complementPolyhedralProduct A F` partition $\prod_{i \in \iota}
X_i$. -/
@[simp]
theorem polyhedralProduct_union_complementPolyhedralProduct (A : ∀ i, Set (X i))
    (F : LowerSet (Set ι)) :
    polyhedralProduct A F ∪ complementPolyhedralProduct A F = Set.univ := Set.union_compl_self _

private lemma empty_mem_iff_ne_bot {F : LowerSet (Set ι)} : (∅ : Set ι) ∈ F ↔ F ≠ ⊥ := by
  refine ⟨fun h hbot ↦ by simp [hbot] at h, fun h ↦ ?_⟩
  obtain ⟨S, hSF⟩ := LowerSet.coe_nonempty.mpr h
  exact F.lower (Set.empty_subset S) hSF

private lemma univ_mem_iff_eq_top {F : LowerSet (Set ι)} : (Set.univ : Set ι) ∈ F ↔ F = ⊤ := by
  refine ⟨fun h ↦ LowerSet.ext (Set.eq_univ_of_forall fun S ↦ F.lower (Set.subset_univ S) h), ?_⟩
  rintro rfl
  exact LowerSet.mem_top

/-- Over the empty lower set $\bot$, the polyhedral product is empty. -/
@[simp]
theorem polyhedralProduct_bot (A : ∀ i, Set (X i)) : polyhedralProduct A ⊥ = ∅ := by ext x; simp

/-- Over the empty lower set $\bot$, the complement polyhedral product is `Set.univ`. -/
@[simp]
theorem complementPolyhedralProduct_bot (A : ∀ i, Set (X i)) :
    complementPolyhedralProduct A ⊥ = Set.univ := by
  rw [← compl_polyhedralProduct, polyhedralProduct_bot, Set.compl_empty]

/-- Over the full lower set $\top$, the polyhedral product is `Set.univ`. -/
@[simp]
theorem polyhedralProduct_top (A : ∀ i, Set (X i)) : polyhedralProduct A ⊤ = Set.univ := by
  ext x; simp

/-- Over the full lower set $\top$, the complement polyhedral product is empty. -/
@[simp]
theorem complementPolyhedralProduct_top (A : ∀ i, Set (X i)) :
    complementPolyhedralProduct A ⊤ = ∅ := by
  rw [← compl_polyhedralProduct, polyhedralProduct_top, Set.compl_univ]

/-- Over `LowerSet.Iic S`, the polyhedral product equals `polyhedralFace A S`. -/
@[simp]
theorem polyhedralProduct_iic (A : ∀ i, Set (X i)) (S : Set ι) :
    polyhedralProduct A (LowerSet.Iic S) = polyhedralFace A S := by
  ext x
  rw [mem_polyhedralProduct_iff, LowerSet.mem_Iic_iff, mem_polyhedralFace_iff_support_subset]

/-- Over `LowerSet.Iic ∅`, the polyhedral product is $\prod_{i \in \iota} A_i$. -/
theorem polyhedralProduct_iic_empty (A : ∀ i, Set (X i)) :
    polyhedralProduct A (LowerSet.Iic ∅) = Set.pi Set.univ A := by
  rw [polyhedralProduct_iic, polyhedralFace_empty]

/-- Over `LowerSet.Iic ∅`, the complement polyhedral product is $(\prod_{i \in \iota} A_i)^c$. -/
@[simp]
theorem complementPolyhedralProduct_iic_empty (A : ∀ i, Set (X i)) :
    complementPolyhedralProduct A (LowerSet.Iic ∅) = (Set.pi Set.univ A)ᶜ := by
  rw [← compl_polyhedralProduct, polyhedralProduct_iic_empty]

/-- Inclusion of lower sets $F \le G$ induces inclusion of polyhedral products. -/
theorem polyhedralProduct_mono_ideal {A : ∀ i, Set (X i)} {F G : LowerSet (Set ι)} (hFG : F ≤ G) :
    polyhedralProduct A F ⊆ polyhedralProduct A G :=
  fun _ hx ↦ mem_polyhedralProduct_iff.mpr (hFG (mem_polyhedralProduct_iff.mp hx))

/-- Inclusion of lower sets $F \le G$ reverses inclusion of complement polyhedral products. -/
theorem complementPolyhedralProduct_anti_ideal {A : ∀ i, Set (X i)} {F G : LowerSet (Set ι)}
    (hFG : F ≤ G) :
    complementPolyhedralProduct A G ⊆ complementPolyhedralProduct A F :=
  Set.compl_subset_compl.mpr (polyhedralProduct_mono_ideal hFG)

/-- Coordinatewise inclusion $A_i \subseteq B_i$ induces inclusion of polyhedral products. -/
theorem polyhedralProduct_mono_pair {A B : ∀ i, Set (X i)} (hAB : ∀ i, A i ⊆ B i)
    (F : LowerSet (Set ι)) :
    polyhedralProduct A F ⊆ polyhedralProduct B F :=
  fun x hx ↦ mem_polyhedralProduct_iff.mpr
    (F.lower (polyhedralSupport_anti hAB x) (mem_polyhedralProduct_iff.mp hx))

/-- Coordinatewise inclusion $A_i \subseteq B_i$ reverses inclusion of complement polyhedral
products. -/
theorem complementPolyhedralProduct_anti_pair {A B : ∀ i, Set (X i)} (hAB : ∀ i, A i ⊆ B i)
    (F : LowerSet (Set ι)) :
    complementPolyhedralProduct B F ⊆ complementPolyhedralProduct A F :=
  Set.compl_subset_compl.mpr (polyhedralProduct_mono_pair hAB F)

/-- Polyhedral products preserve binary joins of lower sets. -/
@[simp]
theorem polyhedralProduct_sup (A : ∀ i, Set (X i)) (F G : LowerSet (Set ι)) :
    polyhedralProduct A (F ⊔ G) = polyhedralProduct A F ∪ polyhedralProduct A G := by ext x; simp

/-- Polyhedral products preserve binary meets of lower sets. -/
@[simp]
theorem polyhedralProduct_inf (A : ∀ i, Set (X i)) (F G : LowerSet (Set ι)) :
    polyhedralProduct A (F ⊓ G) = polyhedralProduct A F ∩ polyhedralProduct A G := by ext x; simp

/-- Complement polyhedral products convert binary joins of lower sets into intersections. -/
@[simp]
theorem complementPolyhedralProduct_sup (A : ∀ i, Set (X i)) (F G : LowerSet (Set ι)) :
    complementPolyhedralProduct A (F ⊔ G) =
      complementPolyhedralProduct A F ∩ complementPolyhedralProduct A G := by
  rw [← compl_polyhedralProduct, polyhedralProduct_sup, Set.compl_union, compl_polyhedralProduct,
    compl_polyhedralProduct]

/-- Complement polyhedral products convert binary meets of lower sets into unions. -/
@[simp]
theorem complementPolyhedralProduct_inf (A : ∀ i, Set (X i)) (F G : LowerSet (Set ι)) :
    complementPolyhedralProduct A (F ⊓ G) =
      complementPolyhedralProduct A F ∪ complementPolyhedralProduct A G := by
  rw [← compl_polyhedralProduct, polyhedralProduct_inf, Set.compl_inter, compl_polyhedralProduct,
    compl_polyhedralProduct]

/-- Polyhedral products preserve arbitrary suprema of lower sets. -/
@[simp]
theorem polyhedralProduct_iSup {κ : Sort*} (A : ∀ i, Set (X i)) (F : κ → LowerSet (Set ι)) :
    polyhedralProduct A (⨆ k, F k) = ⋃ k, polyhedralProduct A (F k) := by ext x; simp

/-- Polyhedral products preserve arbitrary infima of lower sets. -/
@[simp]
theorem polyhedralProduct_iInf {κ : Sort*} (A : ∀ i, Set (X i)) (F : κ → LowerSet (Set ι)) :
    polyhedralProduct A (⨅ k, F k) = ⋂ k, polyhedralProduct A (F k) := by ext x; simp

/-- Complement polyhedral products convert arbitrary suprema of lower sets into intersections. -/
@[simp]
theorem complementPolyhedralProduct_iSup {κ : Sort*} (A : ∀ i, Set (X i))
    (F : κ → LowerSet (Set ι)) :
    complementPolyhedralProduct A (⨆ k, F k) = ⋂ k, complementPolyhedralProduct A (F k) := by
  rw [← compl_polyhedralProduct, polyhedralProduct_iSup, Set.compl_iUnion]; rfl

/-- Complement polyhedral products convert arbitrary infima of lower sets into unions. -/
@[simp]
theorem complementPolyhedralProduct_iInf {κ : Sort*} (A : ∀ i, Set (X i))
    (F : κ → LowerSet (Set ι)) :
    complementPolyhedralProduct A (⨅ k, F k) = ⋃ k, complementPolyhedralProduct A (F k) := by
  rw [← compl_polyhedralProduct, polyhedralProduct_iInf, Set.compl_iInter]; rfl

/-- For $F \neq \bot$, the polyhedral product of the trivial family $A_i = X_i$ is `Set.univ`. -/
theorem polyhedralProduct_univ_pair (X : ι → Type*) {F : LowerSet (Set ι)} (hF : F ≠ ⊥) :
    polyhedralProduct (fun i ↦ (Set.univ : Set (X i))) F = Set.univ := by
  have h_empty : (∅ : Set ι) ∈ F := empty_mem_iff_ne_bot.mpr hF
  ext x; simp [h_empty]

/-- For $F \neq \bot$, the complement polyhedral product of $A_i = X_i$ is empty. -/
theorem complementPolyhedralProduct_univ_pair (X : ι → Type*) {F : LowerSet (Set ι)} (hF : F ≠ ⊥) :
    complementPolyhedralProduct (fun i ↦ (Set.univ : Set (X i))) F = ∅ := by
  rw [← compl_polyhedralProduct, polyhedralProduct_univ_pair X hF, Set.compl_univ]

end SetTheory

/-! ### Point-set topology in Tychonoff product spaces -/

section PointSetTopology

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

/-- `polyhedralFace A S` is closed whenever $A_i$ is closed in $X_i$ for every $i \notin S$. -/
theorem isClosed_polyhedralFace {A : ∀ i, Set (X i)} {S : Set ι}
    (hA : ∀ i, i ∉ S → IsClosed (A i)) :
    IsClosed (polyhedralFace A S) := by
  rw [polyhedralFace_eq_pi]; exact isClosed_set_pi hA

/-- `polyhedralFace A S` is open whenever $S^c$ is finite and $A_i$ is open for $i \notin S$. -/
theorem isOpen_polyhedralFace {A : ∀ i, Set (X i)} {S : Set ι} (hS : Sᶜ.Finite)
    (hA : ∀ i, i ∉ S → IsOpen (A i)) :
    IsOpen (polyhedralFace A S) := by
  rw [polyhedralFace_eq_pi]; exact isOpen_set_pi hS hA

/-- Tychonoff compactness of `polyhedralFace A S` when $X_i$ is compact for every $i \in S$ and
$A_i$ is compact for every $i \notin S$. -/
theorem isCompact_polyhedralFace_of_isCompact_univ {A : ∀ i, Set (X i)} {S : Set ι}
    (hX : ∀ i ∈ S, IsCompact (Set.univ : Set (X i))) (hA : ∀ i, i ∉ S → IsCompact (A i)) :
    IsCompact (polyhedralFace A S) := by
  classical
  have h_eq : polyhedralFace A S =
      {x : ∀ i, X i | ∀ i, x i ∈ if i ∈ S then Set.univ else A i} := by
    ext x
    simp only [mem_polyhedralFace_iff, Set.mem_ofPred_eq]
    refine ⟨fun hx i ↦ ?_, fun hx i hiS ↦ ?_⟩
    · by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi, hx i hi]
    · simpa [hiS] using hx i
  rw [h_eq]
  refine isCompact_pi_infinite fun i ↦ ?_
  by_cases hi : i ∈ S
  · simpa [hi] using hX i hi
  · simpa [hi] using hA i hi

/-- Tychonoff compactness of `polyhedralFace A S` in a product of compact spaces when $A_i$ is
compact for every $i \notin S$. -/
theorem isCompact_polyhedralFace [∀ i, CompactSpace (X i)] {A : ∀ i, Set (X i)} {S : Set ι}
    (hA : ∀ i, i ∉ S → IsCompact (A i)) :
    IsCompact (polyhedralFace A S) :=
  isCompact_polyhedralFace_of_isCompact_univ (fun _ _ ↦ isCompact_univ) hA

/-- Closure commutes with forming an elementary face block. -/
theorem closure_polyhedralFace (A : ∀ i, Set (X i)) (S : Set ι) :
    closure (polyhedralFace A S) = polyhedralFace (fun i ↦ closure (A i)) S := by
  rw [polyhedralFace_eq_pi, closure_pi_set, ← polyhedralFace_eq_pi]

/-- `polyhedralFace A S` is dense in $\prod_{i \in \iota} X_i$ whenever $A_i$ is dense for every
$i \notin S$. -/
theorem dense_polyhedralFace {A : ∀ i, Set (X i)} {S : Set ι} (hA : ∀ i, i ∉ S → Dense (A i)) :
    Dense (polyhedralFace A S) := by
  rw [polyhedralFace_eq_pi]; exact dense_pi Sᶜ hA

/-- If every $A_i$ is closed and $F$ is finite, `polyhedralProduct A F` is closed. -/
theorem isClosed_polyhedralProduct_of_finite {A : ∀ i, Set (X i)} {F : LowerSet (Set ι)}
    (hA : ∀ i, IsClosed (A i)) (hF : (F : Set (Set ι)).Finite) :
    IsClosed (polyhedralProduct A F) :=
  hF.isClosed_biUnion fun _ _ ↦ isClosed_polyhedralFace fun i _ ↦ hA i

/-- If every $A_i$ is closed and $F$ is finite, `complementPolyhedralProduct A F` is open. -/
theorem isOpen_complementPolyhedralProduct_of_finite {A : ∀ i, Set (X i)} {F : LowerSet (Set ι)}
    (hA : ∀ i, IsClosed (A i)) (hF : (F : Set (Set ι)).Finite) :
    IsOpen (complementPolyhedralProduct A F) :=
  (isClosed_polyhedralProduct_of_finite hA hF).isOpen_compl

/-- Over a finite index type $\iota$, closedness of every $A_i$ implies closedness of
`polyhedralProduct A F`. -/
theorem isClosed_polyhedralProduct [Finite ι] {A : ∀ i, Set (X i)} (hA : ∀ i, IsClosed (A i))
    (F : LowerSet (Set ι)) :
    IsClosed (polyhedralProduct A F) :=
  isClosed_polyhedralProduct_of_finite hA (F : Set (Set ι)).toFinite

/-- Over a finite index type $\iota$, closedness of every $A_i$ implies openness of
`complementPolyhedralProduct A F`. -/
theorem isOpen_complementPolyhedralProduct [Finite ι] {A : ∀ i, Set (X i)}
    (hA : ∀ i, IsClosed (A i)) (F : LowerSet (Set ι)) :
    IsOpen (complementPolyhedralProduct A F) :=
  (isClosed_polyhedralProduct hA F).isOpen_compl

/-- Over a finite index type $\iota$, openness of every $A_i$ implies openness of
`polyhedralProduct A F`. -/
theorem isOpen_polyhedralProduct [Finite ι] {A : ∀ i, Set (X i)} (hA : ∀ i, IsOpen (A i))
    (F : LowerSet (Set ι)) :
    IsOpen (polyhedralProduct A F) :=
  isOpen_biUnion fun S _ ↦ isOpen_polyhedralFace Sᶜ.toFinite fun i _ ↦ hA i

/-- Over a finite index type $\iota$, openness of every $A_i$ implies closedness of
`complementPolyhedralProduct A F`. -/
theorem isClosed_complementPolyhedralProduct [Finite ι] {A : ∀ i, Set (X i)}
    (hA : ∀ i, IsOpen (A i)) (F : LowerSet (Set ι)) :
    IsClosed (complementPolyhedralProduct A F) :=
  isClosed_compl_iff.mpr (isOpen_polyhedralProduct hA F)

/-- In a product of compact spaces, compactness of every $A_i$ and finiteness of $F$ imply
compactness of `polyhedralProduct A F`. -/
theorem isCompact_polyhedralProduct_of_finite [∀ i, CompactSpace (X i)] {A : ∀ i, Set (X i)}
    {F : LowerSet (Set ι)} (hA : ∀ i, IsCompact (A i)) (hF : (F : Set (Set ι)).Finite) :
    IsCompact (polyhedralProduct A F) :=
  hF.isCompact_biUnion fun _ _ ↦ isCompact_polyhedralFace fun i _ ↦ hA i

/-- Over a finite index type $\iota$ of compact spaces, compactness of every $A_i$ implies
compactness of `polyhedralProduct A F`. -/
theorem isCompact_polyhedralProduct [Finite ι] [∀ i, CompactSpace (X i)] {A : ∀ i, Set (X i)}
    (hA : ∀ i, IsCompact (A i)) (F : LowerSet (Set ι)) :
    IsCompact (polyhedralProduct A F) :=
  isCompact_polyhedralProduct_of_finite hA (F : Set (Set ι)).toFinite

/-- When $F$ is finite, taking closures commutes with forming the polyhedral product. -/
theorem closure_polyhedralProduct_of_finite (A : ∀ i, Set (X i)) {F : LowerSet (Set ι)}
    (hF : (F : Set (Set ι)).Finite) :
    closure (polyhedralProduct A F) = polyhedralProduct (fun i ↦ closure (A i)) F := by
  have h_coe : polyhedralProduct A F = ⋃ S ∈ (F : Set (Set ι)), polyhedralFace A S := rfl
  rw [h_coe, hF.closure_biUnion]
  simp_rw [closure_polyhedralFace]
  rfl

/-- Over a finite index type $\iota$, taking closures commutes with forming the polyhedral product.
-/
theorem closure_polyhedralProduct [Finite ι] (A : ∀ i, Set (X i)) (F : LowerSet (Set ι)) :
    closure (polyhedralProduct A F) = polyhedralProduct (fun i ↦ closure (A i)) F :=
  closure_polyhedralProduct_of_finite A (F : Set (Set ι)).toFinite

/-- If every $A_i$ is dense in $X_i$ and $F \neq \bot$, `polyhedralProduct A F` is dense in
$\prod_{i \in \iota} X_i$. -/
theorem dense_polyhedralProduct_of_ne_bot {A : ∀ i, Set (X i)} {F : LowerSet (Set ι)}
    (hA : ∀ i, Dense (A i)) (hF : F ≠ ⊥) :
    Dense (polyhedralProduct A F) := by
  have h_empty : (∅ : Set ι) ∈ F := empty_mem_iff_ne_bot.mpr hF
  refine (dense_polyhedralFace (S := ∅) fun i _ ↦ hA i).mono ?_
  exact fun x hx ↦ mem_polyhedralProduct_iff_exists.mpr ⟨∅, h_empty, hx⟩

/-- If every $A_i^c$ is dense in $X_i$ and $F \neq \top$, `complementPolyhedralProduct A F` is
dense in $\prod_{i \in \iota} X_i$. -/
theorem dense_complementPolyhedralProduct_of_ne_top {A : ∀ i, Set (X i)} {F : LowerSet (Set ι)}
    (hA : ∀ i, Dense (A i)ᶜ) (hF : F ≠ ⊤) :
    Dense (complementPolyhedralProduct A F) := by
  have h_univ : (Set.univ : Set ι) ∉ F := univ_mem_iff_eq_top.not.mpr hF
  refine (dense_pi Set.univ fun i _ ↦ hA i).mono fun x hx ↦ ?_
  rw [mem_complementPolyhedralProduct_iff]
  have h_supp : polyhedralSupport A x = Set.univ :=
    Set.eq_univ_of_forall fun i ↦ hx i (Set.mem_univ i)
  rwa [h_supp]

end PointSetTopology

/-! ### Concrete nontrivial witnesses on `Fin 2 → ℝ` and the real moment-angle square -/

section ConcreteWitnesses

/-- The lower set $\partial \Delta^1 = \mathrm{Iic}(\{0\}) \sqcup \mathrm{Iic}(\{1\})$ of proper
faces of the $1$-simplex on `Fin 2`. -/
def simplexOneBoundary : LowerSet (Set (Fin 2)) :=
  LowerSet.Iic ({0} : Set (Fin 2)) ⊔ LowerSet.Iic ({1} : Set (Fin 2))

/-- Definitional unfolding of `TopologicalSpace.simplexOneBoundary`. -/
lemma simplexOneBoundary_def :
    simplexOneBoundary = LowerSet.Iic ({0} : Set (Fin 2)) ⊔ LowerSet.Iic ({1} : Set (Fin 2)) := rfl

/-- Membership in `simplexOneBoundary` holds iff $S \subseteq \{0\}$ or $S \subseteq \{1\}$. -/
@[simp, grind =]
lemma mem_simplexOneBoundary_iff {S : Set (Fin 2)} :
    S ∈ simplexOneBoundary ↔ S ⊆ ({0} : Set (Fin 2)) ∨ S ⊆ ({1} : Set (Fin 2)) := Iff.rfl

private lemma mem_simplexOneBoundary_iff_notMem {S : Set (Fin 2)} :
    S ∈ simplexOneBoundary ↔ (1 : Fin 2) ∉ S ∨ (0 : Fin 2) ∉ S := by
  rw [mem_simplexOneBoundary_iff, Set.subset_singleton_iff, Set.subset_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro (h0 | h1)
    · exact Or.inl fun h1S ↦ absurd (h0 1 h1S) (by decide)
    · exact Or.inr fun h0S ↦ absurd (h1 0 h0S) (by decide)
  · rintro (h1 | h0)
    · refine Or.inl fun i hi ↦ ?_
      fin_cases i
      · rfl
      · exact False.elim (h1 hi)
    · refine Or.inr fun i hi ↦ ?_
      fin_cases i
      · exact False.elim (h0 hi)
      · rfl

/-- The lower set `simplexOneBoundary` is nonempty ($\neq \bot$). -/
theorem simplexOneBoundary_ne_bot : simplexOneBoundary ≠ ⊥ := by
  rw [← empty_mem_iff_ne_bot, mem_simplexOneBoundary_iff]
  exact Or.inl (Set.empty_subset _)

/-- The lower set `simplexOneBoundary` omits $\mathrm{Fin}\,2$ ($\neq \top$). -/
theorem simplexOneBoundary_ne_top : simplexOneBoundary ≠ ⊤ := by
  rw [Ne, ← univ_mem_iff_eq_top, mem_simplexOneBoundary_iff_notMem]
  simp

/-- On $\mathrm{Fin}\,2 \to \mathbb{R}$ with $A_i = \{0\}$, the polyhedral product over
`simplexOneBoundary` is the coordinate-axes union $\{x \mid x_0 = 0 \lor x_1 = 0\}$. -/
theorem polyhedralProduct_zeroSingleton_simplexOneBoundary_eq :
    polyhedralProduct (fun _ : Fin 2 ↦ ({0} : Set ℝ)) simplexOneBoundary =
      {x : Fin 2 → ℝ | x 0 = 0 ∨ x 1 = 0} := by
  ext x
  rw [mem_polyhedralProduct_iff, mem_simplexOneBoundary_iff_notMem]
  simp [or_comm]

/-- On $\mathrm{Fin}\,2 \to \mathbb{R}$ with $A_i = \{0\}$, the complement polyhedral product over
`simplexOneBoundary` is the punctured plane $\{x \mid x_0 \neq 0 \land x_1 \neq 0\}$. -/
theorem complementPolyhedralProduct_zeroSingleton_simplexOneBoundary_eq :
    complementPolyhedralProduct (fun _ : Fin 2 ↦ ({0} : Set ℝ)) simplexOneBoundary =
      {x : Fin 2 → ℝ | x 0 ≠ 0 ∧ x 1 ≠ 0} := by
  rw [complementPolyhedralProduct_def, polyhedralProduct_zeroSingleton_simplexOneBoundary_eq]
  ext x; simp [not_or]

/-- Positive membership witness: $(1, 0) \in (\mathbb{R}, \{0\})^{\partial \Delta^1}$. -/
theorem mem_polyhedralProduct_zeroSingleton_simplexOneBoundary :
    (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) ∈
      polyhedralProduct (fun _ : Fin 2 ↦ ({0} : Set ℝ)) simplexOneBoundary := by
  rw [polyhedralProduct_zeroSingleton_simplexOneBoundary_eq, Set.mem_ofPred_eq]
  exact Or.inr rfl

/-- Positive membership witness: $(1, 1)$ belongs to the complement polyhedral product of
$(\mathbb{R}, \{0\})$ over `simplexOneBoundary`. -/
theorem mem_complementPolyhedralProduct_zeroSingleton_simplexOneBoundary :
    (fun _ : Fin 2 ↦ (1 : ℝ)) ∈
      complementPolyhedralProduct (fun _ : Fin 2 ↦ ({0} : Set ℝ)) simplexOneBoundary := by
  rw [complementPolyhedralProduct_zeroSingleton_simplexOneBoundary_eq, Set.mem_ofPred_eq]
  exact ⟨one_ne_zero, one_ne_zero⟩

/-- Negative membership witness: $(1, 1) \notin (\mathbb{R}, \{0\})^{\partial \Delta^1}$. -/
theorem notMem_polyhedralProduct_zeroSingleton_simplexOneBoundary :
    (fun _ : Fin 2 ↦ (1 : ℝ)) ∉
      polyhedralProduct (fun _ : Fin 2 ↦ ({0} : Set ℝ)) simplexOneBoundary := by
  rw [← Set.mem_compl_iff, compl_polyhedralProduct]
  exact mem_complementPolyhedralProduct_zeroSingleton_simplexOneBoundary

/-- The coordinate-axes polyhedral product $(\mathbb{R}, \{0\})^{\partial \Delta^1}$ is closed in
$\mathrm{Fin}\,2 \to \mathbb{R}$. -/
theorem isClosed_polyhedralProduct_zeroSingleton_simplexOneBoundary :
    IsClosed (polyhedralProduct (fun _ : Fin 2 ↦ ({0} : Set ℝ)) simplexOneBoundary) :=
  isClosed_polyhedralProduct (fun _ ↦ isClosed_singleton) simplexOneBoundary

/-- The complement polyhedral product of $(\mathbb{R}, \{0\})$ over `simplexOneBoundary` is open in
$\mathrm{Fin}\,2 \to \mathbb{R}$. -/
theorem isOpen_complementPolyhedralProduct_zeroSingleton_simplexOneBoundary :
    IsOpen (complementPolyhedralProduct (fun _ : Fin 2 ↦ ({0} : Set ℝ)) simplexOneBoundary) :=
  isOpen_complementPolyhedralProduct (fun _ ↦ isClosed_singleton) simplexOneBoundary

/-- The complement polyhedral product of $(\mathbb{R}, \{0\})$ over `simplexOneBoundary` is dense in
$\mathrm{Fin}\,2 \to \mathbb{R}$. -/
theorem dense_complementPolyhedralProduct_zeroSingleton_simplexOneBoundary :
    Dense (complementPolyhedralProduct (fun _ : Fin 2 ↦ ({0} : Set ℝ)) simplexOneBoundary) :=
  dense_complementPolyhedralProduct_of_ne_top (fun _ ↦ dense_compl_singleton 0)
    simplexOneBoundary_ne_top

/-- The two-point boundary $S^0 = \{-1, 1\}$ inside the compact interval $[-1, 1]$. -/
def unitIntervalBoundary : Set (Set.Icc (-1 : ℝ) 1) :=
  {x : Set.Icc (-1 : ℝ) 1 | (x : ℝ) = -1 ∨ (x : ℝ) = 1}

/-- Definitional unfolding of `TopologicalSpace.unitIntervalBoundary`. -/
lemma unitIntervalBoundary_def :
    unitIntervalBoundary = {x : Set.Icc (-1 : ℝ) 1 | (x : ℝ) = -1 ∨ (x : ℝ) = 1} := rfl

/-- Membership characterization of `unitIntervalBoundary` inside $[-1, 1]$. -/
@[simp, grind =]
lemma mem_unitIntervalBoundary_iff {x : Set.Icc (-1 : ℝ) 1} :
    x ∈ unitIntervalBoundary ↔ (x : ℝ) = -1 ∨ (x : ℝ) = 1 := Iff.rfl

/-- `unitIntervalBoundary` is closed in $[-1, 1]$. -/
theorem isClosed_unitIntervalBoundary : IsClosed unitIntervalBoundary :=
  (isClosed_eq continuous_subtype_val continuous_const).union
    (isClosed_eq continuous_subtype_val continuous_const)

/-- `unitIntervalBoundary` is compact in $[-1, 1]$. -/
theorem isCompact_unitIntervalBoundary : IsCompact unitIntervalBoundary :=
  isClosed_unitIntervalBoundary.isCompact

/-- The open interval $(-1, 1) = [-1, 1] \setminus \{-1, 1\}$ is dense in $[-1, 1]$. -/
theorem dense_compl_unitIntervalBoundary : Dense unitIntervalBoundaryᶜ := by
  rw [dense_iff_closure_eq, Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  have h_img : Subtype.val '' unitIntervalBoundaryᶜ = Set.Ioo (-1 : ℝ) 1 := by
    ext t
    simp only [Set.mem_image, Set.mem_compl_iff, mem_unitIntervalBoundary_iff, not_or, Set.mem_Ioo]
    refine ⟨?_, fun ht ↦ ⟨⟨t, Set.Ioo_subset_Icc_self ht⟩, ⟨ht.1.ne', ht.2.ne⟩, rfl⟩⟩
    rintro ⟨⟨y, hy1, hy2⟩, ⟨hne1, hne2⟩, rfl⟩
    exact ⟨lt_of_le_of_ne hy1 (Ne.symm hne1), lt_of_le_of_ne hy2 hne2⟩
  rw [h_img, closure_Ioo (by norm_num)]
  ext x; simp

/-- The *real moment-angle square* $\mathcal{Z}_{\partial \Delta^1} =
([-1, 1], \{-1, 1\})^{\partial \Delta^1} \subseteq [-1, 1]^2$. -/
def realMomentAngleSquare : Set (Fin 2 → Set.Icc (-1 : ℝ) 1) :=
  polyhedralProduct (fun _ : Fin 2 ↦ unitIntervalBoundary) simplexOneBoundary

/-- Definitional unfolding of `TopologicalSpace.realMomentAngleSquare`. -/
lemma realMomentAngleSquare_def :
    realMomentAngleSquare =
      polyhedralProduct (fun _ : Fin 2 ↦ unitIntervalBoundary) simplexOneBoundary := rfl

/-- A point $x \in [-1, 1]^2$ lies in `realMomentAngleSquare` iff at least one coordinate is
$\pm 1$. -/
@[simp, grind =]
theorem mem_realMomentAngleSquare_iff {x : Fin 2 → Set.Icc (-1 : ℝ) 1} :
    x ∈ realMomentAngleSquare ↔
      ((x 0 : ℝ) = -1 ∨ (x 0 : ℝ) = 1) ∨ ((x 1 : ℝ) = -1 ∨ (x 1 : ℝ) = 1) := by
  rw [realMomentAngleSquare_def, mem_polyhedralProduct_iff, mem_simplexOneBoundary_iff_notMem,
    notMem_polyhedralSupport_iff, notMem_polyhedralSupport_iff, mem_unitIntervalBoundary_iff,
    mem_unitIntervalBoundary_iff, or_comm]

/-- A point $x \in [-1, 1]^2$ belongs to the complement of `realMomentAngleSquare` iff both
coordinates lie in $(-1, 1)$. -/
theorem mem_complement_realMomentAngleSquare_iff {x : Fin 2 → Set.Icc (-1 : ℝ) 1} :
    x ∈ complementPolyhedralProduct (fun _ : Fin 2 ↦ unitIntervalBoundary) simplexOneBoundary ↔
      (x 0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 ∧ (x 1 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [complementPolyhedralProduct_def, Set.mem_compl_iff, ← realMomentAngleSquare_def,
    mem_realMomentAngleSquare_iff, not_or, not_or, not_or]
  refine ⟨fun ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩ ↦
    ⟨⟨lt_of_le_of_ne (x 0).2.1 (Ne.symm h0a), lt_of_le_of_ne (x 0).2.2 h0b⟩,
     ⟨lt_of_le_of_ne (x 1).2.1 (Ne.symm h1a), lt_of_le_of_ne (x 1).2.2 h1b⟩⟩,
    fun ⟨h0, h1⟩ ↦ ⟨⟨h0.1.ne', h0.2.ne⟩, ⟨h1.1.ne', h1.2.ne⟩⟩⟩

/-- Positive witness on $[-1, 1]^2$: the edge midpoint $(1, 0)$ lies in `realMomentAngleSquare`. -/
theorem mem_realMomentAngleSquare_edgePoint :
    (fun i : Fin 2 ↦
      if i = 0 then (⟨1, by norm_num⟩ : Set.Icc (-1 : ℝ) 1) else ⟨0, by norm_num⟩) ∈
      realMomentAngleSquare := by
  rw [mem_realMomentAngleSquare_iff]
  exact Or.inl (Or.inr rfl)

/-- Positive witness in the complement of `realMomentAngleSquare`: $(0, 0)$ lies in the open
interior $(-1, 1)^2$. -/
theorem mem_complement_realMomentAngleSquare_origin :
    (fun _ : Fin 2 ↦ (⟨0, by norm_num⟩ : Set.Icc (-1 : ℝ) 1)) ∈
      complementPolyhedralProduct (fun _ : Fin 2 ↦ unitIntervalBoundary) simplexOneBoundary := by
  rw [mem_complement_realMomentAngleSquare_iff]
  norm_num

/-- Negative witness on $[-1, 1]^2$: $(0, 0) \notin \mathrm{realMomentAngleSquare}$. -/
theorem notMem_realMomentAngleSquare_origin :
    (fun _ : Fin 2 ↦ (⟨0, by norm_num⟩ : Set.Icc (-1 : ℝ) 1)) ∉ realMomentAngleSquare := by
  rw [realMomentAngleSquare_def, ← Set.mem_compl_iff, compl_polyhedralProduct]
  exact mem_complement_realMomentAngleSquare_origin

/-- `realMomentAngleSquare` is closed in $[-1, 1]^2$. -/
theorem isClosed_realMomentAngleSquare : IsClosed realMomentAngleSquare :=
  isClosed_polyhedralProduct (fun _ ↦ isClosed_unitIntervalBoundary) simplexOneBoundary

/-- `realMomentAngleSquare` is compact in $[-1, 1]^2$. -/
theorem isCompact_realMomentAngleSquare : IsCompact realMomentAngleSquare :=
  isCompact_polyhedralProduct (fun _ ↦ isCompact_unitIntervalBoundary) simplexOneBoundary

/-- The complement polyhedral product of `realMomentAngleSquare` is open in $[-1, 1]^2$. -/
theorem isOpen_complement_realMomentAngleSquare :
    IsOpen
      (complementPolyhedralProduct (fun _ : Fin 2 ↦ unitIntervalBoundary) simplexOneBoundary) :=
  isOpen_complementPolyhedralProduct (fun _ ↦ isClosed_unitIntervalBoundary) simplexOneBoundary

/-- The complement polyhedral product of `realMomentAngleSquare` is dense in $[-1, 1]^2$. -/
theorem dense_complement_realMomentAngleSquare :
    Dense
      (complementPolyhedralProduct (fun _ : Fin 2 ↦ unitIntervalBoundary) simplexOneBoundary) :=
  dense_complementPolyhedralProduct_of_ne_top (fun _ ↦ dense_compl_unitIntervalBoundary)
    simplexOneBoundary_ne_top

end ConcreteWitnesses

end TopologicalSpace
