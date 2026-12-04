module

public import PaperLib.Topology.TopologicalSpace.Bases.MultiplicativeBasis

/-!
# Multiplicative Basis Closure and Subbases

This module defines `PaperLib.TopologicalSpace.multiplicativeBasisClosure`, sending any family
$\mathcal{S} \subseteq \mathcal{P}(X)$ of subsets of a set $X$ to the hull
$\mathrm{mcl}(\mathcal{S}) = \{\emptyset\} \cup \mathcal{C}(\mathcal{S})$ obtained by adjoining
$\emptyset$ to the finite-intersection closure of $\mathcal{S}$. We characterize membership in
`FiniteInter.finiteInterClosure` and `PaperLib.TopologicalSpace.multiplicativeBasisClosure` via
finite set-indexed intersections, prove monotonicity, the hull universal property, idempotence,
and commutation with setwise preimages, establish that $\mathrm{mcl}(\mathcal{S})$ is a
multiplicative topological basis of $(X, t)$ if and only if $\mathcal{S}$ generates $t$ as a
subbasis, show that countability is preserved under $\mathrm{mcl}$, and construct the
coordinate-slice subbasis witness on discrete $\mathbb{Z} \times \mathbb{Z}$.

## Main declarations

- `PaperLib.TopologicalSpace.multiplicativeBasisClosure`,
  `PaperLib.TopologicalSpace.multiplicativeBasisClosure_def`:
  the multiplicative basis closure $\mathrm{mcl}(\mathcal{S}) = \{\emptyset\} \cup
  \mathcal{C}(\mathcal{S})$ of a family of subsets.
- `PaperLib.FiniteInter.mem_finiteInterClosure_iff_exists_finite_sInter`,
  `PaperLib.TopologicalSpace.mem_multiplicativeBasisClosure_iff`: explicit membership
  characterizations as intersections of finite subcollections of $\mathcal{S}$ (together with
  $\emptyset$).
- `PaperLib.TopologicalSpace.empty_mem_multiplicativeBasisClosure`,
  `PaperLib.TopologicalSpace.univ_mem_multiplicativeBasisClosure`,
  `PaperLib.TopologicalSpace.subset_multiplicativeBasisClosure`,
  `PaperLib.TopologicalSpace.mem_multiplicativeBasisClosure_of_mem`,
  `PaperLib.TopologicalSpace.inter_mem_multiplicativeBasisClosure`,
  `PaperLib.TopologicalSpace.finiteInter_multiplicativeBasisClosure`,
  `PaperLib.TopologicalSpace.finset_inf_mem_multiplicativeBasisClosure`,
  `PaperLib.TopologicalSpace.sInter_mem_multiplicativeBasisClosure`: basic membership and
  finite-intersection closure properties of $\mathrm{mcl}(\mathcal{S})$.
- `PaperLib.TopologicalSpace.multiplicativeBasisClosure_mono`,
  `PaperLib.TopologicalSpace.multiplicativeBasisClosure_subset_iff`,
  `PaperLib.TopologicalSpace.multiplicativeBasisClosure_idem`,
  `PaperLib.TopologicalSpace.preimage_multiplicativeBasisClosure`: monotonicity, hull universal
  property, idempotence, and commutation with setwise preimages.
- `PaperLib.TopologicalSpace.generateFrom_multiplicativeBasisClosure`,
  `PaperLib.TopologicalSpace.isMultiplicativeBasis_multiplicativeBasisClosure_iff`,
  `PaperLib.TopologicalSpace.IsTopologicalBasis.isMultiplicativeBasis_multiplicativeBasisClosure`,
  `PaperLib.TopologicalSpace.IsMultiplicativeBasis.multiplicativeBasisClosure_eq`,
  `PaperLib.TopologicalSpace.IsTopologicalBasis.multiplicativeBasisClosure_eq_iff`: subbasis
  characterization and fixed-point characterization of multiplicative topological bases.
- `PaperLib.Set.Countable.multiplicativeBasisClosure`,
  `PaperLib.TopologicalSpace.exists_countable_isMultiplicativeBasis`: preservation of countability
  under $\mathrm{mcl}$ and existence of countable multiplicative topological bases on
  second-countable spaces.
- `PaperLib.TopologicalSpace.intProdSlices`, `PaperLib.TopologicalSpace.intProdSlices_def`,
  `PaperLib.TopologicalSpace.mem_intProdSlices_iff`,
  `PaperLib.TopologicalSpace.generateFrom_intProdSlices_eq_bot`,
  `PaperLib.TopologicalSpace.not_isTopologicalBasis_intProdSlices`,
  `PaperLib.TopologicalSpace.intProdSlices_ssubset_multiplicativeBasisClosure`,
  `PaperLib.TopologicalSpace.multiplicativeBasisClosure_intProdSlices_ssubset_univ`,
  `PaperLib.TopologicalSpace.countable_multiplicativeBasisClosure_intProdSlices`,
  `PaperLib.TopologicalSpace.isMultiplicativeBasis_multiplicativeBasisClosure_intProdSlices`,
  `PaperLib.TopologicalSpace.exists_nontrivial_subbasis_multiplicativeBasisClosure`: discrete
  $\mathbb{Z} \times \mathbb{Z}$ coordinate-slice subbasis witness separating subbases,
  multiplicative basis closures, and full power sets.
-/

public section

open Topology

namespace PaperLib.FiniteInter

/-- A subset $U \subseteq X$ belongs to `FiniteInter.finiteInterClosure S` if and only if $U$ is
the intersection $\bigcap_{V \in \mathcal{F}} V$ of some finite subcollection
$\mathcal{F} \subseteq \mathcal{S}$ (with the empty intersection equal to $X$). -/
theorem mem_finiteInterClosure_iff_exists_finite_sInter
    {X : Type*} {S : Set (Set X)} {U : Set X} :
    U ∈ _root_.FiniteInter.finiteInterClosure S ↔
      ∃ F : Set (Set X), F.Finite ∧ F ⊆ S ∧ U = ⋂₀ F := by
  constructor
  · intro hU
    induction hU using _root_.FiniteInter.finiteInterClosure_induction with
    | basic s hs =>
      exact ⟨{s}, Set.finite_singleton s, Set.singleton_subset_iff.mpr hs,
        (Set.sInter_singleton s).symm⟩
    | univ =>
      exact ⟨∅, Set.finite_empty, Set.empty_subset S, Set.sInter_empty.symm⟩
    | inter s t _ _ ihs iht =>
      obtain ⟨F₁, hF₁fin, hF₁sub, rfl⟩ := ihs
      obtain ⟨F₂, hF₂fin, hF₂sub, rfl⟩ := iht
      exact ⟨F₁ ∪ F₂, hF₁fin.union hF₂fin, Set.union_subset hF₁sub hF₂sub,
        (Set.sInter_union F₁ F₂).symm⟩
  · rintro ⟨F, hFfin, hFsub, rfl⟩
    lift F to Finset (Set X) using hFfin
    exact (_root_.FiniteInter.finiteInterClosure_finiteInter S).finiteInter_mem F
      (hFsub.trans (_root_.FiniteInter.subset_finiteInterClosure S))

end PaperLib.FiniteInter

open TopologicalSpace

namespace PaperLib.TopologicalSpace

section Hull

variable {X : Type*}

/-- For a family $\mathcal{S} \subseteq \mathcal{P}(X)$ of subsets of a set $X$, the multiplicative
basis closure $\mathrm{mcl}(\mathcal{S})$ is the union of $\{\emptyset\}$ with the
finite-intersection closure of $\mathcal{S}$. -/
def multiplicativeBasisClosure (S : Set (Set X)) : Set (Set X) :=
  insert ∅ (_root_.FiniteInter.finiteInterClosure S)

/-- Definitional unfolding of `PaperLib.TopologicalSpace.multiplicativeBasisClosure`. -/
lemma multiplicativeBasisClosure_def (S : Set (Set X)) :
    multiplicativeBasisClosure S = insert ∅ (_root_.FiniteInter.finiteInterClosure S) := by
  rfl

/-- Explicit characterization of membership in
`PaperLib.TopologicalSpace.multiplicativeBasisClosure`: a subset $U \subseteq X$ belongs to
$\mathrm{mcl}(\mathcal{S})$ if and only if either $U = \emptyset$ or $U$ is the intersection of a
finite subcollection of $\mathcal{S}$. -/
@[grind =]
theorem mem_multiplicativeBasisClosure_iff {S : Set (Set X)} {U : Set X} :
    U ∈ multiplicativeBasisClosure S ↔
      U = ∅ ∨ ∃ F : Set (Set X), F.Finite ∧ F ⊆ S ∧ U = ⋂₀ F := by
  rw [multiplicativeBasisClosure_def, Set.mem_insert_iff,
    PaperLib.FiniteInter.mem_finiteInterClosure_iff_exists_finite_sInter]

/-- The empty set belongs to the multiplicative basis closure of any family of subsets. -/
@[simp, grind .]
lemma empty_mem_multiplicativeBasisClosure (S : Set (Set X)) :
    ∅ ∈ multiplicativeBasisClosure S :=
  Set.mem_insert ∅ _

/-- The whole space `Set.univ` belongs to the multiplicative basis closure of any family of
subsets. -/
@[simp, grind .]
lemma univ_mem_multiplicativeBasisClosure (S : Set (Set X)) :
    Set.univ ∈ multiplicativeBasisClosure S :=
  Set.mem_insert_of_mem ∅ (_root_.FiniteInter.finiteInterClosure_finiteInter S).univ_mem

/-- Every family of subsets is contained in its multiplicative basis closure. -/
lemma subset_multiplicativeBasisClosure (S : Set (Set X)) :
    S ⊆ multiplicativeBasisClosure S :=
  (_root_.FiniteInter.subset_finiteInterClosure S).trans (Set.subset_insert ∅ _)

/-- Every member of $\mathcal{S}$ belongs to $\mathrm{mcl}(\mathcal{S})$. -/
lemma mem_multiplicativeBasisClosure_of_mem {S : Set (Set X)} {U : Set X} (hU : U ∈ S) :
    U ∈ multiplicativeBasisClosure S :=
  subset_multiplicativeBasisClosure S hU

/-- The multiplicative basis closure of any family is closed under binary intersections. -/
lemma inter_mem_multiplicativeBasisClosure {S : Set (Set X)} {U V : Set X}
    (hU : U ∈ multiplicativeBasisClosure S) (hV : V ∈ multiplicativeBasisClosure S) :
    U ∩ V ∈ multiplicativeBasisClosure S := by
  rw [multiplicativeBasisClosure_def] at hU hV
  rcases Set.mem_insert_iff.mp hU with rfl | hU
  · simp only [Set.empty_inter, empty_mem_multiplicativeBasisClosure]
  · rcases Set.mem_insert_iff.mp hV with rfl | hV
    · simp only [Set.inter_empty, empty_mem_multiplicativeBasisClosure]
    · exact Set.mem_insert_of_mem ∅
        ((_root_.FiniteInter.finiteInterClosure_finiteInter S).inter_mem hU hV)

/-- The multiplicative basis closure of any family satisfies `FiniteInter`. -/
lemma finiteInter_multiplicativeBasisClosure (S : Set (Set X)) :
    _root_.FiniteInter (multiplicativeBasisClosure S) :=
  ⟨univ_mem_multiplicativeBasisClosure S,
    fun _ hU _ hV ↦ inter_mem_multiplicativeBasisClosure hU hV⟩

/-- The multiplicative basis closure of any family is closed under `Finset`-indexed
intersections. -/
lemma finset_inf_mem_multiplicativeBasisClosure {ι : Type*} {S : Set (Set X)} (s : Finset ι)
    (U : ι → Set X) (hU : ∀ i ∈ s, U i ∈ multiplicativeBasisClosure S) :
    (⋂ i ∈ s, U i) ∈ multiplicativeBasisClosure S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ] using
      univ_mem_multiplicativeBasisClosure S
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact inter_mem_multiplicativeBasisClosure (hU a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hU i (Finset.mem_insert_of_mem hi))

/-- The multiplicative basis closure of any family is closed under intersections of finite
subcollections. -/
lemma sInter_mem_multiplicativeBasisClosure {S T : Set (Set X)} (hT : T.Finite)
    (hTS : T ⊆ multiplicativeBasisClosure S) :
    ⋂₀ T ∈ multiplicativeBasisClosure S := by
  lift T to Finset (Set X) using hT
  exact (finiteInter_multiplicativeBasisClosure S).finiteInter_mem T hTS

/-- Multiplicative basis closure is monotone with respect to inclusion of families. -/
lemma multiplicativeBasisClosure_mono {S T : Set (Set X)} (h : S ⊆ T) :
    multiplicativeBasisClosure S ⊆ multiplicativeBasisClosure T := by
  rw [multiplicativeBasisClosure_def, multiplicativeBasisClosure_def]
  exact Set.insert_subset_insert
    (_root_.FiniteInter.finiteInterClosure_min
      (h.trans (_root_.FiniteInter.subset_finiteInterClosure T))
      (_root_.FiniteInter.finiteInterClosure_finiteInter T))

/-- Hull universal property of `PaperLib.TopologicalSpace.multiplicativeBasisClosure`: for any
family $\mathcal{B} \subseteq \mathcal{P}(X)$ containing $X$ and $\emptyset$ and closed under
binary intersections, $\mathrm{mcl}(\mathcal{S}) \subseteq \mathcal{B}$ if and only if
$\mathcal{S} \subseteq \mathcal{B}$. -/
theorem multiplicativeBasisClosure_subset_iff {S B : Set (Set X)} (huniv : Set.univ ∈ B)
    (hempty : ∅ ∈ B) (hinter : ∀ ⦃U : Set X⦄, U ∈ B → ∀ ⦃V : Set X⦄, V ∈ B → U ∩ V ∈ B) :
    multiplicativeBasisClosure S ⊆ B ↔ S ⊆ B := by
  refine ⟨(subset_multiplicativeBasisClosure S).trans, fun hSB ↦ ?_⟩
  rw [multiplicativeBasisClosure_def, Set.insert_subset_iff]
  exact ⟨hempty, _root_.FiniteInter.finiteInterClosure_min hSB ⟨huniv, hinter⟩⟩

/-- Multiplicative basis closure is idempotent:
$\mathrm{mcl}(\mathrm{mcl}(\mathcal{S})) = \mathrm{mcl}(\mathcal{S})$. -/
@[simp, grind =]
theorem multiplicativeBasisClosure_idem (S : Set (Set X)) :
    multiplicativeBasisClosure (multiplicativeBasisClosure S) = multiplicativeBasisClosure S :=
  Set.Subset.antisymm
    ((multiplicativeBasisClosure_subset_iff
      (univ_mem_multiplicativeBasisClosure S)
      (empty_mem_multiplicativeBasisClosure S)
      fun _ hU _ hV ↦ inter_mem_multiplicativeBasisClosure hU hV).mpr Set.Subset.rfl)
    (subset_multiplicativeBasisClosure _)

end Hull

section PreimageAndCountable

/-- Multiplicative basis closure commutes with setwise preimage along any map $f : X \to Y$. -/
theorem preimage_multiplicativeBasisClosure {X Y : Type*} (f : X → Y) (S : Set (Set Y)) :
    Set.preimage f '' multiplicativeBasisClosure S =
      multiplicativeBasisClosure (Set.preimage f '' S) := by
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr ?_) ?_
  · refine (multiplicativeBasisClosure_subset_iff ?_ ?_ ?_).mpr ?_
    · simpa only [Set.mem_preimage, Set.preimage_univ] using
        univ_mem_multiplicativeBasisClosure (Set.preimage f '' S)
    · simpa only [Set.mem_preimage, Set.preimage_empty] using
        empty_mem_multiplicativeBasisClosure (Set.preimage f '' S)
    · intro W₁ hW₁ W₂ hW₂
      simpa only [Set.mem_preimage, Set.preimage_inter] using
        inter_mem_multiplicativeBasisClosure hW₁ hW₂
    · exact fun W hW ↦ mem_multiplicativeBasisClosure_of_mem ⟨W, hW, rfl⟩
  · refine (multiplicativeBasisClosure_subset_iff ?_ ?_ ?_).mpr
      (Set.image_mono (subset_multiplicativeBasisClosure S))
    · exact ⟨Set.univ, univ_mem_multiplicativeBasisClosure S, Set.preimage_univ⟩
    · exact ⟨∅, empty_mem_multiplicativeBasisClosure S, Set.preimage_empty⟩
    · rintro _ ⟨W₁, hW₁, rfl⟩ _ ⟨W₂, hW₂, rfl⟩
      exact ⟨W₁ ∩ W₂, inter_mem_multiplicativeBasisClosure hW₁ hW₂, Set.preimage_inter⟩

/-- For any family $\mathcal{S} \subseteq \mathcal{P}(X)$, the topology generated by
$\mathrm{mcl}(\mathcal{S})$ equals the topology generated by $\mathcal{S}$. -/
@[simp, grind =]
theorem generateFrom_multiplicativeBasisClosure {X : Type*} (S : Set (Set X)) :
    generateFrom (multiplicativeBasisClosure S) = generateFrom S := by
  refine le_antisymm (generateFrom_anti (subset_multiplicativeBasisClosure S))
    (le_generateFrom ?_)
  exact (multiplicativeBasisClosure_subset_iff (B := {U : Set X | IsOpen[generateFrom S] U})
    (@isOpen_univ X (generateFrom S))
    (@isOpen_empty X (generateFrom S))
    fun _ hU _ hV ↦ @IsOpen.inter X (generateFrom S) _ _ hU hV).mpr
    fun _ hU ↦ isOpen_generateFrom_of_mem hU

end PreimageAndCountable

end PaperLib.TopologicalSpace

namespace PaperLib.Set

/-- If a family $\mathcal{S} \subseteq \mathcal{P}(X)$ is countable, then its multiplicative basis
closure $\mathrm{mcl}(\mathcal{S})$ is countable. -/
theorem Countable.multiplicativeBasisClosure {X : Type*} {S : Set (Set X)}
    (hS : S.Countable) :
    (PaperLib.TopologicalSpace.multiplicativeBasisClosure S).Countable := by
  refine (((_root_.Set.countable_ofPred_finite_subset hS).image _root_.Set.sInter).insert ∅).mono
    fun U hU ↦ ?_
  rcases PaperLib.TopologicalSpace.mem_multiplicativeBasisClosure_iff.mp hU with
    rfl | ⟨F, hFfin, hFS, rfl⟩
  · exact _root_.Set.mem_insert ∅ _
  · exact _root_.Set.mem_insert_of_mem ∅ ⟨F, ⟨hFfin, hFS⟩, rfl⟩

end PaperLib.Set

namespace PaperLib.TopologicalSpace

section SubbasisCharacterization

/-- For a topological space $(X, t)$ and a family $\mathcal{S} \subseteq \mathcal{P}(X)$, the
closure $\mathrm{mcl}(\mathcal{S})$ is a multiplicative topological basis of $(X, t)$ if and only
if $\mathcal{S}$ generates $t$ as a subbasis. -/
theorem isMultiplicativeBasis_multiplicativeBasisClosure_iff {X : Type*} [t : TopologicalSpace X]
    {S : Set (Set X)} :
    IsMultiplicativeBasis (multiplicativeBasisClosure S) ↔ t = generateFrom S := by
  refine ⟨fun h ↦ ?_, fun ht ↦ ?_⟩
  · simpa only [generateFrom_multiplicativeBasisClosure] using h.eq_generateFrom
  · rw [isMultiplicativeBasis_iff_isTopologicalBasis_and_finiteInter]
    refine ⟨isTopologicalBasis_of_subbasis_of_finiteInter ?_
        (finiteInter_multiplicativeBasisClosure S),
      finiteInter_multiplicativeBasisClosure S,
      empty_mem_multiplicativeBasisClosure S⟩
    simpa only [generateFrom_multiplicativeBasisClosure] using ht

/-- For any topological basis $\mathcal{B}$ of $X$, its multiplicative basis closure
$\mathrm{mcl}(\mathcal{B})$ is a multiplicative topological basis of $X$. -/
theorem IsTopologicalBasis.isMultiplicativeBasis_multiplicativeBasisClosure {X : Type*}
    [TopologicalSpace X] {B : Set (Set X)} (hB : IsTopologicalBasis B) :
    IsMultiplicativeBasis (multiplicativeBasisClosure B) :=
  isMultiplicativeBasis_multiplicativeBasisClosure_iff.mpr hB.eq_generateFrom

/-- Every multiplicative topological basis $\mathcal{B}$ of $X$ is equal to its own multiplicative
basis closure. -/
theorem IsMultiplicativeBasis.multiplicativeBasisClosure_eq {X : Type*} [TopologicalSpace X]
    {B : Set (Set X)} (hB : IsMultiplicativeBasis B) :
    multiplicativeBasisClosure B = B :=
  Set.Subset.antisymm
    ((multiplicativeBasisClosure_subset_iff hB.univ_mem hB.empty_mem
      fun _ hU _ hV ↦ hB.inter_mem hU hV).mpr Set.Subset.rfl)
    (subset_multiplicativeBasisClosure B)

/-- A topological basis $\mathcal{B}$ of $X$ satisfies $\mathrm{mcl}(\mathcal{B}) = \mathcal{B}$
if and only if $\mathcal{B}$ is a multiplicative topological basis of $X$. -/
theorem IsTopologicalBasis.multiplicativeBasisClosure_eq_iff {X : Type*} [TopologicalSpace X]
    {B : Set (Set X)} (hB : IsTopologicalBasis B) :
    multiplicativeBasisClosure B = B ↔ IsMultiplicativeBasis B :=
  ⟨fun h ↦ h ▸ IsTopologicalBasis.isMultiplicativeBasis_multiplicativeBasisClosure hB,
    IsMultiplicativeBasis.multiplicativeBasisClosure_eq⟩

/-- Every second-countable topological space admits a countable multiplicative topological
basis. -/
theorem exists_countable_isMultiplicativeBasis (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] :
    ∃ B : Set (Set X), B.Countable ∧ IsMultiplicativeBasis B :=
  ⟨multiplicativeBasisClosure (countableBasis X),
    PaperLib.Set.Countable.multiplicativeBasisClosure (countable_countableBasis X),
    IsTopologicalBasis.isMultiplicativeBasis_multiplicativeBasisClosure
      (isBasis_countableBasis X)⟩

end SubbasisCharacterization

section IntProdSlices

/-- The subbasis of vertical and horizontal coordinate slices
$\{\{a\} \times \mathbb{Z} \mid a \in \mathbb{Z}\} \cup
\{\mathbb{Z} \times \{b\} \mid b \in \mathbb{Z}\}$ on $\mathbb{Z} \times \mathbb{Z}$. -/
def intProdSlices : Set (Set (ℤ × ℤ)) :=
  (Set.range fun a : ℤ ↦ ({a} : Set ℤ) ×ˢ Set.univ) ∪
    (Set.range fun b : ℤ ↦ Set.univ ×ˢ ({b} : Set ℤ))

/-- Definitional unfolding of `PaperLib.TopologicalSpace.intProdSlices`. -/
lemma intProdSlices_def :
    intProdSlices =
      (Set.range fun a : ℤ ↦ ({a} : Set ℤ) ×ˢ Set.univ) ∪
        (Set.range fun b : ℤ ↦ Set.univ ×ˢ ({b} : Set ℤ)) := by
  rfl

/-- Membership characterization for `PaperLib.TopologicalSpace.intProdSlices`. -/
@[grind =]
lemma mem_intProdSlices_iff {U : Set (ℤ × ℤ)} :
    U ∈ intProdSlices ↔
      (∃ a : ℤ, ({a} : Set ℤ) ×ˢ Set.univ = U) ∨
        (∃ b : ℤ, Set.univ ×ˢ ({b} : Set ℤ) = U) := by
  rw [intProdSlices_def, Set.mem_union, Set.mem_range, Set.mem_range]

private lemma singleton_eq_slice_inter (a b : ℤ) :
    ({(a, b)} : Set (ℤ × ℤ)) =
      (({a} : Set ℤ) ×ˢ Set.univ) ∩ (Set.univ ×ˢ ({b} : Set ℤ)) := by
  ext ⟨x, y⟩
  simp only [Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
    and_true, true_and]

private lemma not_subset_singleton_zero_of_mem_intProdSlices {U : Set (ℤ × ℤ)}
    (hU : U ∈ intProdSlices) :
    ¬ U ⊆ {(0, 0)} := by
  intro hsub
  rcases mem_intProdSlices_iff.mp hU with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · have hmem : (a, (1 : ℤ)) ∈ ({(0, 0)} : Set (ℤ × ℤ)) :=
      hsub ⟨Set.mem_singleton a, Set.mem_univ 1⟩
    rw [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    omega
  · have hmem : ((1 : ℤ), b) ∈ ({(0, 0)} : Set (ℤ × ℤ)) :=
      hsub ⟨Set.mem_univ 1, Set.mem_singleton b⟩
    rw [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    omega

/-- The coordinate-slice family `PaperLib.TopologicalSpace.intProdSlices` generates the discrete
topology $\bot$ on $\mathbb{Z} \times \mathbb{Z}$. -/
theorem generateFrom_intProdSlices_eq_bot :
    generateFrom intProdSlices = (⊥ : TopologicalSpace (ℤ × ℤ)) := by
  refine eq_bot_iff.mpr (_root_.TopologicalSpace.le_def.mpr fun W _ ↦ ?_)
  have hsing : ∀ p : ℤ × ℤ, IsOpen[generateFrom intProdSlices] ({p} : Set (ℤ × ℤ)) := by
    rintro ⟨a, b⟩
    rw [singleton_eq_slice_inter a b]
    exact @IsOpen.inter _ (generateFrom intProdSlices) _ _
      (isOpen_generateFrom_of_mem (mem_intProdSlices_iff.mpr (Or.inl ⟨a, rfl⟩)))
      (isOpen_generateFrom_of_mem (mem_intProdSlices_iff.mpr (Or.inr ⟨b, rfl⟩)))
  rw [← Set.biUnion_of_singleton W]
  exact @isOpen_biUnion _ _ (generateFrom intProdSlices) _ _ fun p _ ↦ hsing p

/-- The coordinate-slice family `PaperLib.TopologicalSpace.intProdSlices` is not a topological
basis of $\mathbb{Z} \times \mathbb{Z}$, since no slice is contained in the open singleton
$\{(0, 0)\}$. -/
theorem not_isTopologicalBasis_intProdSlices : ¬ IsTopologicalBasis intProdSlices := by
  intro hB
  obtain ⟨U, hU, -, hUsub⟩ :=
    hB.exists_subset_of_mem_open (Set.mem_singleton (0, 0)) (isOpen_discrete _)
  exact not_subset_singleton_zero_of_mem_intProdSlices hU hUsub

/-- The coordinate-slice subbasis is strictly contained in its multiplicative basis closure, since
$\{(0, 0)\} \in \mathrm{mcl}(\mathcal{S}) \setminus \mathcal{S}$. -/
theorem intProdSlices_ssubset_multiplicativeBasisClosure :
    intProdSlices ⊂ multiplicativeBasisClosure intProdSlices := by
  refine (Set.ssubset_iff_of_subset (subset_multiplicativeBasisClosure intProdSlices)).mpr
    ⟨{(0, 0)}, ?_, fun h00 ↦ not_subset_singleton_zero_of_mem_intProdSlices h00 Set.Subset.rfl⟩
  rw [singleton_eq_slice_inter 0 0]
  exact inter_mem_multiplicativeBasisClosure
    (mem_multiplicativeBasisClosure_of_mem (mem_intProdSlices_iff.mpr (Or.inl ⟨0, rfl⟩)))
    (mem_multiplicativeBasisClosure_of_mem (mem_intProdSlices_iff.mpr (Or.inr ⟨0, rfl⟩)))

/-- The multiplicative basis closure of `PaperLib.TopologicalSpace.intProdSlices` is strictly
contained in $\mathcal{P}(\mathbb{Z} \times \mathbb{Z})$, witnessed by the two-point diagonal
subset $\{(0, 0), (1, 1)\}$. -/
theorem multiplicativeBasisClosure_intProdSlices_ssubset_univ :
    multiplicativeBasisClosure intProdSlices ⊂ Set.univ := by
  refine (Set.ssubset_iff_of_subset (Set.subset_univ _)).mpr
    ⟨({(0, 0), (1, 1)} : Set (ℤ × ℤ)), Set.mem_univ _, fun hD ↦ ?_⟩
  rcases mem_multiplicativeBasisClosure_iff.mp hD with h_emp | ⟨F, -, hFS, hDF⟩
  · have h00 : ((0 : ℤ), (0 : ℤ)) ∈ (∅ : Set (ℤ × ℤ)) :=
      h_emp ▸ Set.mem_insert (0, 0) {(1, 1)}
    exact h00
  · have hF_empty : F = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun V hVF ↦ ?_
      have h00 : (0, 0) ∈ V := Set.mem_sInter.mp (hDF ▸ Set.mem_insert (0, 0) {(1, 1)}) V hVF
      have h11 : (1, 1) ∈ V :=
        Set.mem_sInter.mp (hDF ▸ Set.mem_insert_of_mem (0, 0) (Set.mem_singleton (1, 1))) V hVF
      rcases mem_intProdSlices_iff.mp (hFS hVF) with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · have ha0 : (0 : ℤ) = a := Set.mem_singleton_iff.mp h00.1
        have ha1 : (1 : ℤ) = a := Set.mem_singleton_iff.mp h11.1
        omega
      · have hb0 : (0 : ℤ) = b := Set.mem_singleton_iff.mp h00.2
        have hb1 : (1 : ℤ) = b := Set.mem_singleton_iff.mp h11.2
        omega
    rw [hF_empty, Set.sInter_empty] at hDF
    have h10 : ((1 : ℤ), (0 : ℤ)) ∈ ({(0, 0), (1, 1)} : Set (ℤ × ℤ)) :=
      hDF.symm ▸ Set.mem_univ (1, 0)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h10
    omega

/-- The multiplicative basis closure of `PaperLib.TopologicalSpace.intProdSlices` is countable. -/
theorem countable_multiplicativeBasisClosure_intProdSlices :
    (multiplicativeBasisClosure intProdSlices).Countable := by
  refine PaperLib.Set.Countable.multiplicativeBasisClosure ?_
  rw [intProdSlices_def]
  exact (Set.countable_range _).union (Set.countable_range _)

/-- The multiplicative basis closure of `PaperLib.TopologicalSpace.intProdSlices` is a
multiplicative topological basis of $\mathbb{Z} \times \mathbb{Z}$. -/
theorem isMultiplicativeBasis_multiplicativeBasisClosure_intProdSlices :
    IsMultiplicativeBasis (multiplicativeBasisClosure intProdSlices) :=
  isMultiplicativeBasis_multiplicativeBasisClosure_iff.mpr
    (DiscreteTopology.eq_bot.trans generateFrom_intProdSlices_eq_bot.symm)

/-- Witness theorem: there exists a nontrivial topological space $(X, t)$ and a subbasis
$\mathcal{S} \subseteq \mathcal{P}(X)$ generating $t$ such that $\mathcal{S}$ is not a topological
basis, $\mathcal{S} \subsetneq \mathrm{mcl}(\mathcal{S}) \subsetneq \mathcal{P}(X)$, and
$\mathrm{mcl}(\mathcal{S})$ is a multiplicative topological basis of $(X, t)$. -/
theorem exists_nontrivial_subbasis_multiplicativeBasisClosure :
    ∃ (X : Type) (t : TopologicalSpace X) (S : Set (Set X)),
      Nontrivial X ∧
        t = @generateFrom X S ∧
        ¬ @IsTopologicalBasis X t S ∧
        S ⊂ multiplicativeBasisClosure S ∧
        multiplicativeBasisClosure S ⊂ Set.univ ∧
        @IsMultiplicativeBasis X t (multiplicativeBasisClosure S) :=
  ⟨ℤ × ℤ, inferInstance, intProdSlices, ⟨⟨(0, 0), (1, 0), by decide⟩⟩,
    DiscreteTopology.eq_bot.trans generateFrom_intProdSlices_eq_bot.symm,
    not_isTopologicalBasis_intProdSlices,
    intProdSlices_ssubset_multiplicativeBasisClosure,
    multiplicativeBasisClosure_intProdSlices_ssubset_univ,
    isMultiplicativeBasis_multiplicativeBasisClosure_intProdSlices⟩

end IntProdSlices

end PaperLib.TopologicalSpace

end
