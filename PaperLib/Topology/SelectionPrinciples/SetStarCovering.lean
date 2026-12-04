module

public import PaperLib.Topology.SelectionPrinciples.MrowkaIsbell
public import PaperLib.Topology.SelectionPrinciples.StarLindelofRefinement

/-!
# Set Star-Compact and Set Star-Lindelöf Topological Spaces

Set-restricted star-covering properties introduced by Kočinac, Konca, and Singh:
set starcompactness (`Topology.IsSetStarCompactSpace`), set strong starcompactness
(`Topology.IsSetStronglyStarCompactSpace`), set star-Lindelöfness
(`Topology.IsSetStarLindelofSpace`), set strong star-Lindelöfness
(`Topology.IsSetStronglyStarLindelofSpace`), and the auxiliary preimage covering classes
`Topology.IsNearlySetStarLindelofSpace` and `Topology.IsNearlySetStronglyStarLindelofSpace`,
together with their implication diagram, $\mathrm{TFAE}$ characterizations on regular para-Lindelöf
and meta-Lindelöf spaces, clopen subspace heredity, continuous surjective image invariance,
preimage permanence under open closed finite-to-one and open perfect maps, and domain-authentic
sharpness witnesses under standard Lean axioms.

## Main declarations

- `Topology.IsSetStarCompactSpace`, `Topology.IsSetStronglyStarCompactSpace`,
  `Topology.IsSetStarLindelofSpace`, `Topology.IsSetStronglyStarLindelofSpace`,
  `Topology.IsNearlySetStarLindelofSpace`, `Topology.IsNearlySetStronglyStarLindelofSpace`:
  set star-covering and nearly set star-covering classes with `_iff` and `_iff_forall_nonempty`
  characterizations.
- `CountablyCompactSpace.toIsSetStronglyStarCompactSpace`,
  `CountablyCompactSpace.toIsSetStronglyStarLindelofSpace`,
  `LindelofSpace.toIsSetStronglyStarLindelofSpace`: diagram implications from countable compactness
  and Lindelöfness without extra separation axioms.
- `Topology.regularSpace_paraLindelofSpace_starLindelof_tfae`,
  `Topology.metaLindelofSpace_starLindelof_tfae`: `List.TFAE` characterizations collapsing the
  star-Lindelöf hierarchy in regular para-Lindelöf and meta-Lindelöf spaces.
- `IsClopen.isSetStarLindelofSpace`, `IsClopen.isSetStronglyStarLindelofSpace`,
  `Topology.not_isSetStarLindelofSpace_of_discreteTopology_of_not_countable`: clopen heredity and
  obstruction on uncountable discrete spaces.
- `Topology.IsSetStarLindelofSpace.of_continuous_surjective`,
  `Topology.IsSetStronglyStarLindelofSpace.of_continuous_surjective`, `Topology.IsPerfectMap`,
  `Topology.IsNearlySetStronglyStarLindelofSpace.of_open_closed_finite_to_one`,
  `Topology.IsNearlySetStarLindelofSpace.of_open_closed_compact_fibers`,
  `Topology.IsNearlySetStarLindelofSpace.of_open_isPerfectMap`: invariance under continuous
  surjections and preimages under open closed finite-to-one and open perfect maps.
- `Topology.isSetStronglyStarLindelofSpace_nat`, `Topology.not_isSetStarCompactSpace_nat`,
  `Topology.isStronglyStarLindelofSpace_psiSpace_treeBranchFamily`,
  `Topology.not_isSetStronglyStarLindelofSpace_psiSpace_treeBranchFamily`: sharpness witnesses on
  $\mathbb{N}$ and $\Psi(\mathcal{A})$.
-/

public section

open Filter Function Set Topology

namespace Topology

/-! ### Set star-covering and nearly set star-covering classes -/

section SetStarClasses

/-- A topological space $X$ is **set starcompact** if for every subset $A \subseteq X$ and every
collection $\mathcal{U}$ of open subsets of $X$ covering $\overline{A}$, there exists a finite
subfamily $\mathcal{V} \subseteq \mathcal{U}$ with
$A \subseteq \mathrm{St}(\bigcup \mathcal{V}, \mathcal{U})$. -/
class IsSetStarCompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Existence of a finite subfamily whose star covers $A$. -/
  exists_finite_subset_coverStar :
    ∀ (A : Set X) (𝒰 : Set (Set X)), (∀ U ∈ 𝒰, IsOpen U) → closure A ⊆ ⋃₀ 𝒰 →
      ∃ 𝒱 ⊆ 𝒰, 𝒱.Finite ∧ A ⊆ coverStar (⋃₀ 𝒱) 𝒰

section
variable {X : Type*} [TopologicalSpace X]

theorem isSetStarCompactSpace_iff :
    IsSetStarCompactSpace X ↔
      ∀ (A : Set X) (𝒰 : Set (Set X)), (∀ U ∈ 𝒰, IsOpen U) → closure A ⊆ ⋃₀ 𝒰 →
        ∃ 𝒱 ⊆ 𝒰, 𝒱.Finite ∧ A ⊆ coverStar (⋃₀ 𝒱) 𝒰 :=
  ⟨fun h ↦ h.exists_finite_subset_coverStar, fun h ↦ ⟨h⟩⟩

/-- Equivalence of `Topology.IsSetStarCompactSpace` with quantification restricted to nonempty
subsets $A \subseteq X$. -/
theorem isSetStarCompactSpace_iff_forall_nonempty :
    IsSetStarCompactSpace X ↔
      ∀ (A : Set X), A.Nonempty → ∀ (𝒰 : Set (Set X)), (∀ U ∈ 𝒰, IsOpen U) → closure A ⊆ ⋃₀ 𝒰 →
        ∃ 𝒱 ⊆ 𝒰, 𝒱.Finite ∧ A ⊆ coverStar (⋃₀ 𝒱) 𝒰 := by
  refine ⟨fun h A _ 𝒰 h𝒰 hcov ↦ h.exists_finite_subset_coverStar A 𝒰 h𝒰 hcov,
    fun h ↦ ⟨fun A 𝒰 h𝒰 hcov ↦ ?_⟩⟩
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, empty_subset _, finite_empty, empty_subset _⟩
  · exact h A hne 𝒰 h𝒰 hcov

end

/-- A topological space $X$ is **set strongly starcompact** if for every subset $A \subseteq X$ and
every collection $\mathcal{U}$ of open subsets of $X$ covering $\overline{A}$, there exists a
finite subset $F \subseteq \overline{A}$ with $A \subseteq \mathrm{St}(F, \mathcal{U})$. -/
class IsSetStronglyStarCompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Existence of a finite subset of $\overline{A}$ whose star covers $A$. -/
  exists_finite_subset_closure_coverStar :
    ∀ (A : Set X) (𝒰 : Set (Set X)), (∀ U ∈ 𝒰, IsOpen U) → closure A ⊆ ⋃₀ 𝒰 →
      ∃ F ⊆ closure A, F.Finite ∧ A ⊆ coverStar F 𝒰

section
variable {X : Type*} [TopologicalSpace X]

theorem isSetStronglyStarCompactSpace_iff :
    IsSetStronglyStarCompactSpace X ↔
      ∀ (A : Set X) (𝒰 : Set (Set X)), (∀ U ∈ 𝒰, IsOpen U) → closure A ⊆ ⋃₀ 𝒰 →
        ∃ F ⊆ closure A, F.Finite ∧ A ⊆ coverStar F 𝒰 :=
  ⟨fun h ↦ h.exists_finite_subset_closure_coverStar, fun h ↦ ⟨h⟩⟩

/-- Equivalence of `Topology.IsSetStronglyStarCompactSpace` with quantification restricted to
nonempty subsets $A \subseteq X$. -/
theorem isSetStronglyStarCompactSpace_iff_forall_nonempty :
    IsSetStronglyStarCompactSpace X ↔
      ∀ (A : Set X), A.Nonempty → ∀ (𝒰 : Set (Set X)), (∀ U ∈ 𝒰, IsOpen U) → closure A ⊆ ⋃₀ 𝒰 →
        ∃ F ⊆ closure A, F.Finite ∧ A ⊆ coverStar F 𝒰 := by
  refine ⟨fun h A _ 𝒰 h𝒰 hcov ↦ h.exists_finite_subset_closure_coverStar A 𝒰 h𝒰 hcov,
    fun h ↦ ⟨fun A 𝒰 h𝒰 hcov ↦ ?_⟩⟩
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, empty_subset _, finite_empty, empty_subset _⟩
  · exact h A hne 𝒰 h𝒰 hcov

end

/-- A topological space $X$ is **set star-Lindelöf** if for every subset $A \subseteq X$ and every
collection $\mathcal{U}$ of open subsets of $X$ covering $\overline{A}$, there exists a countable
subfamily $\mathcal{V} \subseteq \mathcal{U}$ with
$A \subseteq \mathrm{St}(\bigcup \mathcal{V}, \mathcal{U})$. -/
class IsSetStarLindelofSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Existence of a countable subfamily whose star covers $A$. -/
  exists_countable_subset_coverStar :
    ∀ (A : Set X) (𝒰 : Set (Set X)), (∀ U ∈ 𝒰, IsOpen U) → closure A ⊆ ⋃₀ 𝒰 →
      ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ A ⊆ coverStar (⋃₀ 𝒱) 𝒰

section
variable {X : Type*} [TopologicalSpace X]

theorem isSetStarLindelofSpace_iff :
    IsSetStarLindelofSpace X ↔
      ∀ (A : Set X) (𝒰 : Set (Set X)), (∀ U ∈ 𝒰, IsOpen U) → closure A ⊆ ⋃₀ 𝒰 →
        ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ A ⊆ coverStar (⋃₀ 𝒱) 𝒰 :=
  ⟨fun h ↦ h.exists_countable_subset_coverStar, fun h ↦ ⟨h⟩⟩

/-- Equivalence of `Topology.IsSetStarLindelofSpace` with quantification restricted to nonempty
subsets $A \subseteq X$. -/
theorem isSetStarLindelofSpace_iff_forall_nonempty :
    IsSetStarLindelofSpace X ↔
      ∀ (A : Set X), A.Nonempty → ∀ (𝒰 : Set (Set X)), (∀ U ∈ 𝒰, IsOpen U) → closure A ⊆ ⋃₀ 𝒰 →
        ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ A ⊆ coverStar (⋃₀ 𝒱) 𝒰 := by
  refine ⟨fun h A _ 𝒰 h𝒰 hcov ↦ h.exists_countable_subset_coverStar A 𝒰 h𝒰 hcov,
    fun h ↦ ⟨fun A 𝒰 h𝒰 hcov ↦ ?_⟩⟩
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, empty_subset _, countable_empty, empty_subset _⟩
  · exact h A hne 𝒰 h𝒰 hcov

end

/-- A topological space $X$ is **set strongly star-Lindelöf** if for every subset $A \subseteq X$
and every collection $\mathcal{U}$ of open subsets of $X$ covering $\overline{A}$, there exists a
countable subset $F \subseteq \overline{A}$ with $A \subseteq \mathrm{St}(F, \mathcal{U})$. -/
class IsSetStronglyStarLindelofSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Existence of a countable subset of $\overline{A}$ whose star covers $A$. -/
  exists_countable_subset_closure_coverStar :
    ∀ (A : Set X) (𝒰 : Set (Set X)), (∀ U ∈ 𝒰, IsOpen U) → closure A ⊆ ⋃₀ 𝒰 →
      ∃ F ⊆ closure A, F.Countable ∧ A ⊆ coverStar F 𝒰

section
variable {X : Type*} [TopologicalSpace X]

theorem isSetStronglyStarLindelofSpace_iff :
    IsSetStronglyStarLindelofSpace X ↔
      ∀ (A : Set X) (𝒰 : Set (Set X)), (∀ U ∈ 𝒰, IsOpen U) → closure A ⊆ ⋃₀ 𝒰 →
        ∃ F ⊆ closure A, F.Countable ∧ A ⊆ coverStar F 𝒰 :=
  ⟨fun h ↦ h.exists_countable_subset_closure_coverStar, fun h ↦ ⟨h⟩⟩

/-- Equivalence of `Topology.IsSetStronglyStarLindelofSpace` with quantification restricted to
nonempty subsets $A \subseteq X$. -/
theorem isSetStronglyStarLindelofSpace_iff_forall_nonempty :
    IsSetStronglyStarLindelofSpace X ↔
      ∀ (A : Set X), A.Nonempty → ∀ (𝒰 : Set (Set X)), (∀ U ∈ 𝒰, IsOpen U) → closure A ⊆ ⋃₀ 𝒰 →
        ∃ F ⊆ closure A, F.Countable ∧ A ⊆ coverStar F 𝒰 := by
  refine ⟨fun h A _ 𝒰 h𝒰 hcov ↦ h.exists_countable_subset_closure_coverStar A 𝒰 h𝒰 hcov,
    fun h ↦ ⟨fun A 𝒰 h𝒰 hcov ↦ ?_⟩⟩
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, empty_subset _, countable_empty, empty_subset _⟩
  · exact h A hne 𝒰 h𝒰 hcov

end

/-- A topological space $X$ is **nearly set star-Lindelöf** if for every subset $A \subseteq X$
and every open cover $\mathcal{U}$ of $X$, there exists a countable subfamily
$\mathcal{V} \subseteq \mathcal{U}$ with
$A \subseteq \mathrm{St}(\bigcup \mathcal{V}, \mathcal{U})$. -/
class IsNearlySetStarLindelofSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Existence of a countable subfamily whose star covers $A$. -/
  exists_countable_subset_coverStar_of_isOpenCover :
    ∀ (A : Set X) (𝒰 : Set (Set X)), Set.IsOpenCover 𝒰 →
      ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ A ⊆ coverStar (⋃₀ 𝒱) 𝒰

section
variable {X : Type*} [TopologicalSpace X]

theorem isNearlySetStarLindelofSpace_iff :
    IsNearlySetStarLindelofSpace X ↔
      ∀ (A : Set X) (𝒰 : Set (Set X)), Set.IsOpenCover 𝒰 →
        ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ A ⊆ coverStar (⋃₀ 𝒱) 𝒰 :=
  ⟨fun h ↦ h.exists_countable_subset_coverStar_of_isOpenCover, fun h ↦ ⟨h⟩⟩

end

/-- A topological space $X$ is **nearly set strongly star-Lindelöf** if for every subset
$A \subseteq X$ and every open cover $\mathcal{U}$ of $X$, there exists a countable subset
$F \subseteq X$ with $A \subseteq \mathrm{St}(F, \mathcal{U})$. -/
class IsNearlySetStronglyStarLindelofSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Existence of a countable subset whose star covers $A$. -/
  exists_countable_set_coverStar_of_isOpenCover :
    ∀ (A : Set X) (𝒰 : Set (Set X)), Set.IsOpenCover 𝒰 →
      ∃ F : Set X, F.Countable ∧ A ⊆ coverStar F 𝒰

section
variable {X : Type*} [TopologicalSpace X]

theorem isNearlySetStronglyStarLindelofSpace_iff :
    IsNearlySetStronglyStarLindelofSpace X ↔
      ∀ (A : Set X) (𝒰 : Set (Set X)), Set.IsOpenCover 𝒰 →
        ∃ F : Set X, F.Countable ∧ A ⊆ coverStar F 𝒰 :=
  ⟨fun h ↦ h.exists_countable_set_coverStar_of_isOpenCover, fun h ↦ ⟨h⟩⟩

end

end SetStarClasses

/-! ### Implication hierarchy and bridges -/

section SetStarHierarchy

variable {X : Type*} [TopologicalSpace X]

/-- Every set strongly starcompact space is set starcompact. -/
instance (priority := 100) IsSetStronglyStarCompactSpace.toIsSetStarCompactSpace
    [IsSetStronglyStarCompactSpace X] : IsSetStarCompactSpace X where
  exists_finite_subset_coverStar A 𝒰 h𝒰 hcov := by
    obtain ⟨F, hFcl, hFfin, hAcov⟩ :=
      IsSetStronglyStarCompactSpace.exists_finite_subset_closure_coverStar A 𝒰 h𝒰 hcov
    have : Finite F := hFfin.to_subtype
    choose U hU𝒰 hxU using fun x : F ↦ mem_sUnion.mp (hcov (hFcl x.2))
    refine ⟨range U, by rintro _ ⟨x, rfl⟩; exact hU𝒰 x, finite_range U, hAcov.trans ?_⟩
    exact coverStar_mono_left fun x hx ↦ mem_sUnion.mpr ⟨U ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hxU _⟩

/-- Every set strongly starcompact space is set strongly star-Lindelöf. -/
instance (priority := 100) IsSetStronglyStarCompactSpace.toIsSetStronglyStarLindelofSpace
    [IsSetStronglyStarCompactSpace X] : IsSetStronglyStarLindelofSpace X where
  exists_countable_subset_closure_coverStar A 𝒰 h𝒰 hcov :=
    let ⟨F, hFcl, hFfin, hAcov⟩ :=
      IsSetStronglyStarCompactSpace.exists_finite_subset_closure_coverStar A 𝒰 h𝒰 hcov
    ⟨F, hFcl, hFfin.countable, hAcov⟩

/-- Every set starcompact space is set star-Lindelöf. -/
instance (priority := 100) IsSetStarCompactSpace.toIsSetStarLindelofSpace
    [IsSetStarCompactSpace X] : IsSetStarLindelofSpace X where
  exists_countable_subset_coverStar A 𝒰 h𝒰 hcov :=
    let ⟨𝒱, h𝒱sub, h𝒱fin, hAcov⟩ :=
      IsSetStarCompactSpace.exists_finite_subset_coverStar A 𝒰 h𝒰 hcov
    ⟨𝒱, h𝒱sub, h𝒱fin.countable, hAcov⟩

/-- Every Lindelöf space is set strongly star-Lindelöf. -/
instance (priority := 100) _root_.LindelofSpace.toIsSetStronglyStarLindelofSpace
    [LindelofSpace X] : IsSetStronglyStarLindelofSpace X where
  exists_countable_subset_closure_coverStar A 𝒰 h𝒰 hcov := by
    obtain ⟨r, hrcnt, hrcov⟩ := isClosed_closure.isLindelof.elim_countable_subcover
      (fun U : 𝒰 ↦ U.1) (fun U ↦ h𝒰 U.1 U.2) (by rwa [← sUnion_eq_iUnion])
    let ℛ : Set 𝒰 := {U ∈ r | (closure A ∩ U.1).Nonempty}
    have : Countable ℛ := (hrcnt.mono (sep_subset _ _)).to_subtype
    choose x hxcl hxU using fun U : ℛ ↦ U.2.2
    refine ⟨range x, by rintro _ ⟨U, rfl⟩; exact hxcl U, countable_range x, fun a ha ↦ ?_⟩
    obtain ⟨U, hUr, haU⟩ := mem_iUnion₂.mp (hrcov (subset_closure ha))
    refine mem_coverStar_iff.mpr ⟨U.1, U.2, haU, x ⟨U, hUr, a, subset_closure ha, haU⟩, ?_,
      mem_range_self _⟩
    exact hxU ⟨U, hUr, a, subset_closure ha, haU⟩

/-- Every countably compact space is set strongly starcompact (without separation axioms). -/
instance (priority := 100) _root_.CountablyCompactSpace.toIsSetStronglyStarCompactSpace
    [CountablyCompactSpace X] : IsSetStronglyStarCompactSpace X where
  exists_finite_subset_closure_coverStar A 𝒰 h𝒰 hcov := by
    classical
    by_contra hno
    have hmiss : ∀ F : Finset X, (F : Set X) ⊆ closure A →
        ∃ y ∈ A, y ∉ coverStar (F : Set X) 𝒰 :=
      fun F hFcl ↦ by
        by_contra hall
        push Not at hall
        exact hno ⟨F, hFcl, F.finite_toSet, hall⟩
    let step : {F : Finset X // (F : Set X) ⊆ closure A} →
        {F : Finset X // (F : Set X) ⊆ closure A} := fun p ↦
      let h := Classical.choose_spec (hmiss p.1 p.2)
      ⟨insert (Classical.choose (hmiss p.1 p.2)) p.1, by
        rw [Finset.coe_insert]
        exact insert_subset (subset_closure h.1) p.2⟩
    let P : ℕ → {F : Finset X // (F : Set X) ⊆ closure A} :=
      Nat.rec ⟨∅, by simp⟩ fun _ p ↦ step p
    let x : ℕ → X := fun n ↦ Classical.choose (hmiss (P n).1 (P n).2)
    have hxA : ∀ n, x n ∈ A := fun n ↦ (Classical.choose_spec (hmiss (P n).1 (P n).2)).1
    have hx_not : ∀ n, x n ∉ coverStar ((P n).1 : Set X) 𝒰 := fun n ↦
      (Classical.choose_spec (hmiss (P n).1 (P n).2)).2
    have hP_mono : ∀ ⦃m n : ℕ⦄, m ≤ n → ((P m).1 : Set X) ⊆ (P n).1 := fun m n hmn ↦
      Nat.leRec Subset.rfl
        (fun _ _ ih ↦ ih.trans (Finset.coe_subset.mpr (Finset.subset_insert _ _))) hmn
    have hx_mem_P : ∀ ⦃i j : ℕ⦄, i < j → x i ∈ ((P j).1 : Set X) := fun i j hij ↦
      hP_mono (Nat.succ_le_of_lt hij) (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    have hsep : ∀ ⦃i j : ℕ⦄, i < j → x j ∉ coverStar {x i} 𝒰 := fun i j hij hmem ↦
      hx_not j (coverStar_mono_left (singleton_subset_iff.mpr (hx_mem_P hij)) hmem)
    have hsub : ∀ U ∈ 𝒰, ∀ i j : ℕ, x i ∈ U → x j ∈ U → i = j := fun U hU i j hxi hxj ↦ by
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact False.elim (hsep hij (mem_coverStar_iff.mpr ⟨U, hU, hxj, x i, hxi, rfl⟩))
      · rfl
      · exact False.elim (hsep hji (mem_coverStar_iff.mpr ⟨U, hU, hxi, x j, hxj, rfl⟩))
    have hx_inj : Injective x := fun i j hij ↦ by
      obtain ⟨U, hU, hxi⟩ := mem_sUnion.mp (hcov (subset_closure (hxA i)))
      exact hsub U hU i j hxi (hij ▸ hxi)
    let V : ℕ → Set X := fun n ↦ coverStar {x n} 𝒰
    have hV_open : ∀ n, IsOpen (V n) := fun n ↦ by
      dsimp only [V]
      rw [coverStar_def]
      exact isOpen_sUnion fun U hU ↦ h𝒰 U (mem_ofPred_eq.mp hU).1
    have hV_cov : closure (range x) ⊆ ⋃ n, V n := by
      intro z hz
      obtain ⟨U, hU, hzU⟩ := mem_sUnion.mp (hcov (closure_mono (range_subset_iff.mpr hxA) hz))
      obtain ⟨w, hwU, hw_rng⟩ := nonempty_def.mp (mem_closure_iff.mp hz U (h𝒰 U hU) hzU)
      obtain ⟨n, rfl⟩ := hw_rng
      exact mem_iUnion.mpr ⟨n, mem_coverStar_iff.mpr ⟨U, hU, hzU, x n, hwU, rfl⟩⟩
    obtain ⟨s, hs⟩ := isClosed_closure.isCountablyCompact.elim_finite_subcover hV_open hV_cov
    let N : ℕ := s.sup id + 1
    obtain ⟨n, hns, hxNV⟩ := mem_iUnion₂.mp (hs (subset_closure (mem_range_self N)))
    have hn_lt : n < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hns)
    exact hsep hn_lt hxNV

/-- Every countably compact space is set strongly star-Lindelöf. -/
instance (priority := 100) _root_.CountablyCompactSpace.toIsSetStronglyStarLindelofSpace
    [CountablyCompactSpace X] : IsSetStronglyStarLindelofSpace X :=
  inferInstance

/-- Every set strongly star-Lindelöf space is set star-Lindelöf. -/
instance (priority := 100) IsSetStronglyStarLindelofSpace.toIsSetStarLindelofSpace
    [IsSetStronglyStarLindelofSpace X] : IsSetStarLindelofSpace X where
  exists_countable_subset_coverStar A 𝒰 h𝒰 hcov := by
    obtain ⟨F, hFcl, hFcnt, hAcov⟩ :=
      IsSetStronglyStarLindelofSpace.exists_countable_subset_closure_coverStar A 𝒰 h𝒰 hcov
    have : Countable F := hFcnt.to_subtype
    choose U hU𝒰 hxU using fun x : F ↦ mem_sUnion.mp (hcov (hFcl x.2))
    refine ⟨range U, by rintro _ ⟨x, rfl⟩; exact hU𝒰 x, countable_range U, hAcov.trans ?_⟩
    exact coverStar_mono_left fun x hx ↦ mem_sUnion.mpr ⟨U ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hxU _⟩

/-- Every set strongly star-Lindelöf space is strongly star-Lindelöf. -/
instance (priority := 100) IsSetStronglyStarLindelofSpace.toIsStronglyStarLindelofSpace
    [IsSetStronglyStarLindelofSpace X] : IsStronglyStarLindelofSpace X where
  exists_countable_set_coverStar 𝒰 h𝒰 := by
    obtain ⟨F, _, hFcnt, hcov⟩ :=
      IsSetStronglyStarLindelofSpace.exists_countable_subset_closure_coverStar Set.univ 𝒰
        (fun U hU ↦ h𝒰.isOpen hU) (by rw [closure_univ, h𝒰.sUnion_eq_univ])
    exact ⟨F, hFcnt, eq_univ_iff_forall.mpr fun x ↦ hcov (mem_univ x)⟩

/-- Every set star-Lindelöf space is star-Lindelöf. -/
instance (priority := 100) IsSetStarLindelofSpace.toIsStarLindelofSpace
    [IsSetStarLindelofSpace X] : IsStarLindelofSpace X where
  exists_countable_subset_coverStar 𝒰 h𝒰 := by
    obtain ⟨𝒱, h𝒱sub, h𝒱cnt, hcov⟩ :=
      IsSetStarLindelofSpace.exists_countable_subset_coverStar Set.univ 𝒰
        (fun U hU ↦ h𝒰.isOpen hU) (by rw [closure_univ, h𝒰.sUnion_eq_univ])
    exact ⟨𝒱, h𝒱sub, h𝒱cnt, eq_univ_iff_forall.mpr fun x ↦ hcov (mem_univ x)⟩

/-- Every set strongly starcompact space is strongly starcompact. -/
instance (priority := 100) IsSetStronglyStarCompactSpace.toIsStronglyStarCompactSpace
    [IsSetStronglyStarCompactSpace X] : IsStronglyStarCompactSpace X where
  exists_finite_set_coverStar 𝒰 h𝒰 := by
    obtain ⟨F, _, hFfin, hcov⟩ :=
      IsSetStronglyStarCompactSpace.exists_finite_subset_closure_coverStar Set.univ 𝒰
        (fun U hU ↦ h𝒰.isOpen hU) (by rw [closure_univ, h𝒰.sUnion_eq_univ])
    exact ⟨F, hFfin, eq_univ_iff_forall.mpr fun x ↦ hcov (mem_univ x)⟩

/-- Every set starcompact space is starcompact. -/
instance (priority := 100) IsSetStarCompactSpace.toIsStarCompactSpace
    [IsSetStarCompactSpace X] : IsStarCompactSpace X where
  exists_finite_subset_coverStar 𝒰 h𝒰 := by
    obtain ⟨𝒱, h𝒱sub, h𝒱fin, hcov⟩ :=
      IsSetStarCompactSpace.exists_finite_subset_coverStar Set.univ 𝒰
        (fun U hU ↦ h𝒰.isOpen hU) (by rw [closure_univ, h𝒰.sUnion_eq_univ])
    exact ⟨𝒱, h𝒱sub, h𝒱fin, eq_univ_iff_forall.mpr fun x ↦ hcov (mem_univ x)⟩

/-- Every set star-Lindelöf space is nearly set star-Lindelöf. -/
instance (priority := 100) IsSetStarLindelofSpace.toIsNearlySetStarLindelofSpace
    [IsSetStarLindelofSpace X] : IsNearlySetStarLindelofSpace X where
  exists_countable_subset_coverStar_of_isOpenCover A 𝒰 h𝒰 :=
    IsSetStarLindelofSpace.exists_countable_subset_coverStar A 𝒰
      (fun _ hU ↦ h𝒰.isOpen hU) (h𝒰.sUnion_eq_univ ▸ subset_univ _)

/-- Every set strongly star-Lindelöf space is nearly set strongly star-Lindelöf. -/
instance (priority := 100) IsSetStronglyStarLindelofSpace.toIsNearlySetStronglyStarLindelofSpace
    [IsSetStronglyStarLindelofSpace X] : IsNearlySetStronglyStarLindelofSpace X where
  exists_countable_set_coverStar_of_isOpenCover A 𝒰 h𝒰 := by
    obtain ⟨F, _, hFcnt, hcov⟩ :=
      IsSetStronglyStarLindelofSpace.exists_countable_subset_closure_coverStar A 𝒰
        (fun _ hU ↦ h𝒰.isOpen hU) (h𝒰.sUnion_eq_univ ▸ subset_univ _)
    exact ⟨F, hFcnt, hcov⟩

/-- Every nearly set strongly star-Lindelöf space is nearly set star-Lindelöf. -/
instance (priority := 100) IsNearlySetStronglyStarLindelofSpace.toIsNearlySetStarLindelofSpace
    [IsNearlySetStronglyStarLindelofSpace X] : IsNearlySetStarLindelofSpace X where
  exists_countable_subset_coverStar_of_isOpenCover A 𝒰 h𝒰 := by
    obtain ⟨F, hFcnt, hAcov⟩ :=
      IsNearlySetStronglyStarLindelofSpace.exists_countable_set_coverStar_of_isOpenCover A 𝒰 h𝒰
    have : Countable F := hFcnt.to_subtype
    choose U hU𝒰 hxU using fun x : F ↦ h𝒰.exists_mem x.1
    refine ⟨range U, by rintro _ ⟨x, rfl⟩; exact hU𝒰 x, countable_range U, hAcov.trans ?_⟩
    exact coverStar_mono_left fun x hx ↦ mem_sUnion.mpr ⟨U ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hxU _⟩

end SetStarHierarchy

/-! ### TFAE characterizations on regular para-Lindelöf and meta-Lindelöf spaces -/

section SetStarTFAE

variable {X : Type*} [TopologicalSpace X]

/-- In a $\mathrm{T}_3$ (regular Hausdorff) para-Lindelöf topological space $X$, Lindelöfness, set
strong star-Lindelöfness, set star-Lindelöfness, strong star-Lindelöfness, and star-Lindelöfness
are all equivalent. -/
theorem t3Space_paraLindelofSpace_starLindelof_tfae [T3Space X] [ParaLindelofSpace X] :
    List.TFAE [
      LindelofSpace X,
      IsSetStronglyStarLindelofSpace X,
      IsSetStarLindelofSpace X,
      IsStronglyStarLindelofSpace X,
      IsStarLindelofSpace X
    ] := by
  tfae_have 1 → 2 := fun _ ↦ inferInstance
  tfae_have 2 → 3 := fun _ ↦ inferInstance
  tfae_have 3 → 5 := fun _ ↦ inferInstance
  tfae_have 2 → 4 := fun _ ↦ inferInstance
  tfae_have 4 → 5 := fun _ ↦ inferInstance
  tfae_have 5 → 1 := fun _ ↦
    lindelofSpace_of_t3Space_paraLindelofSpace_isStarLindelofSpace
  tfae_finish

/-- In a meta-Lindelöf topological space $X$, Lindelöfness, set strong star-Lindelöfness, and
strong star-Lindelöfness are equivalent. -/
theorem metaLindelofSpace_starLindelof_tfae [MetaLindelofSpace X] :
    List.TFAE [
      LindelofSpace X,
      IsSetStronglyStarLindelofSpace X,
      IsStronglyStarLindelofSpace X
    ] := by
  tfae_have 1 → 2 := fun _ ↦ inferInstance
  tfae_have 2 → 3 := fun _ ↦ inferInstance
  tfae_have 3 → 1 := fun _ ↦
    lindelofSpace_of_metaLindelofSpace_isStronglyStarLindelofSpace
  tfae_finish

end SetStarTFAE

/-! ### Homeomorphisms, clopen subspaces, continuous images, and preimages -/

section Permanence

private theorem isSetStarLindelofSpace_of_homeomorph {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (φ : A ≃ₜ B) (hA : IsSetStarLindelofSpace A) :
    IsSetStarLindelofSpace B := by
  refine ⟨fun S 𝒰 h𝒰 hcov ↦ ?_⟩
  let 𝒰' : Set (Set A) := (fun U : Set B ↦ φ ⁻¹' U) '' 𝒰
  have h𝒰' : ∀ U' ∈ 𝒰', IsOpen U' := by
    rintro _ ⟨U, hU, rfl⟩
    exact (h𝒰 U hU).preimage φ.continuous
  have hcov' : closure (φ ⁻¹' S) ⊆ ⋃₀ 𝒰' := by
    rw [← φ.preimage_closure]
    intro a ha
    obtain ⟨U, hU, hφa⟩ := mem_sUnion.mp (hcov ha)
    exact mem_sUnion.mpr ⟨φ ⁻¹' U, ⟨U, hU, rfl⟩, hφa⟩
  obtain ⟨𝒱', h𝒱'sub, h𝒱'cnt, hScov'⟩ :=
    hA.exists_countable_subset_coverStar (φ ⁻¹' S) 𝒰' h𝒰' hcov'
  have : Countable 𝒱' := h𝒱'cnt.to_subtype
  choose g hg𝒰 hg_eq using fun V' : 𝒱' ↦ h𝒱'sub V'.2
  refine ⟨range g, by rintro _ ⟨V', rfl⟩; exact hg𝒰 V', countable_range g, fun y hyS ↦ ?_⟩
  obtain ⟨V', hV'𝒰', hφyV', a, haV', ha𝒱'⟩ :=
    mem_coverStar_iff.mp (hScov' (show φ.symm y ∈ φ ⁻¹' S by simpa using hyS))
  obtain ⟨U, hU, rfl⟩ := hV'𝒰'
  obtain ⟨W', hW', haW'⟩ := mem_sUnion.mp ha𝒱'
  refine mem_coverStar_iff.mpr ⟨U, hU, by simpa using hφyV', φ a, haV', mem_sUnion.mpr ?_⟩
  refine ⟨g ⟨W', hW'⟩, ⟨⟨W', hW'⟩, rfl⟩, ?_⟩
  have hW'_eq : φ ⁻¹' g ⟨W', hW'⟩ = W' := hg_eq ⟨W', hW'⟩
  have ha_pre : a ∈ φ ⁻¹' g ⟨W', hW'⟩ := hW'_eq.symm ▸ haW'
  exact ha_pre

private theorem isSetStronglyStarLindelofSpace_of_homeomorph {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (φ : A ≃ₜ B)
    (hA : IsSetStronglyStarLindelofSpace A) : IsSetStronglyStarLindelofSpace B := by
  refine ⟨fun S 𝒰 h𝒰 hcov ↦ ?_⟩
  let 𝒰' : Set (Set A) := (fun U : Set B ↦ φ ⁻¹' U) '' 𝒰
  have h𝒰' : ∀ U' ∈ 𝒰', IsOpen U' := by
    rintro _ ⟨U, hU, rfl⟩
    exact (h𝒰 U hU).preimage φ.continuous
  have hcov' : closure (φ ⁻¹' S) ⊆ ⋃₀ 𝒰' := by
    rw [← φ.preimage_closure]
    intro a ha
    obtain ⟨U, hU, hφa⟩ := mem_sUnion.mp (hcov ha)
    exact mem_sUnion.mpr ⟨φ ⁻¹' U, ⟨U, hU, rfl⟩, hφa⟩
  obtain ⟨F, hFcl, hFcnt, hScov'⟩ :=
    hA.exists_countable_subset_closure_coverStar (φ ⁻¹' S) 𝒰' h𝒰' hcov'
  refine ⟨φ '' F, ?_, hFcnt.image φ, fun y hyS ↦ ?_⟩
  · rintro _ ⟨a, haF, rfl⟩
    have ha_img : φ a ∈ φ '' closure (φ ⁻¹' S) := mem_image_of_mem φ (hFcl haF)
    rw [φ.image_closure, φ.surjective.image_preimage] at ha_img
    exact ha_img
  · obtain ⟨V', hV'𝒰', hφyV', a, haV', haF⟩ :=
      mem_coverStar_iff.mp (hScov' (show φ.symm y ∈ φ ⁻¹' S by simpa using hyS))
    obtain ⟨U, hU, rfl⟩ := hV'𝒰'
    exact mem_coverStar_iff.mpr ⟨U, hU, by simpa using hφyV', φ a, haV', mem_image_of_mem φ haF⟩

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Set star-Lindelöfness is invariant under homeomorphisms. -/
theorem _root_.Homeomorph.isSetStarLindelofSpace_iff (e : X ≃ₜ Y) :
    IsSetStarLindelofSpace X ↔ IsSetStarLindelofSpace Y :=
  ⟨isSetStarLindelofSpace_of_homeomorph e, isSetStarLindelofSpace_of_homeomorph e.symm⟩

/-- Set strong star-Lindelöfness is invariant under homeomorphisms. -/
theorem _root_.Homeomorph.isSetStronglyStarLindelofSpace_iff (e : X ≃ₜ Y) :
    IsSetStronglyStarLindelofSpace X ↔ IsSetStronglyStarLindelofSpace Y :=
  ⟨isSetStronglyStarLindelofSpace_of_homeomorph e,
    isSetStronglyStarLindelofSpace_of_homeomorph e.symm⟩

/-- Every clopen subspace of a set star-Lindelöf space is set star-Lindelöf. -/
theorem _root_.IsClopen.isSetStarLindelofSpace [IsSetStarLindelofSpace X] {A : Set X}
    (hA : IsClopen A) : IsSetStarLindelofSpace A := by
  refine ⟨fun B 𝒰 h𝒰 hcov ↦ ?_⟩
  let 𝒰' : Set (Set X) := (fun U : Set A ↦ Subtype.val '' U) '' 𝒰
  have h𝒰' : ∀ U' ∈ 𝒰', IsOpen U' := by
    rintro _ ⟨U, hU, rfl⟩
    exact hA.isOpen.isOpenMap_subtype_val U (h𝒰 U hU)
  have hcl_eq : closure (Subtype.val '' B) = Subtype.val '' closure B :=
    hA.isClosed.isClosedEmbedding_subtypeVal.closure_image_eq B
  have hcov' : closure (Subtype.val '' B) ⊆ ⋃₀ 𝒰' := by
    rw [hcl_eq]
    rintro _ ⟨b, hbcl, rfl⟩
    obtain ⟨U, hU, hbU⟩ := mem_sUnion.mp (hcov hbcl)
    exact mem_sUnion.mpr ⟨Subtype.val '' U, ⟨U, hU, rfl⟩, mem_image_of_mem Subtype.val hbU⟩
  obtain ⟨𝒱', h𝒱'sub, h𝒱'cnt, hBcov'⟩ :=
    IsSetStarLindelofSpace.exists_countable_subset_coverStar (Subtype.val '' B) 𝒰' h𝒰' hcov'
  have : Countable 𝒱' := h𝒱'cnt.to_subtype
  choose g hg𝒰 hg_eq using fun V' : 𝒱' ↦ h𝒱'sub V'.2
  refine ⟨range g, by rintro _ ⟨V', rfl⟩; exact hg𝒰 V', countable_range g, fun b hbB ↦ ?_⟩
  obtain ⟨V', hV'𝒰', hbV', x, hxV', hx𝒱'⟩ :=
    mem_coverStar_iff.mp (hBcov' (mem_image_of_mem Subtype.val hbB))
  obtain ⟨U, hU, rfl⟩ := hV'𝒰'
  obtain ⟨y, hyU, hyx⟩ := hxV'
  obtain ⟨W', hW', hxW'⟩ := mem_sUnion.mp hx𝒱'
  have hW'_eq : Subtype.val '' g ⟨W', hW'⟩ = W' := hg_eq ⟨W', hW'⟩
  have hxW'_img : x ∈ Subtype.val '' g ⟨W', hW'⟩ := hW'_eq.symm ▸ hxW'
  obtain ⟨z, hzW', hzx⟩ := hxW'_img
  have hyz : y = z := Subtype.ext (hyx.trans hzx.symm)
  refine mem_coverStar_iff.mpr ⟨U, hU, Subtype.val_injective.mem_set_image.mp hbV', y, hyU, ?_⟩
  exact mem_sUnion.mpr ⟨g ⟨W', hW'⟩, ⟨⟨W', hW'⟩, rfl⟩, hyz ▸ hzW'⟩

/-- Every clopen subspace of a set strongly star-Lindelöf space is set strongly star-Lindelöf. -/
theorem _root_.IsClopen.isSetStronglyStarLindelofSpace [IsSetStronglyStarLindelofSpace X]
    {A : Set X} (hA : IsClopen A) : IsSetStronglyStarLindelofSpace A := by
  refine ⟨fun B 𝒰 h𝒰 hcov ↦ ?_⟩
  let 𝒰' : Set (Set X) := (fun U : Set A ↦ Subtype.val '' U) '' 𝒰
  have h𝒰' : ∀ U' ∈ 𝒰', IsOpen U' := by
    rintro _ ⟨U, hU, rfl⟩
    exact hA.isOpen.isOpenMap_subtype_val U (h𝒰 U hU)
  have hcl_eq : closure (Subtype.val '' B) = Subtype.val '' closure B :=
    hA.isClosed.isClosedEmbedding_subtypeVal.closure_image_eq B
  have hcov' : closure (Subtype.val '' B) ⊆ ⋃₀ 𝒰' := by
    rw [hcl_eq]
    rintro _ ⟨b, hbcl, rfl⟩
    obtain ⟨U, hU, hbU⟩ := mem_sUnion.mp (hcov hbcl)
    exact mem_sUnion.mpr ⟨Subtype.val '' U, ⟨U, hU, rfl⟩, mem_image_of_mem Subtype.val hbU⟩
  obtain ⟨F', hF'cl, hF'cnt, hBcov'⟩ :=
    IsSetStronglyStarLindelofSpace.exists_countable_subset_closure_coverStar
      (Subtype.val '' B) 𝒰' h𝒰' hcov'
  refine ⟨Subtype.val ⁻¹' F', ?_, hF'cnt.preimage Subtype.val_injective, fun b hbB ↦ ?_⟩
  · intro a ha
    have ha_img : (a : X) ∈ Subtype.val '' closure B := hcl_eq ▸ hF'cl ha
    exact Subtype.val_injective.mem_set_image.mp ha_img
  · obtain ⟨V', hV'𝒰', hbV', x, hxV', hxF'⟩ :=
      mem_coverStar_iff.mp (hBcov' (mem_image_of_mem Subtype.val hbB))
    obtain ⟨U, hU, rfl⟩ := hV'𝒰'
    obtain ⟨y, hyU, rfl⟩ := hxV'
    exact mem_coverStar_iff.mpr
      ⟨U, hU, Subtype.val_injective.mem_set_image.mp hbV', y, hyU, hxF'⟩

/-- An uncountable discrete topological space is not set star-Lindelöf. -/
theorem not_isSetStarLindelofSpace_of_discreteTopology_of_not_countable
    [DiscreteTopology X] (hX : ¬ (Set.univ : Set X).Countable) :
    ¬ IsSetStarLindelofSpace X := by
  intro hSL
  let 𝒰 : Set (Set X) := range fun x : X ↦ ({x} : Set X)
  obtain ⟨𝒱, h𝒱sub, h𝒱cnt, hcov⟩ :=
    hSL.exists_countable_subset_coverStar Set.univ 𝒰 (fun _ _ ↦ isOpen_discrete _)
      (fun x _ ↦ mem_sUnion.mpr ⟨{x}, ⟨x, rfl⟩, rfl⟩)
  have h𝒱_sUnion : (⋃₀ 𝒱).Countable := h𝒱cnt.sUnion fun V hV ↦ by
    obtain ⟨x, rfl⟩ := h𝒱sub hV
    exact countable_singleton x
  apply hX
  refine h𝒱_sUnion.mono fun x _ ↦ ?_
  obtain ⟨U, ⟨y, rfl⟩, hxU, z, hzU, hz𝒱⟩ := mem_coverStar_iff.mp (hcov (mem_univ x))
  rw [mem_singleton_iff] at hxU hzU
  subst hxU hzU
  exact hz𝒱

/-- Every continuous surjective image of a set star-Lindelöf space is set star-Lindelöf. -/
theorem IsSetStarLindelofSpace.of_continuous_surjective [IsSetStarLindelofSpace X]
    {f : X → Y} (hf_cont : Continuous f) (hf_surj : Surjective f) :
    IsSetStarLindelofSpace Y := by
  refine ⟨fun B 𝒱 h𝒱 hcov ↦ ?_⟩
  let 𝒰 : Set (Set X) := (fun V : Set Y ↦ f ⁻¹' V) '' 𝒱
  have h𝒰 : ∀ U ∈ 𝒰, IsOpen U := by
    rintro _ ⟨V, hV, rfl⟩
    exact (h𝒱 V hV).preimage hf_cont
  have hcov' : closure (f ⁻¹' B) ⊆ ⋃₀ 𝒰 := by
    refine (hf_cont.closure_preimage_subset B).trans fun x hx ↦ ?_
    obtain ⟨V, hV, hfxV⟩ := mem_sUnion.mp (hcov hx)
    exact mem_sUnion.mpr ⟨f ⁻¹' V, ⟨V, hV, rfl⟩, hfxV⟩
  obtain ⟨𝒰', h𝒰'sub, h𝒰'cnt, hAcov⟩ :=
    IsSetStarLindelofSpace.exists_countable_subset_coverStar (f ⁻¹' B) 𝒰 h𝒰 hcov'
  have : Countable 𝒰' := h𝒰'cnt.to_subtype
  choose g hg𝒱 hg_eq using fun U' : 𝒰' ↦ h𝒰'sub U'.2
  refine ⟨range g, by rintro _ ⟨U', rfl⟩; exact hg𝒱 U', countable_range g, fun y hyB ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf_surj y
  obtain ⟨U, hU𝒰, hxU, z, hzU, hz𝒰'⟩ := mem_coverStar_iff.mp (hAcov hyB)
  obtain ⟨V, hV, rfl⟩ := hU𝒰
  obtain ⟨W', hW', hzW'⟩ := mem_sUnion.mp hz𝒰'
  have hW'_eq : f ⁻¹' g ⟨W', hW'⟩ = W' := hg_eq ⟨W', hW'⟩
  have hz_pre : z ∈ f ⁻¹' g ⟨W', hW'⟩ := hW'_eq.symm ▸ hzW'
  exact mem_coverStar_iff.mpr
    ⟨V, hV, hxU, f z, hzU, mem_sUnion.mpr ⟨g ⟨W', hW'⟩, ⟨⟨W', hW'⟩, rfl⟩, hz_pre⟩⟩

/-- Every continuous surjective image of a set strongly star-Lindelöf space is set strongly
star-Lindelöf. -/
theorem IsSetStronglyStarLindelofSpace.of_continuous_surjective
    [IsSetStronglyStarLindelofSpace X] {f : X → Y}
    (hf_cont : Continuous f) (hf_surj : Surjective f) :
    IsSetStronglyStarLindelofSpace Y := by
  refine ⟨fun B 𝒱 h𝒱 hcov ↦ ?_⟩
  let 𝒰 : Set (Set X) := (fun V : Set Y ↦ f ⁻¹' V) '' 𝒱
  have h𝒰 : ∀ U ∈ 𝒰, IsOpen U := by
    rintro _ ⟨V, hV, rfl⟩
    exact (h𝒱 V hV).preimage hf_cont
  have hcov' : closure (f ⁻¹' B) ⊆ ⋃₀ 𝒰 := by
    refine (hf_cont.closure_preimage_subset B).trans fun x hx ↦ ?_
    obtain ⟨V, hV, hfxV⟩ := mem_sUnion.mp (hcov hx)
    exact mem_sUnion.mpr ⟨f ⁻¹' V, ⟨V, hV, rfl⟩, hfxV⟩
  obtain ⟨F, hFcl, hFcnt, hAcov⟩ :=
    IsSetStronglyStarLindelofSpace.exists_countable_subset_closure_coverStar (f ⁻¹' B) 𝒰 h𝒰 hcov'
  refine ⟨f '' F, ?_, hFcnt.image f, fun y hyB ↦ ?_⟩
  · rintro _ ⟨x, hxF, rfl⟩
    exact hf_cont.closure_preimage_subset B (hFcl hxF)
  · obtain ⟨x, rfl⟩ := hf_surj y
    obtain ⟨U, hU𝒰, hxU, z, hzU, hzF⟩ := mem_coverStar_iff.mp (hAcov hyB)
    obtain ⟨V, hV, rfl⟩ := hU𝒰
    exact mem_coverStar_iff.mpr ⟨V, hV, hxU, f z, hzU, mem_image_of_mem f hzF⟩

/-- A map $f : X \to Y$ between topological spaces is **perfect** if it is continuous, closed,
surjective, and has compact fibers $f^{-1}(\{y\})$ for all $y \in Y$. -/
def IsPerfectMap (f : X → Y) : Prop :=
  Continuous f ∧ IsClosedMap f ∧ Surjective f ∧ ∀ y : Y, IsCompact (f ⁻¹' {y})

theorem isPerfectMap_iff (f : X → Y) :
    IsPerfectMap f ↔
      Continuous f ∧ IsClosedMap f ∧ Surjective f ∧ ∀ y : Y, IsCompact (f ⁻¹' {y}) :=
  Iff.rfl

/-- If $f : X \to Y$ is a continuous, open, closed, finite-to-one map into a set strongly
star-Lindelöf space $Y$, then $X$ is nearly set strongly star-Lindelöf. -/
theorem IsNearlySetStronglyStarLindelofSpace.of_open_closed_finite_to_one
    [IsSetStronglyStarLindelofSpace Y] {f : X → Y}
    (hf_open : IsOpenMap f) (hf_closed : IsClosedMap f)
    (hf_fin : ∀ y : Y, (f ⁻¹' {y}).Finite) :
    IsNearlySetStronglyStarLindelofSpace X := by
  refine ⟨fun A 𝒰 h𝒰 ↦ ?_⟩
  let B : Set Y := f '' A
  have hex : ∀ y : closure B, ∃ ℱ : Finset (Set X),
      (∀ U ∈ ℱ, U ∈ 𝒰 ∧ (U ∩ (f ⁻¹' {y.1})).Nonempty) ∧
        f ⁻¹' {y.1} ⊆ ⋃ U ∈ ℱ, U := by
    intro y
    have : Finite (f ⁻¹' {y.1}) := (hf_fin y.1).to_subtype
    have : Fintype (f ⁻¹' {y.1}) := Fintype.ofFinite _
    choose U hU𝒰 hxU using fun x : (f ⁻¹' {y.1}) ↦ h𝒰.exists_mem x.1
    classical
    refine ⟨Finset.univ.image U, ?_, fun x hx ↦ ?_⟩
    · intro W hW
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hW
      exact ⟨hU𝒰 x, x.1, hxU x, x.2⟩
    · refine mem_iUnion₂.mpr ⟨U ⟨x, hx⟩, ?_, hxU ⟨x, hx⟩⟩
      exact Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩
  choose ℱ hℱ_prop hℱ_cov using hex
  let O : closure B → Set Y := fun y ↦ (f '' (⋃ U ∈ ℱ y, U)ᶜ)ᶜ
  have hO_open : ∀ y : closure B, IsOpen (O y) := fun y ↦
    (hf_closed _
      (isOpen_biUnion fun U hU ↦ h𝒰.isOpen (hℱ_prop y U hU).1).isClosed_compl).isOpen_compl
  have hyO : ∀ y : closure B, y.1 ∈ O y := by
    intro y hy_img
    obtain ⟨x, hx_not, hxy⟩ := hy_img
    exact hx_not (hℱ_cov y hxy)
  let V : closure B → Set Y := fun y ↦ O y ∩ ⋂ U ∈ ℱ y, f '' U
  have hV_open : ∀ y : closure B, IsOpen (V y) := fun y ↦
    (hO_open y).inter
      (isOpen_biInter_finset fun U hU ↦ hf_open U (h𝒰.isOpen (hℱ_prop y U hU).1))
  have hyV : ∀ y : closure B, y.1 ∈ V y := fun y ↦
    ⟨hyO y, mem_iInter₂.mpr fun U hU ↦
      let ⟨x, hxU, hxy⟩ := (hℱ_prop y U hU).2; ⟨x, hxU, hxy⟩⟩
  have hV_pre : ∀ y : closure B, f ⁻¹' V y ⊆ ⋃ U ∈ ℱ y, U := by
    intro y x hx
    by_contra hx_not
    exact hx.1 ⟨x, hx_not, rfl⟩
  let 𝒱 : Set (Set Y) := range V
  have h𝒱_open : ∀ W ∈ 𝒱, IsOpen W := by
    rintro _ ⟨y, rfl⟩
    exact hV_open y
  have h𝒱_cov : closure B ⊆ ⋃₀ 𝒱 := fun y hy ↦
    mem_sUnion.mpr ⟨V ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, hyV ⟨y, hy⟩⟩
  obtain ⟨F, _, hFcnt, hBcov⟩ :=
    IsSetStronglyStarLindelofSpace.exists_countable_subset_closure_coverStar B 𝒱 h𝒱_open h𝒱_cov
  refine ⟨f ⁻¹' F, ?_, fun x hxA ↦ ?_⟩
  · have heq : f ⁻¹' F = ⋃ z ∈ F, f ⁻¹' {z} := by ext x; simp
    rw [heq]
    exact hFcnt.biUnion fun z _ ↦ (hf_fin z).countable
  · obtain ⟨W, ⟨y, rfl⟩, hfxW, z, hzW, hzF⟩ := mem_coverStar_iff.mp (hBcov ⟨x, hxA, rfl⟩)
    obtain ⟨U, hUℱ, hxU⟩ := mem_iUnion₂.mp (hV_pre y hfxW)
    have hz_fU : z ∈ f '' U := mem_iInter₂.mp hzW.2 U hUℱ
    obtain ⟨w, hwU, rfl⟩ := hz_fU
    exact mem_coverStar_iff.mpr ⟨U, (hℱ_prop y U hUℱ).1, hxU, w, hwU, hzF⟩

/-- If $f : X \to Y$ is a continuous, open, closed map with compact fibers into a set
star-Lindelöf space $Y$, then $X$ is nearly set star-Lindelöf. -/
theorem IsNearlySetStarLindelofSpace.of_open_closed_compact_fibers
    [IsSetStarLindelofSpace Y] {f : X → Y}
    (hf_open : IsOpenMap f) (hf_closed : IsClosedMap f)
    (hf_comp : ∀ y : Y, IsCompact (f ⁻¹' {y})) :
    IsNearlySetStarLindelofSpace X := by
  refine ⟨fun A 𝒰 h𝒰 ↦ ?_⟩
  let B : Set Y := f '' A
  have hex : ∀ y : closure B, ∃ ℱ : Finset (Set X),
      (∀ U ∈ ℱ, U ∈ 𝒰 ∧ (U ∩ (f ⁻¹' {y.1})).Nonempty) ∧
        f ⁻¹' {y.1} ⊆ ⋃ U ∈ ℱ, U := by
    intro y
    obtain ⟨t, ht⟩ := (hf_comp y.1).elim_finite_subcover (fun U : 𝒰 ↦ U.1)
      (fun U ↦ h𝒰.isOpen U.2) (fun x _ ↦ by
        obtain ⟨U, hU, hxU⟩ := h𝒰.exists_mem x
        exact mem_iUnion.mpr ⟨⟨U, hU⟩, hxU⟩)
    classical
    let t' : Finset 𝒰 := t.filter fun U ↦ (U.1 ∩ (f ⁻¹' {y.1})).Nonempty
    refine ⟨t'.image Subtype.val, ?_, fun x hx ↦ ?_⟩
    · intro W hW
      obtain ⟨U, hUt', rfl⟩ := Finset.mem_image.mp hW
      exact ⟨U.2, (Finset.mem_filter.mp hUt').2⟩
    · obtain ⟨U, hUt, hxU⟩ := mem_iUnion₂.mp (ht hx)
      have hUt' : U ∈ t' := Finset.mem_filter.mpr ⟨hUt, x, hxU, hx⟩
      exact mem_iUnion₂.mpr ⟨U.1, Finset.mem_image.mpr ⟨U, hUt', rfl⟩, hxU⟩
  choose ℱ hℱ_prop hℱ_cov using hex
  let O : closure B → Set Y := fun y ↦ (f '' (⋃ U ∈ ℱ y, U)ᶜ)ᶜ
  have hO_open : ∀ y : closure B, IsOpen (O y) := fun y ↦
    (hf_closed _
      (isOpen_biUnion fun U hU ↦ h𝒰.isOpen (hℱ_prop y U hU).1).isClosed_compl).isOpen_compl
  have hyO : ∀ y : closure B, y.1 ∈ O y := by
    intro y hy_img
    obtain ⟨x, hx_not, hxy⟩ := hy_img
    exact hx_not (hℱ_cov y hxy)
  let V : closure B → Set Y := fun y ↦ O y ∩ ⋂ U ∈ ℱ y, f '' U
  have hV_open : ∀ y : closure B, IsOpen (V y) := fun y ↦
    (hO_open y).inter
      (isOpen_biInter_finset fun U hU ↦ hf_open U (h𝒰.isOpen (hℱ_prop y U hU).1))
  have hyV : ∀ y : closure B, y.1 ∈ V y := fun y ↦
    ⟨hyO y, mem_iInter₂.mpr fun U hU ↦
      let ⟨x, hxU, hxy⟩ := (hℱ_prop y U hU).2; ⟨x, hxU, hxy⟩⟩
  have hV_pre : ∀ y : closure B, f ⁻¹' V y ⊆ ⋃ U ∈ ℱ y, U := by
    intro y x hx
    by_contra hx_not
    exact hx.1 ⟨x, hx_not, rfl⟩
  let 𝒱 : Set (Set Y) := range V
  have h𝒱_open : ∀ W ∈ 𝒱, IsOpen W := by
    rintro _ ⟨y, rfl⟩
    exact hV_open y
  have h𝒱_cov : closure B ⊆ ⋃₀ 𝒱 := fun y hy ↦
    mem_sUnion.mpr ⟨V ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, hyV ⟨y, hy⟩⟩
  obtain ⟨𝒱', h𝒱'sub, h𝒱'cnt, hBcov⟩ :=
    IsSetStarLindelofSpace.exists_countable_subset_coverStar B 𝒱 h𝒱_open h𝒱_cov
  have : Countable 𝒱' := h𝒱'cnt.to_subtype
  choose idx hidx using fun W : 𝒱' ↦ h𝒱'sub W.2
  let 𝒲 : Set (Set X) := ⋃ W : 𝒱', (ℱ (idx W) : Set (Set X))
  refine ⟨𝒲, ?_, countable_iUnion fun W ↦ (ℱ (idx W)).countable_toSet, fun x hxA ↦ ?_⟩
  · intro U hU
    obtain ⟨W, hUW⟩ := mem_iUnion.mp hU
    exact (hℱ_prop (idx W) U hUW).1
  · obtain ⟨W₀, ⟨y, rfl⟩, hfxW₀, z, hzW₀, hz𝒱'⟩ := mem_coverStar_iff.mp (hBcov ⟨x, hxA, rfl⟩)
    obtain ⟨U, hUℱ, hxU⟩ := mem_iUnion₂.mp (hV_pre y hfxW₀)
    have hz_fU : z ∈ f '' U := mem_iInter₂.mp hzW₀.2 U hUℱ
    obtain ⟨w, hwU, rfl⟩ := hz_fU
    obtain ⟨W₁, hW₁, hfwW₁⟩ := mem_sUnion.mp hz𝒱'
    have hw_in : w ∈ ⋃ U' ∈ ℱ (idx ⟨W₁, hW₁⟩), U' :=
      hV_pre (idx ⟨W₁, hW₁⟩) ((hidx ⟨W₁, hW₁⟩).symm ▸ hfwW₁)
    obtain ⟨U', hU'ℱ, hwU'⟩ := mem_iUnion₂.mp hw_in
    refine mem_coverStar_iff.mpr ⟨U, (hℱ_prop y U hUℱ).1, hxU, w, hwU, ?_⟩
    exact mem_sUnion.mpr ⟨U', mem_iUnion.mpr ⟨⟨W₁, hW₁⟩, hU'ℱ⟩, hwU'⟩

/-- If $f : X \to Y$ is an open perfect continuous map and $Y$ is set star-Lindelöf, then $X$ is
nearly set star-Lindelöf. -/
theorem IsNearlySetStarLindelofSpace.of_open_isPerfectMap
    [IsSetStarLindelofSpace Y] {f : X → Y}
    (hf_open : IsOpenMap f) (hf_perf : IsPerfectMap f) :
    IsNearlySetStarLindelofSpace X :=
  IsNearlySetStarLindelofSpace.of_open_closed_compact_fibers hf_open hf_perf.2.1 hf_perf.2.2.2

end Permanence

/-! ### Domain-authentic sharpness witnesses -/

section SharpnessWitnesses

/-- The countable discrete space $\mathbb{N}$ is set strongly star-Lindelöf. -/
theorem isSetStronglyStarLindelofSpace_nat : IsSetStronglyStarLindelofSpace ℕ :=
  inferInstance

/-- The countable discrete space $\mathbb{N}$ is not set starcompact. -/
theorem not_isSetStarCompactSpace_nat : ¬ IsSetStarCompactSpace ℕ := by
  intro hSC
  let 𝒰 : Set (Set ℕ) := range fun n : ℕ ↦ ({n} : Set ℕ)
  obtain ⟨𝒱, h𝒱sub, h𝒱fin, hcov⟩ :=
    hSC.exists_finite_subset_coverStar Set.univ 𝒰 (fun _ _ ↦ isOpen_discrete _)
      (fun n _ ↦ mem_sUnion.mpr ⟨{n}, ⟨n, rfl⟩, rfl⟩)
  have h𝒱_sUnion : (⋃₀ 𝒱).Finite := h𝒱fin.sUnion fun V hV ↦ by
    obtain ⟨n, rfl⟩ := h𝒱sub hV
    exact finite_singleton n
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset h𝒱_sUnion.toFinset
  obtain ⟨U, ⟨k, rfl⟩, hmk, r, hrk, hr𝒱⟩ := mem_coverStar_iff.mp (hcov (mem_univ m))
  rw [mem_singleton_iff] at hmk hrk
  subst hmk hrk
  exact hm (h𝒱_sUnion.mem_toFinset.mpr hr𝒱)

/-- The Mrówka–Isbell space $\Psi(\mathcal{A})$ for the canonical binary-tree almost disjoint
family `Topology.treeBranchFamily` is strongly star-Lindelöf (being separable). -/
theorem isStronglyStarLindelofSpace_psiSpace_treeBranchFamily :
    IsStronglyStarLindelofSpace (PsiSpace treeBranchFamily) := by
  have : TopologicalSpace.SeparableSpace (PsiSpace treeBranchFamily) := by
    refine ⟨⟨Set.range PsiSpace.nat, countable_range _, fun x ↦ ?_⟩⟩
    rw [mem_closure_iff]
    intro U hUo hxU
    rcases PsiSpace.eq_nat_or_rem x with ⟨n, rfl⟩ | ⟨A, rfl⟩
    · exact ⟨PsiSpace.nat n, hxU, ⟨n, rfl⟩⟩
    · obtain ⟨n, _, hnU⟩ :=
        ((isAlmostDisjointFamily_treeBranchFamily.infinite_of_mem A.2).sdiff
          (isOpen_psiSpace_iff.mp hUo A hxU)).nonempty
      exact ⟨PsiSpace.nat n, by by_contra hnot; exact hnU ⟨‹_›, hnot⟩, ⟨n, rfl⟩⟩
  exact inferInstance

/-- The Mrówka–Isbell space $\Psi(\mathcal{A})$ for the uncountable binary-tree almost disjoint
family `Topology.treeBranchFamily` is not set strongly star-Lindelöf. -/
theorem not_isSetStronglyStarLindelofSpace_psiSpace_treeBranchFamily :
    ¬ IsSetStronglyStarLindelofSpace (PsiSpace treeBranchFamily) := by
  intro hSSL
  let A : Set (PsiSpace treeBranchFamily) := Set.range PsiSpace.rem
  let 𝒰 : Set (Set (PsiSpace treeBranchFamily)) :=
    Set.range fun a : treeBranchFamily ↦ psiBasicNbhd a ∅
  have hA_closed : IsClosed A := by
    simpa [A] using isClosed_image_rem (Set.univ : Set treeBranchFamily)
  obtain ⟨F, hFcl, hFcnt, hAcov⟩ :=
    hSSL.exists_countable_subset_closure_coverStar A 𝒰
      (by rintro _ ⟨a, rfl⟩; exact isOpen_psiBasicNbhd a finite_empty)
      (by
        rw [hA_closed.closure_eq]
        rintro _ ⟨a, rfl⟩
        exact mem_sUnion.mpr ⟨psiBasicNbhd a ∅, ⟨a, rfl⟩, rem_mem_psiBasicNbhd a ∅⟩)
  rw [hA_closed.closure_eq] at hFcl
  have htree_uncountable : ¬ Countable treeBranchFamily := by
    intro hcnt
    have hmem : ∀ α : ℕ → Bool, treeBranchSet α ∈ treeBranchFamily := fun α ↦ by
      rw [treeBranchFamily_def]
      exact ⟨α, rfl⟩
    have hcnt_bool : Countable (ℕ → Bool) := Function.Injective.countable
      (f := fun α : ℕ → Bool ↦ (⟨treeBranchSet α, hmem α⟩ : treeBranchFamily))
      fun α β h ↦ treeBranchSet_injective (congrArg Subtype.val h)
    obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨n, hn⟩ := hf fun k ↦ !(f k k)
    have hnn := congr_fun hn n
    cases h : f n n <;> simp [h] at hnn
  have hpre_univ : PsiSpace.rem ⁻¹' A = Set.univ := by
    ext a
    exact ⟨fun _ ↦ mem_univ _, fun _ ↦ ⟨a, rfl⟩⟩
  have hA_uncountable : ¬ A.Countable := by
    intro hAcnt
    have hcnt_univ : Countable (Set.univ : Set treeBranchFamily) :=
      hpre_univ ▸ (hAcnt.preimage PsiSpace.rem_injective).to_subtype
    exact htree_uncountable (Countable.of_equiv _ (Equiv.Set.univ _))
  obtain ⟨b, hbF⟩ : ∃ b : treeBranchFamily, PsiSpace.rem b ∉ F := by
    by_contra hall
    push Not at hall
    exact hA_uncountable (hFcnt.mono (range_subset_iff.mpr hall))
  obtain ⟨U, ⟨a, rfl⟩, hbU, z, hzU, hzF⟩ :=
    mem_coverStar_iff.mp (hAcov ⟨b, rfl⟩)
  obtain rfl : b = a := mem_psiBasicNbhd_rem.mp hbU
  obtain ⟨c, rfl⟩ := hFcl hzF
  obtain rfl : c = b := mem_psiBasicNbhd_rem.mp hzU
  exact hbF hzF

end SharpnessWitnesses

end Topology
