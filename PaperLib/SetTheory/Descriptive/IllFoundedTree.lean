module

public import PaperLib.SetTheory.Descriptive.ProjectiveHierarchy
public import PaperLib.SetTheory.Descriptive.PrunedTree
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import TauCeti.Topology.MetricSpace.Polish.Pi

import PaperLib.SetTheory.Descriptive.UniversalProjective

/-!
# $\boldsymbol{\Sigma}^1_1$-Completeness and Non-Borelness of the Set of Ill-Founded Trees

Zero-dimensional topological spaces (`Descriptive.IsZeroDimensionalSpace`), universe-polymorphic
$\boldsymbol{\Sigma}^1_1$-completeness (`Descriptive.IsSigma11Complete`), the compact Polish space
`Descriptive.treeBoolSet` of Boolean-coded trees in `List ℕ → Bool`, Kechris's theorem establishing
$\boldsymbol{\Sigma}^1_1$-completeness of the set of ill-founded trees
(`Descriptive.illFoundedSubtreeSet` and `Descriptive.illFoundedTreeSet`), Suslin's theorem on the
existence of non-Borel analytic sets on Baire space, non-Borelness of ill-founded trees, and
continuous reduction transfer principles.

## Main declarations

- `Descriptive.IsZeroDimensionalSpace`, `Descriptive.isZeroDimensionalSpace_discrete`,
  `Descriptive.IsZeroDimensionalSpace.pi`, `Descriptive.isZeroDimensionalSpace_pi_discrete`,
  `Descriptive.IsZeroDimensionalSpace.subtype`,
  `Descriptive.IsZeroDimensionalSpace.exists_continuous_injective_baire`: zero-dimensional spaces,
  product and subspace closure, and continuous injections of second-countable $T_1$
  zero-dimensional spaces into Baire space `ℕ → ℕ`.
- `Descriptive.IsSigma11Complete`, `Descriptive.isSigma11Complete_iff_baire`,
  `Descriptive.IsSigma11Complete.exists_continuous_preimage`,
  `Descriptive.IsSigma11Complete.of_continuous_preimage`: $\boldsymbol{\Sigma}^1_1$-completeness,
  its Baire-space characterization, and universe-polymorphic continuous reduction for arbitrary
  zero-dimensional Polish spaces `W' : Type*`.
- `Descriptive.treeBoolSet`, `Descriptive.isClosed_treeBoolSet`,
  `Descriptive.instCompactSpaceTreeBoolSet`, `Descriptive.instPolishSpaceTreeBoolSet`,
  `Descriptive.isZeroDimensionalSpace_treeBoolSet`, `Descriptive.boolToTree`,
  `Descriptive.treeBoolOrderIso`, `Descriptive.illFoundedTreeSet`,
  `Descriptive.illFoundedSubtreeSet`,
  `Descriptive.mem_illFoundedSubtreeSet_iff_not_isWellFounded`,
  `Descriptive.decide_mem_illFoundedTreeSet_iff_not_isWellFounded`: Boolean-coded trees in
  `List ℕ → Bool`, compact Polish and zero-dimensional structure, order isomorphism with
  `Descriptive.tree ℕ`, and bridges to `Descriptive.Tree.IsWellFounded`.
- `Descriptive.sectionTree`, `Descriptive.sectionSubtree`,
  `Descriptive.isSigma11Complete_illFoundedSubtreeSet`,
  `Descriptive.isSigma11Complete_illFoundedTreeSet`: section-tree reduction of closed projections
  on `(ℕ → ℕ) × (ℕ → ℕ)` and $\boldsymbol{\Sigma}^1_1$-completeness of ill-founded trees.
- `Descriptive.exists_analyticSet_not_measurableSet_baire`,
  `Descriptive.IsSigma11Complete.not_measurableSet_borel`,
  `Descriptive.IsSigma11Complete.not_measurableSet`,
  `Descriptive.not_measurableSet_borel_illFoundedSubtreeSet`,
  `Descriptive.not_measurableSet_illFoundedSubtreeSet`,
  `Descriptive.not_measurableSet_borel_illFoundedTreeSet`,
  `Descriptive.not_measurableSet_illFoundedTreeSet`,
  `Descriptive.IsSigma11Complete.of_continuous_reduction`,
  `Descriptive.not_measurableSet_borel_of_continuous_reduction`,
  `Descriptive.not_measurableSet_of_continuous_reduction`: non-Borel analytic sets on Baire space,
  non-Borelness of ill-founded trees, and transfer along continuous reductions on `treeBoolSet`.

## Source correspondence

- Alexander S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics,
  vol. 156, Springer-Verlag, New York, 1995, Theorems 14.2 and 27.1.
-/

@[expose] public section

open Filter Function MeasureTheory PiNat Set TopologicalSpace Topology

namespace Descriptive

/-! ### 1. Zero-Dimensional Spaces and Universe-Polymorphic $\boldsymbol{\Sigma}^1_1$-Completeness
-/

section ZeroDimensionalAndSigma11Complete

/-- A topological space `W` is zero-dimensional (`Descriptive.IsZeroDimensionalSpace W`) if it
admits a topological basis consisting of clopen sets. -/
def IsZeroDimensionalSpace (W : Type*) [TopologicalSpace W] : Prop :=
  ∃ 𝓑 : Set (Set W), IsTopologicalBasis 𝓑 ∧ ∀ s ∈ 𝓑, IsClopen s

lemma isZeroDimensionalSpace_def (W : Type*) [TopologicalSpace W] :
    IsZeroDimensionalSpace W = (∃ 𝓑 : Set (Set W), IsTopologicalBasis 𝓑 ∧ ∀ s ∈ 𝓑, IsClopen s) :=
  rfl

@[simp, grind =] lemma isZeroDimensionalSpace_iff {W : Type*} [TopologicalSpace W] :
    IsZeroDimensionalSpace W ↔ ∃ 𝓑 : Set (Set W), IsTopologicalBasis 𝓑 ∧ ∀ s ∈ 𝓑, IsClopen s :=
  Iff.rfl

/-- Every discrete topological space is zero-dimensional. -/
theorem isZeroDimensionalSpace_discrete (α : Type*) [TopologicalSpace α] [DiscreteTopology α] :
    IsZeroDimensionalSpace α :=
  ⟨{s : Set α | ∃ x : α, s = {x}}, isTopologicalBasis_singletons α, fun _ _ ↦ isClopen_discrete _⟩

/-- An arbitrary product of zero-dimensional topological spaces is zero-dimensional. -/
theorem IsZeroDimensionalSpace.pi {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (hX : ∀ i, IsZeroDimensionalSpace (X i)) : IsZeroDimensionalSpace (∀ i, X i) := by
  choose B hB_basis hB_clopen using hX
  refine ⟨{S | ∃ (U : ∀ i, Set (X i)) (F : Finset ι),
    (∀ i, i ∈ F → U i ∈ B i) ∧ S = (F : Set ι).pi U}, isTopologicalBasis_pi hB_basis, ?_⟩
  rintro S ⟨U, F, hU, rfl⟩
  rw [Set.pi_def]
  exact F.finite_toSet.isClopen_biInter fun i hi ↦
    (hB_clopen i (U i) (hU i hi)).preimage (continuous_apply i)

/-- Every product `ι → α` over a discrete space `α` is zero-dimensional. -/
theorem isZeroDimensionalSpace_pi_discrete (ι : Type*) (α : Type*) [TopologicalSpace α]
    [DiscreteTopology α] : IsZeroDimensionalSpace (ι → α) :=
  IsZeroDimensionalSpace.pi fun _ ↦ isZeroDimensionalSpace_discrete α

/-- Every subspace of a zero-dimensional topological space is zero-dimensional. -/
theorem IsZeroDimensionalSpace.subtype {W : Type*} [TopologicalSpace W]
    (hW : IsZeroDimensionalSpace W) (S : Set W) : IsZeroDimensionalSpace S := by
  rcases hW with ⟨𝓑, h𝓑_basis, h𝓑_clopen⟩
  refine ⟨Set.preimage (Subtype.val : S → W) '' 𝓑,
    isTopologicalBasis_subtype h𝓑_basis (· ∈ S), ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact (h𝓑_clopen s hs).preimage continuous_subtype_val

/-- Every second-countable $T_1$ zero-dimensional topological space `W'` in any universe admits a
continuous injection into Baire space `ℕ → ℕ`. -/
theorem IsZeroDimensionalSpace.exists_continuous_injective_baire {W' : Type*}
    [TopologicalSpace W'] [T1Space W'] [SecondCountableTopology W']
    (hzd : IsZeroDimensionalSpace W') :
    ∃ ι : W' → (ℕ → ℕ), Continuous ι ∧ Injective ι := by
  rcases isEmpty_or_nonempty W' with hEmpty | hNonempty
  · exact ⟨fun w ↦ hEmpty.elim w, continuous_of_discreteTopology, fun w ↦ hEmpty.elim w⟩
  obtain ⟨w₀⟩ := hNonempty
  rcases hzd with ⟨𝓑, h𝓑_basis, h𝓑_clopen⟩
  obtain ⟨𝓒, h𝓒_sub, h𝓒_count, h𝓒_basis⟩ := h𝓑_basis.exists_countable
  obtain ⟨s₀, hs₀, -, -⟩ := h𝓒_basis.exists_subset_of_mem_open (mem_univ w₀) isOpen_univ
  obtain ⟨C, rfl⟩ := h𝓒_count.exists_eq_range ⟨s₀, hs₀⟩
  classical
  have hC_clopen : ∀ k : ℕ, IsClopen (C k) :=
    fun k ↦ h𝓑_clopen (C k) (h𝓒_sub (mem_range_self k))
  let ι : W' → (ℕ → ℕ) := fun w k ↦ if w ∈ C k then 1 else 0
  refine ⟨ι, continuous_pi fun k ↦ continuous_def.mpr fun U _ ↦ ?_, fun x y hxy ↦ ?_⟩
  · by_cases h1 : (1 : ℕ) ∈ U <;> by_cases h0 : (0 : ℕ) ∈ U
    · convert isOpen_univ; ext w; by_cases hw : w ∈ C k <;> simp [ι, hw, h1, h0]
    · convert (hC_clopen k).isOpen; ext w; by_cases hw : w ∈ C k <;> simp [ι, hw, h1, h0]
    · convert (hC_clopen k).compl.isOpen; ext w; by_cases hw : w ∈ C k <;> simp [ι, hw, h1, h0]
    · convert isOpen_empty; ext w; by_cases hw : w ∈ C k <;> simp [ι, hw, h1, h0]
  · by_contra hne
    obtain ⟨s, ⟨k, rfl⟩, hxC, hs_sub⟩ :=
      h𝓒_basis.exists_subset_of_mem_open (mem_compl_singleton_iff.mpr hne) isOpen_compl_singleton
    have hyC : y ∉ C k := fun hyC ↦ mem_compl_singleton_iff.mp (hs_sub hyC) rfl
    have hval := congrFun hxy k
    simp [ι, hxC, hyC] at hval

/-- A subset `Z` of a topological space `W` is $\boldsymbol{\Sigma}^1_1$-complete
(`Descriptive.IsSigma11Complete Z`) if `Z` is analytic (`MeasureTheory.AnalyticSet Z`) and every
analytic subset `Z'` of a zero-dimensional Polish space `W'` reduces continuously to `Z` via
`Z' = f ⁻¹' Z`. -/
def IsSigma11Complete {W : Type*} [TopologicalSpace W] (Z : Set W) : Prop :=
  AnalyticSet Z ∧
    ∀ (W' : Type) [TopologicalSpace W'] [PolishSpace W'],
      IsZeroDimensionalSpace W' →
        ∀ Z' : Set W', AnalyticSet Z' → ∃ f : W' → W, Continuous f ∧ Z' = f ⁻¹' Z

lemma isSigma11Complete_def {W : Type*} [TopologicalSpace W] (Z : Set W) :
    IsSigma11Complete Z =
      (AnalyticSet Z ∧
        ∀ (W' : Type) [TopologicalSpace W'] [PolishSpace W'],
          IsZeroDimensionalSpace W' →
            ∀ Z' : Set W', AnalyticSet Z' → ∃ f : W' → W, Continuous f ∧ Z' = f ⁻¹' Z) :=
  rfl

@[simp, grind =]
lemma isSigma11Complete_iff {W : Type*} [TopologicalSpace W] {Z : Set W} :
    IsSigma11Complete Z ↔
      AnalyticSet Z ∧
        ∀ (W' : Type) [TopologicalSpace W'] [PolishSpace W'],
          IsZeroDimensionalSpace W' →
            ∀ Z' : Set W', AnalyticSet Z' → ∃ f : W' → W, Continuous f ∧ Z' = f ⁻¹' Z :=
  Iff.rfl

/-- Every $\boldsymbol{\Sigma}^1_1$-complete set is analytic. -/
theorem IsSigma11Complete.analyticSet {W : Type*} [TopologicalSpace W] {Z : Set W}
    (hZ : IsSigma11Complete Z) : AnalyticSet Z :=
  hZ.1

/-- **Baire-space characterization of $\boldsymbol{\Sigma}^1_1$-completeness**: an analytic subset
`Z ⊆ W` is $\boldsymbol{\Sigma}^1_1$-complete if and only if every analytic subset of Baire space
`ℕ → ℕ` is a continuous preimage of `Z`. -/
theorem isSigma11Complete_iff_baire {W : Type*} [TopologicalSpace W] {Z : Set W} :
    IsSigma11Complete Z ↔
      AnalyticSet Z ∧
        ∀ A : Set (ℕ → ℕ), AnalyticSet A → ∃ f : (ℕ → ℕ) → W, Continuous f ∧ A = f ⁻¹' Z := by
  refine ⟨fun hZ ↦ ⟨hZ.1, hZ.2 (ℕ → ℕ) (isZeroDimensionalSpace_pi_discrete ℕ ℕ)⟩,
    fun ⟨hZ_an, hBaire⟩ ↦ ⟨hZ_an, fun W' _ _ hzd Z' hZ' ↦ ?_⟩⟩
  obtain ⟨ι, hι_cont, hι_inj⟩ := hzd.exists_continuous_injective_baire
  obtain ⟨g, hg_cont, hg_eq⟩ := hBaire (ι '' Z') (hZ'.image_of_continuous hι_cont)
  refine ⟨g ∘ ι, hg_cont.comp hι_cont, ?_⟩
  rw [preimage_comp, ← hg_eq, preimage_image_eq Z' hι_inj]

/-- **Universe-polymorphic continuous reduction**: if `Z ⊆ W` is $\boldsymbol{\Sigma}^1_1$-complete,
then every analytic subset `Z'` of a zero-dimensional Polish space `W' : Type*` in an arbitrary
universe is a continuous preimage of `Z`. -/
theorem IsSigma11Complete.exists_continuous_preimage {W : Type*} [TopologicalSpace W]
    {Z : Set W} (hZ : IsSigma11Complete Z) {W' : Type*} [TopologicalSpace W'] [PolishSpace W']
    (hzd : IsZeroDimensionalSpace W') {Z' : Set W'} (hZ' : AnalyticSet Z') :
    ∃ f : W' → W, Continuous f ∧ Z' = f ⁻¹' Z := by
  obtain ⟨ι, hι_cont, hι_inj⟩ := hzd.exists_continuous_injective_baire
  obtain ⟨g, hg_cont, hg_eq⟩ :=
    (isSigma11Complete_iff_baire.mp hZ).2 (ι '' Z') (hZ'.image_of_continuous hι_cont)
  refine ⟨g ∘ ι, hg_cont.comp hι_cont, ?_⟩
  rw [preimage_comp, ← hg_eq, preimage_image_eq Z' hι_inj]

/-- $\boldsymbol{\Sigma}^1_1$-completeness transfers forward along any continuous map `g : W₀ → W`
into an analytic target `Z ⊆ W` satisfying `Z₀ = g ⁻¹' Z`. -/
theorem IsSigma11Complete.of_continuous_preimage {W₀ W : Type*} [TopologicalSpace W₀]
    [TopologicalSpace W] {Z₀ : Set W₀} (hZ₀ : IsSigma11Complete Z₀) {Z : Set W}
    (hZ : AnalyticSet Z) {g : W₀ → W} (hg : Continuous g) (hpre : Z₀ = g ⁻¹' Z) :
    IsSigma11Complete Z := by
  refine ⟨hZ, fun W' _ _ hzd Z' hZ' ↦ ?_⟩
  obtain ⟨f, hf_cont, hf_eq⟩ := hZ₀.2 W' hzd Z' hZ'
  exact ⟨g ∘ f, hg.comp hf_cont, by rw [hf_eq, hpre, preimage_comp]⟩

end ZeroDimensionalAndSigma11Complete

/-! ### 2. Compact Polish Space of Boolean-Coded Trees and Ill-Founded Trees -/

section BooleanCodedTrees

/-- The subset `treeBoolSet` ($\mathrm{Tr} \subseteq 2^{\mathbb{N}^{<\mathbb{N}}}$) of prefix-closed
Boolean predicates `T : List ℕ → Bool` on finite sequences of natural numbers. -/
def treeBoolSet : Set (List ℕ → Bool) :=
  {T : List ℕ → Bool | ∀ ⦃s t : List ℕ⦄, s <+: t → T t = true → T s = true}

lemma treeBoolSet_def :
    treeBoolSet = {T : List ℕ → Bool | ∀ ⦃s t : List ℕ⦄, s <+: t → T t = true → T s = true} :=
  rfl

@[simp, grind =]
lemma mem_treeBoolSet_iff {T : List ℕ → Bool} :
    T ∈ treeBoolSet ↔ ∀ ⦃s t : List ℕ⦄, s <+: t → T t = true → T s = true :=
  Iff.rfl

/-- The set `treeBoolSet` of Boolean-coded trees is closed in `List ℕ → Bool`. -/
theorem isClosed_treeBoolSet : IsClosed treeBoolSet := by
  have hEq :
      treeBoolSet =
        ⋂ (s : List ℕ) (t : List ℕ) (_ : s <+: t),
          ({T : List ℕ → Bool | T t = false} ∪ {T : List ℕ → Bool | T s = true}) := by
    ext T
    simp only [mem_treeBoolSet_iff, mem_iInter, mem_union, mem_ofPred_eq]
    refine forall_congr' fun s ↦ forall_congr' fun t ↦ forall_congr' fun _ ↦ ?_
    cases T t <;> cases T s <;> decide
  rw [hEq]
  refine isClosed_iInter fun s ↦ isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦ ?_
  exact ((isClosed_discrete ({false} : Set Bool)).preimage
    (continuous_apply (A := fun _ : List ℕ ↦ Bool) t)).union
    ((isClosed_discrete ({true} : Set Bool)).preimage
      (continuous_apply (A := fun _ : List ℕ ↦ Bool) s))

/-- The set `treeBoolSet` is Borel measurable in `List ℕ → Bool`. -/
theorem measurableSet_treeBoolSet : MeasurableSet treeBoolSet :=
  isClosed_treeBoolSet.measurableSet

/-- The set `treeBoolSet` is measurable with respect to `borel (List ℕ → Bool)`. -/
theorem measurableSet_borel_treeBoolSet : MeasurableSet[borel (List ℕ → Bool)] treeBoolSet := by
  rw [← BorelSpace.measurable_eq]
  exact measurableSet_treeBoolSet

/-- `treeBoolSet` is a compact space in the subspace topology from `List ℕ → Bool`. -/
instance instCompactSpaceTreeBoolSet : CompactSpace treeBoolSet :=
  isCompact_iff_compactSpace.mp isClosed_treeBoolSet.isCompact

/-- `treeBoolSet` is a Polish space in the subspace topology from `List ℕ → Bool`. -/
instance instPolishSpaceTreeBoolSet : PolishSpace treeBoolSet :=
  isClosed_treeBoolSet.polishSpace

/-- `treeBoolSet` is a zero-dimensional topological space. -/
theorem isZeroDimensionalSpace_treeBoolSet : IsZeroDimensionalSpace treeBoolSet :=
  (isZeroDimensionalSpace_pi_discrete (List ℕ) Bool).subtype treeBoolSet

/-- Canonical conversion of a Boolean-coded tree `T : treeBoolSet` into a descriptive tree
`Descriptive.tree ℕ`. -/
def boolToTree (T : treeBoolSet) : tree ℕ where
  val := {s : List ℕ | T.1 s = true}
  property := fun s a h ↦ T.2 (List.prefix_append s [a]) h

lemma boolToTree_def (T : treeBoolSet) :
    (boolToTree T : Set (List ℕ)) = {s : List ℕ | T.1 s = true} :=
  rfl

@[simp, grind =]
lemma mem_boolToTree_iff {T : treeBoolSet} {s : List ℕ} :
    s ∈ boolToTree T ↔ T.1 s = true :=
  Iff.rfl

/-- Characteristic Boolean indicator `(fun s ↦ decide (s ∈ T))` of any descriptive tree
`T : Descriptive.tree ℕ` belongs to `treeBoolSet`. -/
theorem decide_mem_treeBoolSet (T : tree ℕ) [DecidablePred (· ∈ T)] :
    (fun s : List ℕ ↦ decide (s ∈ T)) ∈ treeBoolSet :=
  fun _ _ hst ht ↦ decide_eq_true (Tree.mem_of_prefix hst (of_decide_eq_true ht))

/-- Canonical order isomorphism between the subspace `treeBoolSet` of Boolean-coded trees and
Mathlib's `Descriptive.tree ℕ`. -/
noncomputable def treeBoolOrderIso : treeBoolSet ≃o tree ℕ where
  toFun := boolToTree
  invFun T := by classical exact ⟨fun s ↦ decide (s ∈ T), decide_mem_treeBoolSet T⟩
  left_inv T := by classical ext s; simp
  right_inv T := by classical ext s; simp
  map_rel_iff' {T₁ T₂} := by
    change (∀ ⦃s : List ℕ⦄, T₁.1 s = true → T₂.1 s = true) ↔ ∀ s : List ℕ, T₁.1 s ≤ T₂.1 s
    refine ⟨fun h s ↦ ?_, fun h s hs ↦ Bool.eq_true_of_true_le (hs ▸ h s)⟩
    cases h₁ : T₁.1 s
    · simp
    · rw [h h₁]

@[simp, grind =] lemma treeBoolOrderIso_apply (T : treeBoolSet) :
    treeBoolOrderIso T = boolToTree T := rfl

@[grind =] lemma mem_treeBoolOrderIso_iff {T : treeBoolSet} {s : List ℕ} :
    s ∈ treeBoolOrderIso T ↔ T.1 s = true := Iff.rfl

@[simp, grind =] lemma treeBoolOrderIso_symm_apply_eq_true_iff {T : tree ℕ} {s : List ℕ} :
    (treeBoolOrderIso.symm T).1 s = true ↔ s ∈ T := by
  rw [← mem_treeBoolOrderIso_iff, OrderIso.apply_symm_apply]

/-- The set `illFoundedTreeSet` ($\mathrm{IF} \subseteq \mathrm{Tr} \subseteq
2^{\mathbb{N}^{<\mathbb{N}}}$) of Boolean-coded trees on $\mathbb{N}$ admitting an infinite branch
`z : ℕ → ℕ`. -/
def illFoundedTreeSet : Set (List ℕ → Bool) :=
  {T : List ℕ → Bool | T ∈ treeBoolSet ∧ ∃ z : ℕ → ℕ, ∀ n : ℕ, T (seqPrefix z n) = true}

lemma illFoundedTreeSet_def :
    illFoundedTreeSet =
      {T : List ℕ → Bool | T ∈ treeBoolSet ∧ ∃ z : ℕ → ℕ, ∀ n : ℕ, T (seqPrefix z n) = true} :=
  rfl

@[simp, grind =] lemma mem_illFoundedTreeSet_iff {T : List ℕ → Bool} :
    T ∈ illFoundedTreeSet ↔
      T ∈ treeBoolSet ∧ ∃ z : ℕ → ℕ, ∀ n : ℕ, T (seqPrefix z n) = true := Iff.rfl

/-- Every element of `illFoundedTreeSet` belongs to `treeBoolSet`. -/
theorem illFoundedTreeSet_subset_treeBoolSet : illFoundedTreeSet ⊆ treeBoolSet :=
  fun _ hT ↦ hT.1

/-- The set `illFoundedSubtreeSet` of ill-founded trees viewed as a subset of the Polish subspace
`treeBoolSet`. -/
def illFoundedSubtreeSet : Set treeBoolSet :=
  {T : treeBoolSet | T.1 ∈ illFoundedTreeSet}

lemma illFoundedSubtreeSet_def :
    illFoundedSubtreeSet = {T : treeBoolSet | T.1 ∈ illFoundedTreeSet} := rfl

@[simp, grind =] lemma mem_illFoundedSubtreeSet_iff {T : treeBoolSet} :
    T ∈ illFoundedSubtreeSet ↔ ∃ z : ℕ → ℕ, ∀ n : ℕ, T.1 (seqPrefix z n) = true := by
  simp [illFoundedSubtreeSet]

/-- **Bridge to `Descriptive.Tree.IsWellFounded` on `treeBoolSet`**: a Boolean-coded tree
`T : treeBoolSet` belongs to `illFoundedSubtreeSet` if and only if `boolToTree T` fails to be
well-founded. -/
theorem mem_illFoundedSubtreeSet_iff_not_isWellFounded {T : treeBoolSet} :
    T ∈ illFoundedSubtreeSet ↔ ¬ Tree.IsWellFounded (boolToTree T) := by
  rw [Tree.not_isWellFounded_iff_nonempty_body, mem_illFoundedSubtreeSet_iff]
  rfl

/-- **Bridge to `Descriptive.Tree.IsWellFounded` on `Descriptive.tree ℕ`**: for any descriptive tree
`T : Descriptive.tree ℕ`, its Boolean indicator belongs to `illFoundedTreeSet` if and only if `T`
fails to be well-founded. -/
theorem decide_mem_illFoundedTreeSet_iff_not_isWellFounded (T : tree ℕ)
    [DecidablePred (· ∈ T)] :
    (fun s : List ℕ ↦ decide (s ∈ T)) ∈ illFoundedTreeSet ↔ ¬ Tree.IsWellFounded T := by
  rw [Tree.not_isWellFounded_iff_nonempty_body, mem_illFoundedTreeSet_iff]
  exact ⟨fun ⟨_, z, hz⟩ ↦ ⟨z, fun n ↦ of_decide_eq_true (hz n)⟩,
    fun ⟨z, hz⟩ ↦ ⟨decide_mem_treeBoolSet T, z, fun n ↦ decide_eq_true (hz n)⟩⟩

/-- The full tree `(fun _ ↦ true)` belongs to `treeBoolSet`. -/
theorem const_true_mem_treeBoolSet : (fun _ : List ℕ ↦ true) ∈ treeBoolSet :=
  fun _ _ _ _ ↦ rfl

/-- Concrete satisfiability witness: the full tree `(fun _ ↦ true)` belongs to
`illFoundedTreeSet`. -/
theorem const_true_mem_illFoundedTreeSet : (fun _ : List ℕ ↦ true) ∈ illFoundedTreeSet :=
  ⟨const_true_mem_treeBoolSet, fun _ ↦ 0, fun _ ↦ rfl⟩

/-- The empty tree `(fun _ ↦ false)` belongs to `treeBoolSet`. -/
theorem const_false_mem_treeBoolSet : (fun _ : List ℕ ↦ false) ∈ treeBoolSet :=
  fun _ _ _ h ↦ h

/-- Concrete non-tautology witness: the empty tree `(fun _ ↦ false)` belongs to `treeBoolSet` but
not to `illFoundedTreeSet`. -/
theorem const_false_notMem_illFoundedTreeSet : (fun _ : List ℕ ↦ false) ∉ illFoundedTreeSet := by
  rintro ⟨-, z, hz⟩
  exact Bool.false_ne_true (hz 0)

end BooleanCodedTrees

/-! ### 3. $\boldsymbol{\Sigma}^1_1$-Completeness of Ill-Founded Trees -/

section IllFoundedCompleteness

private lemma tendsto_of_mem_wordCylinder_seqPrefix {A : Type*} [TopologicalSpace A]
    {x : ℕ → A} {u : ℕ → (ℕ → A)} (hu : ∀ n : ℕ, u n ∈ wordCylinder (seqPrefix x n)) :
    Tendsto u atTop (𝓝 x) := by
  rw [tendsto_pi_nhds]
  intro i
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (i + 1)] with n hn
  have hi : i < (seqPrefix x n).length := by simpa using hn
  exact ((getElem_seqPrefix x n i hi).symm.trans (mem_wordCylinder_iff.mp (hu n) i hi).symm)

private lemma forall_seqPrefix_eq_true_iff_forall_wordCylinder {T : List ℕ → Bool}
    {z : ℕ → ℕ} :
    (∀ n : ℕ, T (seqPrefix z n) = true) ↔
      ∀ u : List ℕ, z ∈ wordCylinder u → T u = true := by
  refine ⟨fun h u hu ↦ ?_, fun h n ↦ h (seqPrefix z n) (self_mem_wordCylinder_seqPrefix z n)⟩
  rw [← mem_wordCylinder_iff_seqPrefix_eq.mp hu]
  exact h u.length

/-- The set `illFoundedTreeSet` belongs to $\boldsymbol{\Sigma}^1_1(\mathrm{List}\ \mathbb{N} \to
\mathrm{Bool})$. -/
theorem isProjectiveSigma_one_illFoundedTreeSet :
    IsProjectiveSigma 1 illFoundedTreeSet := by
  let F : Set ((List ℕ → Bool) × (ℕ → ℕ)) :=
    (Prod.fst ⁻¹' treeBoolSet) ∩
      ⋂ u : List ℕ,
        ((Prod.snd ⁻¹' (wordCylinder u)ᶜ) ∪ (Prod.fst ⁻¹' {T : List ℕ → Bool | T u = true}))
  have hF_closed : IsClosed F := by
    refine (isClosed_treeBoolSet.preimage continuous_fst).inter (isClosed_iInter fun u ↦ ?_)
    exact ((isOpen_wordCylinder u).isClosed_compl.preimage continuous_snd).union
      (((isClosed_discrete ({true} : Set Bool)).preimage
        (continuous_apply (A := fun _ : List ℕ ↦ Bool) u)).preimage continuous_fst)
  refine ⟨F, hF_closed, ?_⟩
  ext T
  simp only [F, mem_illFoundedTreeSet_iff, forall_seqPrefix_eq_true_iff_forall_wordCylinder,
    mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_inter_iff, mem_preimage,
    mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq]
  classical
  exact ⟨fun ⟨hT, z, hz⟩ ↦ ⟨z, hT, fun u ↦ if hu : z ∈ wordCylinder u then Or.inr (hz u hu)
      else Or.inl hu⟩,
    fun ⟨z, hT, hz⟩ ↦ ⟨hT, z, fun u hu ↦ (hz u).resolve_left (not_not.mpr hu)⟩⟩

/-- The set `illFoundedTreeSet` is analytic in `List ℕ → Bool`. -/
theorem analyticSet_illFoundedTreeSet : AnalyticSet illFoundedTreeSet :=
  isProjectiveSigma_one_illFoundedTreeSet.analyticSet

/-- The set `illFoundedSubtreeSet` belongs to $\boldsymbol{\Sigma}^1_1(\mathrm{treeBoolSet})$. -/
theorem isProjectiveSigma_one_illFoundedSubtreeSet :
    IsProjectiveSigma 1 illFoundedSubtreeSet :=
  isProjectiveSigma_one_illFoundedTreeSet.preimage continuous_subtype_val

/-- The set `illFoundedSubtreeSet` is analytic in `treeBoolSet`. -/
theorem analyticSet_illFoundedSubtreeSet : AnalyticSet illFoundedSubtreeSet :=
  isProjectiveSigma_one_illFoundedSubtreeSet.analyticSet

/-- Given `F ⊆ (ℕ → ℕ) × (ℕ → ℕ)` and `α : ℕ → ℕ`, the Boolean-coded section tree
`sectionTree F α : List ℕ → Bool` records whether `(wordCylinder (seqPrefix α |v|) ×ˢ
wordCylinder v) ∩ F` is nonempty. -/
noncomputable def sectionTree (F : Set ((ℕ → ℕ) × (ℕ → ℕ))) (α : ℕ → ℕ) (v : List ℕ) : Bool := by
  classical
  exact decide (((wordCylinder (seqPrefix α v.length)) ×ˢ (wordCylinder v) ∩ F).Nonempty)

@[simp, grind =] lemma sectionTree_eq_true_iff {F : Set ((ℕ → ℕ) × (ℕ → ℕ))} {α : ℕ → ℕ}
    {v : List ℕ} :
    sectionTree F α v = true ↔
      ((wordCylinder (seqPrefix α v.length)) ×ˢ (wordCylinder v) ∩ F).Nonempty := by
  classical
  simp [sectionTree]

/-- At a node `v : List ℕ`, `sectionTree F α v` depends only on `seqPrefix α v.length`. -/
lemma sectionTree_congr {F : Set ((ℕ → ℕ) × (ℕ → ℕ))} {α α' : ℕ → ℕ} {v : List ℕ}
    (h : seqPrefix α v.length = seqPrefix α' v.length) :
    sectionTree F α v = sectionTree F α' v := by
  rw [Bool.eq_iff_iff, sectionTree_eq_true_iff, sectionTree_eq_true_iff, h]

/-- The map `α ↦ sectionTree F α` from Baire space `ℕ → ℕ` to `List ℕ → Bool` is continuous. -/
theorem continuous_sectionTree (F : Set ((ℕ → ℕ) × (ℕ → ℕ))) :
    Continuous (sectionTree F) := by
  refine continuous_pi fun v ↦ continuous_iff_continuousAt.mpr fun α ↦ ?_
  refine (continuousAt_const (y := sectionTree F α v)).congr (eventually_of_mem
    ((isOpen_wordCylinder (seqPrefix α v.length)).mem_nhds
      (self_mem_wordCylinder_seqPrefix α v.length)) fun α' hα' ↦ ?_)
  have hpref : seqPrefix α' v.length = seqPrefix α v.length := by
    simpa using mem_wordCylinder_iff_seqPrefix_eq.mp hα'
  exact (sectionTree_congr hpref).symm

/-- For every `F ⊆ (ℕ → ℕ) × (ℕ → ℕ)` and `α : ℕ → ℕ`, `sectionTree F α` belongs to
`treeBoolSet`. -/
theorem sectionTree_mem_treeBoolSet (F : Set ((ℕ → ℕ) × (ℕ → ℕ))) (α : ℕ → ℕ) :
    sectionTree F α ∈ treeBoolSet := by
  intro u v huv hv
  rw [sectionTree_eq_true_iff] at hv ⊢
  rcases hv with ⟨⟨x, y⟩, ⟨hx, hy⟩, hxyF⟩
  exact ⟨(x, y), ⟨(seqPrefix_prefix_of_le α huv.length_le).wordCylinder_subset hx,
    huv.wordCylinder_subset hy⟩, hxyF⟩

/-- For any closed set `F ⊆ (ℕ → ℕ) × (ℕ → ℕ)`, `sectionTree F α` is ill-founded if and only if
`α` lies in the first-coordinate projection `Prod.fst '' F`. -/
theorem sectionTree_mem_illFoundedTreeSet_iff {F : Set ((ℕ → ℕ) × (ℕ → ℕ))} (hF : IsClosed F)
    (α : ℕ → ℕ) :
    sectionTree F α ∈ illFoundedTreeSet ↔ α ∈ Prod.fst '' F := by
  refine ⟨fun ⟨_, β, hβ⟩ ↦ ?_, fun ⟨⟨_, β⟩, hαβF, rfl⟩ ↦ ⟨sectionTree_mem_treeBoolSet F α, β, ?_⟩⟩
  · have hne : ∀ n : ℕ,
        ((wordCylinder (seqPrefix α n)) ×ˢ (wordCylinder (seqPrefix β n)) ∩ F).Nonempty := by
      intro n
      simpa using sectionTree_eq_true_iff.mp (hβ n)
    choose p hp_cyl hp_F using hne
    have hlim₁ : Tendsto (fun n ↦ (p n).1) atTop (𝓝 α) :=
      tendsto_of_mem_wordCylinder_seqPrefix fun n ↦ (hp_cyl n).1
    have hlim₂ : Tendsto (fun n ↦ (p n).2) atTop (𝓝 β) :=
      tendsto_of_mem_wordCylinder_seqPrefix fun n ↦ (hp_cyl n).2
    have hmem : (α, β) ∈ F :=
      hF.mem_of_tendsto (hlim₁.prodMk_nhds hlim₂) (Eventually.of_forall hp_F)
    exact ⟨(α, β), hmem, rfl⟩
  · intro n
    rw [sectionTree_eq_true_iff, length_seqPrefix]
    exact ⟨(α, β), ⟨self_mem_wordCylinder_seqPrefix α n, self_mem_wordCylinder_seqPrefix β n⟩, hαβF⟩

/-- The section-tree map `(ℕ → ℕ) → treeBoolSet` taking values in the Polish subspace of
Boolean-coded trees. -/
noncomputable def sectionSubtree (F : Set ((ℕ → ℕ) × (ℕ → ℕ))) (α : ℕ → ℕ) : treeBoolSet :=
  ⟨sectionTree F α, sectionTree_mem_treeBoolSet F α⟩

@[simp, grind =]
lemma val_sectionSubtree (F : Set ((ℕ → ℕ) × (ℕ → ℕ))) (α : ℕ → ℕ) :
    (sectionSubtree F α : List ℕ → Bool) = sectionTree F α :=
  rfl

/-- `sectionSubtree F` is continuous from Baire space `ℕ → ℕ` into `treeBoolSet`. -/
theorem continuous_sectionSubtree (F : Set ((ℕ → ℕ) × (ℕ → ℕ))) :
    Continuous (sectionSubtree F) :=
  (continuous_sectionTree F).subtype_mk _

/-- For closed `F ⊆ (ℕ → ℕ) × (ℕ → ℕ)`, the preimage of `illFoundedSubtreeSet` under
`sectionSubtree F` equals `Prod.fst '' F`. -/
theorem preimage_illFoundedSubtreeSet_sectionSubtree {F : Set ((ℕ → ℕ) × (ℕ → ℕ))}
    (hF : IsClosed F) :
    sectionSubtree F ⁻¹' illFoundedSubtreeSet = Prod.fst '' F := by
  ext α
  exact sectionTree_mem_illFoundedTreeSet_iff hF α

/-- For closed `F ⊆ (ℕ → ℕ) × (ℕ → ℕ)`, the preimage of `illFoundedTreeSet` under `sectionTree F`
equals `Prod.fst '' F`. -/
theorem preimage_illFoundedTreeSet_sectionTree {F : Set ((ℕ → ℕ) × (ℕ → ℕ))}
    (hF : IsClosed F) :
    sectionTree F ⁻¹' illFoundedTreeSet = Prod.fst '' F := by
  ext α
  exact sectionTree_mem_illFoundedTreeSet_iff hF α

/-- **$\boldsymbol{\Sigma}^1_1$-completeness of ill-founded trees in `treeBoolSet`**: the subset
`illFoundedSubtreeSet` of the zero-dimensional compact Polish space `treeBoolSet` is
$\boldsymbol{\Sigma}^1_1$-complete. -/
theorem isSigma11Complete_illFoundedSubtreeSet :
    IsSigma11Complete illFoundedSubtreeSet := by
  rw [isSigma11Complete_iff_baire]
  refine ⟨analyticSet_illFoundedSubtreeSet, fun A hA ↦ ?_⟩
  obtain ⟨F, hF, rfl⟩ := isProjectiveSigma_one_iff.mp (isProjectiveSigma_one_iff_analyticSet.mpr hA)
  exact ⟨sectionSubtree F, continuous_sectionSubtree F,
    (preimage_illFoundedSubtreeSet_sectionSubtree hF).symm⟩

/-- **$\boldsymbol{\Sigma}^1_1$-completeness of ill-founded trees in `List ℕ → Bool`**: the subset
`illFoundedTreeSet` of `List ℕ → Bool` is $\boldsymbol{\Sigma}^1_1$-complete. -/
theorem isSigma11Complete_illFoundedTreeSet :
    IsSigma11Complete illFoundedTreeSet :=
  isSigma11Complete_illFoundedSubtreeSet.of_continuous_preimage
    analyticSet_illFoundedTreeSet continuous_subtype_val rfl

end IllFoundedCompleteness

/-! ### 4. Non-Borel Analytic Sets, Non-Borelness of `IF`, and Reduction Transfer -/

section NonBorelAndReductionTransfer

/-- **Existence of a non-Borel analytic set on Baire space**: there exists an analytic subset of
`ℕ → ℕ` that is not Borel measurable. -/
theorem exists_analyticSet_not_measurableSet_baire :
    ∃ A : Set (ℕ → ℕ), AnalyticSet A ∧ ¬ MeasurableSet A := by
  refine ⟨(diagonalProjectivePi 1)ᶜ,
    (isProjectiveSigma_compl_diagonalProjectivePi 1).analyticSet, fun hMeas ↦ ?_⟩
  have hDiagMeas : MeasurableSet (diagonalProjectivePi 1) := by
    simpa using hMeas.compl
  exact not_isProjectiveSigma_diagonalProjectivePi 1
    hDiagMeas.analyticSet.isProjectiveSigma_one

/-- No $\boldsymbol{\Sigma}^1_1$-complete subset `Z` of a topological space `W` belongs to
$\boldsymbol{\Pi}^1_1(W)$. -/
theorem IsSigma11Complete.not_isProjectivePi_one {W : Type*} [TopologicalSpace W] {Z : Set W}
    (hZ : IsSigma11Complete Z) : ¬ IsProjectivePi 1 Z := by
  intro hPi
  obtain ⟨f, hf_cont, hf_eq⟩ :=
    hZ.exists_continuous_preimage (isZeroDimensionalSpace_pi_discrete ℕ ℕ)
      (isProjectiveSigma_compl_diagonalProjectivePi 1).analyticSet
  have hPre : f ⁻¹' Zᶜ = diagonalProjectivePi 1 := by
    rw [preimage_compl, ← hf_eq, compl_compl]
  exact not_isProjectiveSigma_diagonalProjectivePi 1
    (hPre ▸ hPi.isProjectiveSigma_compl.preimage hf_cont)

/-- No $\boldsymbol{\Sigma}^1_1$-complete subset `Z` of a topological space `W` belongs to
$\boldsymbol{\Delta}^1_1(W)$. -/
theorem IsSigma11Complete.not_isProjectiveDelta_one {W : Type*} [TopologicalSpace W] {Z : Set W}
    (hZ : IsSigma11Complete Z) : ¬ IsProjectiveDelta 1 Z :=
  fun h ↦ hZ.not_isProjectivePi_one h.isProjectivePi

/-- Every $\boldsymbol{\Sigma}^1_1$-complete subset `Z` of a topological space `W` is non-Borel
(`¬ MeasurableSet[borel W] Z`). -/
theorem IsSigma11Complete.not_measurableSet_borel {W : Type*} [TopologicalSpace W] {Z : Set W}
    (hZ : IsSigma11Complete Z) : ¬ MeasurableSet[borel W] Z := by
  intro hBorel
  obtain ⟨A, hA_an, hA_not_meas⟩ := exists_analyticSet_not_measurableSet_baire
  obtain ⟨f, hf_cont, hf_eq⟩ :=
    hZ.exists_continuous_preimage (isZeroDimensionalSpace_pi_discrete ℕ ℕ) hA_an
  have hPreBorel : MeasurableSet[borel (ℕ → ℕ)] (f ⁻¹' Z) :=
    hf_cont.borel_measurable hBorel
  rw [← BorelSpace.measurable_eq, ← hf_eq] at hPreBorel
  exact hA_not_meas hPreBorel

/-- In any Borel space `W`, no $\boldsymbol{\Sigma}^1_1$-complete subset `Z ⊆ W` is Borel
measurable. -/
theorem IsSigma11Complete.not_measurableSet {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    [BorelSpace W] {Z : Set W} (hZ : IsSigma11Complete Z) : ¬ MeasurableSet Z := by
  rw [BorelSpace.measurable_eq (α := W)]
  exact hZ.not_measurableSet_borel

/-- Concrete non-tautology witness: the empty set in Baire space is not
$\boldsymbol{\Sigma}^1_1$-complete. -/
theorem not_isSigma11Complete_empty : ¬ IsSigma11Complete (∅ : Set (ℕ → ℕ)) :=
  fun h ↦ h.not_measurableSet MeasurableSet.empty

/-- Concrete non-tautology witness on a nonempty set: `Set.univ` in Baire space is not
$\boldsymbol{\Sigma}^1_1$-complete. -/
theorem not_isSigma11Complete_univ : ¬ IsSigma11Complete (univ : Set (ℕ → ℕ)) :=
  fun h ↦ h.not_measurableSet MeasurableSet.univ

/-- The set `illFoundedSubtreeSet` is not measurable with respect to `borel treeBoolSet`. -/
theorem not_measurableSet_borel_illFoundedSubtreeSet :
    ¬ MeasurableSet[borel treeBoolSet] illFoundedSubtreeSet :=
  isSigma11Complete_illFoundedSubtreeSet.not_measurableSet_borel

/-- The set `illFoundedSubtreeSet` is not Borel measurable in `treeBoolSet`. -/
theorem not_measurableSet_illFoundedSubtreeSet : ¬ MeasurableSet illFoundedSubtreeSet :=
  isSigma11Complete_illFoundedSubtreeSet.not_measurableSet

/-- The set `illFoundedTreeSet` is not measurable with respect to `borel (List ℕ → Bool)`. -/
theorem not_measurableSet_borel_illFoundedTreeSet :
    ¬ MeasurableSet[borel (List ℕ → Bool)] illFoundedTreeSet :=
  isSigma11Complete_illFoundedTreeSet.not_measurableSet_borel

/-- The set `illFoundedTreeSet` is not Borel measurable in `List ℕ → Bool`. -/
theorem not_measurableSet_illFoundedTreeSet : ¬ MeasurableSet illFoundedTreeSet :=
  isSigma11Complete_illFoundedTreeSet.not_measurableSet

/-- **Reduction transfer for $\boldsymbol{\Sigma}^1_1$-completeness**: if `Z ⊆ W` is analytic and
`g : (List ℕ → Bool) → W` is continuous with `∀ T ∈ treeBoolSet, g T ∈ Z ↔ T ∈ illFoundedTreeSet`,
then `Z` is $\boldsymbol{\Sigma}^1_1$-complete. -/
theorem IsSigma11Complete.of_continuous_reduction {W : Type*} [TopologicalSpace W]
    {Z : Set W} (hZ : AnalyticSet Z) {g : (List ℕ → Bool) → W} (hg : Continuous g)
    (hred : ∀ T ∈ treeBoolSet, g T ∈ Z ↔ T ∈ illFoundedTreeSet) :
    IsSigma11Complete Z := by
  refine isSigma11Complete_illFoundedSubtreeSet.of_continuous_preimage hZ
    (hg.comp continuous_subtype_val) ?_
  ext T
  exact (hred T.1 T.2).symm

/-- **Reduction transfer for non-Borelness (`borel W`)**: if `g : (List ℕ → Bool) → W` is
continuous and `∀ T ∈ treeBoolSet, g T ∈ Z ↔ T ∈ illFoundedTreeSet`, then `Z` is not measurable
with respect to `borel W`. -/
theorem not_measurableSet_borel_of_continuous_reduction {W : Type*} [TopologicalSpace W]
    {Z : Set W} {g : (List ℕ → Bool) → W} (hg : Continuous g)
    (hred : ∀ T ∈ treeBoolSet, g T ∈ Z ↔ T ∈ illFoundedTreeSet) :
    ¬ MeasurableSet[borel W] Z := by
  intro hBorel
  have hPre : MeasurableSet[borel (List ℕ → Bool)] (g ⁻¹' Z) :=
    hg.borel_measurable hBorel
  have hEq : illFoundedTreeSet = g ⁻¹' Z ∩ treeBoolSet := by
    ext T
    exact ⟨fun hT ↦ ⟨(hred T hT.1).mpr hT, hT.1⟩, fun ⟨hgz, hT⟩ ↦ (hred T hT).mp hgz⟩
  exact not_measurableSet_borel_illFoundedTreeSet
    (hEq ▸ hPre.inter measurableSet_borel_treeBoolSet)

/-- **Reduction transfer for non-Borelness (`[BorelSpace W]`)**: in a Borel space `W`, if
`g : (List ℕ → Bool) → W` is continuous and `∀ T ∈ treeBoolSet, g T ∈ Z ↔ T ∈ illFoundedTreeSet`,
then `Z` is not Borel measurable. -/
theorem not_measurableSet_of_continuous_reduction {W : Type*} [TopologicalSpace W]
    [MeasurableSpace W] [BorelSpace W] {Z : Set W} {g : (List ℕ → Bool) → W} (hg : Continuous g)
    (hred : ∀ T ∈ treeBoolSet, g T ∈ Z ↔ T ∈ illFoundedTreeSet) :
    ¬ MeasurableSet Z := by
  rw [BorelSpace.measurable_eq (α := W)]
  exact not_measurableSet_borel_of_continuous_reduction hg hred

end NonBorelAndReductionTransfer

end Descriptive
