module

public import PaperLib.SetTheory.Descriptive.EllentuckTopology
public import PaperLib.SetTheory.Descriptive.GalvinPrikry

/-!
# Ellentuck Topology, Completely Ramsey Sets, and Galvin–Prikry Baire Corollaries

This module develops supplementary neighborhood, closure, `σ`-algebra, `σ`-ideal, Baire-category,
and finite-coloring partition corollaries for the canonical Ellentuck topology
(`Descriptive.InfSubNat.ellentuckTopology`) and completely Ramsey / Ramsey-null sets
(`Descriptive.IsCompletelyRamsey`, `Descriptive.IsRamseyNull`) on `[ℕ]^∞` (`Descriptive.InfSubNat`),
building on `PaperLib.SetTheory.Descriptive.EllentuckTopology` and
`PaperLib.SetTheory.Descriptive.GalvinPrikry` under standard Lean axioms.

## Main results

- `ellentuckSet_inter_basic`, `isOpen_ellentuckTopology_iff`: basic neighborhood intersection
  refinement and pointwise basis characterization for `Descriptive.InfSubNat.ellentuckTopology`.
- `not_isRamseyNull_ellentuckSet`: no nonempty basic Ellentuck set `[s, A]` (`s < A`) is
  Ramsey-null.
- `isCompletelyRamsey_ellentuckSet`, `isCompletelyRamsey_of_isClosed_ellentuckTopology`:
  basic Ellentuck sets and Ellentuck-closed sets are completely Ramsey.
- `Descriptive.IsCompletelyRamsey.symmDiff`, `Descriptive.IsCompletelyRamsey.biUnion_countable`,
  `Descriptive.IsCompletelyRamsey.biInter_countable`,
  `Descriptive.IsRamseyNull.biUnion_countable`: closure lemmas in `Descriptive` (enabling
  dot-notation) for symmetric difference and countable indexed unions/intersections.
- `completelyRamseyMeasurableSpace`, `measurableSet_completelyRamseyMeasurableSpace_iff`,
  `isCompletelyRamsey_sigmaAlgebra`: canonical `MeasurableSpace` (`σ`-algebra) of completely
  Ramsey sets and its bundled 9-operation closure summary.
- `not_isMeagre_ellentuckSet`, `ellentuckSet_inter_countable_dense_open_nonempty`:
  non-meagerness of `[s, A]` (`s < A`) and intersection with countable families of dense open sets
  in the Ellentuck topology.
- `completelyRamsey_finiteColoring_homogeneous`, `borel_finiteColoring_homogeneous_basic`,
  `borel_finiteColoring_homogeneous`: finite-coloring homogeneous partition corollaries for
  completely Ramsey and Borel colorings.

## References

- F. Galvin and K. Prikry, *Borel sets and Ramsey's theorem*, Journal of Symbolic Logic (1973),
  doi:10.2307/2272055.
- E. Ellentuck, *A new proof that analytic sets are Ramsey*, Journal of Symbolic Logic (1974),
  doi:10.2307/2272356.
- A. S. Kechris, *Classical Descriptive Set Theory*, Springer (1995), ISBN 0-387-94374-9,
  doi:10.1007/978-1-4612-4190-4.
- S. Todorcevic, *Introduction to Ramsey Spaces*, Princeton University Press (2010).
-/

public section

namespace Descriptive

/-- Completely Ramsey sets are closed under symmetric difference. -/
theorem IsCompletelyRamsey.symmDiff {X Y : Set InfSubNat}
    (hX : IsCompletelyRamsey X) (hY : IsCompletelyRamsey Y) :
    IsCompletelyRamsey (symmDiff X Y) :=
  (hX.sdiff hY).union (hY.sdiff hX)

/-- Completely Ramsey sets are closed under countable indexed unions. -/
theorem IsCompletelyRamsey.biUnion_countable {ι : Type*} {I : Set ι} (hI : I.Countable)
    {X : ι → Set InfSubNat} (hX : ∀ i ∈ I, IsCompletelyRamsey (X i)) :
    IsCompletelyRamsey (⋃ i ∈ I, X i) := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simpa using isCompletelyRamsey_empty
  · obtain ⟨f, hf⟩ := hI.exists_eq_range hne
    have hEq : (⋃ i ∈ I, X i) = ⋃ n : ℕ, X (f n) := by
      rw [hf]; ext z; simp only [Set.mem_iUnion, Set.mem_range, exists_prop]
      exact ⟨fun ⟨_, ⟨n, rfl⟩, hz⟩ ↦ ⟨n, hz⟩, fun ⟨n, hz⟩ ↦ ⟨f n, ⟨n, rfl⟩, hz⟩⟩
    rw [hEq]
    exact IsCompletelyRamsey.iUnion fun n ↦ hX (f n) (hf ▸ Set.mem_range_self n)

/-- Completely Ramsey sets are closed under countable indexed intersections. -/
theorem IsCompletelyRamsey.biInter_countable {ι : Type*} {I : Set ι} (hI : I.Countable)
    {X : ι → Set InfSubNat} (hX : ∀ i ∈ I, IsCompletelyRamsey (X i)) :
    IsCompletelyRamsey (⋂ i ∈ I, X i) := by
  have hEq : (⋂ i ∈ I, X i) = (⋃ i ∈ I, (X i)ᶜ)ᶜ := by ext z; simp
  rw [hEq]
  exact (IsCompletelyRamsey.biUnion_countable hI fun i hi ↦ (hX i hi).compl).compl

/-- Countable indexed unions of Ramsey-null sets are Ramsey-null. -/
theorem IsRamseyNull.biUnion_countable {ι : Type*} {I : Set ι} (hI : I.Countable)
    {X : ι → Set InfSubNat} (hX : ∀ i ∈ I, IsRamseyNull (X i)) :
    IsRamseyNull (⋃ i ∈ I, X i) := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simpa using isRamseyNull_empty
  · obtain ⟨f, hf⟩ := hI.exists_eq_range hne
    have hEq : (⋃ i ∈ I, X i) = ⋃ n : ℕ, X (f n) := by
      rw [hf]; ext z; simp only [Set.mem_iUnion, Set.mem_range, exists_prop]
      exact ⟨fun ⟨_, ⟨n, rfl⟩, hz⟩ ↦ ⟨n, hz⟩, fun ⟨n, hz⟩ ↦ ⟨f n, ⟨n, rfl⟩, hz⟩⟩
    rw [hEq]
    exact IsRamseyNull.iUnion fun n ↦ hX (f n) (hf ▸ Set.mem_range_self n)

end Descriptive

namespace PaperLib.SetTheory.NashWilliamsEllentuckHJ

open _root_.Descriptive
open scoped Topology

/-! ### Section 1: Ellentuck Basis Refinement and Open Set Characterization -/

section EllentuckBasisAndOpen

/-- The intersection of two basic Ellentuck neighborhoods contains a basic neighborhood around any
point in the intersection. -/
theorem ellentuckSet_inter_basic {s₁ s₂ : Finset ℕ} {A₁ A₂ X : InfSubNat}
    (hX : X ∈ ellentuckSet s₁ A₁ ∩ ellentuckSet s₂ A₂) :
    ∃ (t : Finset ℕ) (B : InfSubNat), FinsetLtInfSub t B ∧
      X ∈ ellentuckSet t B ∧
      ellentuckSet t B ⊆ ellentuckSet s₁ A₁ ∩ ellentuckSet s₂ A₂ := by
  let m : ℕ := max s₁.card s₂.card
  let t : Finset ℕ := X.initialFinset m
  let B : InfSubNat := X.dropFinset t
  refine ⟨t, B, X.finsetLtInfSub_dropFinset t,
    mem_ellentuckSet_dropFinset_of_mem_infSubCube_of_mem_infSubCylinder
      (self_mem_infSubCube X) (X.isNatInitialSegment_initialFinset m),
    Set.subset_inter ?_ ?_⟩
  · exact (ellentuckSet_mono_right t
      (dropFinset_initialFinset_subset_dropFinset hX.1 (le_max_left _ _))).trans
      (ellentuckSet_initialFinset_dropFinset_subset hX.1 (le_max_left _ _))
  · exact (ellentuckSet_mono_right t
      (dropFinset_initialFinset_subset_dropFinset hX.2 (le_max_right _ _))).trans
      (ellentuckSet_initialFinset_dropFinset_subset hX.2 (le_max_right _ _))

/-- Pointwise characterization of Ellentuck-open sets in terms of basic neighborhoods `[s, A]`
with `s < A`. -/
theorem isOpen_ellentuckTopology_iff {U : Set InfSubNat} :
    @IsOpen InfSubNat InfSubNat.ellentuckTopology U ↔
      ∀ X ∈ U, ∃ (s : Finset ℕ) (A : InfSubNat), FinsetLtInfSub s A ∧
        X ∈ ellentuckSet s A ∧ ellentuckSet s A ⊆ U := by
  rw [@TopologicalSpace.IsTopologicalBasis.isOpen_iff InfSubNat InfSubNat.ellentuckTopology U
    InfSubNat.ellentuckBasis InfSubNat.isTopologicalBasis_ellentuckBasis]
  constructor
  · intro h X hXU
    obtain ⟨V, hV, hXV, hVU⟩ := h X hXU
    obtain ⟨s, A, hsA, rfl⟩ := InfSubNat.mem_ellentuckBasis_iff.mp hV
    exact ⟨s, A, hsA, hXV, hVU⟩
  · intro h X hXU
    obtain ⟨s, A, hsA, hXs, hsub⟩ := h X hXU
    exact ⟨ellentuckSet s A, InfSubNat.mem_ellentuckBasis_iff.mpr ⟨s, A, hsA, rfl⟩, hXs, hsub⟩

end EllentuckBasisAndOpen

/-! ### Section 2: Completely Ramsey and Ramsey-Null Closure Corollaries -/

section CompletelyRamseyAndRamseyNullCorollaries

/-- No nonempty basic Ellentuck neighborhood `[s, A]` (`s < A`) is Ramsey-null. -/
theorem not_isRamseyNull_ellentuckSet {s : Finset ℕ} {A : InfSubNat}
    (hsA : FinsetLtInfSub s A) : ¬ IsRamseyNull (ellentuckSet s A) := by
  intro hnull
  obtain ⟨B, hBA, hdisj⟩ := hnull s A hsA
  obtain ⟨X, hX⟩ := ellentuckSet_nonempty_of_finsetLtInfSub (hsA.mono_right hBA)
  exact Set.disjoint_left.mp hdisj hX (ellentuckSet_mono_right s hBA hX)

/-- Every basic Ellentuck neighborhood `[s, A]` is completely Ramsey. -/
theorem isCompletelyRamsey_ellentuckSet (s : Finset ℕ) (A : InfSubNat) :
    IsCompletelyRamsey (ellentuckSet s A) :=
  isCompletelyRamsey_of_isOpen_ellentuckTopology
    (InfSubNat.isOpen_ellentuckTopology_ellentuckSet s A)

/-- Every Ellentuck-closed subset of `[ℕ]^∞` is completely Ramsey. -/
theorem isCompletelyRamsey_of_isClosed_ellentuckTopology {F : Set InfSubNat}
    (hF : @IsClosed InfSubNat InfSubNat.ellentuckTopology F) : IsCompletelyRamsey F :=
  isCompletelyRamsey_compl_iff.mp
    (isCompletelyRamsey_of_isOpen_ellentuckTopology
      ((@isOpen_compl_iff InfSubNat F InfSubNat.ellentuckTopology).mpr hF))

/-- Completely Ramsey sets are closed under symmetric difference. -/
theorem IsCompletelyRamsey.symmDiff {X Y : Set InfSubNat}
    (hX : IsCompletelyRamsey X) (hY : IsCompletelyRamsey Y) :
    IsCompletelyRamsey (symmDiff X Y) :=
  (hX.sdiff hY).union (hY.sdiff hX)

/-- Completely Ramsey sets are closed under countable indexed unions. -/
theorem IsCompletelyRamsey.biUnion_countable {ι : Type*} {I : Set ι} (hI : I.Countable)
    {X : ι → Set InfSubNat} (hX : ∀ i ∈ I, IsCompletelyRamsey (X i)) :
    IsCompletelyRamsey (⋃ i ∈ I, X i) := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simpa using isCompletelyRamsey_empty
  · obtain ⟨f, hf⟩ := hI.exists_eq_range hne
    have hEq : (⋃ i ∈ I, X i) = ⋃ n : ℕ, X (f n) := by
      rw [hf]; ext z; simp only [Set.mem_iUnion, Set.mem_range, exists_prop]
      exact ⟨fun ⟨_, ⟨n, rfl⟩, hz⟩ ↦ ⟨n, hz⟩, fun ⟨n, hz⟩ ↦ ⟨f n, ⟨n, rfl⟩, hz⟩⟩
    rw [hEq]
    exact Descriptive.IsCompletelyRamsey.iUnion fun n ↦ hX (f n) (hf ▸ Set.mem_range_self n)

/-- Completely Ramsey sets are closed under countable indexed intersections. -/
theorem IsCompletelyRamsey.biInter_countable {ι : Type*} {I : Set ι} (hI : I.Countable)
    {X : ι → Set InfSubNat} (hX : ∀ i ∈ I, IsCompletelyRamsey (X i)) :
    IsCompletelyRamsey (⋂ i ∈ I, X i) := by
  have hEq : (⋂ i ∈ I, X i) = (⋃ i ∈ I, (X i)ᶜ)ᶜ := by ext z; simp
  rw [hEq]
  exact (IsCompletelyRamsey.biUnion_countable hI fun i hi ↦ (hX i hi).compl).compl

/-- The family of completely Ramsey sets forms a `σ`-algebra on `Descriptive.InfSubNat`, closed
under `∅`, `Set.univ`, `ᶜ`, `∪`, `∩`, `\`, `symmDiff`, countable `⋃`, and countable `⋂`. -/
theorem isCompletelyRamsey_sigmaAlgebra :
    IsCompletelyRamsey ∅ ∧
      IsCompletelyRamsey Set.univ ∧
      (∀ X, IsCompletelyRamsey X → IsCompletelyRamsey Xᶜ) ∧
      (∀ X Y, IsCompletelyRamsey X → IsCompletelyRamsey Y →
        IsCompletelyRamsey (X ∪ Y)) ∧
      (∀ X Y, IsCompletelyRamsey X → IsCompletelyRamsey Y →
        IsCompletelyRamsey (X ∩ Y)) ∧
      (∀ X Y, IsCompletelyRamsey X → IsCompletelyRamsey Y →
        IsCompletelyRamsey (X \ Y)) ∧
      (∀ X Y, IsCompletelyRamsey X → IsCompletelyRamsey Y →
        IsCompletelyRamsey (symmDiff X Y)) ∧
      (∀ X : ℕ → Set InfSubNat, (∀ n, IsCompletelyRamsey (X n)) →
        IsCompletelyRamsey (⋃ n, X n)) ∧
      (∀ X : ℕ → Set InfSubNat, (∀ n, IsCompletelyRamsey (X n)) →
        IsCompletelyRamsey (⋂ n, X n)) :=
  ⟨isCompletelyRamsey_empty, isCompletelyRamsey_univ, fun _ h ↦ h.compl,
    fun _ _ hX hY ↦ hX.union hY, fun _ _ hX hY ↦ hX.inter hY,
    fun _ _ hX hY ↦ hX.sdiff hY, fun _ _ hX hY ↦ IsCompletelyRamsey.symmDiff hX hY,
    fun _ h ↦ Descriptive.IsCompletelyRamsey.iUnion h,
    fun _ h ↦ Descriptive.IsCompletelyRamsey.iInter h⟩

/-- Countable indexed unions of Ramsey-null sets are Ramsey-null. -/
theorem IsRamseyNull.biUnion_countable {ι : Type*} {I : Set ι} (hI : I.Countable)
    {X : ι → Set InfSubNat} (hX : ∀ i ∈ I, IsRamseyNull (X i)) :
    IsRamseyNull (⋃ i ∈ I, X i) := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simpa using isRamseyNull_empty
  · obtain ⟨f, hf⟩ := hI.exists_eq_range hne
    have hEq : (⋃ i ∈ I, X i) = ⋃ n : ℕ, X (f n) := by
      rw [hf]; ext z; simp only [Set.mem_iUnion, Set.mem_range, exists_prop]
      exact ⟨fun ⟨_, ⟨n, rfl⟩, hz⟩ ↦ ⟨n, hz⟩, fun ⟨n, hz⟩ ↦ ⟨f n, ⟨n, rfl⟩, hz⟩⟩
    rw [hEq]
    exact Descriptive.IsRamseyNull.iUnion fun n ↦ hX (f n) (hf ▸ Set.mem_range_self n)

end CompletelyRamseyAndRamseyNullCorollaries

/-! ### Section 3: Baire Category Corollaries in the Ellentuck Topology -/

section EllentuckBaireCorollaries

/-- Every nonempty basic Ellentuck neighborhood `[s, A]` (`s < A`) is non-meagre in the Ellentuck
topology. -/
theorem not_isMeagre_ellentuckSet {s : Finset ℕ} {A : InfSubNat}
    (hsA : FinsetLtInfSub s A) :
    ¬ @IsMeagre InfSubNat InfSubNat.ellentuckTopology (ellentuckSet s A) := by
  rw [← isRamseyNull_iff_isMeagre_ellentuckTopology]
  exact not_isRamseyNull_ellentuckSet hsA

/-- **Baire Category Theorem on Basic Ellentuck Neighborhoods**: every nonempty `[s, A]` (`s < A`)
meets every countable intersection of Ellentuck-dense Ellentuck-open sets. -/
theorem ellentuckSet_inter_countable_dense_open_nonempty
    {s : Finset ℕ} {A : InfSubNat} (hsA : FinsetLtInfSub s A)
    {U : ℕ → Set InfSubNat}
    (hopen : ∀ n : ℕ, @IsOpen InfSubNat InfSubNat.ellentuckTopology (U n))
    (hdense : ∀ n : ℕ, @Dense InfSubNat InfSubNat.ellentuckTopology (U n)) :
    (ellentuckSet s A ∩ ⋂ n, U n).Nonempty := by
  have hd : @Dense InfSubNat InfSubNat.ellentuckTopology (⋂ n, U n) :=
    @dense_iInter_of_isOpen_nat InfSubNat InfSubNat.ellentuckTopology
      InfSubNat.baireSpace_ellentuckTopology U hopen hdense
  exact @Dense.inter_open_nonempty InfSubNat InfSubNat.ellentuckTopology _ hd
    (ellentuckSet s A) (InfSubNat.isOpen_ellentuckTopology_ellentuckSet s A)
    (ellentuckSet_nonempty_of_finsetLtInfSub hsA)

end EllentuckBaireCorollaries

/-! ### Section 4: Finite-Coloring Partition Corollaries -/

section FiniteColoringCorollaries

/-- Private helper: finite-subset induction for finite colorings with completely Ramsey fibers. -/
private lemma exists_homogeneous_of_mem_finset {κ : Type*} (c : InfSubNat → κ)
    (hc : ∀ k : κ, IsCompletelyRamsey (c ⁻¹' {k})) :
    ∀ (F : Finset κ) (s : Finset ℕ) (A : InfSubNat), FinsetLtInfSub s A →
      (∀ X ∈ ellentuckSet s A, c X ∈ F) →
      ∃ (k : κ) (B : InfSubNat), (B : Set ℕ) ⊆ (A : Set ℕ) ∧
        ∀ X ∈ ellentuckSet s B, c X = k := by
  classical
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro s A hsA hF
    obtain ⟨X, hX⟩ := ellentuckSet_nonempty_of_finsetLtInfSub hsA
    exact False.elim (Finset.notMem_empty (c X) (hF X hX))
  | @insert k F _ ih =>
    intro s A hsA hF
    obtain ⟨B₁, hB₁A, hsub | hdisj⟩ := hc k s A hsA
    · exact ⟨k, B₁, hB₁A, fun X hX ↦ Set.mem_singleton_iff.mp (hsub hX)⟩
    · have hF' : ∀ X ∈ ellentuckSet s B₁, c X ∈ F := fun X hX ↦ by
        rcases Finset.mem_insert.mp (hF X (ellentuckSet_mono_right s hB₁A hX)) with hEq | hmemF
        · exact False.elim (Set.disjoint_left.mp hdisj hX hEq)
        · exact hmemF
      obtain ⟨k', B₂, hB₂B₁, hmono⟩ := ih s B₁ (hsA.mono_right hB₁A) hF'
      exact ⟨k', B₂, hB₂B₁.trans hB₁A, hmono⟩

/-- **Completely Ramsey Finite-Coloring Partition Theorem**: for any finite color set `κ` and any
coloring `c : [ℕ]^∞ → κ` whose monochromatic fibers are completely Ramsey, every basic
neighborhood `[s, A]` (`s < A`) refines to a monochromatic neighborhood `[s, B]` (`B ⊆ A`). -/
theorem completelyRamsey_finiteColoring_homogeneous {κ : Type*} [Finite κ]
    (c : InfSubNat → κ) (hc : ∀ k : κ, IsCompletelyRamsey (c ⁻¹' {k}))
    {s : Finset ℕ} {A : InfSubNat} (hsA : FinsetLtInfSub s A) :
    ∃ (k : κ) (B : InfSubNat), (B : Set ℕ) ⊆ (A : Set ℕ) ∧
      ∀ X ∈ ellentuckSet s B, c X = k := by
  have hfin : Fintype κ := Fintype.ofFinite κ
  exact exists_homogeneous_of_mem_finset c hc Finset.univ s A hsA fun _ _ ↦ Finset.mem_univ _

/-- **Galvin–Prikry Borel Finite-Coloring Theorem (Basic Neighborhood Form)**: for any Borel
measurable coloring `c : [ℕ]^∞ → κ` into a finite measurable space with measurable singletons,
every `[s, A]` (`s < A`) refines to a monochromatic `[s, B]` (`B ⊆ A`). -/
theorem borel_finiteColoring_homogeneous_basic {κ : Type*} [Finite κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (c : InfSubNat → κ) (hc : Measurable c)
    {s : Finset ℕ} {A : InfSubNat} (hsA : FinsetLtInfSub s A) :
    ∃ (k : κ) (B : InfSubNat), (B : Set ℕ) ⊆ (A : Set ℕ) ∧
      ∀ X ∈ ellentuckSet s B, c X = k :=
  completelyRamsey_finiteColoring_homogeneous c
    (fun k ↦ (hc (measurableSet_singleton k)).isCompletelyRamsey) hsA

/-- **Galvin–Prikry Borel Finite-Coloring Theorem**: every Borel-measurable finite coloring of
`[ℕ]^∞` is monochromatic on some Ramsey cube `[∅, B]`. -/
theorem borel_finiteColoring_homogeneous {κ : Type*} [Finite κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (c : InfSubNat → κ) (hc : Measurable c) :
    ∃ (k : κ) (B : InfSubNat), ∀ X ∈ ellentuckSet ∅ B, c X = k := by
  obtain ⟨k, B, _, hmono⟩ :=
    borel_finiteColoring_homogeneous_basic c hc (finsetLtInfSub_empty InfSubNat.univ)
  exact ⟨k, B, hmono⟩

end FiniteColoringCorollaries

end PaperLib.SetTheory.NashWilliamsEllentuckHJ
