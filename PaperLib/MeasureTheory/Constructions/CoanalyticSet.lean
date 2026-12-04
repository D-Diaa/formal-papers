module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.SetTheory.Cardinal.Continuum

import TauCeti.MeasureTheory.Constructions.Polish.Analytic

/-!
# Coanalytic Sets, Bi-Analytic Sets, Lusin Separation, and Suslin's Theorem

This module develops coanalytic ($\boldsymbol{\Pi}^1_1$) and bi-analytic ($\boldsymbol{\Delta}^1_1$)
subsets of topological and Polish spaces, Borel separation bridging Mathlib's
`MeasureTheory.MeasurablySeparable`, Lusin separation and Suslin's theorem
($\boldsymbol{\Delta}^1_1 = \mathbf{Borel}$), intrinsic coanalytic ($\boldsymbol{\Pi}^1_1$) and
$\boldsymbol{\Sigma}^1_2$ topological spaces as universe-polymorphic `Prop`-classes, an explicit
coordinate-splitting Borel equivalence on Baire space, and non-vacuity and cardinality separation
witnesses.

## Main declarations

- `MeasureTheory.IsCoanalyticSet`, `MeasureTheory.IsBiAnalyticSet`,
  `MeasureTheory.biAnalyticMeasurableSpace`: coanalytic ($\boldsymbol{\Pi}^1_1$) and bi-analytic
  ($\boldsymbol{\Delta}^1_1$) subsets and the $\sigma$-algebra of bi-analytic subsets of a Polish
  space.
- `MeasureTheory.AreBorelSeparated`, `MeasureTheory.areBorelSeparated_iff_measurablySeparable`,
  `MeasureTheory.AreBorelSeparated.iUnion`, `MeasureTheory.areBorelSeparated_of_analyticSet`,
  `MeasureTheory.measurableSet_iff_isBiAnalyticSet`, `MeasureTheory.suslin_tfae`,
  `MeasureTheory.biAnalyticMeasurableSpace_eq_borel`: Borel separation, Lusin separation, and
  Suslin's four-way equivalence theorem.
- `MeasureTheory.IsCoanalyticSpace`, `MeasureTheory.IsSigma12Space`,
  `MeasureTheory.IsCoanalyticSpace.of_isClosedEmbedding`,
  `MeasureTheory.IsCoanalyticSpace.of_isClosed`, `MeasureTheory.IsCoanalyticSpace.prod_polishSpace`,
  `MeasureTheory.IsCoanalyticSpace.of_polishSpace`,
  `MeasureTheory.IsCoanalyticSpace.toIsSigma12Space`: intrinsic $\boldsymbol{\Pi}^1_1$ and
  $\boldsymbol{\Sigma}^1_2$ topological space `Prop`-classes and stability under closed embeddings
  and Polish products across arbitrary universes.
- `MeasureTheory.baireSquareMeasurableEquiv`, `MeasureTheory.IsSigma12Space.mk_le_continuum`,
  `MeasureTheory.card_le_set_nat_of_isSigma12Space`,
  `MeasureTheory.not_isSigma12Space_pi_set_nat_bool`,
  `MeasureTheory.not_isSigma12Space_set_set_nat`:
  even-odd coordinate-splitting Borel isomorphism `(ℕ → ℕ) ≃ᵐ (ℕ → ℕ) × (ℕ → ℕ)` and `[Nontrivial]`
  positive and negative cardinality separation witnesses.
-/

@[expose] public section

section CoanalyticSets
namespace MeasureTheory

open Set

variable {X : Type*} [TopologicalSpace X]

/-- Let $X$ be a topological space. A subset $A \subseteq X$ is *coanalytic*
($\boldsymbol{\Pi}^1_1$) if its complement $X \setminus A$ is analytic. -/
def IsCoanalyticSet (A : Set X) : Prop :=
  AnalyticSet Aᶜ

/-- Definitional formula for `MeasureTheory.IsCoanalyticSet`. -/
lemma isCoanalyticSet_def (A : Set X) : IsCoanalyticSet A = AnalyticSet Aᶜ := rfl

/-- A subset $A \subseteq X$ is coanalytic if and only if its complement $A^c$ is analytic. -/
@[simp, grind =]
lemma isCoanalyticSet_iff {A : Set X} : IsCoanalyticSet A ↔ AnalyticSet Aᶜ := Iff.rfl

/-- Let $X$ be a topological space. A subset $A \subseteq X$ is *bi-analytic*
($\boldsymbol{\Delta}^1_1$) if both $A$ and its complement $X \setminus A$ are analytic. -/
def IsBiAnalyticSet (A : Set X) : Prop :=
  AnalyticSet A ∧ AnalyticSet Aᶜ

/-- Definitional formula for `MeasureTheory.IsBiAnalyticSet`. -/
lemma isBiAnalyticSet_def (A : Set X) : IsBiAnalyticSet A = (AnalyticSet A ∧ AnalyticSet Aᶜ) := rfl

/-- A subset $A \subseteq X$ is bi-analytic if and only if both $A$ and $A^c$ are analytic. -/
@[simp, grind =]
lemma isBiAnalyticSet_iff {A : Set X} :
    IsBiAnalyticSet A ↔ AnalyticSet A ∧ AnalyticSet Aᶜ := Iff.rfl

/-- A subset $A \subseteq X$ is bi-analytic if and only if it is both analytic and coanalytic. -/
lemma isBiAnalyticSet_iff_analyticSet_and_isCoanalyticSet {A : Set X} :
    IsBiAnalyticSet A ↔ AnalyticSet A ∧ IsCoanalyticSet A :=
  Iff.rfl

/-- Every bi-analytic subset $A \subseteq X$ is analytic. -/
lemma IsBiAnalyticSet.analyticSet {A : Set X} (hA : IsBiAnalyticSet A) : AnalyticSet A := hA.1

/-- Every bi-analytic subset $A \subseteq X$ is coanalytic. -/
lemma IsBiAnalyticSet.isCoanalyticSet {A : Set X} (hA : IsBiAnalyticSet A) : IsCoanalyticSet A :=
  hA.2

/-- The complement of an analytic subset $A \subseteq X$ is coanalytic. -/
lemma isCoanalyticSet_compl_of_analyticSet {A : Set X} (hA : AnalyticSet A) :
    IsCoanalyticSet Aᶜ := by
  simpa [IsCoanalyticSet] using hA

/-- The complement of a coanalytic subset $A \subseteq X$ is analytic. -/
lemma IsCoanalyticSet.analyticSet_compl {A : Set X} (hA : IsCoanalyticSet A) : AnalyticSet Aᶜ := hA

/-- The complement $A^c$ is coanalytic if and only if $A$ is analytic. -/
@[grind =]
lemma isCoanalyticSet_compl_iff {A : Set X} : IsCoanalyticSet Aᶜ ↔ AnalyticSet A := by
  simp [IsCoanalyticSet]

/-- In any topological space $X$, the whole space $X$ is coanalytic. -/
lemma isCoanalyticSet_univ : IsCoanalyticSet (Set.univ : Set X) := by
  simp [IsCoanalyticSet, analyticSet_empty]

/-- In a Polish space $X$, the empty subset $\emptyset \subseteq X$ is coanalytic. -/
lemma isCoanalyticSet_empty [PolishSpace X] : IsCoanalyticSet (∅ : Set X) := by
  rw [isCoanalyticSet_iff, compl_empty]
  exact isClosed_univ.analyticSet

/-- In a Polish space $X$, the empty subset $\emptyset \subseteq X$ is bi-analytic. -/
lemma isBiAnalyticSet_empty [PolishSpace X] : IsBiAnalyticSet (∅ : Set X) :=
  ⟨analyticSet_empty, by simpa using isClosed_univ.analyticSet⟩

/-- In a Polish space $X$, the whole space $X$ is bi-analytic. -/
lemma isBiAnalyticSet_univ [PolishSpace X] : IsBiAnalyticSet (Set.univ : Set X) :=
  ⟨isClosed_univ.analyticSet, by simpa using analyticSet_empty⟩

/-- The complement of a bi-analytic subset $A \subseteq X$ is bi-analytic. -/
lemma IsBiAnalyticSet.compl {A : Set X} (hA : IsBiAnalyticSet A) :
    IsBiAnalyticSet Aᶜ := by
  rw [isBiAnalyticSet_iff, compl_compl]
  exact ⟨hA.2, hA.1⟩

/-- The complement $A^c$ is bi-analytic if and only if $A$ is bi-analytic. -/
@[grind =]
lemma isBiAnalyticSet_compl_iff {A : Set X} :
    IsBiAnalyticSet Aᶜ ↔ IsBiAnalyticSet A :=
  ⟨fun h ↦ by simpa using h.compl, IsBiAnalyticSet.compl⟩

/-- In a Polish space $X$ equipped with its Borel $\sigma$-algebra, every Borel measurable subset
$B \subseteq X$ is coanalytic. -/
lemma isCoanalyticSet_of_measurableSet [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {B : Set X} (hB : MeasurableSet B) :
    IsCoanalyticSet B :=
  hB.compl.analyticSet

/-- In a Polish space $X$ equipped with its Borel $\sigma$-algebra, every Borel measurable subset
$B \subseteq X$ is bi-analytic. -/
lemma isBiAnalyticSet_of_measurableSet [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {B : Set X} (hB : MeasurableSet B) :
    IsBiAnalyticSet B :=
  ⟨hB.analyticSet, hB.compl.analyticSet⟩

/-- In a Hausdorff topological space $X$, a countable union of coanalytic subsets over a nonempty
index type is coanalytic. -/
lemma IsCoanalyticSet.iUnion_of_nonempty {ι : Type*} [Nonempty ι] [Countable ι] [T2Space X]
    {A : ι → Set X} (hA : ∀ i, IsCoanalyticSet (A i)) :
    IsCoanalyticSet (⋃ i, A i) := by
  rw [isCoanalyticSet_iff, compl_iUnion]
  exact AnalyticSet.iInter hA

/-- In a Polish space $X$, a countable union of coanalytic subsets is coanalytic. -/
lemma IsCoanalyticSet.iUnion {ι : Type*} [Countable ι] [PolishSpace X]
    {A : ι → Set X} (hA : ∀ i, IsCoanalyticSet (A i)) :
    IsCoanalyticSet (⋃ i, A i) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [isClosed_univ.analyticSet]
  · exact IsCoanalyticSet.iUnion_of_nonempty hA

/-- In a topological space $X$, a countable intersection of coanalytic subsets is coanalytic. -/
lemma IsCoanalyticSet.iInter {ι : Type*} [Countable ι]
    {A : ι → Set X} (hA : ∀ i, IsCoanalyticSet (A i)) :
    IsCoanalyticSet (⋂ i, A i) := by
  rw [isCoanalyticSet_iff, compl_iInter]
  exact AnalyticSet.iUnion hA

/-- In a Hausdorff topological space $X$, the union of two coanalytic subsets $A, B \subseteq X$
is coanalytic. -/
lemma IsCoanalyticSet.union [T2Space X] {A B : Set X}
    (hA : IsCoanalyticSet A) (hB : IsCoanalyticSet B) :
    IsCoanalyticSet (A ∪ B) := by
  rw [isCoanalyticSet_iff, compl_union]
  exact hA.analyticSet_compl.inter hB.analyticSet_compl

/-- In a topological space $X$, the intersection of two coanalytic subsets $A, B \subseteq X$ is
coanalytic. -/
lemma IsCoanalyticSet.inter {A B : Set X}
    (hA : IsCoanalyticSet A) (hB : IsCoanalyticSet B) :
    IsCoanalyticSet (A ∩ B) := by
  rw [isCoanalyticSet_iff, compl_inter]
  exact hA.analyticSet_compl.union hB.analyticSet_compl

/-- Let $X$ be a Polish space and $Y$ a Hausdorff topological space. The preimage of a coanalytic
subset $A \subseteq Y$ under a continuous map $f : X \to Y$ is coanalytic in $X$. -/
lemma IsCoanalyticSet.preimage_of_continuous {Y : Type*} [TopologicalSpace Y] [PolishSpace X]
    [T2Space Y] {A : Set Y} (hA : IsCoanalyticSet A) {f : X → Y} (hf : Continuous f) :
    IsCoanalyticSet (f ⁻¹' A) := by
  rw [isCoanalyticSet_iff, ← preimage_compl]
  exact hA.analyticSet_compl.preimage hf

/-- Let $X$ and $Y$ be Polish spaces equipped with their Borel $\sigma$-algebras. The preimage of
an analytic subset $A \subseteq Y$ under a Borel measurable map $f : X \to Y$ is analytic in $X$. -/
lemma AnalyticSet.preimage_of_measurable {Y : Type*} [TopologicalSpace Y] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {A : Set Y} (hA : AnalyticSet A) {f : X → Y} (hf : Measurable f) :
    AnalyticSet (f ⁻¹' A) := by
  have hG_meas : MeasurableSet {p : X × Y | f p.1 = p.2} :=
    isClosed_diagonal.measurableSet.preimage ((hf.comp measurable_fst).prodMk measurable_snd)
  have hG_ana : AnalyticSet ({p : X × Y | f p.1 = p.2} ∩ Prod.snd ⁻¹' A) :=
    hG_meas.analyticSet.inter (hA.preimage continuous_snd)
  have heq : Prod.fst '' ({p : X × Y | f p.1 = p.2} ∩ Prod.snd ⁻¹' A) = f ⁻¹' A := by
    ext x
    simp
  rw [← heq]
  exact hG_ana.image_of_continuous continuous_fst

/-- Let $X$ and $Y$ be Polish spaces equipped with their Borel $\sigma$-algebras. The preimage of a
coanalytic subset $A \subseteq Y$ under a Borel measurable map $f : X \to Y$ is coanalytic. -/
lemma IsCoanalyticSet.preimage {Y : Type*} [TopologicalSpace Y] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {A : Set Y} (hA : IsCoanalyticSet A) {f : X → Y} (hf : Measurable f) :
    IsCoanalyticSet (f ⁻¹' A) := by
  rw [isCoanalyticSet_iff, ← preimage_compl]
  exact hA.analyticSet_compl.preimage_of_measurable hf

/-- In a Polish space $X$, a countable union of bi-analytic subsets is bi-analytic. -/
lemma IsBiAnalyticSet.iUnion {ι : Type*} [Countable ι] [PolishSpace X]
    {A : ι → Set X} (hA : ∀ i, IsBiAnalyticSet (A i)) :
    IsBiAnalyticSet (⋃ i, A i) :=
  ⟨AnalyticSet.iUnion (fun i ↦ (hA i).1), IsCoanalyticSet.iUnion (fun i ↦ (hA i).2)⟩

/-- In a Polish space $X$, a countable intersection of bi-analytic subsets is bi-analytic. -/
lemma IsBiAnalyticSet.iInter {ι : Type*} [Countable ι] [PolishSpace X]
    {A : ι → Set X} (hA : ∀ i, IsBiAnalyticSet (A i)) :
    IsBiAnalyticSet (⋂ i, A i) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [isClosed_univ.analyticSet, analyticSet_empty]
  · exact ⟨AnalyticSet.iInter (fun i ↦ (hA i).1), IsCoanalyticSet.iInter (fun i ↦ (hA i).2)⟩

/-- In a Hausdorff topological space $X$, the union of two bi-analytic subsets $A, B \subseteq X$
is bi-analytic. -/
lemma IsBiAnalyticSet.union [T2Space X] {A B : Set X}
    (hA : IsBiAnalyticSet A) (hB : IsBiAnalyticSet B) :
    IsBiAnalyticSet (A ∪ B) :=
  ⟨hA.1.union hB.1, hA.isCoanalyticSet.union hB.isCoanalyticSet⟩

/-- In a Hausdorff topological space $X$, the intersection of two bi-analytic subsets
$A, B \subseteq X$ is bi-analytic. -/
lemma IsBiAnalyticSet.inter [T2Space X] {A B : Set X}
    (hA : IsBiAnalyticSet A) (hB : IsBiAnalyticSet B) :
    IsBiAnalyticSet (A ∩ B) :=
  ⟨hA.1.inter hB.1, hA.isCoanalyticSet.inter hB.isCoanalyticSet⟩

variable (X) in
/-- On a Polish space $X$, the bi-analytic ($\boldsymbol{\Delta}^1_1$) subsets form a
$\sigma$-algebra. -/
@[instance_reducible]
def biAnalyticMeasurableSpace [PolishSpace X] :
    MeasurableSpace X where
  MeasurableSet' := IsBiAnalyticSet
  measurableSet_empty := isBiAnalyticSet_empty
  measurableSet_compl _ h := h.compl
  measurableSet_iUnion _ hf := IsBiAnalyticSet.iUnion hf

/-- A subset $A \subseteq X$ is measurable for `MeasureTheory.biAnalyticMeasurableSpace` if and
only if it is bi-analytic. -/
@[simp, grind =]
lemma measurableSet_biAnalyticMeasurableSpace_iff [PolishSpace X] {A : Set X} :
    @MeasurableSet X (biAnalyticMeasurableSpace X) A ↔ IsBiAnalyticSet A :=
  Iff.rfl

variable (X) in
/-- Definitional formula for `MeasureTheory.biAnalyticMeasurableSpace`. -/
lemma biAnalyticMeasurableSpace_def [PolishSpace X] :
    biAnalyticMeasurableSpace X =
      { MeasurableSet' := IsBiAnalyticSet
        measurableSet_empty := isBiAnalyticSet_empty
        measurableSet_compl := fun _ h ↦ h.compl
        measurableSet_iUnion := fun _ hf ↦ IsBiAnalyticSet.iUnion hf } :=
  rfl

end MeasureTheory
end CoanalyticSets

section BorelSeparation
namespace MeasureTheory

open Set

variable {α : Type*} [MeasurableSpace α]

/-- Two subsets $A, B \subseteq \alpha$ of a measurable space $\alpha$ are *Borel-separated* if
there exists a measurable set $C \subseteq \alpha$ such that $A \subseteq C$ and
$B \cap C = \emptyset$. -/
def AreBorelSeparated (A B : Set α) : Prop :=
  ∃ C : Set α, MeasurableSet C ∧ A ⊆ C ∧ B ∩ C = ∅

/-- Definitional formula for `MeasureTheory.AreBorelSeparated`. -/
lemma areBorelSeparated_def (A B : Set α) :
    AreBorelSeparated A B = (∃ C : Set α, MeasurableSet C ∧ A ⊆ C ∧ B ∩ C = ∅) :=
  rfl

/-- Two subsets $A, B \subseteq \alpha$ are Borel-separated if and only if some measurable set $C$
contains $A$ and is disjoint from $B$. -/
@[simp, grind =]
lemma areBorelSeparated_iff {A B : Set α} :
    AreBorelSeparated A B ↔ ∃ C : Set α, MeasurableSet C ∧ A ⊆ C ∧ B ∩ C = ∅ :=
  Iff.rfl

/-- Two subsets $A, B \subseteq \alpha$ are Borel-separated if and only if there exists a
measurable set $C \subseteq \alpha$ with $A \subseteq C$ and $B \subseteq \alpha \setminus C$. -/
lemma areBorelSeparated_iff_subset_compl {A B : Set α} :
    AreBorelSeparated A B ↔ ∃ C : Set α, MeasurableSet C ∧ A ⊆ C ∧ B ⊆ Cᶜ := by
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← disjoint_iff_inter_eq_empty, subset_compl_iff_disjoint_right]

/-- Two subsets $A, B \subseteq \alpha$ are Borel-separated if and only if they satisfy Mathlib's
`MeasureTheory.MeasurablySeparable`. -/
@[grind =]
lemma areBorelSeparated_iff_measurablySeparable {A B : Set α} :
    AreBorelSeparated A B ↔ MeasurablySeparable A B := by
  rw [areBorelSeparated_iff, MeasurablySeparable]
  refine exists_congr fun C ↦ ?_
  rw [disjoint_iff_inter_eq_empty]
  tauto

/-- Any two Borel-separated subsets are measurably separable. -/
lemma AreBorelSeparated.measurablySeparable {A B : Set α}
    (h : AreBorelSeparated A B) : MeasurablySeparable A B :=
  areBorelSeparated_iff_measurablySeparable.mp h

/-- Any two measurably separable subsets are Borel-separated. -/
lemma areBorelSeparated_of_measurablySeparable
    {A B : Set α} (h : MeasurablySeparable A B) : AreBorelSeparated A B :=
  areBorelSeparated_iff_measurablySeparable.mpr h

/-- Borel separation is symmetric. -/
lemma AreBorelSeparated.symm {A B : Set α}
    (h : AreBorelSeparated A B) : AreBorelSeparated B A := by
  rcases areBorelSeparated_iff_subset_compl.mp h with ⟨C, hC, hAC, hBC⟩
  refine areBorelSeparated_iff_subset_compl.mpr ⟨Cᶜ, hC.compl, hBC, ?_⟩
  simpa using hAC

/-- Subsets $A$ and $B$ are Borel-separated if and only if $B$ and $A$ are Borel-separated. -/
lemma areBorelSeparated_comm {A B : Set α} :
    AreBorelSeparated A B ↔ AreBorelSeparated B A :=
  ⟨AreBorelSeparated.symm, AreBorelSeparated.symm⟩

/-- Any two Borel-separated subsets $A, B \subseteq \alpha$ are disjoint. -/
lemma AreBorelSeparated.disjoint {A B : Set α}
    (h : AreBorelSeparated A B) : Disjoint A B := by
  rcases areBorelSeparated_iff_subset_compl.mp h with ⟨C, -, hAC, hBC⟩
  exact disjoint_of_subset hAC hBC disjoint_compl_right

/-- Borel separation is downward monotone in both arguments. -/
lemma AreBorelSeparated.mono {A A' B B' : Set α}
    (h : AreBorelSeparated A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    AreBorelSeparated A' B' := by
  rcases areBorelSeparated_iff_subset_compl.mp h with ⟨C, hC, hAC, hBC⟩
  exact areBorelSeparated_iff_subset_compl.mpr ⟨C, hC, hA.trans hAC, hB.trans hBC⟩

/-- The empty subset $\emptyset$ is Borel-separated on the left from every subset $B$. -/
lemma areBorelSeparated_empty_left (B : Set α) : AreBorelSeparated ∅ B :=
  ⟨∅, MeasurableSet.empty, Subset.rfl, inter_empty B⟩

/-- Every subset $A$ is Borel-separated on the right from $\emptyset$. -/
lemma areBorelSeparated_empty_right (A : Set α) : AreBorelSeparated A ∅ :=
  ⟨univ, MeasurableSet.univ, subset_univ A, empty_inter univ⟩

/-- Every measurable subset $A \subseteq \alpha$ is Borel-separated from its complement. -/
lemma areBorelSeparated_compl_of_measurableSet {A : Set α}
    (hA : MeasurableSet A) : AreBorelSeparated A Aᶜ :=
  ⟨A, hA, Subset.rfl, compl_inter_self A⟩

/-- **Countable Borel separation**: if $(A_n)$ and $(B_m)$ are countable families of subsets of a
measurable space $\alpha$ such that $A_n$ and $B_m$ are Borel-separated for every $n$ and $m$, then
$\bigcup_n A_n$ and $\bigcup_m B_m$ are Borel-separated. -/
theorem AreBorelSeparated.iUnion {ι κ : Type*} [Countable ι] [Countable κ]
    {A : ι → Set α} {B : κ → Set α} (h : ∀ n m, AreBorelSeparated (A n) (B m)) :
    AreBorelSeparated (⋃ n, A n) (⋃ m, B m) := by
  choose C hC_meas hAC hBC using fun n m ↦ areBorelSeparated_iff_subset_compl.mp (h n m)
  refine areBorelSeparated_iff_subset_compl.mpr ⟨⋃ n, ⋂ m, C n m, ?_, ?_, ?_⟩
  · exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iInter fun m ↦ hC_meas n m
  · refine iUnion_subset fun n ↦ subset_iUnion_of_subset n ?_
    exact subset_iInter fun m ↦ hAC n m
  · rw [compl_iUnion]
    refine iUnion_subset fun m ↦ subset_iInter fun n ↦ ?_
    rw [compl_iInter]
    exact subset_iUnion_of_subset m (hBC n m)

/-- If $A \subseteq \alpha$ is Borel-separated from its complement $\alpha \setminus A$, then $A$
is measurable. -/
lemma measurableSet_of_areBorelSeparated_compl {A : Set α}
    (h : AreBorelSeparated A Aᶜ) : MeasurableSet A := by
  rcases areBorelSeparated_iff_subset_compl.mp h with ⟨C, hC, hAC, hAcC⟩
  obtain rfl : A = C := Subset.antisymm hAC (compl_subset_compl.mp hAcC)
  exact hC

/-- A subset $A \subseteq \alpha$ is measurable if and only if $A$ and $\alpha \setminus A$ are
Borel-separated. -/
lemma measurableSet_iff_areBorelSeparated_compl {A : Set α} :
    MeasurableSet A ↔ AreBorelSeparated A Aᶜ :=
  ⟨areBorelSeparated_compl_of_measurableSet, measurableSet_of_areBorelSeparated_compl⟩

/-- In any measurable space $\alpha$, a nonempty subset $A \subseteq \alpha$ is never
Borel-separated from itself. -/
theorem not_areBorelSeparated_self_of_nonempty {A : Set α}
    (hA : A.Nonempty) : ¬ AreBorelSeparated A A :=
  fun h ↦ hA.ne_empty (disjoint_self.mp h.disjoint)

end MeasureTheory
end BorelSeparation

section SuslinTheorem
namespace MeasureTheory

open Set

variable {X : Type*} [TopologicalSpace X]

/-- **Lusin separation**: in a Hausdorff topological space $X$ whose open sets are measurable, any
two disjoint analytic subsets $A, B \subseteq X$ are Borel-separated. -/
theorem areBorelSeparated_of_analyticSet [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {A B : Set X} (hA : AnalyticSet A) (hB : AnalyticSet B) (h : Disjoint A B) :
    AreBorelSeparated A B :=
  areBorelSeparated_of_measurablySeparable (hA.measurablySeparable hB h)

/-- In a Hausdorff topological space $X$ whose open sets are measurable, every bi-analytic subset
$A \subseteq X$ is Borel-separated from its complement $X \setminus A$. -/
lemma IsBiAnalyticSet.areBorelSeparated_compl [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {A : Set X} (hA : IsBiAnalyticSet A) :
    AreBorelSeparated A Aᶜ :=
  areBorelSeparated_of_analyticSet hA.1 hA.2 disjoint_compl_right

/-- **Suslin's theorem**: in a Hausdorff topological space $X$ whose open sets are measurable,
every bi-analytic subset $A \subseteq X$ is measurable. -/
theorem IsBiAnalyticSet.measurableSet [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {A : Set X} (hA : IsBiAnalyticSet A) : MeasurableSet A :=
  hA.1.measurableSet_of_compl hA.2

/-- **Suslin's theorem** ($\boldsymbol{\Delta}^1_1 = \mathbf{Borel}$): in a Polish space $X$
equipped with its Borel $\sigma$-algebra, a subset $A \subseteq X$ is Borel measurable if and only
if it is bi-analytic. -/
theorem measurableSet_iff_isBiAnalyticSet [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] {A : Set X} :
    MeasurableSet A ↔ IsBiAnalyticSet A :=
  ⟨isBiAnalyticSet_of_measurableSet, IsBiAnalyticSet.measurableSet⟩

/-- Bundled four-way equivalence of Suslin's theorem in a Polish space $X$ equipped with its Borel
$\sigma$-algebra: for any subset $A \subseteq X$, Borel measurability, bi-analyticity, simultaneous
analyticity of $A$ and $X \setminus A$, and Borel separation of $A$ from $X \setminus A$ are
equivalent. -/
theorem suslin_tfae [PolishSpace X] [MeasurableSpace X] [BorelSpace X] (A : Set X) :
    List.TFAE [MeasurableSet A, IsBiAnalyticSet A,
      AnalyticSet A ∧ AnalyticSet Aᶜ, AreBorelSeparated A Aᶜ] := by
  tfae_have 1 → 2 := isBiAnalyticSet_of_measurableSet
  tfae_have 2 → 3 := isBiAnalyticSet_iff.mp
  tfae_have 3 → 4 := fun h ↦ IsBiAnalyticSet.areBorelSeparated_compl (isBiAnalyticSet_iff.mpr h)
  tfae_have 4 → 1 := measurableSet_of_areBorelSeparated_compl
  tfae_finish

variable (X) in
/-- On a Polish space $X$ equipped with its Borel $\sigma$-algebra, the $\sigma$-algebra of
bi-analytic sets coincides with the ambient measurable space. -/
theorem biAnalyticMeasurableSpace_eq [PolishSpace X] [MeasurableSpace X] [BorelSpace X] :
    biAnalyticMeasurableSpace X = ‹MeasurableSpace X› := by
  ext A
  exact measurableSet_iff_isBiAnalyticSet.symm

variable (X) in
/-- On a Polish space $X$, the $\sigma$-algebra of bi-analytic sets coincides with the Borel
$\sigma$-algebra `borel` on $X$. -/
theorem biAnalyticMeasurableSpace_eq_borel [PolishSpace X] :
    biAnalyticMeasurableSpace X = borel X := by
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  exact biAnalyticMeasurableSpace_eq X

end MeasureTheory
end SuslinTheorem

section CoanalyticSpaces
namespace MeasureTheory

open Set Topology Cardinal

private lemma exists_polishSpace_type0_homeomorph (P : Type*) [TopologicalSpace P] [PolishSpace P] :
    ∃ (P₀ : Type) (t₀ : TopologicalSpace P₀), @PolishSpace P₀ t₀ ∧ Nonempty (P ≃ₜ P₀) := by
  rcases isEmpty_or_nonempty P with _ | _
  · let e : Empty ≃ P := (Equiv.equivEmpty P).symm
    let t₀ : TopologicalSpace Empty := TopologicalSpace.induced e inferInstance
    have hpol : @PolishSpace Empty t₀ := e.polishSpace_induced
    let _ : TopologicalSpace Empty := t₀
    exact ⟨Empty, t₀, hpol, ⟨(e.toHomeomorphOfIsInducing ⟨rfl⟩).symm⟩⟩
  · obtain ⟨g, _, hsurj⟩ := PolishSpace.exists_nat_nat_continuous_surjective P
    choose s hs using hsurj
    have hs_inj : Function.Injective s := Function.RightInverse.injective hs
    let P₀ : Type := Set.range s
    let e : P ≃ P₀ := Equiv.ofInjective s hs_inj
    let t₀ : TopologicalSpace P₀ := TopologicalSpace.induced e.symm inferInstance
    have hpol : @PolishSpace P₀ t₀ := e.symm.polishSpace_induced
    let _ : TopologicalSpace P₀ := t₀
    exact ⟨P₀, t₀, hpol, ⟨(e.symm.toHomeomorphOfIsInducing ⟨rfl⟩).symm⟩⟩

/-- A topological space $N$ is a *coanalytic space* ($\boldsymbol{\Pi}^1_1$) if there exist a
Polish space $P$ and a topological embedding $e : N \to P$ whose range is a coanalytic subset of
$P$. Because every Polish space has cardinality at most continuum, $P$ can equivalently be taken in
`Type`. -/
class IsCoanalyticSpace (N : Type*) [TopologicalSpace N] : Prop where
  /-- Existence of a topological embedding into a Polish space in `Type` with coanalytic range. -/
  exists_embedding :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : PolishSpace P)
      (e : N → P), Topology.IsEmbedding e ∧ IsCoanalyticSet (Set.range e)

/-- Characterization of `MeasureTheory.IsCoanalyticSpace` by existence of a topological embedding
into a Polish space in `Type` with coanalytic range. -/
@[simp, grind =]
theorem isCoanalyticSpace_iff {N : Type*} [TopologicalSpace N] :
    IsCoanalyticSpace N ↔
      ∃ (P : Type) (_ : TopologicalSpace P) (_ : PolishSpace P)
        (e : N → P), Topology.IsEmbedding e ∧ IsCoanalyticSet (Set.range e) :=
  ⟨fun h ↦ h.exists_embedding, fun h ↦ ⟨h⟩⟩

/-- A topological space $M$ is a *$\boldsymbol{\Sigma}^1_2$ space* if there exist a coanalytic
topological space $N$ and a continuous surjection $f : N \to M$. Because every coanalytic space
embeds in a Polish space in `Type`, $N$ can equivalently be taken in `Type`. -/
class IsSigma12Space (M : Type*) [TopologicalSpace M] : Prop where
  /-- Existence of a continuous surjection from a coanalytic topological space in `Type`. -/
  exists_surjection :
    ∃ (N : Type) (_ : TopologicalSpace N), IsCoanalyticSpace N ∧
      ∃ f : N → M, Continuous f ∧ Function.Surjective f

/-- Characterization of `MeasureTheory.IsSigma12Space` by existence of a continuous surjection
from a coanalytic topological space in `Type`. -/
@[simp, grind =]
theorem isSigma12Space_iff {M : Type*} [TopologicalSpace M] :
    IsSigma12Space M ↔ ∃ (N : Type) (_ : TopologicalSpace N), IsCoanalyticSpace N ∧
      ∃ f : N → M, Continuous f ∧ Function.Surjective f :=
  ⟨fun h ↦ h.exists_surjection, fun h ↦ ⟨h⟩⟩

/-- If $N_2$ is a coanalytic topological space and $f : N_1 \to N_2$ is a closed embedding, then
$N_1$ is a coanalytic topological space. -/
theorem IsCoanalyticSpace.of_isClosedEmbedding {N₁ N₂ : Type*} [TopologicalSpace N₁]
    [TopologicalSpace N₂] [hN₂ : IsCoanalyticSpace N₂] {f : N₁ → N₂} (hf : IsClosedEmbedding f) :
    IsCoanalyticSpace N₁ := by
  rcases hN₂.exists_embedding with ⟨P, tP, hPol, e, he_emb, hC⟩
  obtain ⟨F, hF_closed, hF_pre⟩ := he_emb.isInducing.isClosed_iff.mp hf.isClosed_range
  refine ⟨P, tP, hPol, e ∘ f, he_emb.comp hf.isEmbedding, ?_⟩
  have h_range : Set.range (e ∘ f) = Set.range e ∩ F := by
    rw [Set.range_comp, ← hF_pre, Set.image_preimage_eq_inter_range, Set.inter_comm]
  rw [h_range]
  let : MeasurableSpace P := borel P
  have : BorelSpace P := ⟨rfl⟩
  exact hC.inter (isCoanalyticSet_of_measurableSet hF_closed.measurableSet)

/-- Every closed subset $F$ of a coanalytic topological space $N$ is a coanalytic topological
space in the subspace topology. -/
theorem _root_.IsClosed.isCoanalyticSpace {N : Type*} [TopologicalSpace N]
    [IsCoanalyticSpace N] {F : Set N} (hF : IsClosed F) :
    IsCoanalyticSpace F :=
  IsCoanalyticSpace.of_isClosedEmbedding hF.isClosedEmbedding_subtypeVal

namespace IsCoanalyticSpace

/-- Every closed subspace $F$ of a coanalytic topological space $N$ is a coanalytic topological
space. -/
instance of_isClosed {N : Type*} [TopologicalSpace N]
    [IsCoanalyticSpace N] {F : Set N} [Fact (IsClosed F)] :
    IsCoanalyticSpace F :=
  of_isClosedEmbedding (Fact.out (p := IsClosed F)).isClosedEmbedding_subtypeVal

/-- Every Polish space $P$ (in any universe) is a coanalytic topological space. -/
instance (priority := 100) of_polishSpace (P : Type*) [TopologicalSpace P]
    [PolishSpace P] : IsCoanalyticSpace P := by
  obtain ⟨P₀, t₀, hpol₀, ⟨h⟩⟩ := exists_polishSpace_type0_homeomorph P
  let _ : TopologicalSpace P₀ := t₀
  refine ⟨⟨P₀, t₀, hpol₀, h, h.isEmbedding, ?_⟩⟩
  rw [h.surjective.range_eq]
  exact isCoanalyticSet_univ

/-- The product $N \times Z$ of a coanalytic topological space $N$ with a Polish space $Z$ (in any
universe) is a coanalytic topological space. -/
instance prod_polishSpace {N Z : Type*} [TopologicalSpace N] [TopologicalSpace Z]
    [hN : IsCoanalyticSpace N] [PolishSpace Z] :
    IsCoanalyticSpace (N × Z) := by
  rcases hN.exists_embedding with ⟨P, tP, hPol, e, he_emb, hC⟩
  obtain ⟨Z₀, tZ₀, hPolZ₀, ⟨hZ⟩⟩ := exists_polishSpace_type0_homeomorph Z
  let _ : TopologicalSpace Z₀ := tZ₀
  refine ⟨⟨P × Z₀, inferInstance, inferInstance, Prod.map e hZ,
    he_emb.prodMap hZ.isEmbedding, ?_⟩⟩
  have h_range : Set.range (Prod.map e hZ) = Prod.fst ⁻¹' Set.range e := by
    ext ⟨p, z₀⟩
    simp only [mem_range, Prod.exists, Prod.map_apply, Prod.mk.injEq, mem_preimage]
    refine ⟨fun ⟨n, _, hn, _⟩ ↦ ⟨n, hn⟩, fun ⟨n, hn⟩ ↦ ⟨n, hZ.symm z₀, hn, hZ.apply_symm_apply z₀⟩⟩
  rw [h_range]
  exact hC.preimage_of_continuous continuous_fst

/-- Every coanalytic topological space $N$ (in any universe) is a $\boldsymbol{\Sigma}^1_2$
topological space. -/
instance (priority := 100) toIsSigma12Space (N : Type*) [TopologicalSpace N]
    [hN : IsCoanalyticSpace N] : IsSigma12Space N := by
  rcases hN.exists_embedding with ⟨P, tP, hPol, e, he_emb, hC⟩
  let _ : TopologicalSpace P := tP
  let N₀ : Type := Set.range e
  let h : N ≃ₜ N₀ := he_emb.toHomeomorph
  have hN₀ : IsCoanalyticSpace N₀ := by
    refine ⟨⟨P, tP, hPol, Subtype.val, IsEmbedding.subtypeVal, ?_⟩⟩
    rw [Subtype.range_val]
    exact hC
  exact ⟨⟨N₀, inferInstance, hN₀, h.symm, h.symm.continuous, h.symm.surjective⟩⟩

end IsCoanalyticSpace

end MeasureTheory
end CoanalyticSpaces

section CoanalyticWitnesses
namespace MeasureTheory

open Set Cardinal

/-- In the product space $\{0, 1\}^{\mathbb{N}^{\mathbb{N}}}$, the full space is not analytic
because by Cantor's diagonal argument no map from $\mathbb{N}^{\mathbb{N}}$ to
$\{0, 1\}^{\mathbb{N}^{\mathbb{N}}}$ is surjective. -/
theorem not_analyticSet_univ_cantor :
    ¬ AnalyticSet (Set.univ : Set ((ℕ → ℕ) → Bool)) := by
  intro h
  have hle : #((ℕ → ℕ) → Bool) ≤ 𝔠 := by
    simpa using h.mk_le_continuum
  have hbaire : #(ℕ → ℕ) = 𝔠 := by
    simp [Cardinal.aleph0_power_aleph0]
  have hgt : 𝔠 < #((ℕ → ℕ) → Bool) := by
    rw [← hbaire]
    simpa [Cardinal.mk_bool] using Cardinal.cantor #(ℕ → ℕ)
  exact not_le_of_gt hgt hle

/-- In the product space $\{0, 1\}^{\mathbb{N}^{\mathbb{N}}}$, the empty subset $\emptyset$ is not
coanalytic. -/
theorem not_isCoanalyticSet_empty_cantor :
    ¬ IsCoanalyticSet (∅ : Set ((ℕ → ℕ) → Bool)) := by
  rw [isCoanalyticSet_iff, compl_empty]
  exact not_analyticSet_univ_cantor

/-- In the product space $\{0, 1\}^{\mathbb{N}^{\mathbb{N}}}$, the full space is not bi-analytic. -/
theorem not_isBiAnalyticSet_univ_cantor :
    ¬ IsBiAnalyticSet (Set.univ : Set ((ℕ → ℕ) → Bool)) :=
  fun h ↦ not_analyticSet_univ_cantor h.1

/-- The compact interval $[0, 1]$ in the Euclidean line $\mathbb{R}$ is coanalytic. -/
theorem isCoanalyticSet_Icc_real : IsCoanalyticSet (Set.Icc (0 : ℝ) 1) :=
  isCoanalyticSet_of_measurableSet isClosed_Icc.measurableSet

/-- The compact interval $[0, 1]$ in the Euclidean line $\mathbb{R}$ is bi-analytic. -/
theorem isBiAnalyticSet_Icc_real : IsBiAnalyticSet (Set.Icc (0 : ℝ) 1) :=
  isBiAnalyticSet_of_measurableSet isClosed_Icc.measurableSet

/-- The disjoint compact intervals $[0, 1]$ and $[2, 3]$ in $\mathbb{R}$ are Borel-separated. -/
theorem areBorelSeparated_Icc_real : AreBorelSeparated (Set.Icc (0 : ℝ) 1) (Set.Icc 2 3) := by
  refine areBorelSeparated_of_analyticSet isClosed_Icc.analyticSet isClosed_Icc.analyticSet ?_
  rw [Set.disjoint_left]
  intro x hx1 hx2
  linarith [hx1.2, hx2.1]

/-- The overlapping compact intervals $[0, 2]$ and $[1, 3]$ in $\mathbb{R}$ are not
Borel-separated. -/
theorem not_areBorelSeparated_Icc_real :
    ¬ AreBorelSeparated (Set.Icc (0 : ℝ) 2) (Set.Icc 1 3) := by
  intro h
  have hmem1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hmem2 : (1 : ℝ) ∈ Set.Icc (1 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  exact Set.disjoint_left.mp h.disjoint hmem1 hmem2

/-- Explicit Borel measurable equivalence between Baire space $\mathbb{N}^{\mathbb{N}}$ and its
square $\mathbb{N}^{\mathbb{N}} \times \mathbb{N}^{\mathbb{N}}$ given by splitting sequences into
even-indexed and odd-indexed coordinates. -/
def baireSquareMeasurableEquiv :
    (ℕ → ℕ) ≃ᵐ ((ℕ → ℕ) × (ℕ → ℕ)) where
  toFun x := (fun n ↦ x (2 * n), fun n ↦ x (2 * n + 1))
  invFun p k := if k % 2 = 0 then p.1 (k / 2) else p.2 (k / 2)
  left_inv x := by
    ext k
    by_cases hk : k % 2 = 0
    · simp only [hk, ↓reduceIte]
      congr 1
      omega
    · simp only [hk, ↓reduceIte]
      congr 1
      omega
  right_inv := fun ⟨y, z⟩ ↦ by
    ext n
    · simp
    · have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
      simp only [hmod, ↓reduceIte]
      congr 1
      omega
  measurable_toFun :=
    (Measurable.of_eval fun n ↦ measurable_pi_apply (2 * n)).prodMk
      (Measurable.of_eval fun n ↦ measurable_pi_apply (2 * n + 1))
  measurable_invFun := by
    refine Measurable.of_eval fun k ↦ ?_
    simp only [Equiv.coe_fn_symm_mk]
    by_cases hk : k % 2 = 0
    · simp only [hk, ↓reduceIte]
      exact (measurable_pi_apply (k / 2)).comp measurable_fst
    · simp only [hk, ↓reduceIte]
      exact (measurable_pi_apply (k / 2)).comp measurable_snd

/-- Forward evaluation of `MeasureTheory.baireSquareMeasurableEquiv`, splitting a sequence into its
even- and odd-indexed coordinates. -/
@[simp, grind =]
lemma baireSquareMeasurableEquiv_apply (x : ℕ → ℕ) :
    baireSquareMeasurableEquiv x = (fun n ↦ x (2 * n), fun n ↦ x (2 * n + 1)) :=
  rfl

/-- Inverse evaluation of `MeasureTheory.baireSquareMeasurableEquiv`, interleaving two sequences
at even and odd indices. -/
@[simp, grind =]
lemma baireSquareMeasurableEquiv_symm_apply (p : (ℕ → ℕ) × (ℕ → ℕ)) (k : ℕ) :
    baireSquareMeasurableEquiv.symm p k =
      if k % 2 = 0 then p.1 (k / 2) else p.2 (k / 2) :=
  rfl

/-- Definitional formula for the underlying function of
`MeasureTheory.baireSquareMeasurableEquiv`. -/
lemma baireSquareMeasurableEquiv_def :
    (baireSquareMeasurableEquiv : (ℕ → ℕ) → ((ℕ → ℕ) × (ℕ → ℕ))) =
      fun x ↦ (fun n ↦ x (2 * n), fun n ↦ x (2 * n + 1)) :=
  rfl

/-- The Euclidean line $\mathbb{R}$ is a coanalytic topological space. -/
theorem isCoanalyticSpace_real : IsCoanalyticSpace ℝ := inferInstance

/-- The Euclidean line $\mathbb{R}$ is a $\boldsymbol{\Sigma}^1_2$ topological space. -/
theorem isSigma12Space_real : IsSigma12Space ℝ := inferInstance

/-- Every $\boldsymbol{\Sigma}^1_2$ topological space $M$ (in any universe) has cardinality at most
continuum $\mathfrak{c}$. -/
theorem IsSigma12Space.mk_le_continuum (M : Type*) [TopologicalSpace M] [hM : IsSigma12Space M] :
    #M ≤ 𝔠 := by
  rcases hM.exists_surjection with ⟨N, tN, hN, f, _, hf_surj⟩
  rcases hN.exists_embedding with ⟨P, tP, hPol, e, he_emb, _⟩
  let _ : TopologicalSpace P := tP
  choose s hs using hf_surj
  have hs_inj : Function.Injective s := Function.RightInverse.injective hs
  have hMN : Cardinal.lift.{0} #M ≤ Cardinal.lift #N :=
    Cardinal.lift_mk_le'.mpr ⟨s, hs_inj⟩
  have hNP : #N ≤ #P := Cardinal.mk_le_of_injective he_emb.injective
  have hP : #P ≤ 𝔠 := by
    simpa using (isClosed_univ (X := P)).analyticSet.mk_le_continuum
  have hle : Cardinal.lift.{0} #M ≤ Cardinal.lift 𝔠 :=
    hMN.trans (Cardinal.lift_le.mpr (hNP.trans hP))
  simpa using hle

/-- Every $\boldsymbol{\Sigma}^1_2$ topological space $M$ in `Type` has cardinality at most
$|\mathcal{P}(\mathbb{N})|$. -/
theorem card_le_set_nat_of_isSigma12Space {M : Type} [TopologicalSpace M]
    (hM : IsSigma12Space M) : #M ≤ #(Set ℕ) := by
  simpa [Cardinal.mk_set, Cardinal.two_power_aleph0] using hM.mk_le_continuum M

/-- The compact Hausdorff Cantor cube $\{0, 1\}^{\mathcal{P}(\mathbb{N})}$ equipped with the
product topology is not a $\boldsymbol{\Sigma}^1_2$ topological space. -/
theorem not_isSigma12Space_pi_set_nat_bool :
    ¬ IsSigma12Space (Set ℕ → Bool) := by
  intro h
  have hle : #(Set ℕ → Bool) ≤ #(Set ℕ) := card_le_set_nat_of_isSigma12Space h
  have hgt : #(Set ℕ) < #(Set ℕ → Bool) := by
    simpa [Cardinal.mk_bool] using Cardinal.cantor #(Set ℕ)
  exact not_le_of_gt hgt hle

/-- The compact Hausdorff Cantor cube $\{0, 1\}^{\mathcal{P}(\mathbb{N})}$ equipped with the
product topology is not a coanalytic topological space. -/
theorem not_isCoanalyticSpace_pi_set_nat_bool :
    ¬ IsCoanalyticSpace (Set ℕ → Bool) :=
  fun hco ↦ not_isSigma12Space_pi_set_nat_bool (hco.toIsSigma12Space _)

/-- The power set $\mathcal{P}(\mathcal{P}(\mathbb{N}))$ equipped with the discrete topology is not
a $\boldsymbol{\Sigma}^1_2$ topological space. -/
theorem not_isSigma12Space_set_set_nat :
    ¬ @IsSigma12Space (Set (Set ℕ)) ⊥ := by
  let : TopologicalSpace (Set (Set ℕ)) := ⊥
  intro h
  have hle : #(Set (Set ℕ)) ≤ #(Set ℕ) := card_le_set_nat_of_isSigma12Space h
  have hgt : #(Set ℕ) < #(Set (Set ℕ)) := by
    rw [Cardinal.mk_set (α := Set ℕ)]
    exact Cardinal.cantor #(Set ℕ)
  exact not_le_of_gt hgt hle

/-- The power set $\mathcal{P}(\mathcal{P}(\mathbb{N}))$ equipped with the discrete topology is not
a coanalytic topological space. -/
theorem not_isCoanalyticSpace_set_set_nat :
    ¬ @IsCoanalyticSpace (Set (Set ℕ)) ⊥ := by
  let : TopologicalSpace (Set (Set ℕ)) := ⊥
  intro hco
  exact not_isSigma12Space_set_set_nat (hco.toIsSigma12Space _)

end MeasureTheory
end CoanalyticWitnesses
