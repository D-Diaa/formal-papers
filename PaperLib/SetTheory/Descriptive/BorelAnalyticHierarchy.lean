module

public import PaperLib.SetTheory.Descriptive.PolishGroupBaire
public import PaperLib.SetTheory.Descriptive.SeparationProperty
public import PaperLib.Topology.Hyperspace.Polish

import PaperLib.SetTheory.Descriptive.UniversalProjective
import TauCeti.MeasureTheory.Constructions.Polish.Analytic
import TauCeti.Topology.Instances.CantorSpace

/-!
# Borel, Analytic, and Projective Hierarchies, Suslin's Theorem, and Polish Groups

This module unifies the classical descriptive set theory of Polish spaces following Kechris
(*Classical Descriptive Set Theory*, GTM 156, Ch. I–II and Ch. IV):

1. **Analytic, coanalytic, and bianalytic pointclasses**: canonical wrappers
   `Descriptive.IsAnalytic`, `Descriptive.IsCoanalytic`, and `Descriptive.IsBianalytic` over
   `MeasureTheory.AnalyticSet` and `MeasureTheory.CoanalyticSet`, their closure properties, and
   their identification with the first projective level $(\mathbf{\Sigma}^1_1, \mathbf{\Pi}^1_1,
   \mathbf{\Delta}^1_1)$.
2. **Transfinite Borel hierarchy strictness**: complements `PolishGroupBaire` with strict
   pointclass inclusions $\mathbf{\Delta}^0_\xi(X) \subsetneq \mathbf{\Sigma}^0_\xi(X)
   \subsetneq \mathbf{\Delta}^0_{\xi + 1}(X)$ and Boolean closure of $\mathbf{\Delta}^0_\xi(X)$.
3. **Analytic set characterizations**: every Borel set is analytic, and on a Polish space $X$
   the four classical descriptions of $\mathbf{\Sigma}^1_1(X)$ are equivalent (continuous image
   of Baire space, projection of closed $F \subseteq X \times \mathbb{N}^{\mathbb{N}}$,
   projection of Borel $B \subseteq X \times Y$ for Polish $Y$, and Suslin kernel of closed sets).
4. **Lusin's First Separation Theorem and Suslin's Theorem**: disjoint analytic sets are
   Borel-separable, `HasSeparationProperty (boldfaceSigmaPointclass X 1)`, and
   $\mathbf{B}(X) = \mathbf{\Delta}^1_1(X)$
   (`Descriptive.measurableSet_iff_isAnalytic_and_isCoanalytic`).
5. **Projective hierarchy strictness**: on every uncountable Polish space $X$,
   $\mathbf{\Sigma}^1_n(X) \neq \mathbf{\Pi}^1_n(X)$ for every $n \ge 1$ and
   $\mathbf{\Delta}^1_1(X) \subsetneq \mathbf{\Sigma}^1_1(X) \subsetneq \mathbf{\Delta}^1_2(X)$.
6. **Baire property and Polish group automatic continuity**: every analytic and coanalytic set
   has the property of Baire, every function between Polish spaces with analytic graph is Borel
   measurable, and every $\mathbf{\Sigma}^1_1$-graph group homomorphism between Polish groups is
   continuous.

All results are proved unconditionally under standard Lean axioms.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Cardinal Ordinal Topology

namespace Descriptive

/-! ### 1. Analytic, coanalytic, and bianalytic pointclasses -/

section AnalyticPointclasses

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A subset $A \subseteq X$ is *analytic* ($\mathbf{\Sigma}^1_1(X)$) if it is an analytic set in
the sense of `MeasureTheory.AnalyticSet` (either empty or the continuous image of Baire space
$\mathbb{N}^{\mathbb{N}}$). -/
@[expose] def IsAnalytic (A : Set X) : Prop :=
  MeasureTheory.AnalyticSet A

/-- A subset $A \subseteq X$ is *coanalytic* ($\mathbf{\Pi}^1_1(X)$) if its complement $A^c$ is
analytic (`MeasureTheory.CoanalyticSet`). -/
@[expose] def IsCoanalytic (A : Set X) : Prop :=
  MeasureTheory.CoanalyticSet A

/-- A subset $A \subseteq X$ is *bianalytic* ($\mathbf{\Delta}^1_1(X)$) if it is both analytic
and coanalytic. -/
@[expose] def IsBianalytic (A : Set X) : Prop :=
  IsAnalytic A ∧ IsCoanalytic A

lemma isAnalytic_def (A : Set X) : IsAnalytic A = MeasureTheory.AnalyticSet A := rfl

lemma isAnalytic_iff {A : Set X} : IsAnalytic A ↔ MeasureTheory.AnalyticSet A := Iff.rfl

lemma isCoanalytic_def (A : Set X) : IsCoanalytic A = MeasureTheory.CoanalyticSet A := rfl

lemma isCoanalytic_iff {A : Set X} : IsCoanalytic A ↔ MeasureTheory.CoanalyticSet A := Iff.rfl

lemma isCoanalytic_iff_isAnalytic_compl {A : Set X} : IsCoanalytic A ↔ IsAnalytic Aᶜ := Iff.rfl

lemma isCoanalytic_compl_iff {A : Set X} : IsCoanalytic Aᶜ ↔ IsAnalytic A := by
  simp [IsCoanalytic, IsAnalytic, MeasureTheory.coanalyticSet_compl_iff]

lemma isBianalytic_def (A : Set X) : IsBianalytic A = (IsAnalytic A ∧ IsCoanalytic A) := rfl

lemma isBianalytic_iff {A : Set X} : IsBianalytic A ↔ IsAnalytic A ∧ IsCoanalytic A := Iff.rfl

lemma IsBianalytic.isAnalytic {A : Set X} (hA : IsBianalytic A) : IsAnalytic A := hA.1

lemma IsBianalytic.isCoanalytic {A : Set X} (hA : IsBianalytic A) : IsCoanalytic A := hA.2

lemma IsBianalytic.compl {A : Set X} (hA : IsBianalytic A) : IsBianalytic Aᶜ :=
  ⟨hA.2, isCoanalytic_compl_iff.mpr hA.1⟩

lemma isBianalytic_compl_iff {A : Set X} : IsBianalytic Aᶜ ↔ IsBianalytic A :=
  ⟨fun h ↦ by simpa using h.compl, IsBianalytic.compl⟩

theorem isProjectiveSigma_one_iff_isAnalytic [PolishSpace X] {A : Set X} :
    IsProjectiveSigma 1 A ↔ IsAnalytic A :=
  isProjectiveSigma_one_iff_analyticSet

theorem isProjectivePi_one_iff_isCoanalytic [PolishSpace X] {A : Set X} :
    IsProjectivePi 1 A ↔ IsCoanalytic A := by
  rw [isProjectivePi_iff, isProjectiveSigma_one_iff_isAnalytic, isCoanalytic_iff_isAnalytic_compl]

theorem isProjectiveDelta_one_iff_isBianalytic [PolishSpace X] {A : Set X} :
    IsProjectiveDelta 1 A ↔ IsBianalytic A := by
  rw [isProjectiveDelta_iff, isProjectiveSigma_one_iff_isAnalytic,
    isProjectivePi_one_iff_isCoanalytic, isBianalytic_iff]

lemma isAnalytic_empty : IsAnalytic (∅ : Set X) := MeasureTheory.analyticSet_empty

lemma isAnalytic_univ [PolishSpace X] : IsAnalytic (Set.univ : Set X) :=
  isClosed_univ.analyticSet

lemma isCoanalytic_univ : IsCoanalytic (Set.univ : Set X) := MeasureTheory.coanalyticSet_univ

lemma isCoanalytic_empty [PolishSpace X] : IsCoanalytic (∅ : Set X) :=
  MeasureTheory.coanalyticSet_empty

theorem IsAnalytic.iUnion {ι : Type*} [Countable ι] {A : ι → Set X}
    (hA : ∀ i, IsAnalytic (A i)) : IsAnalytic (⋃ i, A i) :=
  MeasureTheory.AnalyticSet.iUnion hA

theorem IsAnalytic.union {A B : Set X} (hA : IsAnalytic A) (hB : IsAnalytic B) :
    IsAnalytic (A ∪ B) :=
  MeasureTheory.AnalyticSet.union hA hB

theorem IsAnalytic.iInter {ι : Type*} [Nonempty ι] [Countable ι] [T2Space X] {A : ι → Set X}
    (hA : ∀ i, IsAnalytic (A i)) : IsAnalytic (⋂ i, A i) :=
  MeasureTheory.AnalyticSet.iInter hA

theorem IsAnalytic.inter [T2Space X] {A B : Set X} (hA : IsAnalytic A) (hB : IsAnalytic B) :
    IsAnalytic (A ∩ B) :=
  MeasureTheory.AnalyticSet.inter hA hB

theorem IsAnalytic.image_of_continuous {A : Set X} (hA : IsAnalytic A) {f : X → Y}
    (hf : Continuous f) : IsAnalytic (f '' A) :=
  MeasureTheory.AnalyticSet.image_of_continuous hA hf

theorem IsAnalytic.preimage [PolishSpace X] [T2Space Y] {A : Set Y} (hA : IsAnalytic A)
    {f : X → Y} (hf : Continuous f) : IsAnalytic (f ⁻¹' A) :=
  MeasureTheory.AnalyticSet.preimage hA hf

theorem IsAnalytic.image_fst {A : Set (X × Y)} (hA : IsAnalytic A) :
    IsAnalytic (Prod.fst '' A) :=
  MeasureTheory.AnalyticSet.image_fst hA

theorem IsAnalytic.image_snd {A : Set (X × Y)} (hA : IsAnalytic A) :
    IsAnalytic (Prod.snd '' A) :=
  MeasureTheory.AnalyticSet.image_snd hA

theorem IsAnalytic.prod {A : Set X} {B : Set Y} (hA : IsAnalytic A) (hB : IsAnalytic B) :
    IsAnalytic (A ×ˢ B) :=
  MeasureTheory.AnalyticSet.prod hA hB

theorem IsCoanalytic.iInter {ι : Type*} [Countable ι] {A : ι → Set X}
    (hA : ∀ i, IsCoanalytic (A i)) : IsCoanalytic (⋂ i, A i) :=
  MeasureTheory.CoanalyticSet.iInter hA

theorem IsCoanalytic.inter {A B : Set X} (hA : IsCoanalytic A) (hB : IsCoanalytic B) :
    IsCoanalytic (A ∩ B) :=
  MeasureTheory.CoanalyticSet.inter hA hB

theorem IsCoanalytic.iUnion {ι : Type*} [Nonempty ι] [Countable ι] [T2Space X] {A : ι → Set X}
    (hA : ∀ i, IsCoanalytic (A i)) : IsCoanalytic (⋃ i, A i) :=
  MeasureTheory.CoanalyticSet.iUnion hA

theorem IsCoanalytic.union [T2Space X] {A B : Set X} (hA : IsCoanalytic A) (hB : IsCoanalytic B) :
    IsCoanalytic (A ∪ B) :=
  MeasureTheory.CoanalyticSet.union hA hB

theorem IsCoanalytic.preimage [PolishSpace X] [T2Space Y] {A : Set Y} (hA : IsCoanalytic A)
    {f : X → Y} (hf : Continuous f) : IsCoanalytic (f ⁻¹' A) :=
  MeasureTheory.CoanalyticSet.preimage hf hA

theorem IsAnalytic.of_isClosed [PolishSpace X] {F : Set X} (hF : IsClosed F) : IsAnalytic F :=
  hF.analyticSet

theorem IsAnalytic.of_isOpen [PolishSpace X] {U : Set X} (hU : IsOpen U) : IsAnalytic U :=
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  hU.measurableSet.analyticSet

theorem IsCoanalytic.of_isClosed [PolishSpace X] {F : Set X} (hF : IsClosed F) :
    IsCoanalytic F :=
  hF.coanalyticSet

theorem IsCoanalytic.of_isOpen [PolishSpace X] {U : Set X} (hU : IsOpen U) :
    IsCoanalytic U :=
  hU.coanalyticSet

theorem IsAnalytic.of_measurableSet [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {B : Set X} (hB : MeasurableSet B) : IsAnalytic B :=
  hB.analyticSet

theorem IsCoanalytic.of_measurableSet [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {B : Set X} (hB : MeasurableSet B) : IsCoanalytic B :=
  hB.coanalyticSet

theorem IsBianalytic.of_measurableSet [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {B : Set X} (hB : MeasurableSet B) : IsBianalytic B :=
  ⟨IsAnalytic.of_measurableSet hB, IsCoanalytic.of_measurableSet hB⟩

theorem IsBorelSigma.isAnalytic [PolishSpace X] {ξ : Ordinal.{0}} {A : Set X}
    (hA : IsBorelSigma ξ A) : IsAnalytic A :=
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  IsAnalytic.of_measurableSet hA.measurableSet

theorem IsBorelPi.isAnalytic [PolishSpace X] {ξ : Ordinal.{0}} {A : Set X}
    (hA : IsBorelPi ξ A) : IsAnalytic A :=
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  IsAnalytic.of_measurableSet hA.measurableSet

theorem IsBorelDelta.isBianalytic [PolishSpace X] {ξ : Ordinal.{0}} {A : Set X}
    (hA : IsBorelDelta ξ A) : IsBianalytic A :=
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  IsBianalytic.of_measurableSet hA.measurableSet

end AnalyticPointclasses

/-! ### 2. Additional transfinite Borel hierarchy strictness and closure -/

section BorelHierarchyStrictness

variable {X : Type*} [TopologicalSpace X]

theorem IsBorelDelta.compl {ξ : Ordinal.{0}} {A : Set X} (hA : IsBorelDelta ξ A) :
    IsBorelDelta ξ Aᶜ :=
  TopologicalSpace.IsBorelDelta.compl hA

theorem IsBorelDelta.union [PseudoMetrizableSpace X] {ξ : Ordinal.{0}} {A B : Set X}
    (hA : IsBorelDelta ξ A) (hB : IsBorelDelta ξ B) : IsBorelDelta ξ (A ∪ B) :=
  ⟨hA.1.union hB.1, hA.2.union hB.2⟩

theorem IsBorelDelta.inter [PseudoMetrizableSpace X] {ξ : Ordinal.{0}} {A B : Set X}
    (hA : IsBorelDelta ξ A) (hB : IsBorelDelta ξ B) : IsBorelDelta ξ (A ∩ B) :=
  ⟨hA.1.inter hB.1, hA.2.inter hB.2⟩

theorem IsBorelDelta.sdiff [PseudoMetrizableSpace X] {ξ : Ordinal.{0}} {A B : Set X}
    (hA : IsBorelDelta ξ A) (hB : IsBorelDelta ξ B) : IsBorelDelta ξ (A \ B) :=
  hA.inter hB.compl

/-- On every uncountable Polish space $X$ and countable nonzero ordinal $1 \le \xi < \omega_1$,
$\mathbf{\Sigma}^0_\xi(X) \neq \mathbf{\Pi}^0_\xi(X)$. -/
theorem setOf_isBorelSigma_ne_setOf_isBorelPi_of_polish [PolishSpace X]
    (hunc : ¬ (Set.univ : Set X).Countable) {ξ : Ordinal.{0}}
    (h1 : 1 ≤ ξ) (hω : ξ < Ordinal.omega 1) :
    {A : Set X | IsBorelSigma ξ A} ≠ {A : Set X | IsBorelPi ξ A} := by
  intro heq
  obtain ⟨A, hA_pi, hA_not_sig⟩ := exists_isBorelPi_not_isBorelSigma_of_polish hunc h1 hω
  have hmem : A ∈ {B : Set X | IsBorelSigma ξ B} := by rwa [heq]
  exact hA_not_sig hmem

/-- On every uncountable Polish space $X$ and $1 \le \xi < \omega_1$,
$\mathbf{\Delta}^0_\xi(X) \subsetneq \mathbf{\Sigma}^0_\xi(X)$. -/
theorem setOf_isBorelDelta_ssubset_isBorelSigma_of_polish [PolishSpace X]
    (hunc : ¬ (Set.univ : Set X).Countable) {ξ : Ordinal.{0}}
    (h1 : 1 ≤ ξ) (hω : ξ < Ordinal.omega 1) :
    {A : Set X | IsBorelDelta ξ A} ⊂ {A : Set X | IsBorelSigma ξ A} := by
  refine ssubset_iff_subset_ne.mpr ⟨fun _ h ↦ h.1, fun heq ↦ ?_⟩
  obtain ⟨A, hA_sig, hA_not_pi⟩ := exists_isBorelSigma_not_isBorelPi_of_polish hunc h1 hω
  have hmem : A ∈ {B : Set X | IsBorelDelta ξ B} := by rwa [heq]
  exact hA_not_pi hmem.2

/-- On every uncountable Polish space $X$ and $1 \le \xi < \omega_1$,
$\mathbf{\Sigma}^0_\xi(X) \subsetneq \mathbf{\Delta}^0_{\xi + 1}(X)$. -/
theorem setOf_isBorelSigma_ssubset_isBorelDelta_succ_of_polish [PolishSpace X]
    (hunc : ¬ (Set.univ : Set X).Countable) {ξ : Ordinal.{0}}
    (h1 : 1 ≤ ξ) (hω : ξ < Ordinal.omega 1) :
    {A : Set X | IsBorelSigma ξ A} ⊂ {A : Set X | IsBorelDelta (ξ + 1) A} := by
  refine ssubset_iff_subset_ne.mpr
    ⟨fun _ h ↦ h.isBorelDelta_of_lt h1 (Order.lt_add_one_iff.mpr le_rfl), fun heq ↦ ?_⟩
  obtain ⟨A, hA_pi, hA_not_sig⟩ := exists_isBorelPi_not_isBorelSigma_of_polish hunc h1 hω
  have hmem : A ∈ {B : Set X | IsBorelDelta (ξ + 1) B} :=
    hA_pi.isBorelDelta_of_lt h1 (Order.lt_add_one_iff.mpr le_rfl)
  rw [← heq] at hmem
  exact hA_not_sig hmem

end BorelHierarchyStrictness

/-! ### 3. Equivalent characterizations of analytic sets -/

section AnalyticCharacterizations

variable {X : Type*} [TopologicalSpace X]

private lemma isAnalytic_exists_isClosed_suslinKernel [T2Space X] {A : Set X}
    (hA : IsAnalytic A) :
    ∃ F : List ℕ → Set X, (∀ s : List ℕ, IsClosed (F s)) ∧ A = suslinKernel F := by
  rcases eq_empty_or_nonempty A with rfl | hne
  · refine ⟨fun _ ↦ ∅, fun _ ↦ isClosed_empty, ?_⟩
    ext x
    simp [suslinKernel_def]
  · obtain ⟨γ, _, _, g, hg, rfl⟩ := analyticSet_iff_exists_polishSpace_range.mp hA
    rcases hne with ⟨_, ⟨z₀, rfl⟩⟩
    have : Nonempty γ := ⟨z₀⟩
    obtain ⟨e, he_cont, he_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective γ
    let f : (ℕ → ℕ) → X := g ∘ e
    have hf_cont : Continuous f := hg.comp he_cont
    have hrange : range g = range f := (he_surj.range_comp g).symm
    let F : List ℕ → Set X := fun s ↦ closure (f '' PiNat.wordCylinder s)
    refine ⟨F, fun _ ↦ isClosed_closure, ?_⟩
    rw [hrange]
    ext x
    simp only [mem_range, mem_suslinKernel_iff, F]
    constructor
    · rintro ⟨α, rfl⟩
      refine ⟨α, fun n ↦ subset_closure ⟨α, ?_, rfl⟩⟩
      rw [← PiNat.reverse_res, PiNat.wordCylinder_reverse_res]
      exact PiNat.self_mem_cylinder α n
    · rintro ⟨α, hα⟩
      refine ⟨α, ?_⟩
      by_contra hne_fx
      obtain ⟨U, V, hU, hV, hxU, hfV, hdisj⟩ := t2_separation (Ne.symm hne_fx)
      rcases isOpen_pi_iff.mp (hV.preimage hf_cont) α hfV with ⟨I, u, hu, hIsub⟩
      let n : ℕ := I.sup id + 1
      have hn_sub : PiNat.cylinder α n ⊆ f ⁻¹' V := by
        intro β hβ
        refine hIsub fun i hiI ↦ ?_
        have hi_lt : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hiI)
        rw [PiNat.mem_cylinder_iff.mp hβ i hi_lt]
        exact (hu i hiI).2
      have hword_eq : PiNat.wordCylinder (List.ofFn fun i : Fin n ↦ α i) = PiNat.cylinder α n := by
        rw [← PiNat.reverse_res, PiNat.wordCylinder_reverse_res]
      have hsub_compl : f '' PiNat.wordCylinder (List.ofFn fun i : Fin n ↦ α i) ⊆ Uᶜ := by
        rw [hword_eq]
        rintro _ ⟨β, hβ, rfl⟩
        exact Set.disjoint_right.mp hdisj (hn_sub hβ)
      have hcl_sub : closure (f '' PiNat.wordCylinder (List.ofFn fun i : Fin n ↦ α i)) ⊆ Uᶜ :=
        (isClosed_compl_iff.mpr hU).closure_subset_iff.mpr hsub_compl
      exact hcl_sub (hα n) hxU

private lemma isClosed_suslinKernel_exists_isClosed_fst_image {F : List ℕ → Set X}
    (hF : ∀ s : List ℕ, IsClosed (F s)) :
    ∃ E : Set (X × (ℕ → ℕ)), IsClosed E ∧ suslinKernel F = Prod.fst '' E := by
  let E : Set (X × (ℕ → ℕ)) :=
    ⋂ n : ℕ, {p : X × (ℕ → ℕ) | p.1 ∈ F (List.ofFn fun i : Fin n ↦ p.2 i)}
  refine ⟨E, ?_, ?_⟩
  · refine isClosed_iInter fun n ↦ ?_
    rw [← isOpen_compl_iff]
    have hcompl :
        {p : X × (ℕ → ℕ) | p.1 ∈ F (List.ofFn fun i : Fin n ↦ p.2 i)}ᶜ =
          ⋃ u : Fin n → ℕ, (F (List.ofFn u))ᶜ ×ˢ PiNat.wordCylinder (List.ofFn u) := by
      ext ⟨x, α⟩
      simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, mem_prod]
      constructor
      · intro hx
        refine ⟨fun i : Fin n ↦ α i, hx, ?_⟩
        rw [← PiNat.reverse_res, PiNat.wordCylinder_reverse_res]
        exact PiNat.self_mem_cylinder α n
      · rintro ⟨u, hxu, hαu⟩
        have heq : (List.ofFn fun i : Fin n ↦ α i) = List.ofFn u := by
          refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
          simp only [List.getElem_ofFn]
          have hmem := (PiNat.wordCylinder_eq_iInter (List.ofFn u) ▸ hαu)
          simp only [mem_iInter, mem_preimage, mem_singleton_iff] at hmem
          have hi' : i < (List.ofFn u).length := by simpa using hi₂
          simpa [List.getElem_ofFn] using hmem i hi'
        rwa [heq]
    rw [hcompl]
    exact isOpen_iUnion fun u ↦ (hF (List.ofFn u)).isOpen_compl.prod (PiNat.isOpen_wordCylinder _)
  · ext x
    simp only [mem_suslinKernel_iff, mem_image, Prod.exists, exists_and_right, exists_eq_right,
      E, mem_iInter, mem_ofPred_eq]

/-- Projection of a Borel measurable set in $X \times Y$ for Polish spaces $X, Y$ is analytic. -/
theorem isAnalytic_fst_image_of_measurableSet {Y : Type*} [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {B : Set (X × Y)} (hB : MeasurableSet B) :
    IsAnalytic (Prod.fst '' B) :=
  hB.analyticSet.image_fst

/-- A subset of a Polish space is analytic if and only if it is the projection of a closed subset
of $X \times (\mathbb{N} \to \mathbb{N})$. -/
theorem isAnalytic_iff_exists_isClosed_fst_image [PolishSpace X] {A : Set X} :
    IsAnalytic A ↔ ∃ F : Set (X × (ℕ → ℕ)), IsClosed F ∧ A = Prod.fst '' F := by
  rw [← isProjectiveSigma_one_iff_isAnalytic, isProjectiveSigma_one_iff]

/-- A subset of a Polish space is analytic if and only if it is the Suslin kernel of a Suslin
scheme of closed sets. -/
theorem isAnalytic_iff_exists_isClosed_suslinKernel [PolishSpace X] {A : Set X} :
    IsAnalytic A ↔ ∃ F : List ℕ → Set X, (∀ s : List ℕ, IsClosed (F s)) ∧ A = suslinKernel F := by
  constructor
  · exact isAnalytic_exists_isClosed_suslinKernel
  · rintro ⟨F, hF, rfl⟩
    obtain ⟨E, hE_closed, hE_eq⟩ := isClosed_suslinKernel_exists_isClosed_fst_image hF
    rw [hE_eq]
    exact hE_closed.analyticSet.image_fst

/-- **Equivalent characterizations of analytic sets** on a Polish Borel space $X$:
1. $A$ is analytic (`IsAnalytic A`);
2. $A = \mathrm{proj}_X(F)$ for some closed $F \subseteq X \times (\mathbb{N} \to \mathbb{N})$;
3. $A = \mathrm{proj}_X(B)$ for some Polish Borel space $Y$ and Borel $B \subseteq X \times Y$;
4. $A = \mathcal{A}_s F_s$ (`suslinKernel F`) for a Suslin scheme of closed sets $F_s \subseteq X$.
-/
theorem isAnalytic_tfae [PolishSpace X] [MeasurableSpace X] [BorelSpace X] (A : Set X) :
    List.TFAE [
      IsAnalytic A,
      ∃ F : Set (X × (ℕ → ℕ)), IsClosed F ∧ A = Prod.fst '' F,
      ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : PolishSpace Y)
        (_ : MeasurableSpace Y) (_ : BorelSpace Y) (B : Set (X × Y)),
        MeasurableSet B ∧ A = Prod.fst '' B,
      ∃ F : List ℕ → Set X, (∀ s : List ℕ, IsClosed (F s)) ∧ A = suslinKernel F
    ] := by
  tfae_have 1 → 4 := isAnalytic_exists_isClosed_suslinKernel
  tfae_have 4 → 2 := by
    rintro ⟨F, hF, rfl⟩
    exact isClosed_suslinKernel_exists_isClosed_fst_image hF
  tfae_have 2 → 3 := by
    rintro ⟨F, hF, rfl⟩
    exact ⟨ℕ → ℕ, inferInstance, inferInstance, inferInstance, inferInstance, F, hF.measurableSet,
      rfl⟩
  tfae_have 3 → 1 := by
    rintro ⟨Y, _, _, _, _, B, hB, rfl⟩
    exact isAnalytic_fst_image_of_measurableSet hB
  tfae_finish

end AnalyticCharacterizations

/-! ### 4. Lusin's First Separation Theorem and Suslin's Theorem -/

section LusinAndSuslin

/-- **Lusin's First Separation Theorem**: any two disjoint analytic subsets $A, B$ of a Hausdorff
space $X$ with `OpensMeasurableSpace X` (in particular, any Polish Borel space) are separated by
a Borel measurable set $C$ with $A \subseteq C$ and $\mathrm{Disjoint}\ C\ B$. -/
theorem exists_measurableSet_separating_of_isAnalytic {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {A B : Set X}
    (hA : IsAnalytic A) (hB : IsAnalytic B) (hAB : Disjoint A B) :
    ∃ C : Set X, MeasurableSet C ∧ A ⊆ C ∧ Disjoint C B :=
  MeasureTheory.AnalyticSet.exists_measurableSet_separating hA hB hAB

/-- **Pointclass form of Lusin's First Separation Theorem**: on every Polish space $X$, the
boldface analytic pointclass $\mathbf{\Sigma}^1_1(X)$ has the separation property. -/
theorem hasSeparationProperty_boldfaceSigmaPointclass_one (X : Type*) [TopologicalSpace X]
    [PolishSpace X] :
    HasSeparationProperty (boldfaceSigmaPointclass X 1) := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  rw [hasSeparationProperty_boldfaceSigmaPointclass_iff]
  intro A₁ A₂ hA₁ hA₂ hdisj
  obtain ⟨C, hC_meas, hA₁C, hCA₂⟩ := exists_measurableSet_separating_of_isAnalytic
    (isProjectiveSigma_one_iff_isAnalytic.mp hA₁)
    (isProjectiveSigma_one_iff_isAnalytic.mp hA₂) hdisj
  exact ⟨C, hC_meas.isProjectiveDelta_one, hA₁C, hCA₂.symm.subset_compl_right⟩

/-- **Suslin's Theorem**: in a Polish Borel space $X$, a subset $A \subseteq X$ is Borel measurable
if and only if it is both analytic and coanalytic ($\mathbf{B}(X) = \mathbf{\Delta}^1_1(X)$). -/
theorem measurableSet_iff_isAnalytic_and_isCoanalytic
    {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Set X} :
    MeasurableSet A ↔ Descriptive.IsAnalytic A ∧ Descriptive.IsCoanalytic A :=
  MeasureTheory.measurableSet_iff_analyticSet_and_coanalyticSet

/-- Bianalytic formulation of **Suslin's Theorem**: $\mathbf{B}(X) = \mathbf{\Delta}^1_1(X)$. -/
theorem measurableSet_iff_isBianalytic {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Set X} :
    MeasurableSet A ↔ IsBianalytic A :=
  measurableSet_iff_isAnalytic_and_isCoanalytic

/-- Four-way equivalence for **Suslin's Theorem** on a Polish Borel space $X$. -/
theorem suslin_tfae {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (A : Set X) :
    List.TFAE [
      MeasurableSet A,
      IsBianalytic A,
      IsAnalytic A ∧ IsCoanalytic A,
      IsProjectiveDelta 1 A
    ] := by
  tfae_have 1 ↔ 3 := measurableSet_iff_isAnalytic_and_isCoanalytic
  tfae_have 2 ↔ 3 := isBianalytic_iff
  tfae_have 4 ↔ 2 := isProjectiveDelta_one_iff_isBianalytic
  tfae_finish

end LusinAndSuslin

/-! ### 5. Projective hierarchy strictness on uncountable Polish spaces -/

section ProjectiveStrictness

variable {X : Type*} [TopologicalSpace X] [PolishSpace X]

/-- For every uncountable Polish space $X$ and every projective level $n \ge 1$, there exists a
set in $\mathbf{\Sigma}^1_n(X) \setminus \mathbf{\Pi}^1_n(X)$. -/
theorem exists_isProjectiveSigma_not_isProjectivePi_of_polish_pos
    (hunc : ¬ (Set.univ : Set X).Countable) {n : ℕ} (_hn : 1 ≤ n) :
    ∃ A : Set X, IsProjectiveSigma n A ∧ ¬ IsProjectivePi n A :=
  exists_isProjectiveSigma_not_isProjectivePi_of_polish hunc n

/-- For every uncountable Polish space $X$ and every projective level $n \ge 1$, there exists a
set in $\mathbf{\Pi}^1_n(X) \setminus \mathbf{\Sigma}^1_n(X)$. -/
theorem exists_isProjectivePi_not_isProjectiveSigma_of_polish_pos
    (hunc : ¬ (Set.univ : Set X).Countable) {n : ℕ} (_hn : 1 ≤ n) :
    ∃ A : Set X, IsProjectivePi n A ∧ ¬ IsProjectiveSigma n A :=
  exists_isProjectivePi_not_isProjectiveSigma_of_polish hunc n

/-- On every uncountable Polish Borel space $X$, there exists an analytic set that is not Borel
measurable: $\mathbf{B}(X) \subsetneq \mathbf{\Sigma}^1_1(X)$. -/
theorem exists_isAnalytic_not_measurableSet_of_polish [MeasurableSpace X] [BorelSpace X]
    (hunc : ¬ (Set.univ : Set X).Countable) :
    ∃ A : Set X, IsAnalytic A ∧ ¬ MeasurableSet A := by
  obtain ⟨A, hA_sig, hA_not_pi⟩ := exists_isProjectiveSigma_not_isProjectivePi_of_polish hunc 1
  refine ⟨A, isProjectiveSigma_one_iff_isAnalytic.mp hA_sig, fun hmeas ↦ ?_⟩
  exact hA_not_pi (isProjectivePi_one_iff_isCoanalytic.mpr (IsCoanalytic.of_measurableSet hmeas))

/-- On every uncountable Polish space $X$,
$\mathbf{\Delta}^1_1(X) \subsetneq \mathbf{\Sigma}^1_1(X)$. -/
theorem setOf_isProjectiveDelta_one_ssubset_sigma_one_of_polish
    (hunc : ¬ (Set.univ : Set X).Countable) :
    {A : Set X | IsProjectiveDelta 1 A} ⊂ {A : Set X | IsProjectiveSigma 1 A} := by
  refine ssubset_iff_subset_ne.mpr ⟨fun _ h ↦ h.1, fun heq ↦ ?_⟩
  obtain ⟨A, hA_sig, hA_not_pi⟩ := exists_isProjectiveSigma_not_isProjectivePi_of_polish hunc 1
  have hmem : A ∈ {B : Set X | IsProjectiveDelta 1 B} := by rwa [heq]
  exact hA_not_pi hmem.2

/-- On every uncountable Polish space $X$,
$\mathbf{\Sigma}^1_1(X) \subsetneq \mathbf{\Delta}^1_2(X)$. -/
theorem setOf_isProjectiveSigma_one_ssubset_delta_two_of_polish
    (hunc : ¬ (Set.univ : Set X).Countable) :
    {A : Set X | IsProjectiveSigma 1 A} ⊂ {A : Set X | IsProjectiveDelta 2 A} := by
  refine ssubset_iff_subset_ne.mpr
    ⟨fun _ h ↦ h.isProjectiveDelta_succ le_rfl, fun heq ↦ ?_⟩
  obtain ⟨A, hA_pi, hA_not_sig⟩ := exists_isProjectivePi_not_isProjectiveSigma_of_polish hunc 1
  have hmem : A ∈ {B : Set X | IsProjectiveDelta 2 B} := hA_pi.isProjectiveDelta_succ le_rfl
  rw [← heq] at hmem
  exact hA_not_sig hmem

/-- Strict inclusion chain $\mathbf{\Delta}^1_1(X) \subsetneq \mathbf{\Sigma}^1_1(X)
\subsetneq \mathbf{\Delta}^1_2(X)$ on every uncountable Polish space $X$. -/
theorem projective_strict_chain_of_polish (hunc : ¬ (Set.univ : Set X).Countable) :
    {A : Set X | IsProjectiveDelta 1 A} ⊂ {A : Set X | IsProjectiveSigma 1 A} ∧
      {A : Set X | IsProjectiveSigma 1 A} ⊂ {A : Set X | IsProjectiveDelta 2 A} :=
  ⟨setOf_isProjectiveDelta_one_ssubset_sigma_one_of_polish hunc,
    setOf_isProjectiveSigma_one_ssubset_delta_two_of_polish hunc⟩

end ProjectiveStrictness

/-! ### 6. Baire property of analytic sets and $\mathbf{\Sigma}^1_1$-graph automatic continuity -/

section BairePropertyAndPolishGroups

/-- Every analytic subset of a Hausdorff space (in particular, every Polish space) has the
property of Baire (Lusin–Sierpiński / Nikodym–Marczewski). -/
theorem IsAnalytic.baireMeasurableSet {X : Type*} [TopologicalSpace X] [T2Space X]
    {A : Set X} (hA : IsAnalytic A) : BaireMeasurableSet A :=
  MeasureTheory.AnalyticSet.baireMeasurableSet hA

/-- Every coanalytic subset of a Hausdorff space (in particular, every Polish space) has the
property of Baire. -/
theorem IsCoanalytic.baireMeasurableSet {X : Type*} [TopologicalSpace X] [T2Space X]
    {A : Set X} (hA : IsCoanalytic A) : BaireMeasurableSet A := by
  have hcompl : BaireMeasurableSet Aᶜᶜ :=
    MeasureTheory.AnalyticSet.baireMeasurableSet_compl hA
  simpa using hcompl

/-- Open-set symmetric-difference form of the Baire property for analytic sets. -/
theorem IsAnalytic.exists_isOpen_isMeagre_symmDiff {X : Type*} [TopologicalSpace X] [T2Space X]
    {A : Set X} (hA : IsAnalytic A) :
    ∃ U : Set X, IsOpen U ∧ IsMeagre (symmDiff A U) :=
  MeasureTheory.AnalyticSet.exists_isOpen_isMeagre_symmDiff hA

/-- Open-set symmetric-difference form of the Baire property for coanalytic sets. -/
theorem IsCoanalytic.exists_isOpen_isMeagre_symmDiff {X : Type*} [TopologicalSpace X] [T2Space X]
    {A : Set X} (hA : IsCoanalytic A) :
    ∃ U : Set X, IsOpen U ∧ IsMeagre (symmDiff A U) :=
  baireMeasurableSet_iff_exists_isOpen_isMeagre_symmDiff.mp hA.baireMeasurableSet

/-- **Suslin's graph theorem**: every function $f : X \to Y$ between Polish Borel spaces whose
graph $\{(x, y) \mid f(x) = y\}$ is analytic is Borel measurable. -/
theorem measurable_of_isAnalytic_graph {X Y : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : X → Y}
    (hf : IsAnalytic {p : X × Y | f p.1 = p.2}) :
    Measurable f := by
  intro B hB
  have hpre : ∀ S : Set Y, MeasurableSet S → IsAnalytic (f ⁻¹' S) := by
    intro S hS
    have heq : f ⁻¹' S = Prod.fst '' ({p : X × Y | f p.1 = p.2} ∩ (Set.univ ×ˢ S)) := by
      ext x
      simp only [mem_preimage, mem_image, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_univ,
        true_and, Prod.exists]
      exact ⟨fun hx ↦ ⟨x, f x, ⟨rfl, hx⟩, rfl⟩, fun ⟨_, _, ⟨hy, hyS⟩, hxx⟩ ↦ by rwa [← hxx, hy]⟩
    rw [heq]
    exact (hf.inter (isAnalytic_univ.prod (IsAnalytic.of_measurableSet hS))).image_fst
  refine measurableSet_iff_isAnalytic_and_isCoanalytic.mpr ⟨hpre B hB, ?_⟩
  rw [isCoanalytic_iff_isAnalytic_compl, ← Set.preimage_compl]
  exact hpre Bᶜ hB.compl

/-- **Automatic continuity of $\mathbf{\Sigma}^1_1$-graph homomorphisms between Polish groups**:
every group homomorphism $f : G \to* H$ between Polish groups whose graph is analytic is
continuous. -/
@[to_additive /-- **Automatic continuity of $\mathbf{\Sigma}^1_1$-graph additive homomorphisms
between Polish additive groups**: every additive group homomorphism $f : G \to+ H$ between Polish
additive groups whose graph is analytic is continuous. -/]
theorem continuous_of_isAnalytic_graph_monoidHom {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PolishSpace G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [PolishSpace H] (f : G →* H)
    (hf : IsAnalytic {p : G × H | f p.1 = p.2}) :
    Continuous f := by
  refine continuous_of_baireMeasurable_monoidHom f fun U hU ↦ ?_
  have heq : f ⁻¹' U = Prod.fst '' ({p : G × H | f p.1 = p.2} ∩ (Set.univ ×ˢ U)) := by
    ext g
    simp only [mem_preimage, mem_image, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_univ,
      true_and, Prod.exists]
    exact ⟨fun hg ↦ ⟨g, f g, ⟨rfl, hg⟩, rfl⟩, fun ⟨_, _, ⟨hh, hhU⟩, hgg⟩ ↦ by rwa [← hgg, hh]⟩
  rw [heq]
  exact ((hf.inter (isAnalytic_univ.prod (IsAnalytic.of_isOpen hU))).image_fst).baireMeasurableSet

/-- Projective $\mathbf{\Sigma}^1_1$ formulation of automatic continuity for homomorphisms
between Polish groups. -/
@[to_additive /-- Projective $\mathbf{\Sigma}^1_1$ formulation of automatic continuity for
additive homomorphisms between Polish additive groups. -/]
theorem continuous_of_isProjectiveSigma_one_graph_monoidHom {G H : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [PolishSpace H] (f : G →* H)
    (hf : IsProjectiveSigma 1 {p : G × H | f p.1 = p.2}) :
    Continuous f :=
  continuous_of_isAnalytic_graph_monoidHom f (isProjectiveSigma_one_iff_isAnalytic.mp hf)

end BairePropertyAndPolishGroups

/-! ### 7. Classical examples on $\mathbb{R}$, $\mathbb{N} \to \mathbb{N}$, and
$\mathbb{N} \to \mathrm{Bool}$ -/

section ClassicalWitnesses

private lemma not_countable_univ_cantor : ¬ (Set.univ : Set (ℕ → Bool)).Countable := by
  intro h
  have : Countable (ℕ → Bool) := Set.countable_univ_iff.mp h
  have hle : #(ℕ → Bool) ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have hlt : ℵ₀ < #(ℕ → Bool) := by
    rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat]
    simp only [Cardinal.lift_id, Cardinal.two_power_aleph0]
    exact Cardinal.aleph0_lt_continuum
  exact not_lt_of_ge hle hlt

private lemma not_countable_univ_baire : ¬ (Set.univ : Set (ℕ → ℕ)).Countable := by
  intro h
  have : Countable (ℕ → ℕ) := Set.countable_univ_iff.mp h
  have hle : #(ℕ → ℕ) ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have hlt : ℵ₀ < #(ℕ → ℕ) := by
    rw [Cardinal.mk_arrow, Cardinal.mk_nat]
    simp only [Cardinal.lift_id, Cardinal.aleph0_power_aleph0]
    exact Cardinal.aleph0_lt_continuum
  exact not_lt_of_ge hle hlt

/-- There exists a non-Borel analytic subset of $\mathbb{R}$. -/
theorem exists_isAnalytic_not_measurableSet_real :
    ∃ A : Set ℝ, IsAnalytic A ∧ ¬ MeasurableSet A :=
  exists_isAnalytic_not_measurableSet_of_polish Cardinal.not_countable_real

/-- For every $n \ge 1$,
$\mathbf{\Sigma}^1_n(\mathbb{R}) \neq \mathbf{\Pi}^1_n(\mathbb{R})$. -/
theorem exists_isProjectiveSigma_not_isProjectivePi_real {n : ℕ} (hn : 1 ≤ n) :
    ∃ A : Set ℝ, IsProjectiveSigma n A ∧ ¬ IsProjectivePi n A :=
  exists_isProjectiveSigma_not_isProjectivePi_of_polish_pos Cardinal.not_countable_real hn

/-- The closed unit interval $[0, 1] \subseteq \mathbb{R}$ is bianalytic, and $[0, 1]$ and
$[2, 3]$ are separated by a Borel measurable set. -/
theorem isBianalytic_Icc_real_and_separated :
    IsBianalytic (Set.Icc (0 : ℝ) 1) ∧
      ∃ C : Set ℝ, MeasurableSet C ∧ Set.Icc (0 : ℝ) 1 ⊆ C ∧ Disjoint C (Set.Icc (2 : ℝ) 3) := by
  refine ⟨IsBianalytic.of_measurableSet measurableSet_Icc, ?_⟩
  refine exists_measurableSet_separating_of_isAnalytic
    (IsAnalytic.of_measurableSet measurableSet_Icc)
    (IsAnalytic.of_measurableSet measurableSet_Icc) ?_
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  linarith [hx₁.2, hx₂.1]

/-- There exists a non-Borel analytic subset of Baire space $\mathbb{N} \to \mathbb{N}$. -/
theorem exists_isAnalytic_not_measurableSet_baire :
    ∃ A : Set (ℕ → ℕ), IsAnalytic A ∧ ¬ MeasurableSet A :=
  exists_isAnalytic_not_measurableSet_of_polish not_countable_univ_baire

/-- For every countable nonzero ordinal $1 \le \xi < \omega_1$,
$\mathbf{\Pi}^0_\xi(\mathbb{N} \to \mathbb{N}) \neq
\mathbf{\Sigma}^0_\xi(\mathbb{N} \to \mathbb{N})$. -/
theorem exists_isBorelPi_not_isBorelSigma_baire {ξ : Ordinal.{0}} (h1 : 1 ≤ ξ)
    (hω : ξ < Ordinal.omega 1) :
    ∃ A : Set (ℕ → ℕ), IsBorelPi ξ A ∧ ¬ IsBorelSigma ξ A :=
  exists_isBorelPi_not_isBorelSigma_of_polish not_countable_univ_baire h1 hω

/-- There exists a non-Borel analytic subset of Cantor space $\mathbb{N} \to \mathrm{Bool}$. -/
theorem exists_isAnalytic_not_measurableSet_cantor :
    ∃ A : Set (ℕ → Bool), IsAnalytic A ∧ ¬ MeasurableSet A := by
  have : PolishSpace (ℕ → Bool) := ⟨⟩
  exact exists_isAnalytic_not_measurableSet_of_polish not_countable_univ_cantor

/-- For every $n \ge 1$,
$\mathbf{\Sigma}^1_n(\mathbb{N} \to \mathrm{Bool}) \neq
\mathbf{\Pi}^1_n(\mathbb{N} \to \mathrm{Bool})$. -/
theorem exists_isProjectiveSigma_not_isProjectivePi_cantor {n : ℕ} (hn : 1 ≤ n) :
    ∃ A : Set (ℕ → Bool), IsProjectiveSigma n A ∧ ¬ IsProjectivePi n A := by
  have : PolishSpace (ℕ → Bool) := ⟨⟩
  exact exists_isProjectiveSigma_not_isProjectivePi_of_polish_pos not_countable_univ_cantor hn

/-- The first-coordinate clopen cylinder $\{y \mid y(0) = \mathrm{true}\}$ in Cantor space
$\mathbb{N} \to \mathrm{Bool}$ lies in $\mathbf{\Delta}^0_1(\mathbb{N} \to \mathrm{Bool})$
and is bianalytic. -/
theorem isBorelDelta_one_and_isBianalytic_cantor_cylinder :
    let C : Set (ℕ → Bool) := {y | y 0 = true}
    IsBorelDelta 1 C ∧ IsBianalytic C := by
  have : PolishSpace (ℕ → Bool) := ⟨⟩
  have hcl : IsClopen ({y : ℕ → Bool | y 0 = true}) := by
    have heq : ({y : ℕ → Bool | y 0 = true}) = (fun y : ℕ → Bool ↦ y 0) ⁻¹' {true} := rfl
    rw [heq]
    exact ⟨(isClosed_discrete ({true} : Set Bool)).preimage (continuous_apply (0 : ℕ)),
      (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply (0 : ℕ))⟩
  have hδ : IsBorelDelta 1 ({y : ℕ → Bool | y 0 = true}) := isBorelDelta_one_iff.mpr hcl
  exact ⟨hδ, hδ.isBianalytic⟩

end ClassicalWitnesses

end Descriptive
