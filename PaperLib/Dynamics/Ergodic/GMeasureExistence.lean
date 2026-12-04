module

public import PaperLib.Dynamics.Ergodic.GMeasure
import PaperLib.Probability.StatisticalMechanics.GibbsExistence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Existence and Finite-Window Conditioning for `g`-Measures

This module establishes two foundational theorems for `g`-chains and `g`-measures on two-sided
full shifts `ℤ → S`:

* `ProbabilityTheory.IsGChain.condExp_singleton_Iic_diff`: exact finite-window conditional
  probability formula at a site `n ≤ m` given `Set.Iic m \ {n}` for any strictly positive
  `g`-chain.
* `ProbabilityTheory.exists_isGMeasure_of_continuous`: Keane's existence theorem (1972) asserting
  that every continuous `g`-function on a finite discrete nonempty alphabet admits at least one
  shift-invariant `g`-measure.
* `ProbabilityTheory.exists_nontrivial_isGMeasure_bernoulli_witness`,
  `ProbabilityTheory.exists_nontrivial_nonpositive_gFunction_nonunique_witness`: concrete
  nontrivial witnesses on `ℤ → Bool` illustrating Bernoulli `g`-measures and non-uniqueness when
  strict positivity fails.
-/

public section

open MeasureTheory hiding cylinder
open SymbolicDynamics.FullShift Set Filter Topology
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Elementary configuration-space and integration helpers -/

section Helpers

private lemma measurable_shift_int {S : Type*} [MeasurableSpace S] (k : ℤ) :
    Measurable (shift k : (ℤ → S) → (ℤ → S)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (k + i)

private lemma continuous_shift_int {S : Type*} [TopologicalSpace S] (k : ℤ) :
    Continuous (shift k : (ℤ → S) → (ℤ → S)) :=
  continuous_pi fun i ↦ continuous_apply (k + i)

private lemma continuous_updateCoord_left {S : Type*} [TopologicalSpace S] (k : ℤ) (s : S) :
    Continuous (fun x : ℤ → S ↦ updateCoord x k s) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i = k
  · subst hi; simpa [updateCoord_same] using continuous_const
  · simpa [updateCoord_of_ne hi] using continuous_apply i

private lemma shift_updateCoord_eq {S : Type*} (k : ℤ) (x : ℤ → S) (s : S) :
    shift k (updateCoord x k s) = updateCoord (shift k x) 0 s := by
  ext i
  by_cases hi : i = 0
  · subst hi; simp [SymbolicDynamics.FullShift.shift_apply, updateCoord_same]
  · have hki : k + i ≠ k := by omega
    simp [SymbolicDynamics.FullShift.shift_apply, updateCoord_of_ne hki, updateCoord_of_ne hi]

private lemma shift_updateCoord_shift {S : Type*} (j k : ℤ) (x : ℤ → S) (s : S) :
    shift k (updateCoord (shift j x) k s) = shift (j + k) (updateCoord x (j + k) s) := by
  ext i
  by_cases hi : i = 0
  · subst hi; simp [SymbolicDynamics.FullShift.shift_apply, updateCoord_same]
  · have hki : k + i ≠ k := by omega
    have hjki : j + k + i ≠ j + k := by omega
    rw [SymbolicDynamics.FullShift.shift_apply, SymbolicDynamics.FullShift.shift_apply,
      updateCoord_of_ne hki, SymbolicDynamics.FullShift.shift_apply, ← add_assoc,
      updateCoord_of_ne hjki]

private lemma eq_of_measurable_cylinderEvents {S : Type*} [MeasurableSpace S] {Δ : Set ℤ}
    {φ : (ℤ → S) → ℝ} (hφ : Measurable[cylinderEvents Δ] φ) {x y : ℤ → S}
    (hxy : configAgreeOn Δ x y) : φ x = φ y := by
  let mxy : MeasurableSpace (ℤ → S) :=
    { MeasurableSet' A := x ∈ A ↔ y ∈ A
      measurableSet_empty := Iff.rfl
      measurableSet_compl _ h := not_congr h
      measurableSet_iUnion f hf := by simp only [mem_iUnion]; exact exists_congr hf }
  have hle : cylinderEvents (X := fun _ : ℤ ↦ S) Δ ≤ mxy := by
    refine iSup₂_le fun i hi A hA ↦ ?_
    rcases hA with ⟨B, -, rfl⟩
    change x ∈ (fun z : ℤ → S ↦ z i) ⁻¹' B ↔ y ∈ (fun z : ℤ → S ↦ z i) ⁻¹' B
    simp only [mem_preimage, configAgreeOn_iff.mp hxy i hi]
  exact (hle _ (hφ (measurableSet_singleton (φ y)))).mpr rfl

private lemma measurableSet_cylinder_of_subset {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {F : Finset ℤ} {Δ : Set ℤ} (hF : (F : Set ℤ) ⊆ Δ) (z : ℤ → S) :
    MeasurableSet[cylinderEvents Δ] (cylinder F z) := by
  have hEq : cylinder F z = ⋂ i ∈ F, (fun x : ℤ → S ↦ x i) ⁻¹' {z i} := by
    ext x; simp [SymbolicDynamics.FullShift.mem_cylinder]
  rw [hEq]
  exact Finset.measurableSet_biInter F fun i hi ↦
    measurable_cylinderEvent_apply (hF hi) (measurableSet_singleton (z i))

private lemma measurableSet_cylinder {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (F : Finset ℤ) (z : ℤ → S) : MeasurableSet (cylinder F z) :=
  cylinderEvents_le_pi _ (measurableSet_cylinder_of_subset (Set.subset_univ _) z)

private lemma measurable_indicator_one {α : Type*} [MeasurableSpace α] {A : Set α}
    (hA : MeasurableSet A) : Measurable (A.indicator (1 : α → ℝ)) :=
  measurable_const.indicator hA

private lemma integrable_of_measurable_of_bdd {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Measurable f) (hbdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) : Integrable f μ := by
  obtain ⟨M, hM⟩ := hbdd
  exact Integrable.of_bound hf.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)

private lemma bdd_mul_indicator_one {α : Type*} {φ : α → ℝ} {M : ℝ} (hM : ∀ x, |φ x| ≤ M)
    (A : Set α) : ∃ M' : ℝ, ∀ x, |φ x * A.indicator (1 : α → ℝ) x| ≤ M' :=
  ⟨max M 0, fun x ↦ by
    by_cases hx : x ∈ A
    · simp only [hx, indicator_of_mem, Pi.one_apply, mul_one]
      exact (hM x).trans (le_max_left _ _)
    · simp [hx]⟩

private lemma bdd_mul_unit {α : Type*} {φ ψ : α → ℝ} {M : ℝ} (hM : ∀ x, |φ x| ≤ M)
    (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∀ x, ψ x ≤ 1) : ∃ M' : ℝ, ∀ x, |φ x * ψ x| ≤ M' :=
  ⟨max M 0, fun x ↦ by
    rw [abs_mul, abs_of_nonneg (hψ0 x)]
    calc |φ x| * ψ x ≤ max M 0 * 1 :=
          mul_le_mul ((hM x).trans (le_max_left _ _)) (hψ1 x) (hψ0 x) (le_max_right _ _)
      _ = max M 0 := mul_one _⟩

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (A : Set α) : (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => rw [Finset.sum_insert hj, add_apply, ih, Finset.sum_insert hj]

private lemma lintegral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      rw [lintegral_add_left (hf j (Finset.mem_insert_self j s)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact (hf j (Finset.mem_insert_self j s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      rw [integral_add (hf j (Finset.mem_insert_self j s))
          (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_finset_sum_measure' {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) {f : α → ℝ} (hf : ∀ i ∈ s, Integrable f (ν i)) :
    Integrable f (∑ i ∈ s, ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact (hf j (Finset.mem_insert_self j s)).add_measure
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure' {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) {f : α → ℝ} (hf : ∀ i ∈ s, Integrable f (ν i)) :
    ∫ x, f x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫ x, f x ∂(ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj,
        integral_add_measure (hf j (Finset.mem_insert_self j s))
          (integrable_finset_sum_measure' s ν fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma continuous_indicator_one_of_isClopen {α : Type*} [TopologicalSpace α]
    {A : Set α} (hA : IsClopen A) : Continuous (A.indicator (1 : α → ℝ)) := by
  classical
  rw [continuous_def]
  intro U _
  have hpre : A.indicator (1 : α → ℝ) ⁻¹' U =
      (if (1 : ℝ) ∈ U then A else ∅) ∪ (if (0 : ℝ) ∈ U then Aᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ A <;> by_cases h1 : (1 : ℝ) ∈ U <;> by_cases h0 : (0 : ℝ) ∈ U <;>
      simp [hx, h1, h0]
  rw [hpre]
  have h1o : IsOpen (if (1 : ℝ) ∈ U then A else ∅) := by split_ifs; exacts [hA.isOpen, isOpen_empty]
  have h0o : IsOpen (if (0 : ℝ) ∈ U then Aᶜ else ∅) := by
    split_ifs; exacts [hA.isClosed.isOpen_compl, isOpen_empty]
  exact h1o.union h0o

private lemma prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      rw [Finset.prod_insert hj]
      have h1 : f j ≤ 1 := hf1 j (Finset.mem_insert_self j s)
      have h2 : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
      have h3 : ∏ i ∈ s, f i ≤ 1 := ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi))
      nlinarith [hf0 j (Finset.mem_insert_self j s)]

private lemma isProbabilityMeasure_map_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private def finsetPiFamily (S : Type*) (Δ : Set ℤ) : Set (Set (ℤ → S)) :=
  {A | ∃ (F : Finset ℤ) (t : ℤ → Set S), (F : Set ℤ) ⊆ Δ ∧ A = (F : Set ℤ).pi t}

private lemma isPiSystem_finsetPiFamily (S : Type*) (Δ : Set ℤ) :
    IsPiSystem (finsetPiFamily S Δ) := by
  classical
  rintro A ⟨F₁, t₁, hF₁, rfl⟩ B ⟨F₂, t₂, hF₂, rfl⟩ _
  refine ⟨F₁ ∪ F₂, fun i ↦ (if i ∈ F₁ then t₁ i else Set.univ) ∩
    (if i ∈ F₂ then t₂ i else Set.univ), ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact hF₁ hi
    · exact hF₂ hi
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩ i (hi | hi)
      · by_cases hi2 : i ∈ F₂ <;> simp [hi, hi2, h1 i hi, h2]
      · by_cases hi1 : i ∈ F₁ <;> simp [hi1, hi, h1, h2 i hi]
    · intro h
      exact ⟨fun i hi ↦ by simpa [hi] using (h i (Or.inl hi)).1,
        fun i hi ↦ by simpa [hi] using (h i (Or.inr hi)).2⟩

private lemma cylinderEvents_eq_generateFrom_finsetPi {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (Δ : Set ℤ) :
    cylinderEvents (X := fun _ : ℤ ↦ S) Δ = MeasurableSpace.generateFrom (finsetPiFamily S Δ) := by
  apply le_antisymm
  · refine iSup₂_le fun i hi A hA ↦ ?_
    rcases hA with ⟨B, -, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom ⟨{i}, fun _ ↦ B, ?_, ?_⟩
    · intro j hj; simpa [Finset.mem_singleton.mp hj] using hi
    · ext x; simp
  · refine MeasurableSpace.generateFrom_le ?_
    rintro A ⟨F, t, hF, rfl⟩
    have hEq : (F : Set ℤ).pi t = ⋂ i ∈ F, (fun x : ℤ → S ↦ x i) ⁻¹' (t i) := by ext x; simp
    rw [hEq]
    exact Finset.measurableSet_biInter F fun i hi ↦
      measurable_cylinderEvent_apply (hF hi) (Set.toFinite (t i)).measurableSet

private lemma setIntegral_eq_of_finsetPi {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {μ : Measure (ℤ → S)} {Δ : Set ℤ} {f₁ f₂ : (ℤ → S) → ℝ}
    (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ)
    (hbase : ∀ (F : Finset ℤ) (t : ℤ → Set S), (F : Set ℤ) ⊆ Δ →
      ∫ x in (F : Set ℤ).pi t, f₁ x ∂μ = ∫ x in (F : Set ℤ).pi t, f₂ x ∂μ)
    {A : Set (ℤ → S)} (hA : MeasurableSet[cylinderEvents Δ] A) :
    ∫ x in A, f₁ x ∂μ = ∫ x in A, f₂ x ∂μ := by
  have huniv : ∫ x, f₁ x ∂μ = ∫ x, f₂ x ∂μ := by
    simpa using hbase ∅ (fun _ ↦ Set.univ) (by simp)
  refine MeasurableSpace.induction_on_inter
    (C := fun B _ ↦ ∫ x in B, f₁ x ∂μ = ∫ x in B, f₂ x ∂μ)
    (cylinderEvents_eq_generateFrom_finsetPi (S := S) Δ)
    (isPiSystem_finsetPiFamily S Δ) (by simp) ?_ ?_ ?_ A hA
  · rintro _ ⟨F, t, hF, rfl⟩; exact hbase F t hF
  · intro B hB ih
    have hB_all : MeasurableSet B := cylinderEvents_le_pi B hB
    have h1 := integral_add_compl hB_all hf₁
    have h2 := integral_add_compl hB_all hf₂
    linarith
  · intro B hdisj hBm ih
    have hBm_all : ∀ n, MeasurableSet (B n) := fun n ↦ cylinderEvents_le_pi _ (hBm n)
    rw [integral_iUnion hBm_all hdisj hf₁.integrableOn,
      integral_iUnion hBm_all hdisj hf₂.integrableOn]
    exact tsum_congr ih

private lemma measurable_shift_updateCoord_Iic_diff {S : Type*} [Fintype S] [MeasurableSpace S]
    {g : (ℤ → S) → ℝ} (hg : IsGFunction g) {n m i : ℤ} (him : i ≤ m) (t : S) :
    Measurable[cylinderEvents (Set.Iic m \ {n})] (fun x ↦ g (shift i (updateCoord x n t))) := by
  refine (isGFunction_iff.mp hg).1.comp ?_
  rw [measurable_cylinderEvents_iff]
  intro j hj
  by_cases hijn : i + j = n
  · have hconst : (fun x : ℤ → S ↦ shift i (updateCoord x n t) j) = fun _ ↦ t := by
      ext x; simp [SymbolicDynamics.FullShift.shift_apply, hijn, updateCoord_same]
    rw [hconst]; exact measurable_const
  · have hmem : i + j ∈ Set.Iic m \ {n} :=
      ⟨by have : j ≤ 0 := hj; change i + j ≤ m; omega, hijn⟩
    have heval : (fun x : ℤ → S ↦ shift i (updateCoord x n t) j) = fun x ↦ x (i + j) := by
      ext x; simp [SymbolicDynamics.FullShift.shift_apply, updateCoord_of_ne hijn]
    rw [heval]; exact measurable_cylinderEvent_apply hmem

private lemma measurable_shift_spliceConfig_Icc {S : Type*} [Fintype S] [MeasurableSpace S]
    {g : (ℤ → S) → ℝ} (hg : IsGFunction g) {n m i : ℤ} (him : i ≤ m) (z : ℤ → S) :
    Measurable[cylinderEvents (Set.Iic (n - 1))]
      (fun x ↦ g (shift i (spliceConfig (Finset.Icc n m) z x))) := by
  refine (isGFunction_iff.mp hg).1.comp ?_
  rw [measurable_cylinderEvents_iff]
  intro j hj
  by_cases hij : i + j ∈ Finset.Icc n m
  · have hconst : (fun x : ℤ → S ↦ shift i (spliceConfig (Finset.Icc n m) z x) j) =
        fun _ ↦ z (i + j) := by
      ext x; simp [SymbolicDynamics.FullShift.shift_apply, spliceConfig_of_mem hij]
    rw [hconst]; exact measurable_const
  · have hj0 : j ≤ 0 := hj
    have hmem : i + j ∈ Set.Iic (n - 1) := by
      have hlt : i + j < n := by
        by_contra hge; push Not at hge
        exact hij (Finset.mem_Icc.mpr ⟨hge, by omega⟩)
      change i + j ≤ n - 1; omega
    have heval : (fun x : ℤ → S ↦ shift i (spliceConfig (Finset.Icc n m) z x) j) =
        fun x ↦ x (i + j) := by
      ext x; simp [SymbolicDynamics.FullShift.shift_apply, spliceConfig_of_notMem hij]
    rw [heval]; exact measurable_cylinderEvent_apply hmem

end Helpers

/-! ### Finite-window conditional formula for `g`-chains -/

section CondExpWindow

private lemma IsGChain.integral_mul_indicator_singleton {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {g : (ℤ → S) → ℝ} {μ : Measure (ℤ → S)}
    (hμ : IsGChain g μ) (n : ℤ) (s : S)
    {φ : (ℤ → S) → ℝ} (hφm : Measurable[cylinderEvents (Set.Iic (n - 1))] φ)
    (hφb : ∃ M : ℝ, ∀ x, |φ x| ≤ M) :
    ∫ x, φ x * (cylinder {n} (fun _ ↦ s)).indicator (1 : (ℤ → S) → ℝ) x ∂μ =
      ∫ x, φ x * g (shift n (updateCoord x n s)) ∂μ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  obtain ⟨M, hM⟩ := hφb
  have hind_meas := measurable_indicator_one (measurableSet_cylinder {n} (fun _ ↦ s))
  have hind_int : Integrable ((cylinder {n} (fun _ ↦ s)).indicator (1 : (ℤ → S) → ℝ)) μ :=
    integrable_of_measurable_of_bdd hind_meas
      ⟨1, fun x ↦ by by_cases hx : x ∈ cylinder {n} (fun _ ↦ s) <;> simp [hx]⟩
  have hmul_int : Integrable (fun x ↦ φ x * (cylinder {n} (fun _ ↦ s)).indicator 1 x) μ :=
    integrable_of_measurable_of_bdd ((hφm.mono cylinderEvents_le_pi le_rfl).mul hind_meas)
      (bdd_mul_indicator_one hM _)
  have hpull := condExp_mul_of_stronglyMeasurable_left hφm.stronglyMeasurable hmul_int hind_int
  calc ∫ x, φ x * (cylinder {n} (fun _ ↦ s)).indicator (1 : (ℤ → S) → ℝ) x ∂μ
      = ∫ x, μ[fun y ↦ φ y * (cylinder {n} (fun _ ↦ s)).indicator (1 : (ℤ → S) → ℝ) y |
          cylinderEvents (Set.Iic (n - 1))] x ∂μ := (integral_condExp cylinderEvents_le_pi).symm
    _ = ∫ x, φ x * μ[(cylinder {n} (fun _ ↦ s)).indicator (1 : (ℤ → S) → ℝ) |
          cylinderEvents (Set.Iic (n - 1))] x ∂μ := integral_congr_ae hpull
    _ = ∫ x, φ x * g (shift n (updateCoord x n s)) ∂μ :=
        integral_congr_ae (((isGChain_iff.mp hμ).2 n s).mono fun x hx ↦ by simp [hx])

private lemma IsGChain.integral_mul_indicator_cylinder_Icc {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {g : (ℤ → S) → ℝ} {μ : Measure (ℤ → S)}
    (hg : IsGFunction g) (hμ : IsGChain g μ) (n : ℤ) (k : ℕ) (z : ℤ → S)
    {φ : (ℤ → S) → ℝ} (hφm : Measurable[cylinderEvents (Set.Iic (n - 1))] φ)
    (hφb : ∃ M : ℝ, ∀ x, |φ x| ≤ M) :
    ∫ x, φ x * (cylinder (Finset.Icc n (n + k)) z).indicator (1 : (ℤ → S) → ℝ) x ∂μ =
      ∫ x, φ x * ∏ i ∈ Finset.Icc n (n + k),
        g (shift i (spliceConfig (Finset.Icc n (n + k)) z x)) ∂μ := by
  induction k generalizing φ with
  | zero =>
      have hIcc : Finset.Icc n (n + (0 : ℕ)) = {n} := by simp
      have hcyl : cylinder {n} z = cylinder {n} (fun _ ↦ z n) := by
        ext x; simp [SymbolicDynamics.FullShift.mem_cylinder]
      simp only [hIcc, hcyl, Finset.prod_singleton, spliceConfig_singleton]
      exact hμ.integral_mul_indicator_singleton n (z n) hφm hφb
  | succ k ih =>
      set m : ℤ := n + k
      have hm1 : n + ((k + 1 : ℕ) : ℤ) = m + 1 := by omega
      rw [hm1]
      have hIcc_ins : Finset.Icc n (m + 1) = insert (m + 1) (Finset.Icc n m) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m + 1 ∉ Finset.Icc n m := by simp
      have hmem_iff : ∀ x : ℤ → S, x ∈ cylinder (Finset.Icc n (m + 1)) z ↔
          x ∈ cylinder (Finset.Icc n m) z ∧ x ∈ cylinder {m + 1} (fun _ ↦ z (m + 1)) := by
        intro x
        simp only [SymbolicDynamics.FullShift.mem_cylinder, hIcc_ins, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun h ↦ ⟨fun i hi ↦ h i (Or.inr hi),
            fun i hi ↦ by subst hi; exact h _ (Or.inl rfl)⟩,
          fun ⟨h1, h2⟩ i hi ↦ ?_⟩
        rcases hi with rfl | hi
        · exact h2 _ rfl
        · exact h1 i hi
      let ψ : (ℤ → S) → ℝ := fun x ↦ φ x * (cylinder (Finset.Icc n m) z).indicator 1 x
      have hψm : Measurable[cylinderEvents (Set.Iic ((m + 1) - 1))] ψ :=
        (hφm.mono (cylinderEvents_mono fun i hi ↦ by change i ≤ n - 1 at hi; change i ≤ _; omega)
          le_rfl).mul (measurable_const.indicator (measurableSet_cylinder_of_subset
            (fun i hi ↦ by have := (Finset.mem_Icc.mp hi).2; change i ≤ _; omega) z))
      obtain ⟨M, hM⟩ := hφb
      let h : (ℤ → S) → ℝ :=
        fun x ↦ g (shift (m + 1) (spliceConfig (Finset.Icc n (m + 1)) z x))
      have hstep :
          ∫ x, φ x * (cylinder (Finset.Icc n (m + 1)) z).indicator 1 x ∂μ =
            ∫ x, (φ x * h x) * (cylinder (Finset.Icc n m) z).indicator 1 x ∂μ := by
        calc ∫ x, φ x * (cylinder (Finset.Icc n (m + 1)) z).indicator 1 x ∂μ
            = ∫ x, ψ x * (cylinder {m + 1} (fun _ ↦ z (m + 1))).indicator 1 x ∂μ := by
              congr 1; ext x
              by_cases h1 : x ∈ cylinder (Finset.Icc n m) z <;>
                by_cases h2 : x ∈ cylinder {m + 1} (fun _ ↦ z (m + 1)) <;>
                simp [ψ, hmem_iff, h1, h2]
          _ = ∫ x, ψ x * g (shift (m + 1) (updateCoord x (m + 1) (z (m + 1)))) ∂μ :=
              hμ.integral_mul_indicator_singleton (m + 1) (z (m + 1)) hψm
                (bdd_mul_indicator_one hM _)
          _ = ∫ x, (φ x * h x) * (cylinder (Finset.Icc n m) z).indicator 1 x ∂μ := by
              congr 1; ext x
              by_cases hx : x ∈ cylinder (Finset.Icc n m) z
              · have hgeq : g (shift (m + 1) (updateCoord x (m + 1) (z (m + 1)))) = h x :=
                  hg.eq_of_configAgreeOn_Iic_zero (configAgreeOn_iff.mpr fun j hj ↦ by
                    have hj0 : j ≤ 0 := hj
                    simp only [SymbolicDynamics.FullShift.shift_apply]
                    by_cases hj' : j = 0
                    · subst hj'
                      rw [add_zero, updateCoord_same,
                        spliceConfig_of_mem (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)]
                    · rw [updateCoord_of_ne (by omega)]
                      by_cases hmem : m + 1 + j ∈ Finset.Icc n (m + 1)
                      · rw [spliceConfig_of_mem hmem]
                        exact SymbolicDynamics.FullShift.mem_cylinder.mp hx _
                          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmem).1, by omega⟩)
                      · rw [spliceConfig_of_notMem hmem])
                simp [ψ, hx, hgeq]
              · simp [ψ, hx]
      have hφh_meas : Measurable[cylinderEvents (Set.Iic (n - 1))] (fun x ↦ φ x * h x) :=
        hφm.mul (measurable_shift_spliceConfig_Icc hg le_rfl z)
      rw [hstep, ih hφh_meas (bdd_mul_unit hM (fun _ ↦ hg.nonneg _) (fun _ ↦ hg.le_one _))]
      congr 1; ext x
      have hprod_split :
          (∏ i ∈ Finset.Icc n (m + 1), g (shift i (spliceConfig (Finset.Icc n (m + 1)) z x))) =
            h x * ∏ i ∈ Finset.Icc n m, g (shift i (spliceConfig (Finset.Icc n (m + 1)) z x)) := by
        let q : ℤ → ℝ := fun i ↦ g (shift i (spliceConfig (Finset.Icc n (m + 1)) z x))
        change (∏ i ∈ Finset.Icc n (m + 1), q i) = q (m + 1) * ∏ i ∈ Finset.Icc n m, q i
        rw [hIcc_ins, Finset.prod_insert hnotmem]
      have hprod :
          ∏ i ∈ Finset.Icc n m, g (shift i (spliceConfig (Finset.Icc n m) z x)) =
            ∏ i ∈ Finset.Icc n m, g (shift i (spliceConfig (Finset.Icc n (m + 1)) z x)) := by
        refine Finset.prod_congr rfl fun i hi ↦
          hg.eq_of_configAgreeOn_Iic_zero (configAgreeOn_iff.mpr fun j hj ↦ ?_)
        have hj0 : j ≤ 0 := hj
        have hi2 : i ≤ m := (Finset.mem_Icc.mp hi).2
        simp only [SymbolicDynamics.FullShift.shift_apply]
        by_cases hmem : i + j ∈ Finset.Icc n m
        · rw [spliceConfig_of_mem hmem,
            spliceConfig_of_mem (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmem).1, by omega⟩)]
        · have hmem' : i + j ∉ Finset.Icc n (m + 1) := fun h' ↦ hmem <|
            Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h').1, by omega⟩
          rw [spliceConfig_of_notMem hmem, spliceConfig_of_notMem hmem']
      rw [hprod_split, ← hprod]; ring

/-- Finite-window conditional probability formula for a strictly positive `g`-chain: for any
`n ≤ m` and `s : S`, the conditional probability of `[s]_n` given `cylinderEvents (Set.Iic m \ {n})`
agrees `μ`-almost everywhere with the normalized finite-window product
`(∏ i ∈ Finset.Icc n m, g (shift i (updateCoord x n s))) /
  ∑ t : S, ∏ i ∈ Finset.Icc n m, g (shift i (updateCoord x n t))`. -/
theorem IsGChain.condExp_singleton_Iic_diff {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {g : (ℤ → S) → ℝ} {μ : Measure (ℤ → S)}
    (hg : IsGFunction g) (hpos : ∀ x, 0 < g x) (hμ : IsGChain g μ)
    {n m : ℤ} (hnm : n ≤ m) (s : S) :
    μ[(cylinder {n} (fun _ ↦ s)).indicator (1 : (ℤ → S) → ℝ) |
        cylinderEvents (Set.Iic m \ {n})] =ᵐ[μ]
      fun x ↦ (∏ i ∈ Finset.Icc n m, g (shift i (updateCoord x n s))) /
        ∑ t : S, ∏ i ∈ Finset.Icc n m, g (shift i (updateCoord x n t)) := by
  classical
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let F : (ℤ → S) → ℝ := fun x ↦
    (∏ i ∈ Finset.Icc n m, g (shift i (updateCoord x n s))) /
      ∑ t : S, ∏ i ∈ Finset.Icc n m, g (shift i (updateCoord x n t))
  have hF_meas : Measurable[cylinderEvents (Set.Iic m \ {n})] F := by
    have hterm : ∀ t : S, Measurable[cylinderEvents (Set.Iic m \ {n})]
        (fun x ↦ ∏ i ∈ Finset.Icc n m, g (shift i (updateCoord x n t))) := fun t ↦
      Finset.measurable_prod (Finset.Icc n m) fun i hi ↦
        measurable_shift_updateCoord_Iic_diff hg (Finset.mem_Icc.mp hi).2 t
    exact (hterm s).div (Finset.measurable_sum Finset.univ fun t _ ↦ hterm t)
  have hF_bdd : ∀ x : ℤ → S, |F x| ≤ 1 := fun x ↦ by
    have hnum_pos : 0 < ∏ i ∈ Finset.Icc n m, g (shift i (updateCoord x n s)) :=
      Finset.prod_pos fun i _ ↦ hpos _
    have hnum_le := Finset.single_le_sum (f := fun t : S ↦
      ∏ i ∈ Finset.Icc n m, g (shift i (updateCoord x n t)))
      (fun t _ ↦ Finset.prod_nonneg fun i _ ↦ (hpos _).le) (Finset.mem_univ s)
    rw [abs_of_nonneg (div_nonneg hnum_pos.le (hnum_pos.trans_le hnum_le).le)]
    exact (div_le_one (hnum_pos.trans_le hnum_le)).mpr hnum_le
  have hind_meas := measurable_indicator_one (measurableSet_cylinder {n} (fun _ ↦ s))
  have hind_int : Integrable ((cylinder {n} (fun _ ↦ s)).indicator (1 : (ℤ → S) → ℝ)) μ :=
    integrable_of_measurable_of_bdd hind_meas
      ⟨1, fun x ↦ by by_cases hx : x ∈ cylinder {n} (fun _ ↦ s) <;> simp [hx]⟩
  have hF_int : Integrable F μ :=
    integrable_of_measurable_of_bdd (hF_meas.mono cylinderEvents_le_pi le_rfl) ⟨1, hF_bdd⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq cylinderEvents_le_pi hind_int
    (fun A _ _ ↦ hF_int.integrableOn) ?_ hF_meas.stronglyMeasurable.aestronglyMeasurable).symm
  intro A hA _
  have hA_meas : MeasurableSet A := cylinderEvents_le_pi A hA
  set k : ℕ := (m - n).toNat
  have hnk : n + k = m := by omega
  let extW : (Finset.Ioc n m → S) → (ℤ → S) :=
    fun w i ↦ if hi : i ∈ Finset.Ioc n m then w ⟨i, hi⟩ else s
  have hcyl_part : ∀ x : ℤ → S,
      (∑ w : Finset.Ioc n m → S,
        (cylinder (Finset.Ioc n m) (extW w)).indicator (1 : (ℤ → S) → ℝ) x) = 1 := fun x ↦ by
    let wx : Finset.Ioc n m → S := fun i ↦ x i.1
    rw [Finset.sum_eq_single wx]
    · have hmem : x ∈ cylinder (Finset.Ioc n m) (extW wx) :=
        SymbolicDynamics.FullShift.mem_cylinder.mpr fun i hi ↦ by
          dsimp only [extW, wx]; rw [dite_eq_left_iff.mpr fun h ↦ absurd hi h]
      simp [hmem]
    · intro w _ hne
      have hnot : x ∉ cylinder (Finset.Ioc n m) (extW w) := fun h ↦ hne <| by
        funext ⟨i, hi⟩
        have hxi := SymbolicDynamics.FullShift.mem_cylinder.mp h i hi
        dsimp only [extW] at hxi
        split_ifs at hxi
        exact hxi.symm
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ wx) h
  have hsplit : ∀ {h : (ℤ → S) → ℝ}, Measurable h → (∀ x, |h x| ≤ 1) →
      ∫ x in A, h x ∂μ = ∑ w : Finset.Ioc n m → S,
        ∫ x, A.indicator 1 x * (cylinder (Finset.Ioc n m) (extW w)).indicator 1 x * h x ∂μ := by
    intro h hm hb
    rw [← integral_finset_sum']
    · rw [← integral_indicator hA_meas]
      congr 1; ext x
      rw [← Finset.sum_mul, ← Finset.mul_sum, hcyl_part x, mul_one]
      by_cases hx : x ∈ A <;> simp [hx]
    · intro w _
      exact integrable_of_measurable_of_bdd
        (((measurable_indicator_one hA_meas).mul
          (measurable_indicator_one (measurableSet_cylinder _ _))).mul hm)
        ⟨1, fun x ↦ by
          by_cases hx1 : x ∈ A <;> by_cases hx2 : x ∈ cylinder (Finset.Ioc n m) (extW w) <;>
            simp [hx1, hx2, hb x]⟩
  rw [hsplit (hF_meas.mono cylinderEvents_le_pi le_rfl) hF_bdd,
    hsplit hind_meas (fun x ↦ by by_cases hx : x ∈ cylinder {n} (fun _ ↦ s) <;> simp [hx])]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  let Φw : (ℤ → S) → (ℤ → S) := fun x ↦ spliceConfig (Finset.Ioc n m) (extW w) x
  have hΦw_meas : Measurable[cylinderEvents (Set.Iic (n - 1)),
      cylinderEvents (Set.Iic m \ {n})] Φw := by
    rw [measurable_cylinderEvents_iff]
    intro i hi
    by_cases hiIoc : i ∈ Finset.Ioc n m
    · have hconst : (fun x : ℤ → S ↦ Φw x i) = fun _ ↦ extW w i := by
        ext x; exact spliceConfig_of_mem hiIoc
      rw [hconst]; exact measurable_const
    · have hmem : i ∈ Set.Iic (n - 1) := by
        have him : i ≤ m := hi.1; have hin : i ≠ n := hi.2
        have hlt : i < n := by
          by_contra hge; push Not at hge
          exact hiIoc (Finset.mem_Ioc.mpr ⟨lt_of_le_of_ne hge hin.symm, him⟩)
        change i ≤ n - 1; omega
      have heval : (fun x : ℤ → S ↦ Φw x i) = fun x ↦ x i := by
        ext x; exact spliceConfig_of_notMem hiIoc
      rw [heval]; exact measurable_cylinderEvent_apply hmem
  let Aw : Set (ℤ → S) := Φw ⁻¹' A
  have hAw_meas : MeasurableSet[cylinderEvents (Set.Iic (n - 1))] Aw := hΦw_meas hA
  let ztw : S → (ℤ → S) := fun t ↦ updateCoord (extW w) n t
  let Ptw : S → (ℤ → S) → ℝ := fun t x ↦
    ∏ i ∈ Finset.Icc n m, g (shift i (spliceConfig (Finset.Icc n m) (ztw t) x))
  have hPtw_meas : ∀ t : S, Measurable[cylinderEvents (Set.Iic (n - 1))] (Ptw t) := fun t ↦
    Finset.measurable_prod (Finset.Icc n m) fun i hi ↦
      measurable_shift_spliceConfig_Icc hg (Finset.mem_Icc.mp hi).2 (ztw t)
  have hPtw_pos : ∀ (t : S) (x : ℤ → S), 0 < Ptw t x := fun t x ↦
    Finset.prod_pos fun i _ ↦ hpos _
  let Rw : (ℤ → S) → ℝ := fun x ↦ Ptw s x / ∑ t : S, Ptw t x
  have hRw_meas : Measurable[cylinderEvents (Set.Iic (n - 1))] Rw :=
    (hPtw_meas s).div (Finset.measurable_sum Finset.univ fun t _ ↦ hPtw_meas t)
  have hRw_bdd : ∀ x : ℤ → S, |Rw x| ≤ 1 := fun x ↦ by
    have hnum_le := Finset.single_le_sum (fun t _ ↦ (hPtw_pos t x).le) (Finset.mem_univ s)
    rw [abs_of_nonneg (div_nonneg (hPtw_pos s x).le ((hPtw_pos s x).trans_le hnum_le).le)]
    exact (div_le_one ((hPtw_pos s x).trans_le hnum_le)).mpr hnum_le
  have hAw_on : ∀ x ∈ cylinder (Finset.Ioc n m) (extW w), x ∈ A ↔ x ∈ Aw := fun x hx ↦ by
    have hΦx : Φw x = x := by
      ext i
      dsimp only [Φw]
      by_cases hi : i ∈ Finset.Ioc n m
      · rw [spliceConfig_of_mem hi]; exact (SymbolicDynamics.FullShift.mem_cylinder.mp hx i hi).symm
      · exact spliceConfig_of_notMem hi
    change x ∈ A ↔ Φw x ∈ A; rw [hΦx]
  have hFRw_on : ∀ x ∈ cylinder (Finset.Ioc n m) (extW w), F x = Rw x := fun x hx ↦ by
    have hEqP : ∀ t : S, ∏ i ∈ Finset.Icc n m, g (shift i (updateCoord x n t)) = Ptw t x := fun t ↦
      Finset.prod_congr rfl fun i _ ↦ congrArg (fun u ↦ g (shift i u)) <| by
        ext j
        by_cases hjn : j = n
        · subst hjn
          simp [ztw, updateCoord_same, spliceConfig_of_mem (Finset.mem_Icc.mpr ⟨le_rfl, hnm⟩)]
        · rw [updateCoord_of_ne hjn]
          by_cases hjIcc : j ∈ Finset.Icc n m
          · have hjIoc : j ∈ Finset.Ioc n m := Finset.mem_Ioc.mpr
              ⟨lt_of_le_of_ne (Finset.mem_Icc.mp hjIcc).1 (Ne.symm hjn),
                (Finset.mem_Icc.mp hjIcc).2⟩
            rw [spliceConfig_of_mem hjIcc]
            simp [ztw, updateCoord_of_ne hjn, SymbolicDynamics.FullShift.mem_cylinder.mp hx j hjIoc]
          · rw [spliceConfig_of_notMem hjIcc]
    simp only [F, Rw, hEqP]
  have hcyl_join : ∀ (t : S) (x : ℤ → S),
      (cylinder (Finset.Ioc n m) (extW w)).indicator (1 : (ℤ → S) → ℝ) x *
        (cylinder {n} (fun _ ↦ t)).indicator (1 : (ℤ → S) → ℝ) x =
      (cylinder (Finset.Icc n m) (ztw t)).indicator (1 : (ℤ → S) → ℝ) x := fun t x ↦ by
    have hmem_iff : x ∈ cylinder (Finset.Icc n m) (ztw t) ↔
        x ∈ cylinder (Finset.Ioc n m) (extW w) ∧ x ∈ cylinder {n} (fun _ ↦ t) := by
      simp only [SymbolicDynamics.FullShift.mem_cylinder, Finset.mem_Icc, Finset.mem_Ioc,
        Finset.mem_singleton]
      constructor
      · intro h
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · simpa [ztw, updateCoord_of_ne (ne_of_gt hi.1)] using h i ⟨hi.1.le, hi.2⟩
        · rw [hi]; simpa [ztw, updateCoord_same] using h n ⟨le_rfl, hnm⟩
      · rintro ⟨h1, h2⟩ i ⟨hi1, hi2⟩
        by_cases hin : i = n
        · rw [hin]; simpa [ztw, updateCoord_same] using h2 n rfl
        · simpa [ztw, updateCoord_of_ne hin] using
            h1 i ⟨lt_of_le_of_ne hi1 (Ne.symm hin), hi2⟩
    by_cases h1 : x ∈ cylinder (Finset.Ioc n m) (extW w) <;>
      by_cases h2 : x ∈ cylinder {n} (fun _ ↦ t) <;> simp [hmem_iff, h1, h2]
  have hsing_part : ∀ x : ℤ → S,
      (∑ t : S, (cylinder {n} (fun _ ↦ t)).indicator (1 : (ℤ → S) → ℝ) x) = 1 := fun x ↦ by
    rw [Finset.sum_eq_single (x n)]
    · simp [SymbolicDynamics.FullShift.mem_cylinder]
    · intro t _ hne
      have hnot : x ∉ cylinder {n} (fun _ ↦ t) := fun h ↦ hne <| by
        simpa [SymbolicDynamics.FullShift.mem_cylinder] using
          (h n (Finset.mem_singleton_self n)).symm
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ (x n)) h
  have hAwRw_meas : Measurable[cylinderEvents (Set.Iic (n - 1))]
      (fun x ↦ Aw.indicator (1 : (ℤ → S) → ℝ) x * Rw x) :=
    (measurable_const.indicator hAw_meas).mul hRw_meas
  have hAwRw_bdd : ∀ x, |Aw.indicator (1 : (ℤ → S) → ℝ) x * Rw x| ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ Aw <;> simp [hx, hRw_bdd x]
  calc ∫ x, A.indicator 1 x * (cylinder (Finset.Ioc n m) (extW w)).indicator 1 x * F x ∂μ
      = ∫ x, (Aw.indicator 1 x * Rw x) *
          ∑ t : S, (cylinder (Finset.Icc n m) (ztw t)).indicator (1 : (ℤ → S) → ℝ) x ∂μ := by
        congr 1; ext x
        by_cases hx : x ∈ cylinder (Finset.Ioc n m) (extW w)
        · have hsum : (∑ t : S,
              (cylinder (Finset.Icc n m) (ztw t)).indicator (1 : (ℤ → S) → ℝ) x) = 1 := by
            calc ∑ t : S, (cylinder (Finset.Icc n m) (ztw t)).indicator (1 : (ℤ → S) → ℝ) x
                = ∑ t : S, (cylinder (Finset.Ioc n m) (extW w)).indicator 1 x *
                    (cylinder {n} (fun _ ↦ t)).indicator 1 x :=
                  Finset.sum_congr rfl fun t _ ↦ (hcyl_join t x).symm
              _ = 1 := by
                  simp only [hx, indicator_of_mem, Pi.one_apply, one_mul]
                  exact hsing_part x
          rw [hsum, mul_one, hFRw_on x hx]
          by_cases hxA : x ∈ A
          · simp [hx, hxA, (hAw_on x hx).mp hxA]
          · simp [hx, hxA, show x ∉ Aw from fun h ↦ hxA ((hAw_on x hx).mpr h)]
        · have hsum0 : (∑ t : S,
              (cylinder (Finset.Icc n m) (ztw t)).indicator (1 : (ℤ → S) → ℝ) x) = 0 :=
            Finset.sum_eq_zero fun t _ ↦ by
              rw [← hcyl_join t x]; simp [hx]
          rw [hsum0]; simp [hx]
    _ = ∑ t : S, ∫ x, (Aw.indicator 1 x * Rw x) *
          (cylinder (Finset.Icc n m) (ztw t)).indicator 1 x ∂μ := by
        simp_rw [Finset.mul_sum]
        refine integral_finset_sum' Finset.univ fun t _ ↦
          integrable_of_measurable_of_bdd
            ((hAwRw_meas.mono cylinderEvents_le_pi le_rfl).mul
              (measurable_indicator_one (measurableSet_cylinder _ _)))
            (bdd_mul_indicator_one hAwRw_bdd _)
    _ = ∑ t : S, ∫ x, (Aw.indicator 1 x * Rw x) * Ptw t x ∂μ :=
        Finset.sum_congr rfl fun t _ ↦ by
          simpa [hnk, Ptw] using
            hμ.integral_mul_indicator_cylinder_Icc hg n k (ztw t) hAwRw_meas ⟨1, hAwRw_bdd⟩
    _ = ∫ x, (Aw.indicator 1 x * Rw x) * ∑ t : S, Ptw t x ∂μ := by
        rw [← integral_finset_sum']
        · congr 1; ext x; rw [Finset.mul_sum]
        · intro t _
          exact integrable_of_measurable_of_bdd
            ((hAwRw_meas.mono cylinderEvents_le_pi le_rfl).mul
              ((hPtw_meas t).mono cylinderEvents_le_pi le_rfl))
            (bdd_mul_unit hAwRw_bdd (fun x ↦ (hPtw_pos t x).le) (fun x ↦
              prod_le_one_of_nonneg (Finset.Icc n m) (fun i _ ↦ (hpos _).le)
                (fun i _ ↦ hg.le_one _)))
    _ = ∫ x, Aw.indicator 1 x * Ptw s x ∂μ := by
        congr 1; ext x
        have hden_ne : (∑ t : S, Ptw t x) ≠ 0 :=
          (Finset.sum_pos (fun t _ ↦ hPtw_pos t x) ⟨s, Finset.mem_univ s⟩).ne'
        rw [mul_assoc, div_mul_cancel₀ _ hden_ne]
    _ = ∫ x, Aw.indicator 1 x * (cylinder (Finset.Icc n m) (ztw s)).indicator 1 x ∂μ := by
        have hAw_ind : Measurable[cylinderEvents (Set.Iic (n - 1))]
            (Aw.indicator (1 : (ℤ → S) → ℝ)) := measurable_const.indicator hAw_meas
        simpa [hnk, Ptw] using (hμ.integral_mul_indicator_cylinder_Icc hg n k (ztw s) hAw_ind
          ⟨1, fun x ↦ by
            by_cases hx : x ∈ Aw
            · rw [indicator_of_mem hx]; exact show |(1 : ℝ)| ≤ 1 by norm_num
            · simp [hx]⟩).symm
    _ = ∫ x, A.indicator 1 x * (cylinder (Finset.Ioc n m) (extW w)).indicator 1 x *
          (cylinder {n} (fun _ ↦ s)).indicator 1 x ∂μ := by
        congr 1; ext x
        rw [← hcyl_join s x]
        by_cases hx : x ∈ cylinder (Finset.Ioc n m) (extW w)
        · by_cases hxA : x ∈ A
          · simp [hx, hxA, (hAw_on x hx).mp hxA]
          · simp [hx, hxA, show x ∉ Aw from fun h ↦ hxA ((hAw_on x hx).mpr h)]
        · simp [hx]

end CondExpWindow

/-! ### Keane's existence theorem for continuous `g`-functions -/

section Existence

private def SatisfiesGChainAt {S : Type*} [MeasurableSpace S] (g : (ℤ → S) → ℝ)
    (μ : Measure (ℤ → S)) (k : ℤ) : Prop :=
  ∀ (s : S) (φ : (ℤ → S) → ℝ),
    Measurable[cylinderEvents (Set.Iic (k - 1))] φ → (∃ M : ℝ, ∀ x, |φ x| ≤ M) →
    ∫ x, φ x * (cylinder {k} (fun _ ↦ s)).indicator (1 : (ℤ → S) → ℝ) x ∂μ =
      ∫ x, φ x * g (shift k (updateCoord x k s)) ∂μ

private noncomputable def updateSiteMeasure {S : Type*} [Fintype S] [MeasurableSpace S]
    (g : (ℤ → S) → ℝ) (k : ℤ) (ν : Measure (ℤ → S)) : Measure (ℤ → S) :=
  ∑ s : S,
    (ν.withDensity fun x ↦ ENNReal.ofReal (g (shift k (updateCoord x k s)))).map
      (fun x ↦ updateCoord x k s)

private lemma isProbabilityMeasure_updateSiteMeasure {S : Type*} [Fintype S] [MeasurableSpace S]
    {g : (ℤ → S) → ℝ} (hg : IsGFunction g) (k : ℤ) (ν : Measure (ℤ → S))
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (updateSiteMeasure g k ν) := by
  refine ⟨?_⟩
  rw [updateSiteMeasure, finset_sum_measure_apply]
  have hterm : ∀ s : S,
      ((ν.withDensity fun x ↦ ENNReal.ofReal (g (shift k (updateCoord x k s)))).map
          (fun x ↦ updateCoord x k s)) Set.univ =
        ∫⁻ x, ENNReal.ofReal (g (shift k (updateCoord x k s))) ∂ν := fun s ↦ by
    have hupd : Measurable (fun x : ℤ → S ↦ updateCoord x k s) :=
      measurable_updateCoord (Ξ := fun _ : ℤ ↦ S) k s
    rw [Measure.map_apply hupd MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [hterm]
  rw [← lintegral_finset_sum' Finset.univ fun s _ ↦
    ((hg.measurable_shift_updateCoord k s).mono cylinderEvents_le_pi le_rfl).ennreal_ofReal]
  have hsum1 : ∀ x : ℤ → S,
      (∑ s : S, ENNReal.ofReal (g (shift k (updateCoord x k s)))) = 1 := fun x ↦ by
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ hg.nonneg _]
    have h1 : (∑ s : S, g (shift k (updateCoord x k s))) = 1 := by
      simp_rw [shift_updateCoord_eq]; exact (isGFunction_iff.mp hg).2.2 (shift k x)
    rw [h1, ENNReal.ofReal_one]
  simp_rw [hsum1]
  simp

private lemma integral_updateSiteMeasure {S : Type*} [Fintype S] [MeasurableSpace S]
    {g : (ℤ → S) → ℝ} (hg : IsGFunction g) (k : ℤ) {ν : Measure (ℤ → S)}
    [IsProbabilityMeasure ν] {f : (ℤ → S) → ℝ} (hf : Measurable f)
    (hfb : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    ∫ x, f x ∂(updateSiteMeasure g k ν) =
      ∑ s : S, ∫ x, g (shift k (updateCoord x k s)) * f (updateCoord x k s) ∂ν := by
  have hint : ∀ s ∈ (Finset.univ : Finset S), Integrable f
      ((ν.withDensity fun x ↦ ENNReal.ofReal (g (shift k (updateCoord x k s)))).map
        (fun x ↦ updateCoord x k s)) := fun s _ ↦ by
    have : IsFiniteMeasure
        (ν.withDensity fun x ↦ ENNReal.ofReal (g (shift k (updateCoord x k s)))) := by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      calc ∫⁻ x, ENNReal.ofReal (g (shift k (updateCoord x k s))) ∂ν
          ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂ν := lintegral_mono fun x ↦
            (ENNReal.ofReal_le_ofReal (hg.le_one _)).trans (by simp)
        _ < ⊤ := by simp
    have : IsFiniteMeasure
        ((ν.withDensity fun x ↦ ENNReal.ofReal (g (shift k (updateCoord x k s)))).map
          (fun x ↦ updateCoord x k s)) := Measure.isFiniteMeasure_map _ _
    exact integrable_of_measurable_of_bdd hf hfb
  rw [updateSiteMeasure, integral_finset_sum_measure' Finset.univ _ hint]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hupd : Measurable (fun x : ℤ → S ↦ updateCoord x k s) :=
    measurable_updateCoord (Ξ := fun _ : ℤ ↦ S) k s
  rw [integral_map hupd.aemeasurable hf.aestronglyMeasurable]
  have hw_meas : Measurable (fun x ↦ ENNReal.ofReal (g (shift k (updateCoord x k s)))) :=
    ((hg.measurable_shift_updateCoord k s).mono cylinderEvents_le_pi le_rfl).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hw_meas
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1; ext x; simp [ENNReal.toReal_ofReal (hg.nonneg _)]

private lemma integral_updateSiteMeasure_of_indep {S : Type*} [Fintype S] [MeasurableSpace S]
    {g : (ℤ → S) → ℝ} (hg : IsGFunction g) (k : ℤ) {ν : Measure (ℤ → S)}
    [IsProbabilityMeasure ν] {f : (ℤ → S) → ℝ} (hf : Measurable f)
    (hfb : ∃ M : ℝ, ∀ x, |f x| ≤ M) (hindep : ∀ x s, f (updateCoord x k s) = f x) :
    ∫ x, f x ∂(updateSiteMeasure g k ν) = ∫ x, f x ∂ν := by
  obtain ⟨M, hM⟩ := hfb
  rw [integral_updateSiteMeasure hg k hf ⟨M, hM⟩]
  simp_rw [hindep]
  rw [← integral_finset_sum']
  · congr 1; ext x
    rw [← Finset.sum_mul]
    have h1 : (∑ s : S, g (shift k (updateCoord x k s))) = 1 := by
      simp_rw [shift_updateCoord_eq]; exact (isGFunction_iff.mp hg).2.2 (shift k x)
    rw [h1, one_mul]
  · intro s _
    exact integrable_of_measurable_of_bdd
      (((hg.measurable_shift_updateCoord k s).mono cylinderEvents_le_pi le_rfl).mul hf)
      ⟨max M 0, fun x ↦ by
        rw [abs_mul, abs_of_nonneg (hg.nonneg _)]
        calc g (shift k (updateCoord x k s)) * |f x| ≤ 1 * max M 0 :=
              mul_le_mul (hg.le_one _) ((hM x).trans (le_max_left _ _)) (abs_nonneg _) zero_le_one
          _ = max M 0 := one_mul _⟩

private lemma measurable_mul_cyl {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    {k : ℤ} {s : S} {φ : (ℤ → S) → ℝ} (hφm : Measurable[cylinderEvents (Set.Iic (k - 1))] φ) :
    Measurable (fun x ↦ φ x * (cylinder {k} (fun _ ↦ s)).indicator (1 : (ℤ → S) → ℝ) x) :=
  (hφm.mono cylinderEvents_le_pi le_rfl).mul
    (measurable_indicator_one (measurableSet_cylinder {k} (fun _ ↦ s)))

private lemma measurable_mul_gshift {S : Type*} [Fintype S] [MeasurableSpace S]
    {g : (ℤ → S) → ℝ} (hg : IsGFunction g) {k : ℤ} {s : S} {φ : (ℤ → S) → ℝ}
    (hφm : Measurable[cylinderEvents (Set.Iic (k - 1))] φ) :
    Measurable (fun x ↦ φ x * g (shift k (updateCoord x k s))) :=
  (hφm.mono cylinderEvents_le_pi le_rfl).mul
    ((hg.measurable_shift_updateCoord k s).mono cylinderEvents_le_pi le_rfl)

private lemma satisfiesGChainAt_updateSiteMeasure_self {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {g : (ℤ → S) → ℝ} (hg : IsGFunction g) (k : ℤ)
    (ν : Measure (ℤ → S)) [IsProbabilityMeasure ν] :
    SatisfiesGChainAt g (updateSiteMeasure g k ν) k := by
  classical
  intro s φ hφm ⟨M, hM⟩
  have hφ_indep : ∀ x t, φ (updateCoord x k t) = φ x := fun x t ↦
    eq_of_measurable_cylinderEvents hφm (configAgreeOn_iff.mpr fun i hi ↦ by
      have hi' : i ≤ k - 1 := hi; exact updateCoord_of_ne (by omega))
  have hLHS :
      ∫ x, φ x * (cylinder {k} (fun _ ↦ s)).indicator (1 : (ℤ → S) → ℝ) x
          ∂(updateSiteMeasure g k ν) =
        ∫ x, g (shift k (updateCoord x k s)) * φ x ∂ν := by
    rw [integral_updateSiteMeasure hg k (measurable_mul_cyl hφm) (bdd_mul_indicator_one hM _),
      Finset.sum_eq_single s]
    · congr 1; ext x
      have hmem : updateCoord x k s ∈ cylinder {k} (fun _ ↦ s) :=
        SymbolicDynamics.FullShift.mem_cylinder.mpr fun i hi ↦ by
          rw [Finset.mem_singleton.mp hi, updateCoord_same]
      simp [hφ_indep x s, hmem]
    · intro t _ hne
      have h0 : ∀ x : ℤ → S,
          g (shift k (updateCoord x k t)) * (φ (updateCoord x k t) *
            (cylinder {k} (fun _ ↦ s)).indicator (1 : (ℤ → S) → ℝ) (updateCoord x k t)) = 0 :=
        fun x ↦ by
          have hnot : updateCoord x k t ∉ cylinder {k} (fun _ ↦ s) := fun h ↦ hne <| by
            simpa [updateCoord_same] using
              SymbolicDynamics.FullShift.mem_cylinder.mp h k (Finset.mem_singleton_self k)
          simp [hnot]
      simp [h0]
    · intro h; exact absurd (Finset.mem_univ s) h
  have hRHS := integral_updateSiteMeasure_of_indep hg k (ν := ν)
    (measurable_mul_gshift hg (s := s) hφm)
    (bdd_mul_unit hM (fun _ ↦ hg.nonneg _) (fun _ ↦ hg.le_one _))
    (fun x t ↦ by rw [hφ_indep x t, updateCoord_idem])
  rw [hLHS, hRHS]; congr 1; ext x; ring

private lemma satisfiesGChainAt_updateSiteMeasure_of_lt {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {g : (ℤ → S) → ℝ} (hg : IsGFunction g) {k j : ℤ} (hkj : k < j)
    {ν : Measure (ℤ → S)} [IsProbabilityMeasure ν] (hν : SatisfiesGChainAt g ν k) :
    SatisfiesGChainAt g (updateSiteMeasure g j ν) k := by
  intro s φ hφm ⟨M, hM⟩
  have hφ_indep : ∀ x t, φ (updateCoord x j t) = φ x := fun x t ↦
    eq_of_measurable_cylinderEvents hφm (configAgreeOn_iff.mpr fun i hi ↦ by
      have hi' : i ≤ k - 1 := hi; exact updateCoord_of_ne (by omega))
  have hind_indep : ∀ x t,
      (cylinder {k} (fun _ ↦ s)).indicator (1 : (ℤ → S) → ℝ) (updateCoord x j t) =
        (cylinder {k} (fun _ ↦ s)).indicator (1 : (ℤ → S) → ℝ) x := fun x t ↦ by
    have hiff : updateCoord x j t ∈ cylinder {k} (fun _ ↦ s) ↔ x ∈ cylinder {k} (fun _ ↦ s) := by
      simp [SymbolicDynamics.FullShift.mem_cylinder, updateCoord_of_ne (show k ≠ j by omega)]
    by_cases hx : x ∈ cylinder {k} (fun _ ↦ s) <;> simp [hx, hiff]
  have hg_indep : ∀ x t,
      g (shift k (updateCoord (updateCoord x j t) k s)) = g (shift k (updateCoord x k s)) :=
    fun x t ↦ hg.eq_of_configAgreeOn_Iic_zero (configAgreeOn_iff.mpr fun i hi ↦ by
      have hi0 : i ≤ 0 := hi
      simp only [SymbolicDynamics.FullShift.shift_apply]
      by_cases hik : k + i = k
      · simp [hik, updateCoord_same]
      · simp [updateCoord_of_ne hik, updateCoord_of_ne (show k + i ≠ j by omega)])
  rw [integral_updateSiteMeasure_of_indep hg j (measurable_mul_cyl hφm) (bdd_mul_indicator_one hM _)
      (fun x t ↦ by rw [hφ_indep x t, hind_indep x t]),
    integral_updateSiteMeasure_of_indep hg j (measurable_mul_gshift hg hφm)
      (bdd_mul_unit hM (fun _ ↦ hg.nonneg _) (fun _ ↦ hg.le_one _))
      (fun x t ↦ by rw [hφ_indep x t, hg_indep x t])]
  exact hν s φ hφm ⟨M, hM⟩

private noncomputable def sweepMeasure {S : Type*} [Fintype S] [MeasurableSpace S]
    (g : (ℤ → S) → ℝ) (a : ℤ) : ℕ → Measure (ℤ → S) → Measure (ℤ → S)
  | 0, ν => ν
  | L + 1, ν => updateSiteMeasure g (a + L) (sweepMeasure g a L ν)

private lemma isProbabilityMeasure_sweepMeasure {S : Type*} [Fintype S] [MeasurableSpace S]
    {g : (ℤ → S) → ℝ} (hg : IsGFunction g) (a : ℤ) (L : ℕ) (ν : Measure (ℤ → S))
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (sweepMeasure g a L ν) := by
  induction L with
  | zero => exact ‹IsProbabilityMeasure ν›
  | succ L ih =>
      have := ih
      exact isProbabilityMeasure_updateSiteMeasure hg (a + L) (sweepMeasure g a L ν)

private lemma satisfiesGChainAt_sweepMeasure {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {g : (ℤ → S) → ℝ} (hg : IsGFunction g) (a : ℤ) (L : ℕ)
    (ν : Measure (ℤ → S)) [IsProbabilityMeasure ν] {k : ℤ} (hlo : a ≤ k) (hhi : k < a + L) :
    SatisfiesGChainAt g (sweepMeasure g a L ν) k := by
  induction L with
  | zero => omega
  | succ L ih =>
      have := isProbabilityMeasure_sweepMeasure hg a L ν
      by_cases hEq : k = a + L
      · subst hEq; exact satisfiesGChainAt_updateSiteMeasure_self hg (a + L) (sweepMeasure g a L ν)
      · exact satisfiesGChainAt_updateSiteMeasure_of_lt hg (by omega) (ih (by omega))

private lemma satisfiesGChainAt_map_shift {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {g : (ℤ → S) → ℝ} (hg : IsGFunction g) {ν : Measure (ℤ → S)}
    (j k : ℤ) (hν : SatisfiesGChainAt g ν (j + k)) :
    SatisfiesGChainAt g (ν.map (shift j)) k := by
  intro s φ hφm ⟨M, hM⟩
  have hφ_shift_meas : Measurable[cylinderEvents (Set.Iic (j + k - 1))] (fun x ↦ φ (shift j x)) :=
    hφm.comp (measurable_cylinderEvents_iff.mpr fun i hi ↦ by
      have hi' : i ≤ k - 1 := hi
      exact measurable_cylinderEvent_apply (show j + i ∈ Set.Iic (j + k - 1) by
        change j + i ≤ j + k - 1; omega))
  rw [integral_map (measurable_shift_int j).aemeasurable
      (measurable_mul_cyl hφm).aestronglyMeasurable,
    integral_map (measurable_shift_int j).aemeasurable
      (measurable_mul_gshift hg hφm).aestronglyMeasurable]
  have hcyl_eq : ∀ x : ℤ → S,
      (cylinder {k} (fun _ ↦ s)).indicator (1 : (ℤ → S) → ℝ) (shift j x) =
        (cylinder {j + k} (fun _ ↦ s)).indicator (1 : (ℤ → S) → ℝ) x := fun x ↦ by
    have hiff : shift j x ∈ cylinder {k} (fun _ ↦ s) ↔ x ∈ cylinder {j + k} (fun _ ↦ s) := by
      simp [SymbolicDynamics.FullShift.mem_cylinder, SymbolicDynamics.FullShift.shift_apply]
    by_cases hx : x ∈ cylinder {j + k} (fun _ ↦ s) <;> simp [hx, hiff]
  simp_rw [hcyl_eq, shift_updateCoord_shift]
  exact hν s (fun x ↦ φ (shift j x)) hφ_shift_meas ⟨M, fun x ↦ hM (shift j x)⟩

private noncomputable def cesaroMeasure {S : Type*} [Fintype S] [MeasurableSpace S]
    (g : (ℤ → S) → ℝ) (x₀ : ℤ → S) (N : ℕ) : Measure (ℤ → S) :=
  ((2 * N + 1 : ℕ) : ℝ≥0∞)⁻¹ •
    ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (sweepMeasure g (-(2 * (N : ℤ))) (4 * N + 1) (Measure.dirac x₀)).map (shift j)

private lemma isProbabilityMeasure_cesaroMeasure {S : Type*} [Fintype S] [MeasurableSpace S]
    {g : (ℤ → S) → ℝ} (hg : IsGFunction g) (x₀ : ℤ → S) (N : ℕ) :
    IsProbabilityMeasure (cesaroMeasure g x₀ N) := by
  have := isProbabilityMeasure_sweepMeasure hg (-(2 * (N : ℤ))) (4 * N + 1) (Measure.dirac x₀)
  refine ⟨?_⟩
  rw [cesaroMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, finset_sum_measure_apply]
  have hterm : ∀ j : ℤ,
      ((sweepMeasure g (-(2 * (N : ℤ))) (4 * N + 1) (Measure.dirac x₀)).map (shift j)) Set.univ =
        1 := fun j ↦ by
    rw [Measure.map_apply (measurable_shift_int j) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  have hcard : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by rw [Int.card_Icc]; omega
  simp_rw [hterm, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)

private lemma integral_cesaroMeasure {S : Type*} [Fintype S] [MeasurableSpace S]
    {g : (ℤ → S) → ℝ} (hg : IsGFunction g) (x₀ : ℤ → S) (N : ℕ)
    {f : (ℤ → S) → ℝ} (hf : Measurable f) (hfb : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    ∫ x, f x ∂(cesaroMeasure g x₀ N) =
      ((2 * N + 1 : ℕ) : ℝ)⁻¹ *
        ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ∫ x, f (shift j x)
            ∂(sweepMeasure g (-(2 * (N : ℤ))) (4 * N + 1) (Measure.dirac x₀)) := by
  have := isProbabilityMeasure_sweepMeasure hg (-(2 * (N : ℤ))) (4 * N + 1) (Measure.dirac x₀)
  rw [cesaroMeasure, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  congr 1
  have hint : ∀ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Integrable f
        ((sweepMeasure g (-(2 * (N : ℤ))) (4 * N + 1) (Measure.dirac x₀)).map (shift j)) :=
    fun j _ ↦ by
      have := isProbabilityMeasure_map_measurable
        (μ := sweepMeasure g (-(2 * (N : ℤ))) (4 * N + 1) (Measure.dirac x₀))
        (measurable_shift_int j)
      exact integrable_of_measurable_of_bdd hf hfb
  rw [integral_finset_sum_measure' _ _ hint]
  exact Finset.sum_congr rfl fun j _ ↦
    integral_map (measurable_shift_int j).aemeasurable hf.aestronglyMeasurable

private lemma satisfiesGChainAt_cesaroMeasure {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {g : (ℤ → S) → ℝ} (hg : IsGFunction g) (x₀ : ℤ → S)
    {k : ℤ} {N : ℕ} (hN : k.natAbs ≤ N) :
    SatisfiesGChainAt g (cesaroMeasure g x₀ N) k := by
  intro s φ hφm ⟨M, hM⟩
  rw [integral_cesaroMeasure hg x₀ N (measurable_mul_cyl hφm) (bdd_mul_indicator_one hM _),
    integral_cesaroMeasure hg x₀ N (measurable_mul_gshift hg hφm)
      (bdd_mul_unit hM (fun _ ↦ hg.nonneg _) (fun _ ↦ hg.le_one _))]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 := (Finset.mem_Icc.mp hj).1; have hj2 := (Finset.mem_Icc.mp hj).2
  have hsat := satisfiesGChainAt_map_shift hg j k
    (satisfiesGChainAt_sweepMeasure hg (-(2 * (N : ℤ))) (4 * N + 1) (Measure.dirac x₀)
      (by omega) (by omega))
  have hEq := hsat s φ hφm ⟨M, hM⟩
  rw [integral_map (measurable_shift_int j).aemeasurable
      (measurable_mul_cyl hφm).aestronglyMeasurable,
    integral_map (measurable_shift_int j).aemeasurable
      (measurable_mul_gshift hg hφm).aestronglyMeasurable] at hEq
  exact hEq

private lemma tendsto_cesaroMeasure_shift_sub {S : Type*} [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] {g : (ℤ → S) → ℝ} (hg : IsGFunction g)
    (x₀ : ℤ → S) (f : C(ℤ → S, ℝ)) :
    Tendsto (fun N : ℕ ↦
      (∫ x, f (shift (1 : ℤ) x) ∂(cesaroMeasure g x₀ N)) - ∫ x, f x ∂(cesaroMeasure g x₀ N))
      atTop (𝓝 0) := by
  have : CompactSpace (ℤ → S) := Pi.compactSpace
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℤ → S, |f x| ≤ M := by
    by_cases hne : (Set.univ : Set (ℤ → S)).Nonempty
    · obtain ⟨xmax, -, hmax⟩ := isCompact_univ.exists_isMaxOn hne f.continuous.abs.continuousOn
      exact ⟨|f xmax|, abs_nonneg _, fun x ↦ hmax (mem_univ x)⟩
    · exact ⟨0, le_rfl, fun x ↦ False.elim (hne ⟨x, mem_univ x⟩)⟩
  have hbound : ∀ N : ℕ,
      |(∫ x, f (shift (1 : ℤ) x) ∂(cesaroMeasure g x₀ N)) -
          ∫ x, f x ∂(cesaroMeasure g x₀ N)| ≤ 2 * M / (2 * N + 1 : ℝ) := by
    intro N
    set ρ : Measure (ℤ → S) := sweepMeasure g (-(2 * (N : ℤ))) (4 * N + 1) (Measure.dirac x₀)
    have : IsProbabilityMeasure ρ :=
      isProbabilityMeasure_sweepMeasure hg (-(2 * (N : ℤ))) (4 * N + 1) (Measure.dirac x₀)
    have h1 := integral_cesaroMeasure hg x₀ N (f := fun x ↦ f (shift (1 : ℤ) x))
      (f.continuous.comp (continuous_shift_int 1)).measurable ⟨M, fun x ↦ hM.2 _⟩
    have h2 := integral_cesaroMeasure hg x₀ N f.continuous.measurable ⟨M, hM.2⟩
    let a : ℤ → ℝ := fun j ↦ ∫ x, f (shift j x) ∂ρ
    have hshift_sum :
        (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∫ x, f (shift (1 : ℤ) (shift j x)) ∂ρ) =
          ∑ j ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) + 1), a j := by
      refine Finset.sum_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨j - 1, by simp only [Finset.mem_Icc] at hj ⊢; omega, by omega⟩)
        (fun j _ ↦ by
          congr 1; ext x
          have hs : shift (1 : ℤ) (shift j x) = shift (j + 1) x := by
            ext i; simp only [SymbolicDynamics.FullShift.shift_apply]; congr 1; omega
          rw [hs])
    have htele :
        (∑ j ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) + 1), a j) -
          (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a j) = a (N + 1) - a (-N) := by
      have hI1 : Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) + 1) =
          insert ((N : ℤ) + 1) (Finset.Icc (-(N : ℤ) + 1) (N : ℤ)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hI2 : Finset.Icc (-(N : ℤ)) (N : ℤ) =
          insert (-(N : ℤ)) (Finset.Icc (-(N : ℤ) + 1) (N : ℤ)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI1, hI2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      ring
    have ha_bdd : ∀ j : ℤ, |a j| ≤ M := fun j ↦
      calc |∫ x, f (shift j x) ∂ρ|
          ≤ ∫ x, |f (shift j x)| ∂ρ := abs_integral_le_integral_abs
        _ ≤ ∫ _x, M ∂ρ := integral_mono
            (integrable_of_measurable_of_bdd
              (continuous_abs.comp (f.continuous.comp (continuous_shift_int j))).measurable
              ⟨M, fun x ↦ by simpa [abs_abs] using hM.2 _⟩)
            (integrable_const M) (fun x ↦ hM.2 _)
        _ = M := by simp
    rw [h1, h2]
    change |((2 * N + 1 : ℕ) : ℝ)⁻¹ *
        (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∫ x, f (shift (1 : ℤ) (shift j x)) ∂ρ) -
      ((2 * N + 1 : ℕ) : ℝ)⁻¹ * (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a j)| ≤ _
    rw [hshift_sum, ← mul_sub, htele, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (by positivity)), inv_mul_eq_div]
    have hcast : ((2 * N + 1 : ℕ) : ℝ) = 2 * (N : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc |a (N + 1) - a (-N)| ≤ |a (N + 1)| + |a (-N)| := abs_sub _ _
      _ ≤ M + M := add_le_add (ha_bdd _) (ha_bdd _)
      _ = 2 * M := by ring
  refine squeeze_zero_norm hbound ?_
  have hden : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1
      (Tendsto.const_mul_atTop zero_lt_two tendsto_natCast_atTop_atTop)
  simpa using (tendsto_const_nhds (x := 2 * M)).div_atTop hden

private lemma integral_eq_of_mapClusterPt {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μs : ℕ → ProbabilityMeasure Ω}
    {μ : ProbabilityMeasure Ω} (hclus : MapClusterPt μ atTop μs) (f₁ f₂ : C(Ω, ℝ))
    (htend : Tendsto (fun N ↦ (∫ x, f₁ x ∂(μs N : Measure Ω)) - ∫ x, f₂ x ∂(μs N : Measure Ω))
      atTop (𝓝 0)) :
    ∫ x, f₁ x ∂(μ : Measure Ω) = ∫ x, f₂ x ∂(μ : Measure Ω) := by
  let D : ProbabilityMeasure Ω → ℝ := fun ν ↦
    (∫ x, f₁ x ∂(ν : Measure Ω)) - ∫ x, f₂ x ∂(ν : Measure Ω)
  have hD_cont : Continuous D :=
    (ProbabilityMeasure.continuous_integral_continuousMap f₁).sub
      (ProbabilityMeasure.continuous_integral_continuousMap f₂)
  exact sub_eq_zero.mp (eq_of_nhds_neBot
    ((hclus.continuousAt_comp hD_cont.continuousAt).clusterPt.mono htend))

/-- Keane's existence theorem (1972): every continuous `g`-function on a finite discrete nonempty
alphabet admits at least one shift-invariant `g`-measure on `ℤ → S`. -/
theorem exists_isGMeasure_of_continuous {S : Type*} [Fintype S] [Nonempty S]
    [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    {g : (ℤ → S) → ℝ} (hg : IsGFunction g) (hcont : Continuous g) :
    ∃ μ : Measure (ℤ → S), IsGMeasure g μ := by
  classical
  let x₀ : ℤ → S := fun _ ↦ Classical.arbitrary S
  let μs : ℕ → ProbabilityMeasure (ℤ → S) := fun N ↦
    ⟨cesaroMeasure g x₀ N, isProbabilityMeasure_cesaroMeasure hg x₀ N⟩
  obtain ⟨μ, hclus⟩ := exists_mapClusterPt_probabilityMeasure (L := atTop) μs
  refine ⟨(μ : Measure (ℤ → S)), isGMeasure_iff.mpr ⟨isGChain_iff.mpr ⟨μ.prop, fun k s ↦ ?_⟩, ?_⟩⟩
  · have hF_meas := hg.measurable_shift_updateCoord k s
    have hF_int : Integrable (fun x ↦ g (shift k (updateCoord x k s))) (μ : Measure (ℤ → S)) :=
      integrable_of_measurable_of_bdd (hF_meas.mono cylinderEvents_le_pi le_rfl)
        ⟨1, fun x ↦ by rw [abs_of_nonneg (hg.nonneg _)]; exact hg.le_one _⟩
    have hind_meas := measurable_indicator_one (measurableSet_cylinder {k} (fun _ ↦ s))
    have hind_int : Integrable ((cylinder {k} (fun _ ↦ s)).indicator (1 : (ℤ → S) → ℝ))
        (μ : Measure (ℤ → S)) :=
      integrable_of_measurable_of_bdd hind_meas
        ⟨1, fun x ↦ by by_cases hx : x ∈ cylinder {k} (fun _ ↦ s) <;> simp [hx]⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq cylinderEvents_le_pi hind_int
      (fun _ _ _ ↦ hF_int.integrableOn) ?_ hF_meas.stronglyMeasurable.aestronglyMeasurable).symm
    intro A hA _
    refine setIntegral_eq_of_finsetPi hF_int hind_int (fun F t hF ↦ ?_) hA
    have hB_clopen : IsClopen ((F : Set ℤ).pi t) := isClopen_finset_pi_of_discrete F t
    have hcyl_clopen : IsClopen (cylinder {k} (fun _ ↦ s)) := by
      have hEq : cylinder {k} (fun _ ↦ s) = (({k} : Finset ℤ) : Set ℤ).pi (fun _ ↦ {s}) := by
        ext x; simp [SymbolicDynamics.FullShift.mem_cylinder]
      rw [hEq]; exact isClopen_finset_pi_of_discrete {k} (fun _ ↦ {s})
    let f₁ : C(ℤ → S, ℝ) :=
      ⟨fun x ↦ ((F : Set ℤ).pi t).indicator 1 x * g (shift k (updateCoord x k s)),
        (continuous_indicator_one_of_isClopen hB_clopen).mul
          (hcont.comp ((continuous_shift_int k).comp (continuous_updateCoord_left k s)))⟩
    let f₂ : C(ℤ → S, ℝ) :=
      ⟨fun x ↦ ((F : Set ℤ).pi t).indicator 1 x * (cylinder {k} (fun _ ↦ s)).indicator 1 x,
        (continuous_indicator_one_of_isClopen hB_clopen).mul
          (continuous_indicator_one_of_isClopen hcyl_clopen)⟩
    have htend : Tendsto (fun N ↦ (∫ x, f₁ x ∂(μs N : Measure (ℤ → S))) -
        ∫ x, f₂ x ∂(μs N : Measure (ℤ → S))) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' <| by
        filter_upwards [eventually_ge_atTop k.natAbs] with N hN
        have hB_meas : MeasurableSet[cylinderEvents (Set.Iic (k - 1))] ((F : Set ℤ).pi t) := by
          rw [cylinderEvents_eq_generateFrom_finsetPi]
          exact MeasurableSpace.measurableSet_generateFrom ⟨F, t, hF, rfl⟩
        have hEq := satisfiesGChainAt_cesaroMeasure hg x₀ hN s (((F : Set ℤ).pi t).indicator 1)
          (measurable_const.indicator hB_meas)
          ⟨1, fun x ↦ by by_cases hx : x ∈ (F : Set ℤ).pi t <;> simp [hx]⟩
        exact (sub_eq_zero.mpr hEq.symm).symm
    have heq := integral_eq_of_mapClusterPt hclus f₁ f₂ htend
    have hB_meas_all : MeasurableSet ((F : Set ℤ).pi t) := hB_clopen.isOpen.measurableSet
    rw [← integral_indicator hB_meas_all, ← integral_indicator hB_meas_all]
    have hlhs : (fun x ↦ ((F : Set ℤ).pi t).indicator
        (fun y ↦ g (shift k (updateCoord y k s))) x) = f₁ := by
      ext x
      by_cases hx : x ∈ (F : Set ℤ).pi t
      · simp only [f₁, ContinuousMap.coe_mk, hx, indicator_of_mem, Pi.one_apply, one_mul]
      · simp only [f₁, ContinuousMap.coe_mk, hx, not_false_eq_true, indicator_of_notMem, zero_mul]
    have hrhs : (fun x ↦ ((F : Set ℤ).pi t).indicator
        ((cylinder {k} (fun _ ↦ s)).indicator (1 : (ℤ → S) → ℝ)) x) = f₂ := by
      ext x
      by_cases hx : x ∈ (F : Set ℤ).pi t
      · simp only [f₂, ContinuousMap.coe_mk, hx, indicator_of_mem, Pi.one_apply, one_mul]
      · simp only [f₂, ContinuousMap.coe_mk, hx, not_false_eq_true, indicator_of_notMem, zero_mul]
    rw [hlhs, hrhs]; exact heq
  · refine ⟨measurable_shift_int 1, ?_⟩
    have hprob_map : IsProbabilityMeasure ((μ : Measure (ℤ → S)).map (shift (1 : ℤ))) :=
      isProbabilityMeasure_map_measurable (measurable_shift_int 1)
    refine Measure.ext fun A hA ↦ ?_
    have hpi_gen : (MeasurableSpace.pi : MeasurableSpace (ℤ → S)) =
        MeasurableSpace.generateFrom (finsetPiFamily S Set.univ) := by
      rw [← cylinderEvents_eq_generateFrom_finsetPi (S := S) Set.univ, cylinderEvents_univ]
    refine MeasurableSpace.induction_on_inter
      (C := fun B _ ↦ ((μ : Measure (ℤ → S)).map (shift (1 : ℤ))) B = (μ : Measure (ℤ → S)) B)
      hpi_gen (isPiSystem_finsetPiFamily S Set.univ) (by simp) ?_ ?_ ?_ A hA
    · rintro _ ⟨F, t, -, rfl⟩
      have hA_clopen : IsClopen ((F : Set ℤ).pi t) := isClopen_finset_pi_of_discrete F t
      have hA_meas : MeasurableSet ((F : Set ℤ).pi t) := hA_clopen.isOpen.measurableSet
      let f : C(ℤ → S, ℝ) :=
        ⟨((F : Set ℤ).pi t).indicator 1, continuous_indicator_one_of_isClopen hA_clopen⟩
      let fshift : C(ℤ → S, ℝ) := f.comp ⟨shift (1 : ℤ), continuous_shift_int 1⟩
      have hEqReal := integral_eq_of_mapClusterPt hclus fshift f
        (tendsto_cesaroMeasure_shift_sub hg x₀ f)
      have hLHS : ∫ x, fshift x ∂(μ : Measure (ℤ → S)) =
          (((μ : Measure (ℤ → S)).map (shift (1 : ℤ))) ((F : Set ℤ).pi t)).toReal := by
        change ∫ x, f (shift (1 : ℤ) x) ∂(μ : Measure (ℤ → S)) = _
        rw [← integral_map (measurable_shift_int 1).aemeasurable f.continuous.aestronglyMeasurable]
        change ∫ y, ((F : Set ℤ).pi t).indicator (1 : (ℤ → S) → ℝ) y
            ∂((μ : Measure (ℤ → S)).map (shift (1 : ℤ))) = _
        rw [integral_indicator_one hA_meas]; rfl
      have hRHS : ∫ x, f x ∂(μ : Measure (ℤ → S)) =
          ((μ : Measure (ℤ → S)) ((F : Set ℤ).pi t)).toReal := by
        change ∫ x, ((F : Set ℤ).pi t).indicator (1 : (ℤ → S) → ℝ) x ∂(μ : Measure (ℤ → S)) = _
        rw [integral_indicator_one hA_meas]; rfl
      rw [hLHS, hRHS] at hEqReal
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hEqReal
    · intro B hB ih
      rw [measure_compl hB (measure_ne_top _ _), measure_compl hB (measure_ne_top _ _),
        measure_univ, measure_univ, ih]
    · intro B hdisj hBm ih
      rw [measure_iUnion hdisj hBm, measure_iUnion hdisj hBm]
      exact tsum_congr ih

end Existence

/-! ### Concrete nontrivial witnesses -/

section Witnesses

/-- **Nontrivial Bernoulli `g`-measure witness:** on the nontrivial space `ℤ → Bool`, the constant
`g`-function `g _ = 1 / 2` is positive and continuous and admits the fair two-sided Bernoulli
product measure as a Bernoulli `g`-measure. -/
theorem exists_nontrivial_isGMeasure_bernoulli_witness :
    let g : (ℤ → Bool) → ℝ := fun _ ↦ 1 / 2
    Nontrivial (ℤ → Bool) ∧ IsGFunction g ∧ (∀ x, 0 < g x) ∧ Continuous g ∧
      ∃ (μ : Measure (ℤ → Bool)) (_ : IsProbabilityMeasure μ),
        IsGMeasure g μ ∧ MeasureTheory.IsBernoulli (shift (1 : ℤ)) μ := by
  classical
  dsimp only
  let g : (ℤ → Bool) → ℝ := fun _ ↦ 1 / 2
  let ρ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hρ : IsProbabilityMeasure ρ := ⟨by simp [ρ, ENNReal.inv_two_add_inv_two]⟩
  let μ : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ ρ
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hshift_eq : (shift (1 : ℤ) : (ℤ → Bool) → (ℤ → Bool)) =
      MeasureTheory.coordShift (· + (1 : ℤ)) := by
    ext x i
    simp [SymbolicDynamics.FullShift.shift_apply, MeasureTheory.coordShift_apply, add_comm]
  have hBern : MeasureTheory.IsBernoulli (shift (1 : ℤ)) μ := by
    rw [hshift_eq]; exact MeasureTheory.isBernoulli_coordShift_add_one ρ
  have hg : IsGFunction g := isGFunction_iff.mpr ⟨measurable_const, fun _ ↦ by norm_num [g],
    fun _ ↦ by simp [g]⟩
  have hchain : IsGChain g μ := by
    refine isGChain_iff.mpr ⟨hμ_prob, fun k s ↦ ?_⟩
    have hind_meas := measurable_indicator_one (measurableSet_cylinder {k} (fun _ ↦ s))
    have hind_int : Integrable ((cylinder {k} (fun _ ↦ s)).indicator (1 : (ℤ → Bool) → ℝ)) μ :=
      integrable_of_measurable_of_bdd hind_meas
        ⟨1, fun x ↦ by by_cases hx : x ∈ cylinder {k} (fun _ ↦ s) <;> simp [hx]⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq cylinderEvents_le_pi hind_int
      (fun _ _ _ ↦ (integrable_const (1 / 2 : ℝ)).integrableOn) ?_
      stronglyMeasurable_const.aestronglyMeasurable).symm
    intro A hA _
    refine setIntegral_eq_of_finsetPi (integrable_const (1 / 2 : ℝ)) hind_int (fun F t hF ↦ ?_) hA
    have hnotk : k ∉ F := fun hk ↦ by have := hF hk; change k ≤ k - 1 at this; omega
    have hcyl_meas := measurableSet_cylinder {k} (fun _ ↦ s)
    have hinter : (F : Set ℤ).pi t ∩ cylinder {k} (fun _ ↦ s) =
        ((insert k F : Finset ℤ) : Set ℤ).pi (fun i ↦ if i = k then {s} else t i) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_insert,
        SymbolicDynamics.FullShift.mem_cylinder, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩ i (hik | hi)
        · rw [hik]; simp [h2 k rfl]
        · simp [show i ≠ k from fun h ↦ hnotk (h ▸ hi), h1 i hi]
      · intro h
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · simpa [show i ≠ k from fun h' ↦ hnotk (h' ▸ hi)] using h i (Or.inr hi)
        · rw [hi]; simpa using h k (Or.inl rfl)
    have hρ_sing : ρ {s} = (1 / 2 : ℝ≥0∞) := by cases s <;> simp [ρ]
    have hmeas_eq : μ ((F : Set ℤ).pi t ∩ cylinder {k} (fun _ ↦ s)) =
        (1 / 2 : ℝ≥0∞) * μ ((F : Set ℤ).pi t) := by
      rw [hinter, Measure.infinitePi_pi _ (fun i _ ↦ (Set.toFinite _).measurableSet),
        Finset.prod_insert hnotk,
        Measure.infinitePi_pi _ (fun i _ ↦ (Set.toFinite _).measurableSet)]
      simp only [↓reduceIte, hρ_sing]
      congr 1
      exact Finset.prod_congr rfl fun i hi ↦ by simp [show i ≠ k from fun h ↦ hnotk (h ▸ hi)]
    rw [setIntegral_const, setIntegral_indicator hcyl_meas]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, Measure.real, hmeas_eq,
      ENNReal.toReal_mul]
    norm_num [mul_comm]
  refine ⟨⟨⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ by simpa using congrFun h 0⟩⟩,
    hg, fun _ ↦ by norm_num [g], continuous_const, μ, hμ_prob,
    isGMeasure_iff.mpr ⟨hchain, hBern.measurePreserving⟩, hBern⟩

/-- **Non-uniqueness witness when strict positivity fails:** on `ℤ → Bool`, the continuous
nonnegative `g`-function `g x = if x 0 = x (-1) then 1 else 0` admits two distinct shift-invariant
`g`-measures, namely the Dirac point masses at the constant-`false` and constant-`true`
configurations. -/
theorem exists_nontrivial_nonpositive_gFunction_nonunique_witness :
    let g : (ℤ → Bool) → ℝ := fun x ↦ if x 0 = x (-1) then 1 else 0
    Nontrivial (ℤ → Bool) ∧ IsGFunction g ∧ Continuous g ∧
      ∃ μ₁ μ₂ : Measure (ℤ → Bool), IsGMeasure g μ₁ ∧ IsGMeasure g μ₂ ∧ μ₁ ≠ μ₂ := by
  dsimp only
  let g : (ℤ → Bool) → ℝ := fun x ↦ if x 0 = x (-1) then 1 else 0
  have hg_meas : Measurable[cylinderEvents (Set.Iic (0 : ℤ))] g := by
    have h0 : Measurable[cylinderEvents (Set.Iic (0 : ℤ))] (fun x : ℤ → Bool ↦ x 0) :=
      measurable_cylinderEvent_apply (show (0 : ℤ) ∈ Set.Iic 0 by simp)
    have hm1 : Measurable[cylinderEvents (Set.Iic (0 : ℤ))] (fun x : ℤ → Bool ↦ x (-1)) :=
      measurable_cylinderEvent_apply (show (-1 : ℤ) ∈ Set.Iic 0 by norm_num)
    have hset : MeasurableSet[cylinderEvents (Set.Iic (0 : ℤ))] {x : ℤ → Bool | x 0 = x (-1)} :=
      (h0.prodMk hm1) (measurableSet_eq_fun measurable_fst measurable_snd)
    exact measurable_const.ite hset measurable_const
  have hg : IsGFunction g := isGFunction_iff.mpr ⟨hg_meas,
    fun x ↦ by dsimp [g]; split_ifs <;> norm_num,
    fun x ↦ by cases hx : x (-1) <;> simp [g, updateCoord_same, updateCoord_of_ne, hx]⟩
  have hcont : Continuous g := by
    have hpair : Continuous (fun x : ℤ → Bool ↦ (x 0, x (-1))) :=
      (continuous_apply (0 : ℤ)).prodMk (continuous_apply (-1 : ℤ))
    have hclopen : IsClopen {x : ℤ → Bool | x 0 = x (-1)} :=
      ⟨isClosed_eq (continuous_apply 0) (continuous_apply (-1)),
        (isOpen_discrete {p : Bool × Bool | p.1 = p.2}).preimage hpair⟩
    have hEq : g = ({x : ℤ → Bool | x 0 = x (-1)}).indicator (1 : (ℤ → Bool) → ℝ) := by
      ext x; by_cases h : x 0 = x (-1) <;> simp [g, h]
    rw [hEq]
    exact continuous_indicator_one_of_isClopen hclopen
  have hdirac : ∀ b : Bool, IsGMeasure g (Measure.dirac (fun _ : ℤ ↦ b)) := fun b ↦ by
    let c : ℤ → Bool := fun _ ↦ b
    refine isGMeasure_iff.mpr ⟨isGChain_iff.mpr ⟨inferInstance, fun n s ↦ ?_⟩,
      ⟨measurable_shift_int 1, Measure.ext fun A hA ↦ by
        rw [Measure.map_apply (measurable_shift_int 1) hA,
          Measure.dirac_apply' _ (measurable_shift_int 1 hA), Measure.dirac_apply' _ hA]
        rfl⟩⟩
    have hind_meas := measurable_indicator_one (measurableSet_cylinder {n} (fun _ ↦ s))
    have hind_int : Integrable ((cylinder {n} (fun _ ↦ s)).indicator (1 : (ℤ → Bool) → ℝ))
        (Measure.dirac c) :=
      integrable_of_measurable_of_bdd hind_meas
        ⟨1, fun x ↦ by by_cases hx : x ∈ cylinder {n} (fun _ ↦ s) <;> simp [hx]⟩
    have hF_meas := hg.measurable_shift_updateCoord n s
    have hF_int : Integrable (fun x ↦ g (shift n (updateCoord x n s))) (Measure.dirac c) :=
      integrable_of_measurable_of_bdd (hF_meas.mono cylinderEvents_le_pi le_rfl)
        ⟨1, fun x ↦ by rw [abs_of_nonneg (hg.nonneg _)]; exact hg.le_one _⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq cylinderEvents_le_pi hind_int
      (fun _ _ _ ↦ hF_int.integrableOn) ?_ hF_meas.stronglyMeasurable.aestronglyMeasurable).symm
    intro A hA _
    have hA_meas : MeasurableSet A := cylinderEvents_le_pi A hA
    rw [← integral_indicator hA_meas, ← integral_indicator hA_meas,
      integral_dirac' _ _
        ((hF_meas.mono cylinderEvents_le_pi le_rfl).indicator hA_meas).stronglyMeasurable,
      integral_dirac' _ _ (hind_meas.indicator hA_meas).stronglyMeasurable]
    by_cases hc : c ∈ A
    · simp only [hc, indicator_of_mem]
      have hmem : c ∈ cylinder {n} (fun _ ↦ s) ↔ b = s := by
        simp [c, SymbolicDynamics.FullShift.mem_cylinder]
      by_cases hbs : b = s
      · subst hbs
        simp [g, c, hmem, SymbolicDynamics.FullShift.shift_apply]
      · simp [g, c, hmem, hbs, Ne.symm hbs, SymbolicDynamics.FullShift.shift_apply,
          updateCoord_same, updateCoord_of_ne]
    · simp [hc]
  refine ⟨⟨⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ by simpa using congrFun h 0⟩⟩,
    hg, hcont, Measure.dirac (fun _ ↦ false), Measure.dirac (fun _ ↦ true),
    hdirac false, hdirac true, ?_⟩
  intro hEq
  have hval := congrArg (fun ν : Measure (ℤ → Bool) ↦ ν {fun _ ↦ false}) hEq
  simp only [Measure.dirac_apply' _ (measurableSet_singleton _), mem_singleton_iff,
    indicator_of_mem, Pi.one_apply] at hval
  have hne : (fun _ : ℤ ↦ true) ≠ (fun _ : ℤ ↦ false) := fun h ↦ by simpa using congrFun h 0
  simp [hne] at hval

end Witnesses

end ProbabilityTheory
