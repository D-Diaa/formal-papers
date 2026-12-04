module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShannonMcMillan
public import PaperLib.Dynamics.IteratedFunctionSystem.SignedSimilarity
public import Mathlib.Probability.Kernel.CondDistrib

import PaperLib.MeasureTheory.Constructions.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Projection Entropy and Fiberwise Disintegration of Bernoulli Self-Similar Measures

This module develops one-cylinder partitions, projection entropy for measurable projections of
one-sided Bernoulli measures on `ℕ → ι`, and exact fiberwise disintegration along affine
similarity coding maps:

- `Dynamics.cylinderOnePartition`: the finite 1-cylinder partition of `ℕ → ι` into coordinate-0
  fibers `{ω : ℕ → ι | ω 0 = i}`, together with measurability and Bernoulli partition entropy
  `Dynamics.partitionEntropy_bernoulliSymMeasure_cylinderOnePartition`.
- `Dynamics.bernoulliProjectionEntropy`: the projection entropy
  `h_p - ∫ condInfoFun (comap π) (bernoulliSymMeasure p) (cylinderOnePartition ι)`, together
  with integrability (`Dynamics.integrable_condInfoFun_comap`), bounds
  (`Dynamics.bernoulliProjectionEntropy_nonneg`, `Dynamics.bernoulliProjectionEntropy_le_entropy`),
  and preservation `bernoulliProjectionEntropy p π = h_p` for continuous a.e.-injective
  projections into a Hausdorff Borel space (`Dynamics.bernoulliProjectionEntropy_eq_of_ae_injOn`).
- `Dynamics.condInfoFun_eq_neg_log_condDistrib_ae`: identification of `condInfoFun` with the
  negative log of the regular conditional probability kernel `ProbabilityTheory.condDistrib`.
- `Dynamics.bernoulliSymMeasure_restrict_cylinderOne` and
  `Dynamics.condDistrib_bernoulliSymMeasure_restrict_cylinderOne_ae`: restriction identity and
  self-similar fiberwise disintegration recursion for `Dynamics.affineSimCodingMap`.
- `Dynamics.exists_nontrivial_bernoulliProjectionEntropy_zero_and_pos`: separation witness on a
  nontrivial finite alphabet exhibiting both zero and strictly positive (`log 2`) projection
  entropy.

All declarations live in `namespace Dynamics` under standard Lean axioms.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal Topology

namespace Dynamics

section CylinderOnePartition

private lemma isProbabilityMeasure_discreteWeights {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    IsProbabilityMeasure (∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i) := by
  refine ⟨?_⟩
  rw [finset_sum_measure_apply]
  simp [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hp1]

/-- For probability weights `hp0 : ∀ i, 0 ≤ p i` and `hp1 : ∑ i, p i = 1`, the symbolic Bernoulli
measure `Dynamics.bernoulliSymMeasure p` is a probability measure on `ℕ → ι`. -/
theorem isProbabilityMeasure_bernoulliSymMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    IsProbabilityMeasure (bernoulliSymMeasure p) := by
  have _ := isProbabilityMeasure_discreteWeights hp0 hp1
  rw [bernoulliSymMeasure_def]
  infer_instance

/-- For probability weights `hp0` and `hp1`, `Dynamics.bernoulliSymMeasure p` is finite. -/
theorem isFiniteMeasure_bernoulliSymMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    IsFiniteMeasure (bernoulliSymMeasure p) := by
  have _ := isProbabilityMeasure_bernoulliSymMeasure hp0 hp1
  infer_instance

/-- The finite partition of `Set.univ : Set (ℕ → ι)` into 1-cylinders `{ω : ℕ → ι | ω 0 = i}`
indexed by the initial symbol `i : ι`. -/
@[expose] noncomputable def cylinderOnePartition (ι : Type*) [Fintype ι] :
    Finpartition (Set.univ : Set (ℕ → ι)) :=
  let _ := Classical.decEq (Set (ℕ → ι))
  { parts := Finset.univ.image fun i : ι ↦ {ω : ℕ → ι | ω 0 = i}
    supIndep := by
      refine Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hAB ↦ ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
      have hij : i ≠ j := fun h ↦ hAB (by rw [h])
      exact Set.disjoint_left.mpr fun ω hωi hωj ↦ hij (hωi.symm.trans hωj)
    sup_parts := by
      rw [Finset.sup_id_set_eq_sUnion]
      ext ω
      simp only [Set.mem_sUnion, Finset.mem_coe, Finset.mem_image, Finset.mem_univ,
        true_and, Set.mem_univ, iff_true]
      exact ⟨{ω' | ω' 0 = ω 0}, ⟨ω 0, rfl⟩, rfl⟩
    bot_notMem := by
      intro hbot
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hbot
      have hmem : (fun _ : ℕ ↦ i) ∈ (⊥ : Set (ℕ → ι)) := hi ▸ rfl
      exact hmem }

/-- Membership characterization for the parts of `Dynamics.cylinderOnePartition`. -/
@[simp]
lemma mem_cylinderOnePartition_parts {ι : Type*} [Fintype ι] {A : Set (ℕ → ι)} :
    A ∈ (cylinderOnePartition ι).parts ↔ ∃ i : ι, A = {ω : ℕ → ι | ω 0 = i} := by
  classical
  change A ∈ (Finset.univ.image fun i : ι ↦ {ω : ℕ → ι | ω 0 = i}) ↔ _
  simp [eq_comm]

/-- The parts finset of `Dynamics.cylinderOnePartition ι` is the image of `Finset.univ` under
`i ↦ {ω : ℕ → ι | ω 0 = i}`. -/
lemma cylinderOnePartition_parts (ι : Type*) [Fintype ι]
    [DecidableEq (Set (ℕ → ι))] :
    (cylinderOnePartition ι).parts = Finset.univ.image fun i : ι ↦ {ω : ℕ → ι | ω 0 = i} := by
  ext A
  simp [mem_cylinderOnePartition_parts, eq_comm]

private lemma wordCylinder_singleton_eq {ι : Type*} (i : ι) :
    PiNat.wordCylinder [i] = {ω : ℕ → ι | ω 0 = i} := by
  ext ω
  simp only [PiNat.mem_wordCylinder_iff, List.length_singleton, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h 0 Nat.zero_lt_one, fun h k hk ↦ by
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    exact h⟩

/-- Every part of `Dynamics.cylinderOnePartition ι` is measurable when `ι` has discrete
measurable space structure. -/
lemma measurableSet_mem_cylinderOnePartition {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {A : Set (ℕ → ι)}
    (hA : A ∈ (cylinderOnePartition ι).parts) : MeasurableSet A := by
  obtain ⟨i, rfl⟩ := mem_cylinderOnePartition_parts.mp hA
  exact measurableSet_eq_fun (measurable_pi_apply 0) measurable_const

/-- The Shannon partition entropy of `Dynamics.cylinderOnePartition ι` under
`Dynamics.bernoulliSymMeasure p` equals `-∑ i, p i * Real.log (p i)`. -/
theorem partitionEntropy_bernoulliSymMeasure_cylinderOnePartition {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    MeasureTheory.partitionEntropy (bernoulliSymMeasure p) (cylinderOnePartition ι) =
      -∑ i : ι, p i * Real.log (p i) := by
  classical
  rw [MeasureTheory.partitionEntropy_def, cylinderOnePartition_parts]
  rw [Finset.sum_image fun i _ j _ hij ↦ by
    have hmem : (fun _ : ℕ ↦ i) ∈ {ω : ℕ → ι | ω 0 = j} := hij ▸ rfl
    exact hmem]
  have hterm (i : ι) : Real.negMulLog ((bernoulliSymMeasure p).real {ω : ℕ → ι | ω 0 = i}) =
      -(p i * Real.log (p i)) := by
    rw [← wordCylinder_singleton_eq i, Measure.real,
      bernoulliSymMeasure_wordCylinder hp0 hp1 [i], wordProd_cons, wordProd_nil, mul_one,
      ENNReal.toReal_ofReal (hp0 i), Real.negMulLog]
    ring
  simp_rw [hterm, Finset.sum_neg_distrib]

end CylinderOnePartition

section ProjectionEntropy

/-- Projection entropy of the Bernoulli shift on `ℕ → ι` relative to a map `π : (ℕ → ι) → Y`:
`h_p - ∫ condInfoFun (comap π) (bernoulliSymMeasure p) (cylinderOnePartition ι)`. -/
@[expose] noncomputable def bernoulliProjectionEntropy {ι Y : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSpace Y] (p : ι → ℝ) (π : (ℕ → ι) → Y) : ℝ :=
  -∑ i : ι, p i * Real.log (p i) -
    ∫ ω, MeasureTheory.condInfoFun (MeasurableSpace.comap π ‹MeasurableSpace Y›)
      (bernoulliSymMeasure p) (cylinderOnePartition ι) ω ∂(bernoulliSymMeasure p)

/-- Definitional expansion of `Dynamics.bernoulliProjectionEntropy`. -/
lemma bernoulliProjectionEntropy_def {ι Y : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSpace Y] (p : ι → ℝ) (π : (ℕ → ι) → Y) :
    bernoulliProjectionEntropy p π =
      -∑ i : ι, p i * Real.log (p i) -
        ∫ ω, MeasureTheory.condInfoFun (MeasurableSpace.comap π ‹MeasurableSpace Y›)
          (bernoulliSymMeasure p) (cylinderOnePartition ι) ω ∂(bernoulliSymMeasure p) := rfl

private lemma condExp_indicator_ae_mem_Icc {Ω : Type*} {𝒢 m₀ : MeasurableSpace Ω}
    (μ : Measure[m₀] Ω) [IsProbabilityMeasure μ] (h𝒢 : 𝒢 ≤ m₀) {A : Set Ω}
    (hA : MeasurableSet A) :
    ∀ᵐ ω ∂μ, 0 ≤ μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] ω ∧
      μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] ω ≤ 1 := by
  have h0 : 0 ≤ᵐ[μ] μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] :=
    condExp_nonneg (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have h1 : μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] ≤ᵐ[μ] μ[fun _ : Ω ↦ (1 : ℝ) | 𝒢] :=
    condExp_mono ((integrable_const (1 : ℝ)).indicator hA) (integrable_const (1 : ℝ))
      (Eventually.of_forall fun ω ↦ by by_cases h : ω ∈ A <;> simp [h])
  have hc : μ[fun _ : Ω ↦ (1 : ℝ) | 𝒢] = fun _ ↦ (1 : ℝ) := condExp_const (μ := μ) h𝒢 (1 : ℝ)
  filter_upwards [h0, h1] with ω hω0 hω1
  exact ⟨hω0, by rwa [hc] at hω1⟩

private lemma condExp_indicator_ae_pos_of_mem {Ω : Type*} {𝒢 m₀ : MeasurableSpace Ω}
    (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] (h𝒢 : 𝒢 ≤ m₀) {A : Set Ω}
    (hA : MeasurableSet A) :
    ∀ᵐ ω ∂μ, ω ∈ A → 0 < μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] ω := by
  set S : Set Ω := {ω : Ω | μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] ω ≤ 0}
  have hS_𝒢 : MeasurableSet[𝒢] S := by
    have hce : Measurable[𝒢] (μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢]) :=
      stronglyMeasurable_condExp.measurable
    exact hce measurableSet_Iic
  have hS_meas : MeasurableSet S := h𝒢 S hS_𝒢
  have hint_eq : ∫ ω in S, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ =
      ∫ ω in S, μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] ω ∂μ :=
    (setIntegral_condExp h𝒢 ((integrable_const (1 : ℝ)).indicator hA) hS_𝒢).symm
  have hint_nonpos : ∫ ω in S, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ ≤ 0 := by
    rw [hint_eq]
    exact setIntegral_nonpos hS_meas fun ω hω ↦ hω
  have hAS_zero : μ (A ∩ S) = 0 := by
    have hreal : μ.real (A ∩ S) = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      have h1 : μ.real (A ∩ S) = ∫ ω in S, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
        rw [setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
      linarith
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal
    exact hreal.resolve_right (measure_ne_top μ _)
  have hae : ∀ᵐ ω ∂μ, ω ∉ A ∩ S := by rw [ae_iff]; simpa using hAS_zero
  filter_upwards [hae] with ω hω hωA
  by_contra hle
  exact hω ⟨hωA, not_lt.mp hle⟩

private lemma negMulLog_le_one_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.negMulLog x ≤ 1 := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · simp
  · have hlog : -Real.log x ≤ x⁻¹ - 1 := by
      rw [← Real.log_inv]
      exact Real.log_le_sub_one_of_pos (inv_pos.mpr hxpos)
    calc Real.negMulLog x = x * (-Real.log x) := by rw [Real.negMulLog]; ring
      _ ≤ x * (x⁻¹ - 1) := mul_le_mul_of_nonneg_left hlog hx0
      _ = 1 - x := by field_simp [hxpos.ne']
      _ ≤ 1 := by linarith

private lemma lintegral_indicator_negLog_clamped_le {Ω : Type*} {𝒢 m₀ : MeasurableSpace Ω}
    (μ : Measure[m₀] Ω) [IsProbabilityMeasure μ] (h𝒢 : 𝒢 ≤ m₀) {A : Set Ω}
    (hA : MeasurableSet A) :
    ∫⁻ ω, ENNReal.ofReal (A.indicator (fun x ↦
      -Real.log (max 0 (min 1 (μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] x)))) ω) ∂μ ≤
      ENNReal.ofReal (Real.negMulLog (μ.real A)) := by
  let c : Ω → ℝ := fun x ↦ max 0 (min 1 (μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] x))
  let f : Ω → ℝ := A.indicator fun x ↦ -Real.log (c x)
  have hc_meas_𝒢 : Measurable[𝒢] c :=
    measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
  have hc_meas : Measurable c := hc_meas_𝒢.mono h𝒢 le_rfl
  have hc0 : ∀ x, 0 ≤ c x := fun x ↦ le_max_left _ _
  have hc1 : ∀ x, c x ≤ 1 := fun x ↦ max_le zero_le_one (min_le_left _ _)
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ Set.indicator_nonneg (fun y _ ↦ by
    rcases eq_or_lt_of_le (hc0 y) with h0 | hpos
    · rw [← h0, Real.log_zero, neg_zero]
    · exact neg_nonneg.mpr (Real.log_nonpos hpos.le (hc1 y))) x
  have hc_ae_eq : μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] =ᵐ[μ] c := by
    filter_upwards [condExp_indicator_ae_mem_Icc μ h𝒢 hA] with ω ⟨h0, h1⟩
    simp only [c, min_eq_right h1, max_eq_right h0]
  have hnegMul_int : Integrable (fun ω ↦ Real.negMulLog (c ω)) μ := by
    refine Integrable.of_bound
      ((Real.continuous_negMulLog.measurable.comp hc_meas).aestronglyMeasurable) 1
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.negMulLog_nonneg (hc0 ω) (hc1 ω))]
    exact negMulLog_le_one_of_mem_Icc (hc0 ω) (hc1 ω)
  have hc_int : Integrable c μ :=
    Integrable.of_bound hc_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hc0 ω)]; exact hc1 ω)
  have hjensen : ∫ ω, Real.negMulLog (c ω) ∂μ ≤ Real.negMulLog (μ.real A) := by
    have hj := Real.concaveOn_negMulLog.le_map_integral
      Real.continuous_negMulLog.continuousOn isClosed_Ici
      (Eventually.of_forall fun ω ↦ (hc0 ω : c ω ∈ Set.Ici (0 : ℝ))) hc_int hnegMul_int
    have hmean : ∫ ω, c ω ∂μ = μ.real A := by
      rw [← integral_congr_ae hc_ae_eq, integral_condExp h𝒢,
        integral_indicator_const _ hA, smul_eq_mul, mul_one]
    rwa [hmean] at hj
  let B : ℕ → Set Ω := fun k ↦ {ω : Ω | 1 / ((k : ℝ) + 1) ≤ c ω}
  have hB_meas_𝒢 (k : ℕ) : MeasurableSet[𝒢] (B k) := hc_meas_𝒢 measurableSet_Ici
  have hB_meas (k : ℕ) : MeasurableSet (B k) := h𝒢 _ (hB_meas_𝒢 k)
  have hstep (k : ℕ) :
      ∫⁻ ω, ENNReal.ofReal ((B k).indicator f ω) ∂μ ≤
        ENNReal.ofReal (Real.negMulLog (μ.real A)) := by
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε_pos : 0 < ε := by positivity
    have hε_le : ε ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    let g : Ω → ℝ := (B k).indicator fun x ↦ -Real.log (c x)
    have hg_meas_𝒢 : Measurable[𝒢] g :=
      (hc_meas_𝒢.log.neg).indicator (hB_meas_𝒢 k)
    have hg_sm_𝒢 : StronglyMeasurable[𝒢] g := hg_meas_𝒢.stronglyMeasurable
    have hg_bd : ∀ ω, ‖g ω‖ ≤ -Real.log ε := fun ω ↦ by
      dsimp only [g]
      by_cases hω : ω ∈ B k
      · rw [Set.indicator_of_mem hω, Real.norm_eq_abs,
          abs_of_nonneg (neg_nonneg.mpr (Real.log_nonpos (hε_pos.trans_le hω).le (hc1 ω)))]
        exact neg_le_neg (Real.log_le_log hε_pos hω)
      · rw [Set.indicator_of_notMem hω, norm_zero]
        exact neg_nonneg.mpr (Real.log_nonpos hε_pos.le hε_le)
    have hint_prod : Integrable (A.indicator (fun _ ↦ (1 : ℝ)) * g) μ := by
      refine Integrable.of_bound
        ((((measurable_const.indicator hA).mul (hg_meas_𝒢.mono h𝒢 le_rfl))).aestronglyMeasurable)
        (-Real.log ε) (Eventually.of_forall fun ω ↦ ?_)
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      have ha1 : |A.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := by
        by_cases hω : ω ∈ A <;> simp [hω]
      calc |A.indicator (fun _ ↦ (1 : ℝ)) ω| * |g ω|
          ≤ 1 * ‖g ω‖ := by
            rw [Real.norm_eq_abs]
            exact mul_le_mul ha1 le_rfl (abs_nonneg _) zero_le_one
        _ ≤ -Real.log ε := by rw [one_mul]; exact hg_bd ω
    have hmul_eq : A.indicator (fun _ ↦ (1 : ℝ)) * g = (B k).indicator f := by
      ext ω
      by_cases hωB : ω ∈ B k <;> by_cases hωA : ω ∈ A <;> simp [f, g, hωB, hωA]
    have hint_Bk : Integrable ((B k).indicator f) μ := hmul_eq ▸ hint_prod
    have hce_mul : μ[A.indicator (fun _ ↦ (1 : ℝ)) * g | 𝒢] =ᵐ[μ]
        μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] * g :=
      condExp_mul_of_aestronglyMeasurable_right hg_sm_𝒢.aestronglyMeasurable hint_prod
        ((integrable_const (1 : ℝ)).indicator hA)
    have hle_negMul : ∀ ω, c ω * g ω ≤ Real.negMulLog (c ω) := fun ω ↦ by
      dsimp only [g]
      by_cases hωB : ω ∈ B k
      · rw [Set.indicator_of_mem hωB, Real.negMulLog]; ring_nf; rfl
      · rw [Set.indicator_of_notMem hωB, mul_zero]
        exact Real.negMulLog_nonneg (hc0 ω) (hc1 ω)
    have hint_cg : Integrable (fun ω ↦ c ω * g ω) μ := by
      have hce_int : Integrable (μ[A.indicator (fun _ ↦ (1 : ℝ)) * g | 𝒢]) μ :=
        integrable_condExp
      refine hce_int.congr ?_
      filter_upwards [hce_mul, hc_ae_eq] with ω hω1 hω2
      change μ[A.indicator (fun _ ↦ (1 : ℝ)) * g | 𝒢] ω = c ω * g ω
      rw [hω1, Pi.mul_apply, hω2]
    have hint_le : ∫ ω, (B k).indicator f ω ∂μ ≤ Real.negMulLog (μ.real A) := by
      calc ∫ ω, (B k).indicator f ω ∂μ
          = ∫ ω, (A.indicator (fun _ ↦ (1 : ℝ)) * g) ω ∂μ := by rw [hmul_eq]
        _ = ∫ ω, μ[A.indicator (fun _ ↦ (1 : ℝ)) * g | 𝒢] ω ∂μ := (integral_condExp h𝒢).symm
        _ = ∫ ω, μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] ω * g ω ∂μ :=
            integral_congr_ae hce_mul
        _ = ∫ ω, c ω * g ω ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [hc_ae_eq] with ω hω
            rw [hω]
        _ ≤ ∫ ω, Real.negMulLog (c ω) ∂μ := integral_mono hint_cg hnegMul_int hle_negMul
        _ ≤ Real.negMulLog (μ.real A) := hjensen
    have hBk_nn : 0 ≤ᵐ[μ] (B k).indicator f :=
      Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun x _ ↦ hf_nn x) ω
    rw [← ofReal_integral_eq_lintegral_ofReal hint_Bk hBk_nn]
    exact ENNReal.ofReal_le_ofReal hint_le
  have hsup_ae : (fun ω ↦ ⨆ k : ℕ, ENNReal.ofReal ((B k).indicator f ω)) =ᵐ[μ]
      fun ω ↦ ENNReal.ofReal (f ω) := by
    have hpos_ae : ∀ᵐ ω ∂μ, ω ∈ A → 0 < c ω := by
      filter_upwards [condExp_indicator_ae_pos_of_mem μ h𝒢 hA, hc_ae_eq] with ω hpos heq hωA
      rw [← heq]
      exact hpos hωA
    filter_upwards [hpos_ae] with ω hωpos
    by_cases hωA : ω ∈ A
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (hωpos hωA)
      have hωB : ω ∈ B k := hk.le
      refine le_antisymm (iSup_le fun j ↦ ENNReal.ofReal_le_ofReal ?_) ?_
      · by_cases hωj : ω ∈ B j <;> simp [hωj, hf_nn ω]
      · exact le_iSup_of_le k (by rw [Set.indicator_of_mem hωB])
    · have hf0 : f ω = 0 := Set.indicator_of_notMem hωA _
      refine le_antisymm (iSup_le fun j ↦ ENNReal.ofReal_le_ofReal ?_) ?_
      · by_cases hωj : ω ∈ B j <;> simp [hωj, hf0]
      · rw [hf0, ENNReal.ofReal_zero]; exact zero_le
  have hmono : Monotone fun (k : ℕ) (ω : Ω) ↦ ENNReal.ofReal ((B k).indicator f ω) := by
    intro k l hkl ω
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hωk : ω ∈ B k
    · have hωl : ω ∈ B l := by
        have hle : (1 : ℝ) / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by gcongr)
        exact hle.trans hωk
      rw [Set.indicator_of_mem hωk, Set.indicator_of_mem hωl]
    · rw [Set.indicator_of_notMem hωk]
      exact Set.indicator_nonneg (fun x _ ↦ hf_nn x) ω
  have hmeas_sup (k : ℕ) : Measurable fun ω ↦ ENNReal.ofReal ((B k).indicator f ω) :=
    ENNReal.measurable_ofReal.comp
      (((hc_meas.log.neg).indicator hA).indicator (hB_meas k))
  rw [← lintegral_congr_ae hsup_ae, lintegral_iSup hmeas_sup hmono]
  exact iSup_le hstep

/-- For any measurable map `π : (ℕ → ι) → Y` and probability weights `p`, the conditional
information function `condInfoFun (comap π) (bernoulliSymMeasure p) (cylinderOnePartition ι)`
is integrable. -/
theorem integrable_condInfoFun_comap {ι Y : Type*} [Fintype ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace Y]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {π : (ℕ → ι) → Y} (hπ : Measurable π) :
    Integrable (MeasureTheory.condInfoFun (MeasurableSpace.comap π ‹MeasurableSpace Y›)
      (bernoulliSymMeasure p) (cylinderOnePartition ι)) (bernoulliSymMeasure p) := by
  have _ := isProbabilityMeasure_bernoulliSymMeasure hp0 hp1
  have h𝒢 : MeasurableSpace.comap π ‹MeasurableSpace Y› ≤ MeasurableSpace.pi := hπ.comap_le
  have hdef : MeasureTheory.condInfoFun (MeasurableSpace.comap π ‹MeasurableSpace Y›)
      (bernoulliSymMeasure p) (cylinderOnePartition ι) =
      fun ω ↦ ∑ A ∈ (cylinderOnePartition ι).parts, A.indicator (fun x ↦
        -Real.log (max 0 (min 1 ((bernoulliSymMeasure p)[A.indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap π ‹MeasurableSpace Y›] x)))) ω :=
    funext (MeasureTheory.condInfoFun_def _ _ _)
  rw [hdef]
  refine integrable_finsetSum _ fun A hA ↦ ?_
  have hAm : MeasurableSet A := measurableSet_mem_cylinderOnePartition hA
  let f : (ℕ → ι) → ℝ := A.indicator fun x ↦
    -Real.log (max 0 (min 1 ((bernoulliSymMeasure p)[A.indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap π ‹MeasurableSpace Y›] x)))
  have hc_meas : Measurable fun x ↦
      max 0 (min 1 ((bernoulliSymMeasure p)[A.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap π ‹MeasurableSpace Y›] x)) :=
    measurable_const.max (measurable_const.min
      ((stronglyMeasurable_condExp.mono h𝒢).measurable))
  have hf_meas : Measurable f := (hc_meas.log.neg).indicator hAm
  have hf_nn : ∀ ω, 0 ≤ f ω := fun ω ↦ Set.indicator_nonneg (fun x _ ↦ by
    let c := max 0 (min 1 ((bernoulliSymMeasure p)[A.indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap π ‹MeasurableSpace Y›] x))
    have hc0 : 0 ≤ c := le_max_left _ _
    have hc1 : c ≤ 1 := max_le zero_le_one (min_le_left _ _)
    change 0 ≤ -Real.log c
    rcases eq_or_lt_of_le hc0 with h0 | hpos
    · rw [← h0, Real.log_zero, neg_zero]
    · exact neg_nonneg.mpr (Real.log_nonpos hpos.le hc1)) ω
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  have henorm : (fun ω ↦ ‖f ω‖ₑ) = fun ω ↦ ENNReal.ofReal (f ω) := by
    ext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn ω)]
  rw [HasFiniteIntegral, henorm]
  exact (lintegral_indicator_negLog_clamped_le (bernoulliSymMeasure p) h𝒢 hAm).trans_lt
    ENNReal.ofReal_lt_top

/-- The integral of `condInfoFun (comap π) (bernoulliSymMeasure p) (cylinderOnePartition ι)`
is nonnegative. -/
lemma integral_condInfoFun_comap_nonneg {ι Y : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSpace Y]
    (p : ι → ℝ) (π : (ℕ → ι) → Y) :
    0 ≤ ∫ ω, MeasureTheory.condInfoFun (MeasurableSpace.comap π ‹MeasurableSpace Y›)
      (bernoulliSymMeasure p) (cylinderOnePartition ι) ω ∂(bernoulliSymMeasure p) :=
  integral_nonneg (MeasureTheory.condInfoFun_nonneg _ _ _)

/-- The integral of `condInfoFun (comap π) (bernoulliSymMeasure p) (cylinderOnePartition ι)`
is bounded above by the Bernoulli entropy `-∑ i, p i * Real.log (p i)`. -/
theorem integral_condInfoFun_comap_le {ι Y : Type*} [Fintype ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace Y]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {π : (ℕ → ι) → Y} (hπ : Measurable π) :
    ∫ ω, MeasureTheory.condInfoFun (MeasurableSpace.comap π ‹MeasurableSpace Y›)
      (bernoulliSymMeasure p) (cylinderOnePartition ι) ω ∂(bernoulliSymMeasure p) ≤
      -∑ i : ι, p i * Real.log (p i) := by
  have _ := isProbabilityMeasure_bernoulliSymMeasure hp0 hp1
  have h𝒢 : MeasurableSpace.comap π ‹MeasurableSpace Y› ≤ MeasurableSpace.pi := hπ.comap_le
  let g : Set (ℕ → ι) → (ℕ → ι) → ℝ := fun A x ↦
    A.indicator (fun y ↦
      -Real.log (max 0 (min 1 ((bernoulliSymMeasure p)[A.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap π ‹MeasurableSpace Y›] y)))) x
  have hg_nn (A : Set (ℕ → ι)) (ω : ℕ → ι) : 0 ≤ g A ω := by
    refine Set.indicator_nonneg (fun x _ ↦ ?_) ω
    let c := max 0 (min 1 ((bernoulliSymMeasure p)[A.indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap π ‹MeasurableSpace Y›] x))
    have hc0 : 0 ≤ c := le_max_left _ _
    have hc1 : c ≤ 1 := max_le zero_le_one (min_le_left _ _)
    change 0 ≤ -Real.log c
    rcases eq_or_lt_of_le hc0 with h0 | hpos
    · rw [← h0, Real.log_zero, neg_zero]
    · exact neg_nonneg.mpr (Real.log_nonpos hpos.le hc1)
  have hg_int (A : Set (ℕ → ι)) (hA : A ∈ (cylinderOnePartition ι).parts) :
      Integrable (g A) (bernoulliSymMeasure p) := by
    have hAm : MeasurableSet A := measurableSet_mem_cylinderOnePartition hA
    have hc_meas : Measurable fun x ↦
        max 0 (min 1 ((bernoulliSymMeasure p)[A.indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap π ‹MeasurableSpace Y›] x)) :=
      measurable_const.max (measurable_const.min
        ((stronglyMeasurable_condExp.mono h𝒢).measurable))
    have hf_meas : Measurable (g A) := (hc_meas.log.neg).indicator hAm
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    have henorm : (fun ω ↦ ‖g A ω‖ₑ) = fun ω ↦ ENNReal.ofReal (g A ω) := by
      ext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nn A ω)]
    rw [HasFiniteIntegral, henorm]
    exact (lintegral_indicator_negLog_clamped_le (bernoulliSymMeasure p) h𝒢 hAm).trans_lt
      ENNReal.ofReal_lt_top
  have hdef : (fun ω ↦ MeasureTheory.condInfoFun (MeasurableSpace.comap π ‹MeasurableSpace Y›)
      (bernoulliSymMeasure p) (cylinderOnePartition ι) ω) =
      fun ω ↦ ∑ A ∈ (cylinderOnePartition ι).parts, g A ω :=
    funext (MeasureTheory.condInfoFun_def _ _ _)
  rw [hdef, integral_finsetSum _ hg_int,
    ← partitionEntropy_bernoulliSymMeasure_cylinderOnePartition hp0 hp1,
    MeasureTheory.partitionEntropy_def]
  refine Finset.sum_le_sum fun A hA ↦ ?_
  have hAm : MeasurableSet A := measurableSet_mem_cylinderOnePartition hA
  have hnn : 0 ≤ᵐ[bernoulliSymMeasure p] g A := Eventually.of_forall (hg_nn A)
  have hbound := lintegral_indicator_negLog_clamped_le (bernoulliSymMeasure p) h𝒢 hAm
  rw [← ofReal_integral_eq_lintegral_ofReal (hg_int A hA) hnn] at hbound
  have hle1 : (bernoulliSymMeasure p).real A ≤ 1 :=
    (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ
  exact (ENNReal.ofReal_le_ofReal_iff
    (Real.negMulLog_nonneg measureReal_nonneg hle1)).mp hbound

/-- Projection entropy of any measurable projection of a Bernoulli measure is nonnegative. -/
theorem bernoulliProjectionEntropy_nonneg {ι Y : Type*} [Fintype ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace Y]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {π : (ℕ → ι) → Y} (hπ : Measurable π) :
    0 ≤ bernoulliProjectionEntropy p π := by
  rw [bernoulliProjectionEntropy_def]
  linarith [integral_condInfoFun_comap_le hp0 hp1 hπ]

/-- Projection entropy is bounded above by the full Bernoulli entropy
`-∑ i, p i * Real.log (p i)`. -/
theorem bernoulliProjectionEntropy_le_entropy {ι Y : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSpace Y]
    (p : ι → ℝ) (π : (ℕ → ι) → Y) :
    bernoulliProjectionEntropy p π ≤ -∑ i : ι, p i * Real.log (p i) := by
  rw [bernoulliProjectionEntropy_def]
  linarith [integral_condInfoFun_comap_nonneg p π]

/-- Constant projections have zero Bernoulli projection entropy. -/
theorem bernoulliProjectionEntropy_const {ι Y : Type*} [Fintype ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace Y]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (y₀ : Y) :
    bernoulliProjectionEntropy p (fun _ : ℕ → ι ↦ y₀) = 0 := by
  have _ := isProbabilityMeasure_bernoulliSymMeasure hp0 hp1
  have hbot : MeasurableSpace.comap (fun _ : ℕ → ι ↦ y₀) ‹MeasurableSpace Y› = ⊥ :=
    MeasurableSpace.comap_const y₀
  rw [bernoulliProjectionEntropy_def, hbot,
    integral_congr_ae (MeasureTheory.condInfoFun_bot_ae_eq_infoFun (bernoulliSymMeasure p)
      fun _ hA ↦ measurableSet_mem_cylinderOnePartition hA),
    MeasureTheory.integral_infoFun_eq_partitionEntropy _
      (fun _ hA ↦ measurableSet_mem_cylinderOnePartition hA),
    partitionEntropy_bernoulliSymMeasure_cylinderOnePartition hp0 hp1, sub_self]

/-- If `π : (ℕ → ι) → Y` is continuous into a Hausdorff Borel space `Y` and injective
on a `bernoulliSymMeasure p`-full set `S`, then `bernoulliProjectionEntropy p π = h_p`. -/
theorem bernoulliProjectionEntropy_eq_of_ae_injOn {ι Y : Type*} [Fintype ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [BorelSpace ι]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {π : (ℕ → ι) → Y} (hπ : Continuous π)
    (hinj : ∃ S : Set (ℕ → ι), bernoulliSymMeasure p Sᶜ = 0 ∧ Set.InjOn π S) :
    bernoulliProjectionEntropy p π = -∑ i : ι, p i * Real.log (p i) := by
  have _ : DiscreteMeasurableSpace ι := ⟨fun s ↦ (isOpen_discrete s).measurableSet⟩
  have _ := isProbabilityMeasure_bernoulliSymMeasure hp0 hp1
  have _ : PolishSpace ι := inferInstance
  have _ : PolishSpace (ℕ → ι) := inferInstance
  have _ : BorelSpace (ℕ → ι) := inferInstance
  have _ : T2Space (ℕ → ι) := inferInstance
  have _ : (bernoulliSymMeasure p).InnerRegular := inferInstance
  obtain ⟨S, hSc, hSinj⟩ := hinj
  obtain ⟨N, hSN, hNmeas, hN0⟩ := exists_measurable_superset_of_null hSc
  let S₁ : Set (ℕ → ι) := Nᶜ
  have hS₁_meas : MeasurableSet S₁ := hNmeas.compl
  have hS₁_sub : S₁ ⊆ S := Set.compl_subset_comm.mp hSN
  have hS₁_compl : bernoulliSymMeasure p S₁ᶜ = 0 := by simpa [S₁] using hN0
  have h𝒢 : MeasurableSpace.comap π ‹MeasurableSpace Y› ≤ MeasurableSpace.pi :=
    hπ.measurable.comap_le
  have hpart_ae (A : Set (ℕ → ι)) (hA : A ∈ (cylinderOnePartition ι).parts) :
      (bernoulliSymMeasure p)[A.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap π ‹MeasurableSpace Y›] =ᵐ[bernoulliSymMeasure p]
        A.indicator (fun _ ↦ (1 : ℝ)) := by
    have hAm : MeasurableSet A := measurableSet_mem_cylinderOnePartition hA
    have hAS_meas : MeasurableSet (A ∩ S₁) := hAm.inter hS₁_meas
    have hAS_ne_top : bernoulliSymMeasure p (A ∩ S₁) ≠ ∞ := measure_ne_top _ _
    have hex (k : ℕ) : ∃ K : Set (ℕ → ι), K ⊆ A ∩ S₁ ∧ IsCompact K ∧
        bernoulliSymMeasure p ((A ∩ S₁) \ K) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
      refine hAS_meas.exists_isCompact_sdiff_lt hAS_ne_top ?_
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    choose K hK_sub hK_comp hK_lt using hex
    let B : Set Y := ⋃ k : ℕ, π '' K k
    have hB_meas : MeasurableSet B := MeasurableSet.iUnion fun k ↦
      ((hK_comp k).image hπ).isClosed.measurableSet
    have hpreB_𝒢 : MeasurableSet[MeasurableSpace.comap π ‹MeasurableSpace Y›] (π ⁻¹' B) :=
      ⟨B, hB_meas, rfl⟩
    have hpreB_meas : MeasurableSet (π ⁻¹' B) := h𝒢 _ hpreB_𝒢
    have hdiff_zero : bernoulliSymMeasure p ((A ∩ S₁) \ ⋃ k : ℕ, K k) = 0 := by
      refine le_antisymm ?_ zero_le
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      rw [zero_add]
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hε)
      have hsub : (A ∩ S₁) \ (⋃ j : ℕ, K j) ⊆ (A ∩ S₁) \ K k := fun ω ⟨h1, h2⟩ ↦
        ⟨h1, fun hkω ↦ h2 (Set.mem_iUnion.mpr ⟨k, hkω⟩)⟩
      exact ((measure_mono hsub).trans (hK_lt k).le).trans
        ((ENNReal.ofReal_le_ofReal hk.le).trans_eq ENNReal.ofReal_coe_nnreal)
    have hnull_union :
        bernoulliSymMeasure p (S₁ᶜ ∪ ((A ∩ S₁) \ ⋃ k : ℕ, K k)) = 0 := by
      refine le_antisymm ?_ zero_le
      exact (measure_union_le _ _).trans_eq (by rw [hS₁_compl, hdiff_zero, add_zero])
    have hae_iff : ∀ᵐ ω ∂(bernoulliSymMeasure p), ω ∈ π ⁻¹' B ↔ ω ∈ A := by
      have hae_not : ∀ᵐ ω ∂(bernoulliSymMeasure p),
          ω ∉ S₁ᶜ ∪ ((A ∩ S₁) \ ⋃ k : ℕ, K k) := by
        rw [ae_iff, show {a : ℕ → ι | ¬a ∉ S₁ᶜ ∪ ((A ∩ S₁) \ ⋃ k : ℕ, K k)} =
          S₁ᶜ ∪ ((A ∩ S₁) \ ⋃ k : ℕ, K k) from by ext a; exact not_not]
        exact hnull_union
      filter_upwards [hae_not] with ω hω
      have hωS₁ : ω ∈ S₁ := by
        by_contra h
        exact hω (Or.inl h)
      constructor
      · intro hωB
        rcases Set.mem_iUnion.mp hωB with ⟨k, ω', hω'K, hπeq⟩
        have hω'AS : ω' ∈ A ∩ S₁ := hK_sub k hω'K
        have hωeq : ω' = ω := hSinj (hS₁_sub hω'AS.2) (hS₁_sub hωS₁) hπeq
        exact hωeq ▸ hω'AS.1
      · intro hωA
        have hωK : ω ∈ ⋃ k : ℕ, K k := by
          by_contra hnot
          exact hω (Or.inr ⟨⟨hωA, hωS₁⟩, hnot⟩)
        rcases Set.mem_iUnion.mp hωK with ⟨k, hωKk⟩
        exact Set.mem_iUnion.mpr ⟨k, ω, hωKk, rfl⟩
    have hind_ae : A.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[bernoulliSymMeasure p]
        (π ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hae_iff] with ω hω
      by_cases hAω : ω ∈ A
      · have hBω : ω ∈ π ⁻¹' B := hω.mpr hAω
        simp [hAω, hBω]
      · have hBω : ω ∉ π ⁻¹' B := fun h ↦ hAω (hω.mp h)
        simp [hAω, hBω]
    have hsm_B : StronglyMeasurable[MeasurableSpace.comap π ‹MeasurableSpace Y›]
        ((π ⁻¹' B).indicator (fun _ ↦ (1 : ℝ))) :=
      stronglyMeasurable_const.indicator hpreB_𝒢
    have hce_B : (bernoulliSymMeasure p)[(π ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap π ‹MeasurableSpace Y›] =
        (π ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) :=
      condExp_of_stronglyMeasurable h𝒢 hsm_B ((integrable_const (1 : ℝ)).indicator hpreB_meas)
    exact (condExp_congr_ae hind_ae).trans ((EventuallyEq.of_eq hce_B).trans hind_ae.symm)
  have hzero_ae : MeasureTheory.condInfoFun (MeasurableSpace.comap π ‹MeasurableSpace Y›)
      (bernoulliSymMeasure p) (cylinderOnePartition ι) =ᵐ[bernoulliSymMeasure p]
      fun _ ↦ (0 : ℝ) := by
    have hall : ∀ᵐ ω ∂(bernoulliSymMeasure p),
        ∀ A ∈ ((cylinderOnePartition ι).parts : Set (Set (ℕ → ι))),
          (bernoulliSymMeasure p)[A.indicator (fun _ ↦ (1 : ℝ)) |
            MeasurableSpace.comap π ‹MeasurableSpace Y›] ω =
            A.indicator (fun _ ↦ (1 : ℝ)) ω := by
      rw [ae_ball_iff (cylinderOnePartition ι).parts.countable_toSet]
      exact hpart_ae
    filter_upwards [hall] with ω hω
    have hA_mem : {ω' : ℕ → ι | ω' 0 = ω 0} ∈ (cylinderOnePartition ι).parts :=
      mem_cylinderOnePartition_parts.mpr ⟨ω 0, rfl⟩
    rw [MeasureTheory.condInfoFun_apply_of_mem _ _ hA_mem (rfl : ω 0 = ω 0), hω _ hA_mem,
      Set.indicator_of_mem (rfl : ω 0 = ω 0)]
    simp
  rw [bernoulliProjectionEntropy_def, integral_congr_ae hzero_ae]
  simp

end ProjectionEntropy

section ConditionalDistributionAndRecursion

/-- Almost-everywhere identification of the conditional information function with `-log` of the
regular conditional probability `ProbabilityTheory.condDistrib id π (bernoulliSymMeasure p)`. -/
theorem condInfoFun_eq_neg_log_condDistrib_ae {ι Y : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace Y]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {π : (ℕ → ι) → Y} (hπ : Measurable π) :
    ∀ᵐ ω ∂(bernoulliSymMeasure p),
      MeasureTheory.condInfoFun (MeasurableSpace.comap π ‹MeasurableSpace Y›)
        (bernoulliSymMeasure p) (cylinderOnePartition ι) ω =
        -Real.log ((@ProbabilityTheory.condDistrib (ℕ → ι) Y (ℕ → ι)
          inferInstance inferInstance inferInstance inferInstance inferInstance id π
          (bernoulliSymMeasure p) (isFiniteMeasure_bernoulliSymMeasure hp0 hp1)
          (π ω)).real {ω' : ℕ → ι | ω' 0 = ω 0}) := by
  have _ := isProbabilityMeasure_bernoulliSymMeasure hp0 hp1
  have h𝒢 : MeasurableSpace.comap π ‹MeasurableSpace Y› ≤ MeasurableSpace.pi := hπ.comap_le
  have hcd_all : ∀ᵐ ω ∂(bernoulliSymMeasure p), ∀ i : ι,
      (ProbabilityTheory.condDistrib id π (bernoulliSymMeasure p) (π ω)).real
        {ω' : ℕ → ι | ω' 0 = i} =
        (bernoulliSymMeasure p)[({ω' : ℕ → ι | ω' 0 = i}).indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap π ‹MeasurableSpace Y›] ω := by
    rw [ae_all_iff]
    intro i
    have hAi : MeasurableSet {ω' : ℕ → ι | ω' 0 = i} :=
      measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
    exact ProbabilityTheory.condDistrib_ae_eq_condExp hπ measurable_id hAi
  have hIcc_all : ∀ᵐ ω ∂(bernoulliSymMeasure p), ∀ i : ι,
      0 ≤ (bernoulliSymMeasure p)[({ω' : ℕ → ι | ω' 0 = i}).indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap π ‹MeasurableSpace Y›] ω ∧
        (bernoulliSymMeasure p)[({ω' : ℕ → ι | ω' 0 = i}).indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap π ‹MeasurableSpace Y›] ω ≤ 1 := by
    rw [ae_all_iff]
    intro i
    have hAi : MeasurableSet {ω' : ℕ → ι | ω' 0 = i} :=
      measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
    exact condExp_indicator_ae_mem_Icc (bernoulliSymMeasure p) h𝒢 hAi
  filter_upwards [hcd_all, hIcc_all] with ω hcd hIcc
  have hA_mem : {ω' : ℕ → ι | ω' 0 = ω 0} ∈ (cylinderOnePartition ι).parts :=
    mem_cylinderOnePartition_parts.mpr ⟨ω 0, rfl⟩
  rw [MeasureTheory.condInfoFun_apply_of_mem _ _ hA_mem (rfl : ω 0 = ω 0)]
  obtain ⟨h0, h1⟩ := hIcc (ω 0)
  rw [min_eq_right h1, max_eq_right h0, hcd (ω 0)]

/-- Exact restriction formula for `Dynamics.bernoulliSymMeasure p` onto the 1-cylinder
`{ω : ℕ → ι | ω 0 = i}`:
`(bernoulliSymMeasure p).restrict {ω | ω 0 = i} =
  ENNReal.ofReal (p i) • (bernoulliSymMeasure p).map (seqPrepend i)`. -/
theorem bernoulliSymMeasure_restrict_cylinderOne {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (i : ι) :
    (bernoulliSymMeasure p).restrict {ω : ℕ → ι | ω 0 = i} =
      ENNReal.ofReal (p i) • (bernoulliSymMeasure p).map (seqPrepend i) := by
  classical
  have _ := isProbabilityMeasure_bernoulliSymMeasure hp0 hp1
  let A : Set (ℕ → ι) := {ω : ℕ → ι | ω 0 = i}
  have hprep : Measurable (seqPrepend i : (ℕ → ι) → ℕ → ι) := measurable_seqAppendWord [i]
  refine MeasureTheory.measure_ext_of_wordCylinder fun w ↦ ?_
  rw [Measure.restrict_apply (PiNat.measurableSet_wordCylinder w), smul_apply, smul_eq_mul,
    Measure.map_apply hprep (PiNat.measurableSet_wordCylinder w)]
  cases w with
  | nil =>
    rw [PiNat.wordCylinder_nil, Set.univ_inter, Set.preimage_univ, measure_univ, mul_one,
      ← wordCylinder_singleton_eq i, bernoulliSymMeasure_wordCylinder hp0 hp1 [i],
      wordProd_cons, wordProd_nil, mul_one]
  | cons j u =>
    have hpre_eq : seqPrepend i ⁻¹' PiNat.wordCylinder (j :: u) =
        if i = j then PiNat.wordCylinder u else ∅ := by
      ext ω
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
        simp only [Set.mem_preimage, PiNat.mem_wordCylinder_iff, List.length_cons]
        constructor
        · intro h k hk
          simpa [seqPrepend_succ] using h (k + 1) (Nat.succ_lt_succ hk)
        · intro h k hk
          cases k with
          | zero => simp [seqPrepend_zero]
          | succ m => simpa [seqPrepend_succ] using h m (Nat.succ_lt_succ_iff.mp hk)
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hij h).elim)]
        simp only [Set.mem_preimage, PiNat.mem_wordCylinder_iff, List.length_cons]
        constructor
        · intro h
          exfalso
          have h0 := h 0 (Nat.zero_lt_succ u.length)
          simp only [seqPrepend_zero, List.getElem_cons_zero] at h0
          exact hij h0
        · intro h; exact False.elim h
    by_cases hij : i = j
    · subst hij
      have hsub : PiNat.wordCylinder (i :: u) ⊆ A := fun ω hω ↦ by
        simpa [A] using PiNat.mem_wordCylinder_iff.mp hω 0 (Nat.zero_lt_succ u.length)
      rw [Set.inter_eq_left.mpr hsub, bernoulliSymMeasure_wordCylinder hp0 hp1 (i :: u),
        wordProd_cons, ENNReal.ofReal_mul (hp0 i), hpre_eq,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        bernoulliSymMeasure_wordCylinder hp0 hp1 u]
    · have hinter : PiNat.wordCylinder (j :: u) ∩ A = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, PiNat.mem_wordCylinder_iff, List.length_cons, A,
          Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hω hj
        exact hij (hj.symm.trans (hω 0 (Nat.zero_lt_succ u.length)))
      rw [hinter, measure_empty, hpre_eq, ite_eq_right_iff.mpr (fun h ↦ (hij h).elim),
        measure_empty, mul_zero]

/-- **Self-similar fiberwise disintegration recursion**: for an affine similarity IFS on `ℝ` with
`0 < |r_i| < 1` and probability weights `p`, the conditional measure `η y` of
`bernoulliSymMeasure p` given `π y = affineSimCodingMap r t ω` satisfies
`(η y).restrict {ω | ω 0 = i} =`
`ENNReal.ofReal ((η y).real {ω | ω 0 = i}) • (η ((y - t i) / r i)).map (seqPrepend i)`
for `ν = π_* (bernoulliSymMeasure p)`-almost every `y`. -/
theorem condDistrib_bernoulliSymMeasure_restrict_cylinderOne_ae {ι : Type*} [Fintype ι]
    [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t p : ι → ℝ} (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (i : ι) :
    let π := affineSimCodingMap r t
    let m := bernoulliSymMeasure p
    let ν := m.map π
    let η := @ProbabilityTheory.condDistrib (ℕ → ι) ℝ (ℕ → ι)
      inferInstance inferInstance inferInstance inferInstance inferInstance id π m
      (isFiniteMeasure_bernoulliSymMeasure hp0 hp1)
    ∀ᵐ y ∂ν, (η y).restrict {ω : ℕ → ι | ω 0 = i} =
      ENNReal.ofReal ((η y).real {ω : ℕ → ι | ω 0 = i}) •
        (η ((y - t i) / r i)).map (seqPrepend i) := by
  intro π m ν η
  have _ := isProbabilityMeasure_bernoulliSymMeasure hp0 hp1
  have hπ : Measurable π := measurable_affineSimCodingMap_abs hr0 hr1
  have _ : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map_iff hπ.aemeasurable |>.mpr
    inferInstance
  let A : Set (ℕ → ι) := {ω : ℕ → ι | ω 0 = i}
  have hA : MeasurableSet A := measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  have hprep : Measurable (seqPrepend i : (ℕ → ι) → ℕ → ι) := measurable_seqAppendWord [i]
  let S : ℝ → ℝ := affineSimIFS r t i
  let T : ℝ → ℝ := fun y ↦ (y - t i) / r i
  have hS : Measurable S :=
    (isContractingSimilarity_abs_affineSimIFS hr0 hr1 i).continuous.measurable
  have hT : Measurable T := (measurable_id.sub measurable_const).div_const _
  have hr_ne : r i ≠ 0 := abs_pos.mp (hr0 i)
  have hTS (x : ℝ) : T (S x) = x := by
    simp only [T, S, affineSimIFS_apply]
    field_simp [hr_ne]
    ring
  have hπ_prep (ω : ℕ → ι) : π (seqPrepend i ω) = S (π ω) :=
    affineSimCodingMap_seqPrepend_abs hr0 hr1 i ω
  have hwd_eq : ν.withDensity (fun y ↦ η y A) = (m.restrict A).map π := by
    ext E hE
    rw [withDensity_apply _ hE, Measure.map_apply hπ hE, Measure.restrict_apply (hπ hE),
      setLIntegral_map hE (Kernel.measurable_coe η hA) hπ,
      ProbabilityTheory.setLIntegral_preimage_condDistrib hπ measurable_id.aemeasurable hA hE,
      Set.preimage_id, Set.inter_comm]
  have hword (w : List ι) : ∀ᵐ y ∂ν,
      ((η y).restrict A) (PiNat.wordCylinder w) =
        (ENNReal.ofReal ((η y).real A) • (η (T y)).map (seqPrepend i))
          (PiNat.wordCylinder w) := by
    let W := PiNat.wordCylinder w
    have hW : MeasurableSet W := PiNat.measurableSet_wordCylinder w
    have hf1_m : Measurable fun y ↦ η y (W ∩ A) := Kernel.measurable_coe η (hW.inter hA)
    have hf2_m : Measurable fun y ↦ η y A * η (T y) (seqPrepend i ⁻¹' W) :=
      (Kernel.measurable_coe η hA).mul
        ((Kernel.measurable_coe η (hprep hW)).comp hT)
    have hae : (fun y ↦ η y (W ∩ A)) =ᵐ[ν]
        fun y ↦ η y A * η (T y) (seqPrepend i ⁻¹' W) := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hf1_m hf2_m fun E hE _ ↦ ?_
      have hLHS : ∫⁻ y in E, η y (W ∩ A) ∂ν =
          ENNReal.ofReal (p i) * m (π ⁻¹' (S ⁻¹' E) ∩ seqPrepend i ⁻¹' W) := by
        rw [setLIntegral_map hE hf1_m hπ,
          ProbabilityTheory.setLIntegral_preimage_condDistrib hπ measurable_id.aemeasurable
            (hW.inter hA) hE,
          Set.preimage_id, ← Set.inter_assoc, ← Measure.restrict_apply ((hπ hE).inter hW),
          bernoulliSymMeasure_restrict_cylinderOne hp0 hp1 i, smul_apply, smul_eq_mul,
          Measure.map_apply hprep ((hπ hE).inter hW), Set.preimage_inter,
          show seqPrepend i ⁻¹' (π ⁻¹' E) = π ⁻¹' (S ⁻¹' E) by ext ω; simp [hπ_prep]]
      have hRHS : ∫⁻ y in E, η y A * η (T y) (seqPrepend i ⁻¹' W) ∂ν =
          ENNReal.ofReal (p i) * m (π ⁻¹' (S ⁻¹' E) ∩ seqPrepend i ⁻¹' W) := by
        let g : ℝ → ℝ≥0∞ := fun y ↦ η (T y) (seqPrepend i ⁻¹' W)
        have hg_m : Measurable g := (Kernel.measurable_coe η (hprep hW)).comp hT
        have hcomp : m.map (π ∘ seqPrepend i) = ν.map S := by
          rw [show π ∘ seqPrepend i = S ∘ π from funext hπ_prep,
            ← Measure.map_map hS hπ]
        calc ∫⁻ y in E, η y A * g y ∂ν
            = ∫⁻ y in E, g y ∂(ν.withDensity (fun y ↦ η y A)) :=
                (setLIntegral_withDensity_eq_setLIntegral_mul ν (Kernel.measurable_coe η hA)
                  hg_m hE).symm
          _ = ∫⁻ y in E, g y ∂((m.restrict A).map π) := by rw [hwd_eq]
          _ = ∫⁻ y in E, g y ∂(ENNReal.ofReal (p i) • (m.map (seqPrepend i)).map π) := by
                rw [bernoulliSymMeasure_restrict_cylinderOne hp0 hp1 i,
                  Measure.map_smul _ hπ.aemeasurable]
          _ = ENNReal.ofReal (p i) * ∫⁻ y in E, g y ∂(ν.map S) := by
                rw [Measure.map_map hπ hprep, hcomp, Measure.restrict_smul,
                  lintegral_smul_measure, smul_eq_mul]
          _ = ENNReal.ofReal (p i) * ∫⁻ x in S ⁻¹' E, g (S x) ∂ν := by
                rw [setLIntegral_map hE hg_m hS]
          _ = ENNReal.ofReal (p i) * ∫⁻ x in S ⁻¹' E, η x (seqPrepend i ⁻¹' W) ∂ν := by
                simp_rw [g, hTS]
          _ = ENNReal.ofReal (p i) *
                ∫⁻ ω in π ⁻¹' (S ⁻¹' E), η (π ω) (seqPrepend i ⁻¹' W) ∂m := by
                rw [setLIntegral_map (hS hE) (Kernel.measurable_coe η (hprep hW)) hπ]
          _ = ENNReal.ofReal (p i) * m (π ⁻¹' (S ⁻¹' E) ∩ seqPrepend i ⁻¹' W) := by
                rw [ProbabilityTheory.setLIntegral_preimage_condDistrib hπ
                  measurable_id.aemeasurable (hprep hW) (hS hE), Set.preimage_id]
      exact hLHS.trans hRHS.symm
    filter_upwards [hae] with y hy
    rw [Measure.restrict_apply hW, smul_apply, smul_eq_mul,
      Measure.map_apply hprep hW, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top (η y) A)]
    exact hy
  have hword_all : ∀ᵐ y ∂ν, ∀ w : List ι,
      ((η y).restrict A) (PiNat.wordCylinder w) =
        (ENNReal.ofReal ((η y).real A) • (η (T y)).map (seqPrepend i))
          (PiNat.wordCylinder w) :=
    ae_all_iff.mpr hword
  filter_upwards [hword_all] with y hy
  exact MeasureTheory.measure_ext_of_wordCylinder hy

end ConditionalDistributionAndRecursion

section SeparationWitness

private lemma affineSimCodingMap_oneThird_mem_Icc (ω : ℕ → Fin 2) :
    0 ≤ affineSimCodingMap (fun _ : Fin 2 ↦ (1 / 3 : ℝ)) (fun i : Fin 2 ↦ (i : ℝ)) ω ∧
      affineSimCodingMap (fun _ : Fin 2 ↦ (1 / 3 : ℝ)) (fun i : Fin 2 ↦ (i : ℝ)) ω ≤
        (3 / 2 : ℝ) := by
  have hr0 : ∀ i : Fin 2, (0 : ℝ) < |(1 / 3 : ℝ)| := fun _ ↦ by norm_num
  have hr1 : ∀ i : Fin 2, |(1 / 3 : ℝ)| < 1 := fun _ ↦ by norm_num
  have hsum := summable_affineSimCoding_term_abs
    (r := fun _ : Fin 2 ↦ (1 / 3 : ℝ)) (t := fun i : Fin 2 ↦ (i : ℝ)) hr0 hr1 ω
  have hgeom : Summable (fun n : ℕ ↦ ((1 / 3 : ℝ) ^ n)) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [affineSimCodingMap_def]
  constructor
  · refine tsum_nonneg fun n ↦ mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ by norm_num)
  · have hle : ∀ n : ℕ, ((ω n : ℕ) : ℝ) * ∏ _k ∈ Finset.range n, (1 / 3 : ℝ) ≤ (1 / 3 : ℝ) ^ n :=
      fun n ↦ by
        rw [Finset.prod_const, Finset.card_range]
        have hcast : ((ω n : ℕ) : ℝ) ≤ 1 := by
          exact_mod_cast Nat.le_of_lt_succ (ω n).isLt
        exact mul_le_of_le_one_left (by positivity) hcast
    calc ∑' n : ℕ, ((ω n : ℕ) : ℝ) * ∏ _k ∈ Finset.range n, (1 / 3 : ℝ)
        ≤ ∑' n : ℕ, (1 / 3 : ℝ) ^ n := hsum.tsum_le_tsum hle hgeom
      _ = (1 - (1 / 3 : ℝ))⁻¹ := tsum_geometric_of_lt_one (by norm_num) (by norm_num)
      _ = 3 / 2 := by norm_num

private lemma injective_affineSimCodingMap_oneThird :
    Function.Injective
      (affineSimCodingMap (fun _ : Fin 2 ↦ (1 / 3 : ℝ)) (fun i : Fin 2 ↦ (i : ℝ))) := by
  have hr0 : ∀ i : Fin 2, (0 : ℝ) < |(1 / 3 : ℝ)| := fun _ ↦ by norm_num
  have hr1 : ∀ i : Fin 2, |(1 / 3 : ℝ)| < 1 := fun _ ↦ by norm_num
  have heq (ω : ℕ → Fin 2) :
      affineSimCodingMap (fun _ : Fin 2 ↦ (1 / 3 : ℝ)) (fun i : Fin 2 ↦ (i : ℝ)) ω =
        (1 / 3 : ℝ) * affineSimCodingMap (fun _ : Fin 2 ↦ (1 / 3 : ℝ))
          (fun i : Fin 2 ↦ (i : ℝ)) (seqShift ω) + ((ω 0 : ℕ) : ℝ) := by
    have h1 := affineSimCodingMap_seqPrepend_abs hr0 hr1
      (t := fun i : Fin 2 ↦ (i : ℝ)) (ω 0) (seqShift ω)
    rw [seqPrepend_zero_seqShift, affineSimIFS_apply] at h1
    exact h1
  have hshift_eq : ∀ ω₁ ω₂ : ℕ → Fin 2,
      affineSimCodingMap (fun _ : Fin 2 ↦ (1 / 3 : ℝ)) (fun i : Fin 2 ↦ (i : ℝ)) ω₁ =
        affineSimCodingMap (fun _ : Fin 2 ↦ (1 / 3 : ℝ)) (fun i : Fin 2 ↦ (i : ℝ)) ω₂ →
      ω₁ 0 = ω₂ 0 ∧
        affineSimCodingMap (fun _ : Fin 2 ↦ (1 / 3 : ℝ)) (fun i : Fin 2 ↦ (i : ℝ)) (seqShift ω₁) =
          affineSimCodingMap (fun _ : Fin 2 ↦ (1 / 3 : ℝ))
            (fun i : Fin 2 ↦ (i : ℝ)) (seqShift ω₂) := by
    intro ω₁ ω₂ h
    have h01 := affineSimCodingMap_oneThird_mem_Icc (seqShift ω₁)
    have h02 := affineSimCodingMap_oneThird_mem_Icc (seqShift ω₂)
    have e1 := heq ω₁
    have e2 := heq ω₂
    have hfirst : ω₁ 0 = ω₂ 0 := by
      rcases (by omega : ω₁ 0 = 0 ∨ ω₁ 0 = 1) with h1 | h1 <;>
        rcases (by omega : ω₂ 0 = 0 ∨ ω₂ 0 = 1) with h2 | h2
      · rw [h1, h2]
      · exfalso
        rw [h1, Fin.val_zero, Nat.cast_zero, add_zero] at e1
        rw [h2, Fin.val_one, Nat.cast_one] at e2
        linarith
      · exfalso
        rw [h1, Fin.val_one, Nat.cast_one] at e1
        rw [h2, Fin.val_zero, Nat.cast_zero, add_zero] at e2
        linarith
      · rw [h1, h2]
    refine ⟨hfirst, ?_⟩
    rw [hfirst] at e1
    linarith
  intro ω₁ ω₂ hπ
  funext n
  induction n generalizing ω₁ ω₂ with
  | zero => exact (hshift_eq ω₁ ω₂ hπ).1
  | succ n ih => exact ih (hshift_eq ω₁ ω₂ hπ).2

/-- Separation witness on the nontrivial alphabet `Fin 2` with uniform weights `1 / 2`: the
constant projection has projection entropy `0`, whereas the middle-thirds Cantor coding map has
projection entropy `Real.log 2 > 0`. -/
theorem exists_nontrivial_bernoulliProjectionEntropy_zero_and_pos :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (_ : Nontrivial ι)
      (_ : TopologicalSpace ι) (_ : DiscreteTopology ι)
      (_ : MeasurableSpace ι) (_ : DiscreteMeasurableSpace ι)
      (p : ι → ℝ), (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      ∃ (π₀ π₁ : (ℕ → ι) → ℝ), Continuous π₀ ∧ Continuous π₁ ∧
        bernoulliProjectionEntropy p π₀ = 0 ∧
        bernoulliProjectionEntropy p π₁ = Real.log 2 ∧
        0 < bernoulliProjectionEntropy p π₁ := by
  let _ : TopologicalSpace (Fin 2) := ⊥
  have _ : DiscreteTopology (Fin 2) := ⟨rfl⟩
  have _ : BorelSpace (Fin 2) := inferInstance
  let p : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hp0 : ∀ i : Fin 2, 0 ≤ p i := fun _ ↦ by norm_num
  have hp1 : ∑ i : Fin 2, p i = 1 := by norm_num
  let π₀ : (ℕ → Fin 2) → ℝ := fun _ ↦ (0 : ℝ)
  let π₁ : (ℕ → Fin 2) → ℝ :=
    affineSimCodingMap (fun _ : Fin 2 ↦ (1 / 3 : ℝ)) (fun i : Fin 2 ↦ (i : ℝ))
  have hπ₁_cont : Continuous π₁ := continuous_affineSimCodingMap_abs
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  have hπ₁_ent : bernoulliProjectionEntropy p π₁ = Real.log 2 := by
    rw [bernoulliProjectionEntropy_eq_of_ae_injOn hp0 hp1 hπ₁_cont
      ⟨Set.univ, by simp, injective_affineSimCodingMap_oneThird.injOn⟩]
    simp only [p, Fin.sum_univ_two]
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
    ring
  refine ⟨Fin 2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, p, hp0, hp1, π₀, π₁, continuous_const, hπ₁_cont,
    bernoulliProjectionEntropy_const hp0 hp1 0, hπ₁_ent,
    hπ₁_ent ▸ Real.log_pos one_lt_two⟩

end SeparationWitness

end Dynamics
