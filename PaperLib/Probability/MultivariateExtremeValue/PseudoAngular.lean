module

public import PaperLib.Probability.MultivariateExtremeValue.AngularMeasure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Pseudo-Angular Decomposition, Normalized Block Maxima, and Exponent Pushforward

This module develops the pseudo-angular decomposition, componentwise normalized block maxima,
and homogeneous spectral exponent pushforward measure on `Fin d → ℝ`, together with the
inclusion–exclusion characterization of weak convergence to `mevMeasure H` and the elementary
equivalence between pointwise sublevel convergence and multivariate regular variation:

1. **Pseudo-radius and pseudo-angle**: `pseudoRadius z = ∑ i, z i`,
   `pseudoAngle z = (pseudoRadius z)⁻¹ • z`, and the conditional angular probability law
   `condPseudoAngleLaw μ u` on `Fin d → ℝ` given `u < pseudoRadius z`.
2. **Normalized block maxima**: the componentwise normalized block-maximum law `normBlockMax μ n`
   and bundled `blockMaxLaw μ n : ProbabilityMeasure (Fin d → ℝ)`, with exact sublevel product
   identity `measureReal_normBlockMax_sublevel`.
3. **Exponent pushforward measure**: `expMeasurePush H` realizing the homogeneous spectral measure
   on `Fin d → ℝ` as the pushforward of `spectralIntensity H` along `(t, w) ↦ ((d : ℝ) / t) • w`,
   computing `expMeasurePush H {z | ∃ i, x i < z i} = ENNReal.ofReal (exponentMeasure H x)`
   and radial–angular product integrals over `{z | r < pseudoRadius z}`.
4. **Unit Fréchet marginal positivity & block-maxima equivalences**:
   `ae_pos_of_map_eq_frechetMeasure`, `pos_measure_pseudoRadius_gt_of_map_eq_frechetMeasure`,
   `tendsto_mevMeasure_iff_forall_sublevel`, and `tendsto_blockMaxLaw_sublevel_iff_regVar`.

## Main declarations

* `ProbabilityTheory.AngularMeasure.toProbabilityMeasure`,
  `ProbabilityTheory.pseudoRadius`, `ProbabilityTheory.pseudoAngle`,
  `ProbabilityTheory.condPseudoAngleLaw`, `ProbabilityTheory.normBlockMax`,
  `ProbabilityTheory.blockMaxLaw`, `ProbabilityTheory.expMeasurePush`.
* `ProbabilityTheory.measureReal_normBlockMax_sublevel`,
  `ProbabilityTheory.expMeasurePush_union_gt`,
  `ProbabilityTheory.measureReal_expMeasurePush_union_gt`,
  `ProbabilityTheory.ae_nonneg_expMeasurePush`,
  `ProbabilityTheory.measureReal_expMeasurePush_pseudoRadius_gt`,
  `ProbabilityTheory.setIntegral_expMeasurePush_pseudoRadius_gt`.
* `ProbabilityTheory.ae_pos_of_map_eq_frechetMeasure`,
  `ProbabilityTheory.pos_measure_pseudoRadius_gt_of_map_eq_frechetMeasure`.
* `ProbabilityTheory.tendsto_mevMeasure_iff_forall_sublevel`,
  `ProbabilityTheory.tendsto_blockMaxLaw_sublevel_iff_regVar`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Pseudo-Radius, Pseudo-Angle, and Normalized Block Maxima -/

/-- View a bundled `AngularMeasure d` as a `ProbabilityMeasure (Fin d → ℝ)`. -/
def AngularMeasure.toProbabilityMeasure {d : ℕ} (H : AngularMeasure d) :
    ProbabilityMeasure (Fin d → ℝ) :=
  ⟨H.measure, inferInstance⟩

/-- Underlying measure of `AngularMeasure.toProbabilityMeasure`. -/
@[simp]
theorem AngularMeasure.coe_toProbabilityMeasure {d : ℕ} (H : AngularMeasure d) :
    ((H.toProbabilityMeasure : ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ)) =
      H.measure := rfl

/-- The `ℓ¹` pseudo-radius `R(z) = ∑ i, z i` on `Fin d → ℝ`. -/
def pseudoRadius {d : ℕ} (z : Fin d → ℝ) : ℝ := ∑ i : Fin d, z i

/-- Definitional unfolding of `ProbabilityTheory.pseudoRadius`. -/
theorem pseudoRadius_def {d : ℕ} (z : Fin d → ℝ) : pseudoRadius z = ∑ i : Fin d, z i := rfl

/-- Continuity of `ProbabilityTheory.pseudoRadius`. -/
@[fun_prop]
theorem continuous_pseudoRadius {d : ℕ} : Continuous (pseudoRadius (d := d)) :=
  continuous_finsetSum _ fun i _ ↦ continuous_apply i

/-- Measurability of `ProbabilityTheory.pseudoRadius`. -/
@[fun_prop]
theorem measurable_pseudoRadius {d : ℕ} : Measurable (pseudoRadius (d := d)) :=
  continuous_pseudoRadius.measurable

/-- Scalar homogeneity of `ProbabilityTheory.pseudoRadius`. -/
@[simp]
theorem pseudoRadius_smul {d : ℕ} (c : ℝ) (z : Fin d → ℝ) :
    pseudoRadius (c • z) = c * pseudoRadius z := by
  simp only [pseudoRadius_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- Nonnegativity of `pseudoRadius z` when all coordinates of `z` are nonnegative. -/
theorem pseudoRadius_nonneg {d : ℕ} {z : Fin d → ℝ} (hz : ∀ i : Fin d, 0 ≤ z i) :
    0 ≤ pseudoRadius z :=
  Finset.sum_nonneg fun i _ ↦ hz i

/-- Every vector on `simplexSet d` has `pseudoRadius` equal to `1`. -/
theorem pseudoRadius_eq_one_of_mem_simplexSet {d : ℕ} {w : Fin d → ℝ} (hw : w ∈ simplexSet d) :
    pseudoRadius w = 1 := by
  rw [pseudoRadius_def]; exact (mem_simplexSet_iff.mp hw).2

/-- The pseudo-angular projection `W(z) = (pseudoRadius z)⁻¹ • z` on `Fin d → ℝ` (defaulting to
`0` when `pseudoRadius z = 0`). -/
def pseudoAngle {d : ℕ} (z : Fin d → ℝ) : Fin d → ℝ :=
  (pseudoRadius z)⁻¹ • z

/-- Definitional unfolding of `ProbabilityTheory.pseudoAngle`. -/
theorem pseudoAngle_def {d : ℕ} (z : Fin d → ℝ) : pseudoAngle z = (pseudoRadius z)⁻¹ • z := rfl

/-- Measurability of `ProbabilityTheory.pseudoAngle`. -/
@[fun_prop]
theorem measurable_pseudoAngle {d : ℕ} : Measurable (pseudoAngle (d := d)) := by
  rw [show (pseudoAngle (d := d)) = fun z ↦ (pseudoRadius z)⁻¹ • z from rfl]
  exact measurable_pseudoRadius.inv.smul measurable_id

/-- Continuity of `pseudoAngle` wherever `pseudoRadius z ≠ 0`. -/
theorem continuousAt_pseudoAngle {d : ℕ} {z : Fin d → ℝ} (hz : pseudoRadius z ≠ 0) :
    ContinuousAt (pseudoAngle (d := d)) z :=
  (continuous_pseudoRadius.continuousAt.inv₀ hz).smul continuousAt_id

/-- Scale invariance of `pseudoAngle` under nonzero scaling. -/
@[simp]
theorem pseudoAngle_smul {d : ℕ} {c : ℝ} (hc : c ≠ 0) (z : Fin d → ℝ) :
    pseudoAngle (c • z) = pseudoAngle z := by
  ext i
  simp only [pseudoAngle_def, pseudoRadius_smul, Pi.smul_apply, smul_eq_mul, mul_inv]
  by_cases hr : pseudoRadius z = 0
  · simp [hr]
  · field_simp [hc, hr]

/-- When `z` is coordinatewise nonnegative with strictly positive `pseudoRadius`, `pseudoAngle z`
lies in `simplexSet d`. -/
theorem pseudoAngle_mem_simplexSet {d : ℕ} {z : Fin d → ℝ} (hz : ∀ i : Fin d, 0 ≤ z i)
    (hr : 0 < pseudoRadius z) : pseudoAngle z ∈ simplexSet d := by
  rw [mem_simplexSet_iff]
  refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hr.le) (hz i), ?_⟩
  simp only [pseudoAngle_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← pseudoRadius_def]
  exact inv_mul_cancel₀ hr.ne'

/-- Reconstruction `pseudoRadius z • pseudoAngle z = z` whenever `pseudoRadius z ≠ 0`. -/
theorem pseudoRadius_smul_pseudoAngle {d : ℕ} {z : Fin d → ℝ} (hr : pseudoRadius z ≠ 0) :
    pseudoRadius z • pseudoAngle z = z := by
  rw [pseudoAngle_def, smul_smul, mul_inv_cancel₀ hr, one_smul]

/-- Conditional law of the pseudo-angle `pseudoAngle z` given radial exceedance
`u < pseudoRadius z`, bundled as a `ProbabilityMeasure (Fin d → ℝ)` (defaulting to `dirac 0` when
the conditioning event has zero or infinite measure). -/
def condPseudoAngleLaw {d : ℕ} (μ : Measure (Fin d → ℝ)) (u : ℝ) :
    ProbabilityMeasure (Fin d → ℝ) :=
  let s : Set (Fin d → ℝ) := {z | u < pseudoRadius z}
  if h : μ s ≠ 0 ∧ μ s ≠ ∞ then
    (⟨(μ[|s]).map pseudoAngle, by
      have : IsProbabilityMeasure μ[|s] := cond_isProbabilityMeasure_of_finite h.1 h.2
      infer_instance⟩ : ProbabilityMeasure (Fin d → ℝ))
  else (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure (Fin d → ℝ))

/-- Definitional unfolding of `ProbabilityTheory.condPseudoAngleLaw`. -/
theorem condPseudoAngleLaw_def {d : ℕ} (μ : Measure (Fin d → ℝ)) (u : ℝ) :
    condPseudoAngleLaw μ u =
      let s : Set (Fin d → ℝ) := {z | u < pseudoRadius z}
      if h : μ s ≠ 0 ∧ μ s ≠ ∞ then
        (⟨(μ[|s]).map pseudoAngle, by
          have : IsProbabilityMeasure μ[|s] := cond_isProbabilityMeasure_of_finite h.1 h.2
          infer_instance⟩ : ProbabilityMeasure (Fin d → ℝ))
      else (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure (Fin d → ℝ)) := rfl

/-- On finite measures, when `0 < μ {z | u < pseudoRadius z}`, `condPseudoAngleLaw μ u` equals
`(μ[|{z | u < pseudoRadius z}]).map pseudoAngle`. -/
theorem coe_condPseudoAngleLaw_of_pos {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    {u : ℝ} (hpos : 0 < μ {z | u < pseudoRadius z}) :
    ((condPseudoAngleLaw μ u : ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ)) =
      (μ[|{z | u < pseudoRadius z}]).map pseudoAngle := by
  rw [condPseudoAngleLaw_def]
  dsimp only
  rw [dite_eq_left ⟨hpos.ne', measure_ne_top μ _⟩]
  rfl

/-- Positive scaling law for `condPseudoAngleLaw`: for `0 < c`,
`condPseudoAngleLaw (μ.map (c • ·)) u = condPseudoAngleLaw μ (u / c)`. -/
theorem condPseudoAngleLaw_map_smul {d : ℕ} (μ : Measure (Fin d → ℝ)) {c : ℝ} (hc : 0 < c)
    (u : ℝ) : condPseudoAngleLaw (μ.map (c • ·)) u = condPseudoAngleLaw μ (u / c) := by
  have hm_smul : Measurable (fun z : Fin d → ℝ ↦ c • z) := measurable_id.const_smul c
  have hm_s1 : MeasurableSet {z : Fin d → ℝ | u < pseudoRadius z} :=
    measurableSet_lt measurable_const measurable_pseudoRadius
  have hm_s2 : MeasurableSet {z : Fin d → ℝ | u / c < pseudoRadius z} :=
    measurableSet_lt measurable_const measurable_pseudoRadius
  have hpre : (fun z : Fin d → ℝ ↦ c • z) ⁻¹' {z | u < pseudoRadius z} =
      {z | u / c < pseudoRadius z} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, pseudoRadius_smul]
    exact (div_lt_iff₀' hc).symm
  have hμ_eq : (μ.map (c • ·)) {z | u < pseudoRadius z} = μ {z | u / c < pseudoRadius z} := by
    rw [Measure.map_apply hm_smul hm_s1, hpre]
  rw [condPseudoAngleLaw_def, condPseudoAngleLaw_def]
  dsimp only
  by_cases h : μ {z | u / c < pseudoRadius z} ≠ 0 ∧ μ {z | u / c < pseudoRadius z} ≠ ∞
  · have h' : (μ.map (c • ·)) {z | u < pseudoRadius z} ≠ 0 ∧
        (μ.map (c • ·)) {z | u < pseudoRadius z} ≠ ∞ := hμ_eq ▸ h
    rw [dite_eq_left h', dite_eq_left h]
    apply Subtype.ext
    refine Measure.ext fun t ht ↦ ?_
    rw [Measure.map_apply measurable_pseudoAngle ht, Measure.map_apply measurable_pseudoAngle ht,
      cond_apply hm_s1, cond_apply hm_s2, hμ_eq]
    congr 1
    rw [Measure.map_apply hm_smul (hm_s1.inter (measurable_pseudoAngle ht)), Set.preimage_inter,
      hpre]
    congr 1
    ext z
    simp [Set.mem_preimage, pseudoAngle_smul hc.ne']
  · have h' : ¬ ((μ.map (c • ·)) {z | u < pseudoRadius z} ≠ 0 ∧
        (μ.map (c • ·)) {z | u < pseudoRadius z} ≠ ∞) := fun h1 ↦ h (hμ_eq ▸ h1)
    rw [dite_eq_right h', dite_eq_right h]

/-- Distribution of the `n`-fold normalized componentwise block maximum `n⁻¹ • (max_{k} Z_k)` for
i.i.d. draws from `μ` (defaulting to `dirac 0` at `n = 0`). -/
def normBlockMax {d : ℕ} (μ : Measure (Fin d → ℝ)) (n : ℕ) : Measure (Fin d → ℝ) :=
  if hn : 0 < n then
    (Measure.pi fun _ : Fin n ↦ μ).map fun (Z : Fin n → Fin d → ℝ) (i : Fin d) ↦
      (n : ℝ)⁻¹ * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun k ↦ Z k i
  else Measure.dirac 0

/-- Definitional unfolding of `ProbabilityTheory.normBlockMax`. -/
theorem normBlockMax_def {d : ℕ} (μ : Measure (Fin d → ℝ)) (n : ℕ) :
    normBlockMax μ n = if hn : 0 < n then
      (Measure.pi fun _ : Fin n ↦ μ).map fun (Z : Fin n → Fin d → ℝ) (i : Fin d) ↦
        (n : ℝ)⁻¹ * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun k ↦ Z k i
    else Measure.dirac 0 := rfl

/-- For any probability measure `μ`, `normBlockMax μ n` is a probability measure. -/
instance instIsProbabilityMeasureNormBlockMax {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] (n : ℕ) : IsProbabilityMeasure (normBlockMax μ n) := by
  rw [normBlockMax_def]
  split_ifs with hn
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  · infer_instance

/-- Bundled `ProbabilityMeasure` of the `n`-fold normalized componentwise block maximum under `μ`.
-/
def blockMaxLaw {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (n : ℕ) :
    ProbabilityMeasure (Fin d → ℝ) :=
  ⟨normBlockMax μ n, inferInstance⟩

/-- Definitional unfolding of `ProbabilityTheory.blockMaxLaw`. -/
theorem blockMaxLaw_def {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (n : ℕ) :
    blockMaxLaw μ n = ⟨normBlockMax μ n, inferInstance⟩ := rfl

/-- Underlying measure of `ProbabilityTheory.blockMaxLaw`. -/
@[simp]
theorem coe_blockMaxLaw {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (n : ℕ) :
    ((blockMaxLaw μ n : ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ)) =
      normBlockMax μ n := rfl

/-- Exact product formula for the joint sublevel CDF of `normBlockMax μ n` (`0 < n`):
`(normBlockMax μ n).real {z | ∀ i, z i ≤ x i} = (μ.real {z | ∀ i, z i ≤ (n : ℝ) * x i}) ^ n`. -/
theorem measureReal_normBlockMax_sublevel {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) (x : Fin d → ℝ) :
    (normBlockMax μ n).real {z : Fin d → ℝ | ∀ i : Fin d, z i ≤ x i} =
      (μ.real {z : Fin d → ℝ | ∀ i : Fin d, z i ≤ (n : ℝ) * x i}) ^ n := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let f : (Fin n → Fin d → ℝ) → Fin d → ℝ :=
    fun Z i ↦ (n : ℝ)⁻¹ * Finset.univ.sup' hne fun k ↦ Z k i
  have hf : Measurable f := measurable_pi_iff.mpr fun i ↦ measurable_const.mul <| by
    convert Finset.measurable_sup' hne (f := fun k (Z : Fin n → Fin d → ℝ) ↦ Z k i)
      fun k _ ↦ (measurable_pi_apply i).comp (measurable_pi_apply k) using 1
    ext Z; simp [Finset.sup'_apply]
  have hs_meas : MeasurableSet {z : Fin d → ℝ | ∀ i : Fin d, z i ≤ x i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (measurable_pi_apply i) measurable_const
  have hpre : f ⁻¹' {z : Fin d → ℝ | ∀ i : Fin d, z i ≤ x i} =
      Set.pi Set.univ fun _ : Fin n ↦ {z : Fin d → ℝ | ∀ i : Fin d, z i ≤ (n : ℝ) * x i} := by
    ext Z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, f]
    constructor
    · intro h k i
      exact (inv_mul_le_iff₀ hnR).mp ((mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun j ↦ Z j i) (Finset.mem_univ k)) (inv_nonneg.mpr hnR.le)).trans (h i))
    · intro h i
      exact (mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun k _ ↦ h k i)
        (inv_nonneg.mpr hnR.le)).trans_eq (by field_simp [hnR.ne'])
  rw [normBlockMax_def, dite_eq_left hn, map_measureReal_apply hf hs_meas, hpre, measureReal_def,
    Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
    measureReal_def]

/-! ### 2. Exponent Pushforward Measure and Fréchet Marginal Positivity -/

/-- Homogeneous spectral exponent measure on `Fin d → ℝ`, defined as the pushforward of
`spectralIntensity H = volume.restrict (Ioi 0) ×ˢ H.measure` along
`(t, w) ↦ ((d : ℝ) / t) • w`. -/
def expMeasurePush {d : ℕ} (H : AngularMeasure d) : Measure (Fin d → ℝ) :=
  (spectralIntensity H).map fun p : ℝ × (Fin d → ℝ) ↦ ((d : ℝ) / p.1) • p.2

/-- Definitional unfolding of `ProbabilityTheory.expMeasurePush`. -/
theorem expMeasurePush_def {d : ℕ} (H : AngularMeasure d) :
    expMeasurePush H =
      (spectralIntensity H).map fun p : ℝ × (Fin d → ℝ) ↦ ((d : ℝ) / p.1) • p.2 := rfl

private lemma measurable_spectralPush (d : ℕ) :
    Measurable fun p : ℝ × (Fin d → ℝ) ↦ ((d : ℝ) / p.1) • p.2 :=
  measurable_pi_iff.mpr fun i ↦ by dsimp only [Pi.smul_apply, smul_eq_mul]; fun_prop

private lemma ae_spectralIntensity_mem {d : ℕ} (H : AngularMeasure d) :
    ∀ᵐ p ∂spectralIntensity H, 0 < p.1 ∧ p.2 ∈ simplexSet d := by
  have h1 : (spectralIntensity H) ((Set.Ioi (0 : ℝ))ᶜ ×ˢ Set.univ) = 0 := by
    rw [spectralIntensity_def, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioi.compl,
      Set.compl_inter_self, measure_empty, zero_mul]
  have h2 : (spectralIntensity H) (Set.univ ×ˢ (simplexSet d)ᶜ) = 0 := by
    have hH : H.measure (simplexSet d)ᶜ = 0 := ae_iff.mp H.ae_mem_simplexSet
    rw [spectralIntensity_def, Measure.prod_prod, hH, mul_zero]
  rw [ae_iff]
  refine measure_mono_null (t := (Set.Ioi (0 : ℝ))ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ (simplexSet d)ᶜ)
    (fun p hp ↦ ?_) (measure_union_null h1 h2)
  by_contra hnot
  simp only [Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Set.mem_Ioi, Set.mem_univ, and_true,
    true_and, not_or, not_not] at hnot
  exact hp hnot

/-- Exact `ENNReal` measure of `{z | ∃ i, x i < z i}` (`∀ i, 0 < x i`) under
`expMeasurePush H`. -/
theorem expMeasurePush_union_gt {d : ℕ} [NeZero d] (H : AngularMeasure d) {x : Fin d → ℝ}
    (hx : ∀ i : Fin d, 0 < x i) :
    expMeasurePush H {z : Fin d → ℝ | ∃ i : Fin d, x i < z i} =
      ENNReal.ofReal (exponentMeasure H x) := by
  have hd : 0 < d := NeZero.pos d
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty
  let E : Set (Fin d → ℝ) := {z | ∃ i : Fin d, x i < z i}
  have hE_meas : MeasurableSet E := by
    rw [show E = ⋃ i : Fin d, {z : Fin d → ℝ | x i < z i} from by ext z; simp [E]]
    exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)
  let A : Set (ℝ × (Fin d → ℝ)) := {(t, w) | 0 < t ∧ ∃ i : Fin d, x i < (d : ℝ) * w i / t}
  have hA_meas : MeasurableSet A := by
    rw [show A = ⋃ i : Fin d, {(t, w) : ℝ × (Fin d → ℝ) | 0 < t ∧ x i < (d : ℝ) * w i / t} from
      by ext ⟨t, w⟩; simp [A]]
    exact MeasurableSet.iUnion fun i ↦ (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const
        (by fun_prop : Measurable fun p : ℝ × (Fin d → ℝ) ↦ (d : ℝ) * p.2 i / p.1))
  have hpre : (fun p : ℝ × (Fin d → ℝ) ↦ ((d : ℝ) / p.1) • p.2) ⁻¹' E =ᵐ[spectralIntensity H]
      A := by
    filter_upwards [ae_spectralIntensity_mem H] with ⟨t, w⟩ ⟨ht, _⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, A, Pi.smul_apply, smul_eq_mul, ht,
      true_and]
    exact exists_congr fun i ↦ by rw [div_mul_eq_mul_div]
  rw [expMeasurePush_def, Measure.map_apply (measurable_spectralPush d) hE_meas,
    measure_congr hpre, spectralIntensity_def, Measure.prod_apply_symm hA_meas]
  have hae : (fun w : Fin d → ℝ ↦ (volume.restrict (Set.Ioi (0 : ℝ)))
        ((fun t ↦ (t, w)) ⁻¹' A)) =ᵐ[H.measure]
      fun w ↦ ENNReal.ofReal ((d : ℝ) * Finset.univ.sup' hne fun i ↦ w i / x i) := by
    filter_upwards [H.ae_mem_simplexSet] with w _
    have hw_pre : (fun t : ℝ ↦ (t, w)) ⁻¹' A =
        Set.Ioo (0 : ℝ) ((d : ℝ) * Finset.univ.sup' hne fun i ↦ w i / x i) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, Set.mem_Ioo, and_congr_right_iff]
      refine fun ht ↦ ⟨fun ⟨i, hi⟩ ↦ ?_, fun hlt ↦ ?_⟩
      · rw [lt_div_iff₀ ht, mul_comm, ← lt_div_iff₀ (hx i), mul_div_assoc] at hi
        exact hi.trans_le (mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun j ↦ w j / x j) (Finset.mem_univ i)) hdR.le)
      · obtain ⟨i, _, hi⟩ := (Finset.lt_sup'_iff hne).mp ((div_lt_iff₀' hdR).mpr hlt)
        refine ⟨i, ?_⟩
        rw [lt_div_iff₀ ht, mul_comm, ← lt_div_iff₀ (hx i), mul_div_assoc]
        exact (div_lt_iff₀' hdR).mp hi
    rw [hw_pre, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self, Real.volume_Ioo, sub_zero]
  rw [lintegral_congr_ae hae]
  have hnn : ∀ᵐ w ∂H.measure, 0 ≤ (d : ℝ) * Finset.univ.sup' hne fun i ↦ w i / x i :=
    H.ae_mem_simplexSet.mono fun w hw ↦ mul_nonneg hdR.le ((div_nonneg
      ((mem_simplexSet_iff.mp hw).1 ⟨0, hd⟩) (hx ⟨0, hd⟩).le).trans
        (Finset.le_sup' (fun j ↦ w j / x j) (Finset.mem_univ ⟨0, hd⟩)))
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_sup_div H hd x).const_mul (d : ℝ)) hnn,
    integral_const_mul, exponentMeasure_of_pos H hd]

/-- Real measure of `{z | ∃ i, x i < z i}` (`∀ i, 0 < x i`) under `expMeasurePush H`. -/
theorem measureReal_expMeasurePush_union_gt {d : ℕ} [NeZero d] (H : AngularMeasure d)
    {x : Fin d → ℝ} (hx : ∀ i : Fin d, 0 < x i) :
    (expMeasurePush H).real {z : Fin d → ℝ | ∃ i : Fin d, x i < z i} =
      exponentMeasure H x := by
  rw [measureReal_def, expMeasurePush_union_gt H hx,
    ENNReal.toReal_ofReal (exponentMeasure_nonneg H fun i ↦ (hx i).le)]

/-- `expMeasurePush H` concentrates almost everywhere on `{z | ∀ i, 0 ≤ z i}`. -/
theorem ae_nonneg_expMeasurePush {d : ℕ} (H : AngularMeasure d) :
    ∀ᵐ z ∂expMeasurePush H, ∀ i : Fin d, 0 ≤ z i := by
  have hm : MeasurableSet {z : Fin d → ℝ | ∀ i : Fin d, 0 ≤ z i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
  rw [expMeasurePush_def, ae_map_iff (measurable_spectralPush d).aemeasurable hm]
  filter_upwards [ae_spectralIntensity_mem H] with ⟨t, w⟩ ⟨ht, hw⟩ i
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg d) ht.le) ((mem_simplexSet_iff.mp hw).1 i)

/-- Exact measure of the radial-exceedance region `{z | r < pseudoRadius z}` under
`expMeasurePush H` (`0 < r`). -/
theorem measureReal_expMeasurePush_pseudoRadius_gt {d : ℕ} [NeZero d] (H : AngularMeasure d)
    {r : ℝ} (hr : 0 < r) :
    (expMeasurePush H).real {z : Fin d → ℝ | r < pseudoRadius z} = (d : ℝ) / r := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hm_s : MeasurableSet {z : Fin d → ℝ | r < pseudoRadius z} :=
    measurableSet_lt measurable_const measurable_pseudoRadius
  have hpre : (fun p : ℝ × (Fin d → ℝ) ↦ ((d : ℝ) / p.1) • p.2) ⁻¹'
        {z : Fin d → ℝ | r < pseudoRadius z} =ᵐ[spectralIntensity H]
      Set.Ioo (0 : ℝ) ((d : ℝ) / r) ×ˢ Set.univ := by
    filter_upwards [ae_spectralIntensity_mem H] with ⟨t, w⟩ ⟨ht, hw⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioo, Set.mem_univ,
      and_true, pseudoRadius_smul, pseudoRadius_eq_one_of_mem_simplexSet hw, mul_one]
    exact ⟨fun h ↦ ⟨ht, (lt_div_iff₀ hr).mpr (by
        rw [mul_comm, ← lt_div_iff₀ ht]; exact h)⟩,
      fun ⟨_, ht'⟩ ↦ by rw [lt_div_iff₀ ht, mul_comm, ← lt_div_iff₀ hr]; exact ht'⟩
  rw [expMeasurePush_def, map_measureReal_apply (measurable_spectralPush d) hm_s,
    measureReal_congr hpre, spectralIntensity_def, measureReal_def, Measure.prod_prod,
    Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self,
    Real.volume_Ioo, sub_zero, measure_univ, mul_one,
    ENNReal.toReal_ofReal (div_nonneg hdR.le hr.le)]

/-- Exact product integral over `{z | r < pseudoRadius z}` under `expMeasurePush H` (`0 < r`)
for bounded measurable angular observables `f`. -/
theorem setIntegral_expMeasurePush_pseudoRadius_gt {d : ℕ} [NeZero d] (H : AngularMeasure d)
    {r : ℝ} (hr : 0 < r) {f : (Fin d → ℝ) → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ w : Fin d → ℝ, |f w| ≤ C) :
    ∫ z in {z : Fin d → ℝ | r < pseudoRadius z}, f (pseudoAngle z) ∂expMeasurePush H =
      ((d : ℝ) / r) * ∫ w, f w ∂H.measure := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hm_s : MeasurableSet {z : Fin d → ℝ | r < pseudoRadius z} :=
    measurableSet_lt measurable_const measurable_pseudoRadius
  have hpre_eq : (fun p : ℝ × (Fin d → ℝ) ↦
        ({z : Fin d → ℝ | r < pseudoRadius z}.indicator (fun z ↦ f (pseudoAngle z)))
          (((d : ℝ) / p.1) • p.2)) =ᵐ[spectralIntensity H]
      (Set.Ioo (0 : ℝ) ((d : ℝ) / r) ×ˢ Set.univ).indicator (fun p ↦ f p.2) := by
    filter_upwards [ae_spectralIntensity_mem H] with ⟨t, w⟩ ⟨ht, hw⟩
    have hdt : (d : ℝ) / t ≠ 0 := (div_pos hdR ht).ne'
    have hrad : pseudoRadius (((d : ℝ) / t) • w) = (d : ℝ) / t := by
      rw [pseudoRadius_smul, pseudoRadius_eq_one_of_mem_simplexSet hw, mul_one]
    have hang : pseudoAngle (((d : ℝ) / t) • w) = w := by
      rw [pseudoAngle_smul hdt, pseudoAngle_def, pseudoRadius_eq_one_of_mem_simplexSet hw,
        inv_one, one_smul]
    have hmem : r < (d : ℝ) / t ↔ t ∈ Set.Ioo (0 : ℝ) ((d : ℝ) / r) :=
      ⟨fun h ↦ ⟨ht, (lt_div_iff₀ hr).mpr (by rw [mul_comm, ← lt_div_iff₀ ht]; exact h)⟩,
        fun h ↦ by rw [lt_div_iff₀ ht, mul_comm, ← lt_div_iff₀ hr]; exact h.2⟩
    by_cases hlt : r < (d : ℝ) / t
    · have hp : (t, w) ∈ Set.Ioo (0 : ℝ) ((d : ℝ) / r) ×ˢ Set.univ := ⟨hmem.mp hlt, trivial⟩
      rw [Set.indicator_of_mem (by simpa [hrad] using hlt), Set.indicator_of_mem hp, hang]
    · have hp : (t, w) ∉ Set.Ioo (0 : ℝ) ((d : ℝ) / r) ×ˢ Set.univ := fun h ↦ hlt (hmem.mpr h.1)
      rw [Set.indicator_of_notMem (by simpa [hrad] using hlt), Set.indicator_of_notMem hp]
  have hm_prod : MeasurableSet
      (Set.Ioo (0 : ℝ) ((d : ℝ) / r) ×ˢ (Set.univ : Set (Fin d → ℝ))) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  have hf_meas : Measurable (fun z : Fin d → ℝ ↦ f (pseudoAngle z)) :=
    hf.comp measurable_pseudoAngle
  rw [← integral_indicator hm_s, expMeasurePush_def,
    integral_map (measurable_spectralPush d).aemeasurable
      (hf_meas.indicator hm_s).aestronglyMeasurable,
    integral_congr_ae hpre_eq, integral_indicator hm_prod, spectralIntensity_def,
    ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) ((d : ℝ) / r))) :=
    ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top⟩
  have hint_prod : Integrable (fun p : ℝ × (Fin d → ℝ) ↦ f p.2)
      ((volume.restrict (Set.Ioo (0 : ℝ) ((d : ℝ) / r))).prod H.measure) :=
    Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable C
      (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hC p.2)
  rw [integral_prod _ hint_prod]
  dsimp only
  rw [integral_const, measureReal_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (div_nonneg hdR.le hr.le), smul_eq_mul]

/-- If every coordinate marginal of a measure `μ` on `Fin d → ℝ` is `frechetMeasure 1`,
then `μ` concentrates almost surely on `(0, ∞)^d`. -/
theorem ae_pos_of_map_eq_frechetMeasure {d : ℕ} (μ : Measure (Fin d → ℝ))
    (hmarg : ∀ i : Fin d, μ.map (· i) = frechetMeasure 1) :
    ∀ᵐ z ∂μ, ∀ i : Fin d, 0 < z i := by
  have : IsProbabilityMeasure (frechetMeasure 1) := isProbabilityMeasure_frechetMeasure one_pos
  rw [ae_all_iff]
  intro i
  have hnull : μ {z : Fin d → ℝ | z i ≤ 0} = 0 := by
    have hmeas : MeasurableSet (Set.Iic (0 : ℝ)) := measurableSet_Iic
    change μ ((fun z : Fin d → ℝ ↦ z i) ⁻¹' Set.Iic 0) = 0
    rw [← Measure.map_apply (measurable_pi_apply i) hmeas, hmarg i]
    have hreal : (frechetMeasure 1).real (Set.Iic 0) = 0 := by
      rw [← cdf_eq_real, cdf_frechetMeasure_one, ite_eq_right (lt_irrefl 0)]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal
  simpa [ae_iff] using hnull

/-- Under unit Fréchet marginals in positive dimension `[NeZero d]`, every radial exceedance event
`{z | u < pseudoRadius z}` (`u > 0`) has strictly positive `μ`-measure. -/
theorem pos_measure_pseudoRadius_gt_of_map_eq_frechetMeasure {d : ℕ} [NeZero d]
    (μ : Measure (Fin d → ℝ)) (hmarg : ∀ i : Fin d, μ.map (· i) = frechetMeasure 1)
    {u : ℝ} (hu : 0 < u) :
    0 < μ {z : Fin d → ℝ | u < pseudoRadius z} := by
  have : IsProbabilityMeasure (frechetMeasure 1) := isProbabilityMeasure_frechetMeasure one_pos
  have hae := ae_pos_of_map_eq_frechetMeasure μ hmarg
  have h0_pos : 0 < (frechetMeasure 1).real (Set.Ioi u) := by
    rw [show Set.Ioi u = (Set.Iic u)ᶜ from by ext x; simp,
      measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
      cdf_frechetMeasure_one, ite_eq_left hu]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr hu)))
  have hμ0_pos : 0 < μ {z : Fin d → ℝ | u < z 0} := by
    by_contra hle
    have hz : μ {z : Fin d → ℝ | u < z 0} = 0 := le_antisymm (not_lt.mp hle) bot_le
    change μ ((fun z : Fin d → ℝ ↦ z 0) ⁻¹' Set.Ioi u) = 0 at hz
    rw [← Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi, hmarg 0] at hz
    rw [measureReal_def, hz, ENNReal.toReal_zero] at h0_pos
    exact lt_irrefl 0 h0_pos
  have hsub : {z : Fin d → ℝ | u < z 0 ∧ ∀ i : Fin d, 0 < z i} ⊆
      {z : Fin d → ℝ | u < pseudoRadius z} := fun z ⟨hz0, hpos⟩ ↦
    hz0.trans_le (by
      rw [pseudoRadius_def]
      exact Finset.single_le_sum (fun i _ ↦ (hpos i).le) (Finset.mem_univ 0))
  have hmeas_inter : μ {z : Fin d → ℝ | u < z 0 ∧ ∀ i : Fin d, 0 < z i} =
      μ {z : Fin d → ℝ | u < z 0} := by
    refine measure_congr ?_
    filter_upwards [hae] with z hz
    simp [hz]
  exact hμ0_pos.trans_le (hmeas_inter ▸ measure_mono hsub)

/-! ### 3. Inclusion–Exclusion Sublevel and Regular Variation Equivalences -/

section InclusionExclusionBoxes

private lemma indicator_pi_Ioc_eq_sum {d : ℕ} (a b z : Fin d → ℝ) (hab : ∀ i : Fin d, a i ≤ b i) :
    (Set.pi Set.univ fun i : Fin d ↦ Set.Ioc (a i) (b i)).indicator (fun _ ↦ (1 : ℝ)) z =
      ∑ T : Finset (Fin d), (-1 : ℝ) ^ T.card *
        {w : Fin d → ℝ | ∀ i : Fin d, w i ≤ if i ∈ T then a i else b i}.indicator
          (fun _ ↦ (1 : ℝ)) z := by
  have hleft : (Set.pi Set.univ fun i : Fin d ↦ Set.Ioc (a i) (b i)).indicator (fun _ ↦ (1 : ℝ)) z =
      ∏ i : Fin d, ((Set.Iic (b i)).indicator (fun _ ↦ (1 : ℝ)) (z i) -
        (Set.Iic (a i)).indicator (fun _ ↦ (1 : ℝ)) (z i)) := by
    have hfac (i : Fin d) : (Set.Iic (b i)).indicator (fun _ ↦ (1 : ℝ)) (z i) -
        (Set.Iic (a i)).indicator (fun _ ↦ (1 : ℝ)) (z i) =
        (Set.Ioc (a i) (b i)).indicator (fun _ ↦ (1 : ℝ)) (z i) := by
      by_cases hza : z i ≤ a i
      · have hzb : z i ≤ b i := hza.trans (hab i)
        simp [hza, hzb, not_lt.mpr hza]
      · by_cases hzb : z i ≤ b i
        · simp [hza, hzb, lt_of_not_ge hza]
        · simp [hza, hzb]
    simp_rw [hfac]
    by_cases hz : z ∈ Set.pi Set.univ fun i : Fin d ↦ Set.Ioc (a i) (b i)
    · rw [Set.indicator_of_mem hz]
      refine (Finset.prod_eq_one fun i _ ↦ ?_).symm
      exact Set.indicator_of_mem (f := fun _ : ℝ ↦ (1 : ℝ)) (hz i (Set.mem_univ i))
    · rw [Set.indicator_of_notMem hz]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hz
      obtain ⟨i₀, hi₀⟩ := hz
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
        (Set.indicator_of_notMem (f := fun _ : ℝ ↦ (1 : ℝ)) hi₀)).symm
  rw [hleft, Finset.prod_sub]
  simp only [Finset.powerset_univ]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [mul_assoc]
  congr 1
  by_cases hz : ∀ i : Fin d, z i ≤ if i ∈ T then a i else b i
  · rw [Set.indicator_of_mem hz]
    have h1 : ∏ i ∈ Finset.univ \ T, (Set.Iic (b i)).indicator (fun _ ↦ (1 : ℝ)) (z i) = 1 :=
      Finset.prod_eq_one fun i hi ↦ Set.indicator_of_mem (f := fun _ : ℝ ↦ (1 : ℝ)) (by
        have h := hz i; rw [ite_eq_right (Finset.mem_sdiff.mp hi).2] at h; exact h)
    have h2 : ∏ i ∈ T, (Set.Iic (a i)).indicator (fun _ ↦ (1 : ℝ)) (z i) = 1 :=
      Finset.prod_eq_one fun i hi ↦ Set.indicator_of_mem (f := fun _ : ℝ ↦ (1 : ℝ)) (by
        have h := hz i; rw [ite_eq_left hi] at h; exact h)
    rw [h1, h2, mul_one]
  · rw [Set.indicator_of_notMem hz]
    push Not at hz
    obtain ⟨i₀, hi₀⟩ := hz
    by_cases hi₀T : i₀ ∈ T
    · rw [ite_eq_left hi₀T] at hi₀
      rw [Finset.prod_eq_zero hi₀T
        (Set.indicator_of_notMem (f := fun _ : ℝ ↦ (1 : ℝ)) (not_le.mpr hi₀)), mul_zero]
    · rw [ite_eq_right hi₀T] at hi₀
      rw [Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₀, hi₀T⟩)
        (Set.indicator_of_notMem (f := fun _ : ℝ ↦ (1 : ℝ)) (not_le.mpr hi₀)), zero_mul]

private lemma measureReal_pi_Ioc_eq_sum {d : ℕ} (ν : Measure (Fin d → ℝ)) [IsFiniteMeasure ν]
    (a b : Fin d → ℝ) (hab : ∀ i : Fin d, a i ≤ b i) :
    ν.real (Set.pi Set.univ fun i : Fin d ↦ Set.Ioc (a i) (b i)) =
      ∑ T : Finset (Fin d), (-1 : ℝ) ^ T.card *
        ν.real {w : Fin d → ℝ | ∀ i : Fin d, w i ≤ if i ∈ T then a i else b i} := by
  have hm_box : MeasurableSet (Set.pi Set.univ fun i : Fin d ↦ Set.Ioc (a i) (b i)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hm_sub (T : Finset (Fin d)) :
      MeasurableSet {w : Fin d → ℝ | ∀ i : Fin d, w i ≤ if i ∈ T then a i else b i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (measurable_pi_apply i) measurable_const
  have hint (T : Finset (Fin d)) (_ : T ∈ Finset.univ) :
      Integrable (fun w ↦ (-1 : ℝ) ^ T.card *
        {w : Fin d → ℝ | ∀ i : Fin d, w i ≤ if i ∈ T then a i else b i}.indicator
          (fun _ ↦ (1 : ℝ)) w) ν :=
    ((integrable_const (1 : ℝ)).indicator (hm_sub T)).const_mul _
  rw [← integral_indicator_one hm_box,
    show (Set.pi Set.univ fun i : Fin d ↦ Set.Ioc (a i) (b i)).indicator (1 : (Fin d → ℝ) → ℝ) =
      fun z ↦ ∑ T : Finset (Fin d), (-1 : ℝ) ^ T.card *
        {w : Fin d → ℝ | ∀ i : Fin d, w i ≤ if i ∈ T then a i else b i}.indicator
          (fun _ ↦ (1 : ℝ)) z from funext fun z ↦ indicator_pi_Ioc_eq_sum a b z hab,
    integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [integral_const_mul,
    show {w : Fin d → ℝ | ∀ i : Fin d, w i ≤ if i ∈ T then a i else b i}.indicator
      (fun _ ↦ (1 : ℝ)) = {w : Fin d → ℝ | ∀ i : Fin d, w i ≤ if i ∈ T then a i else b i}.indicator
      (1 : (Fin d → ℝ) → ℝ) from rfl,
    integral_indicator_one (hm_sub T)]

private lemma mevMeasure_frontier_sublevel_eq_zero {d : ℕ} [NeZero d] (H : AngularMeasure d)
    (x : Fin d → ℝ) :
    (mevMeasure H) (frontier {z : Fin d → ℝ | ∀ i : Fin d, z i ≤ x i}) = 0 := by
  let B : Set (Fin d → ℝ) := {z | ∀ i : Fin d, z i ≤ x i}
  have hB_closed : IsClosed B := by
    rw [show B = ⋂ i : Fin d, {z : Fin d → ℝ | z i ≤ x i} from by ext z; simp [B]]
    exact isClosed_iInter fun i ↦ isClosed_le (continuous_apply i) continuous_const
  have hB_open_sub : {z : Fin d → ℝ | ∀ i : Fin d, z i < x i} ⊆ interior B := by
    refine interior_maximal (fun z hz i ↦ (hz i).le) ?_
    rw [show {z : Fin d → ℝ | ∀ i : Fin d, z i < x i} =
      ⋂ i : Fin d, {z : Fin d → ℝ | z i < x i} from by ext z; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (continuous_apply i) continuous_const
  have hfr_sub : frontier B ⊆ ⋃ i : Fin d, {z : Fin d → ℝ | z i = x i} := fun z hz ↦ by
    have hcl : z ∈ B := hB_closed.closure_eq ▸ hz.1
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnot
    exact hz.2 (hB_open_sub fun i ↦ lt_of_le_of_ne (hcl i) (hnot i))
  refine measure_mono_null hfr_sub (measure_iUnion_null fun i ↦ ?_)
  have hm_eq : (mevMeasure H) {z : Fin d → ℝ | z i = x i} = frechetMeasure 1 {x i} := by
    change (mevMeasure H) ((fun z : Fin d → ℝ ↦ z i) ⁻¹' {x i}) = _
    rw [← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _),
      map_eval_mevMeasure_eq_frechetMeasure H i]
  have hnull : frechetMeasure 1 {x i} = 0 := by
    have : IsProbabilityMeasure (frechetMeasure 1) := isProbabilityMeasure_frechetMeasure one_pos
    exact (Measure.continuousAt_cdf_iff (frechetMeasure 1) (x i)).mp
      (continuous_cdf_frechetMeasure one_pos).continuousAt
  exact hm_eq.trans hnull

/-- Weak convergence of probability measures on `Fin d → ℝ` to `mevMeasure H` along a countably
generated filter is equivalent to pointwise convergence of the joint sublevel cumulative
distribution functions to `mevJointCdf H`. -/
theorem tendsto_mevMeasure_iff_forall_sublevel {d : ℕ} [NeZero d] (H : AngularMeasure d)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] (P : ι → ProbabilityMeasure (Fin d → ℝ)) :
    Tendsto P l (𝓝 ⟨mevMeasure H, inferInstance⟩) ↔
      ∀ x : Fin d → ℝ, Tendsto (fun a ↦ ((P a : ProbabilityMeasure (Fin d → ℝ)) :
        Measure (Fin d → ℝ)).real {z : Fin d → ℝ | ∀ i, z i ≤ x i})
        l (𝓝 (mevJointCdf H x)) := by
  constructor
  · intro h x
    have hm_null := mevMeasure_frontier_sublevel_eq_zero H x
    have hmeas := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hm_null
    have hreal : Tendsto (fun a ↦ ((P a : ProbabilityMeasure (Fin d → ℝ)) :
        Measure (Fin d → ℝ)).real {z : Fin d → ℝ | ∀ i, z i ≤ x i})
        l (𝓝 ((mevMeasure H).real {z : Fin d → ℝ | ∀ i, z i ≤ x i})) := by
      simpa only [Function.comp_def, measureReal_def, ProbabilityMeasure.coe_mk] using
        (ENNReal.tendsto_toReal (measure_ne_top (mevMeasure H) _)).comp hmeas
    rwa [measureReal_mevMeasure_sublevel H x] at hreal
  · intro h
    let S : Set (Set (Fin d → ℝ)) :=
      {s | ∃ a b : Fin d → ℝ, s = Set.pi Set.univ fun i : Fin d ↦ Set.Ioc (a i) (b i)}
    have hpi : IsPiSystem S := by
      rintro _ ⟨a₁, b₁, rfl⟩ _ ⟨a₂, b₂, rfl⟩ -
      refine ⟨fun i ↦ max (a₁ i) (a₂ i), fun i ↦ min (b₁ i) (b₂ i), ?_⟩
      ext z
      simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.mem_Ioc, forall_true_left,
        max_lt_iff, le_min_iff]
      exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨⟨(h1 i).1, (h2 i).1⟩, ⟨(h1 i).2, (h2 i).2⟩⟩,
        fun h12 ↦ ⟨fun i ↦ ⟨(h12 i).1.1, (h12 i).2.1⟩, fun i ↦ ⟨(h12 i).1.2, (h12 i).2.2⟩⟩⟩
    refine hpi.tendsto_probabilityMeasure_of_tendsto_of_mem ?_ ?_ ?_
    · rintro _ ⟨a, b, rfl⟩
      exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
    · intro u hu x hx
      rw [Metric.isOpen_iff] at hu
      obtain ⟨r, hr, hball⟩ := hu x hx
      let a : Fin d → ℝ := fun i ↦ x i - r / 2
      let b : Fin d → ℝ := fun i ↦ x i + r / 2
      refine ⟨Set.pi Set.univ fun i ↦ Set.Ioc (a i) (b i), ⟨a, b, rfl⟩, ?_, fun y hy ↦ hball ?_⟩
      · refine Filter.mem_of_superset (IsOpen.mem_nhds
          (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo) fun i _ ↦ ?_)
          (Set.pi_mono fun i _ ↦ Set.Ioo_subset_Ioc_self)
        exact ⟨sub_lt_self _ (half_pos hr), lt_add_of_pos_right _ (half_pos hr)⟩
      · rw [Metric.mem_ball, dist_pi_lt_iff hr]
        intro i
        have hyi := hy i (Set.mem_univ i)
        rw [Real.dist_eq, abs_lt]
        exact ⟨by dsimp [a] at hyi; linarith [hyi.1], by dsimp [b] at hyi; linarith [hyi.2]⟩
    · rintro _ ⟨a, b, rfl⟩
      by_cases hab : ∀ i : Fin d, a i ≤ b i
      · rw [← NNReal.tendsto_coe]
        let Q : ProbabilityMeasure (Fin d → ℝ) := ⟨mevMeasure H, inferInstance⟩
        have hcoe : (Q (Set.pi Set.univ fun i : Fin d ↦ Set.Ioc (a i) (b i)) : ℝ) =
            ∑ T : Finset (Fin d), (-1 : ℝ) ^ T.card *
              (mevMeasure H).real
                {w : Fin d → ℝ | ∀ i : Fin d, w i ≤ if i ∈ T then a i else b i} := by
          rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
          exact measureReal_pi_Ioc_eq_sum (mevMeasure H) a b hab
        have hP (i : ι) : (P i (Set.pi Set.univ fun k ↦ Set.Ioc (a k) (b k)) : ℝ) =
            ∑ T : Finset (Fin d), (-1 : ℝ) ^ T.card *
              ((P i : ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ)).real
                {w : Fin d → ℝ | ∀ k : Fin d, w k ≤ if k ∈ T then a k else b k} := by
          rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
          exact measureReal_pi_Ioc_eq_sum _ a b hab
        simp_rw [hP]
        change Tendsto _ l (𝓝 (Q _ : ℝ))
        rw [hcoe]
        refine tendsto_finsetSum Finset.univ fun T _ ↦ ?_
        have hT := (h fun k ↦ if k ∈ T then a k else b k).const_mul ((-1 : ℝ) ^ T.card)
        rwa [← measureReal_mevMeasure_sublevel H] at hT
      · push Not at hab
        obtain ⟨i₀, hi₀⟩ := hab
        have hempty : (Set.pi Set.univ fun i : Fin d ↦ Set.Ioc (a i) (b i)) = ∅ := by
          ext z; simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ioc, forall_true_left,
            Set.mem_empty_iff_false, iff_false, not_forall]
          exact ⟨i₀, fun h ↦ by linarith⟩
        let Q : ProbabilityMeasure (Fin d → ℝ) := ⟨mevMeasure H, inferInstance⟩
        change Tendsto (fun i ↦ P i (Set.pi Set.univ fun i : Fin d ↦ Set.Ioc (a i) (b i)))
          l (𝓝 (Q (Set.pi Set.univ fun i : Fin d ↦ Set.Ioc (a i) (b i))))
        simp only [hempty, ProbabilityMeasure.coeFn_empty]
        exact tendsto_const_nhds

/-- Pointwise convergence of the normalized block-maximum sublevel CDFs `(blockMaxLaw μ (n + 1))` to
`mevJointCdf H` is equivalent to multivariate regular variation of `μ` against `exponentMeasure H`
on `(0, ∞)^d`. -/
theorem tendsto_blockMaxLaw_sublevel_iff_regVar {d : ℕ} [NeZero d] (H : AngularMeasure d)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] :
    (∀ x : Fin d → ℝ,
      Tendsto (fun n : ℕ ↦ ((blockMaxLaw μ (n + 1) : ProbabilityMeasure (Fin d → ℝ)) :
        Measure (Fin d → ℝ)).real {z : Fin d → ℝ | ∀ i, z i ≤ x i})
        atTop (𝓝 (mevJointCdf H x))) ↔
    (∀ x : Fin d → ℝ, (∀ i : Fin d, 0 < x i) →
      Tendsto (fun u : ℝ ↦ u * μ.real {z : Fin d → ℝ | ∃ i, u * x i < z i})
        atTop (𝓝 (exponentMeasure H x))) := by
  have hcompl (u : ℝ) (x : Fin d → ℝ) :
      μ.real {z : Fin d → ℝ | ∃ i : Fin d, u * x i < z i} =
        1 - μ.real {z : Fin d → ℝ | ∀ i : Fin d, z i ≤ u * x i} := by
    have hm : MeasurableSet {z : Fin d → ℝ | ∀ i : Fin d, z i ≤ u * x i} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i ↦ measurableSet_le (measurable_pi_apply i) measurable_const
    rw [show {z : Fin d → ℝ | ∃ i : Fin d, u * x i < z i} =
      {z : Fin d → ℝ | ∀ i : Fin d, z i ≤ u * x i}ᶜ from by ext z; simp,
      measureReal_compl hm, probReal_univ]
  constructor
  · intro h x hx
    have hpow : Tendsto (fun n : ℕ ↦
        (μ.real {z : Fin d → ℝ | ∀ i : Fin d, z i ≤ (n : ℝ) * x i}) ^ n)
        atTop (𝓝 (Real.exp (-exponentMeasure H x))) := by
      rw [← tendsto_add_atTop_iff_nat 1, ← mevJointCdf_of_pos H hx]
      refine (h x).congr fun n ↦ ?_
      rw [coe_blockMaxLaw, measureReal_normBlockMax_sublevel μ (Nat.succ_pos n) x]
    have hnat : Tendsto (fun n : ℕ ↦
        (n : ℝ) * μ.real {z : Fin d → ℝ | ∃ i : Fin d, (n : ℝ) * x i < z i})
        atTop (𝓝 (exponentMeasure H x)) := by
      simp_rw [hcompl]
      exact (tendsto_pow_exp_neg_iff_tendsto_mul_one_sub
        (Eventually.of_forall fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)).mp hpow
    let T : ℝ → ℝ := fun u ↦ μ.real {z : Fin d → ℝ | ∃ i : Fin d, u * x i < z i}
    have hT_anti : Antitone T := fun u v huv ↦ measureReal_mono
      (fun z ⟨i, hi⟩ ↦ ⟨i, hi.trans_le' (mul_le_mul_of_nonneg_right huv (hx i).le)⟩)
    have hT_nn (u : ℝ) : 0 ≤ T u := measureReal_nonneg
    have hlo : Tendsto (fun u : ℝ ↦ (⌊u⌋₊ : ℝ) * T ((⌊u⌋₊ : ℝ) + 1))
        atTop (𝓝 (exponentMeasure H x)) := by
      have hfloor : Tendsto (fun u : ℝ ↦ (⌊u⌋₊ : ℕ)) atTop atTop :=
        tendsto_nat_floor_atTop
      have hnat1 := (tendsto_add_atTop_iff_nat 1).mpr hnat
      have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        rw [sub_zero] at ht
        exact ht.congr' ((eventually_gt_atTop 0).mono fun n _ ↦ by
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          field_simp [hpos.ne']; ring)
      have hprod : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) *
            (((n : ℝ) + 1) * T ((n : ℝ) + 1))) atTop (𝓝 (1 * exponentMeasure H x)) :=
        hratio.mul (hnat1.congr fun n ↦ by simp [T, Nat.cast_add, Nat.cast_one])
      rw [one_mul] at hprod
      refine (hprod.comp hfloor).congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hn0 : 0 < ⌊u⌋₊ := Nat.floor_pos.mpr hu
      have hnR : (0 : ℝ) < ⌊u⌋₊ := Nat.cast_pos.mpr hn0
      dsimp only [Function.comp_def]
      field_simp [hnR.ne', (by positivity : (⌊u⌋₊ : ℝ) + 1 ≠ 0)]
    have hhi : Tendsto (fun u : ℝ ↦ ((⌊u⌋₊ : ℝ) + 1) * T (⌊u⌋₊ : ℝ))
        atTop (𝓝 (exponentMeasure H x)) := by
      have hfloor : Tendsto (fun u : ℝ ↦ (⌊u⌋₊ : ℕ)) atTop atTop :=
        tendsto_nat_floor_atTop
      have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
        have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        rw [add_zero] at ht
        exact ht.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ by
          have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          field_simp [hnR.ne'])
      have hprod : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) / (n : ℝ)) *
            ((n : ℝ) * T (n : ℝ))) atTop (𝓝 (1 * exponentMeasure H x)) :=
        hratio.mul hnat
      rw [one_mul] at hprod
      refine (hprod.comp hfloor).congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hn0 : 0 < ⌊u⌋₊ := Nat.floor_pos.mpr hu
      have hnR : (0 : ℝ) < ⌊u⌋₊ := Nat.cast_pos.mpr hn0
      dsimp only [Function.comp_def]
      field_simp [hnR.ne']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u _
      exact mul_le_mul (Nat.floor_le (by positivity))
        (hT_anti (Nat.lt_floor_add_one u).le) (hT_nn _) (by positivity)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u _
      exact mul_le_mul (Nat.lt_floor_add_one u).le
        (hT_anti (Nat.floor_le (by positivity))) (hT_nn _) (by positivity)
  · intro h x
    by_cases hx : ∀ i : Fin d, 0 < x i
    · rw [mevJointCdf_of_pos H hx]
      have hnat : Tendsto (fun n : ℕ ↦
          (n : ℝ) * (1 - μ.real {z : Fin d → ℝ | ∀ i : Fin d, z i ≤ (n : ℝ) * x i}))
          atTop (𝓝 (exponentMeasure H x)) := by
        simpa only [Function.comp_def, ← hcompl] using (h x hx).comp tendsto_natCast_atTop_atTop
      have hpow := (tendsto_pow_exp_neg_iff_tendsto_mul_one_sub
        (Eventually.of_forall fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)).mpr hnat
      refine ((tendsto_add_atTop_iff_nat 1).mpr hpow).congr fun n ↦ ?_
      rw [coe_blockMaxLaw, measureReal_normBlockMax_sublevel μ (Nat.succ_pos n) x]
    · rw [mevJointCdf_of_not_pos H hx]
      push Not at hx
      obtain ⟨i₀, hi₀⟩ := hx
      have hlt_one : μ.real {z : Fin d → ℝ | z i₀ ≤ 0} < 1 := by
        by_contra hge
        have h1 : μ.real {z : Fin d → ℝ | z i₀ ≤ 0} = 1 :=
          le_antisymm measureReal_le_one (not_lt.mp hge)
        have hnull : μ {z : Fin d → ℝ | 0 < z i₀} = 0 := by
          have hm : MeasurableSet {z : Fin d → ℝ | z i₀ ≤ 0} :=
            measurableSet_le (measurable_pi_apply i₀) measurable_const
          rw [show {z : Fin d → ℝ | 0 < z i₀} = {z : Fin d → ℝ | z i₀ ≤ 0}ᶜ from by
            ext z; simp, ← measureReal_eq_zero_iff (measure_ne_top μ _),
            measureReal_compl hm, probReal_univ, h1, sub_self]
        let eps : ℝ := ((d : ℝ) ^ 2 + 1)⁻¹
        have heps : 0 < eps := by positivity
        let y : Fin d → ℝ := fun i ↦ if i = i₀ then eps else 1
        have hy : ∀ i : Fin d, 0 < y i := fun i ↦ by dsimp [y]; split_ifs <;> linarith
        have hle_u : ∀ u > 0, u * μ.real {z : Fin d → ℝ | ∃ i : Fin d, u * y i < z i} ≤
            u * μ.real {z : Fin d → ℝ | ∃ i : Fin d, u * (1 : ℝ) < z i} := fun u hu ↦ by
          refine mul_le_mul_of_nonneg_left ?_ hu.le
          have hsub : {z : Fin d → ℝ | ∃ i : Fin d, u * y i < z i} ⊆
              {z : Fin d → ℝ | 0 < z i₀} ∪
                {z : Fin d → ℝ | ∃ i : Fin d, u * (1 : ℝ) < z i} := by
            rintro z ⟨i, hi⟩
            by_cases hii₀ : i = i₀
            · subst hii₀; left; exact (mul_pos hu (by simpa [y] using heps)).trans hi
            · right; refine ⟨i, ?_⟩; simpa [y, hii₀] using hi
          calc μ.real {z | ∃ i, u * y i < z i}
              ≤ μ.real ({z | 0 < z i₀} ∪ {z | ∃ i, u * 1 < z i}) := measureReal_mono hsub
            _ ≤ μ.real {z | 0 < z i₀} + μ.real {z | ∃ i, u * 1 < z i} :=
                measureReal_union_le _ _
            _ = μ.real {z | ∃ i, u * 1 < z i} := by simp [measureReal_def, hnull]
        have hlim_le : exponentMeasure H y ≤ exponentMeasure H (fun _ ↦ 1) :=
          le_of_tendsto_of_tendsto (h y hy) (h (fun _ ↦ 1) fun _ ↦ zero_lt_one)
            ((eventually_gt_atTop (0 : ℝ)).mono hle_u)
        have hd : 0 < d := NeZero.pos d
        have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
        have hlow : eps⁻¹ ≤ exponentMeasure H y := by
          rw [exponentMeasure_of_pos H hd]
          have hint := integral_mono ((H.integrable_coord i₀).div_const eps)
            (integrable_sup_div H hd y) fun w ↦ by
              have hle := Finset.le_sup' (fun j ↦ w j / y j) (Finset.mem_univ i₀)
              simpa only [y, ite_true] using hle
          rw [integral_div, H.integral_coord_eq i₀] at hint
          have hlhs : (d : ℝ) * ((d : ℝ)⁻¹ / eps) = eps⁻¹ := by
            field_simp [hdR.ne', heps.ne']
          exact hlhs ▸ mul_le_mul_of_nonneg_left hint hdR.le
        have hupp : exponentMeasure H (fun _ ↦ 1) ≤ (d : ℝ) := by
          rw [exponentMeasure_of_pos H hd]
          have hint : ∫ w : Fin d → ℝ, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ w i / 1)
              ∂H.measure ≤ ∫ _ : Fin d → ℝ, (1 : ℝ) ∂H.measure :=
            integral_mono_ae (integrable_sup_div H hd _) (integrable_const 1)
              (H.ae_mem_simplexSet.mono fun w hw ↦ Finset.sup'_le _ _ fun i _ ↦ by
                simpa using (mem_Icc_of_mem_simplexSet hw i).2)
          rw [integral_const, probReal_univ, smul_eq_mul, mul_one] at hint
          exact (mul_le_mul_of_nonneg_left hint hdR.le).trans_eq (mul_one _)
        have hcontr : (d : ℝ) ^ 2 + 1 ≤ (d : ℝ) := by
          calc (d : ℝ) ^ 2 + 1 = eps⁻¹ := by simp [eps]
            _ ≤ exponentMeasure H y := hlow
            _ ≤ exponentMeasure H (fun _ ↦ 1) := hlim_le
            _ ≤ (d : ℝ) := hupp
        nlinarith
      have hpow0 : Tendsto (fun n : ℕ ↦ (μ.real {z : Fin d → ℝ | z i₀ ≤ 0}) ^ (n + 1))
          atTop (𝓝 0) :=
        ((tendsto_add_atTop_iff_nat 1).mpr
          (tendsto_pow_atTop_nhds_zero_of_lt_one measureReal_nonneg hlt_one))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow0
        (fun _ ↦ by rw [coe_blockMaxLaw]; exact measureReal_nonneg) fun n ↦ ?_
      rw [coe_blockMaxLaw, measureReal_normBlockMax_sublevel μ (Nat.succ_pos n) x]
      refine pow_le_pow_left₀ measureReal_nonneg (measureReal_mono fun z hz ↦ ?_) _
      exact (hz i₀).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hi₀)

end InclusionExclusionBoxes

end ProbabilityTheory

end
