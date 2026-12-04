module

public import PaperLib.Statistics.Dependence.Quadrant.Basic
public import PaperLib.Statistics.Survival.Defs

/-!
# Multivariate Orthant Dependence, Bivariate Duality, and Parallel Inclusion–Exclusion

This module develops multivariate joint survival functions and cumulative distribution functions on
`ι → ℝ`, positive and negative upper/lower orthant dependence (`IsPUOD`, `IsNUOD`, `IsPLOD`,
`IsNLOD`) at both the measure level and the random-variable level, diagonal series and parallel
system comparisons against independent marginals, equivalence with bivariate quadrant dependence
(`PQD`/`NQD`) and opposite-sign surplus duality on `Fin 2`, Poincaré's inclusion–exclusion formula
for the survival function of finite parallel systems, and strict separation witnesses showing that
diagonal survival comparison does not imply orthant dependence.

## Main declarations

* `ProbabilityTheory.jointSurvivalPi`, `ProbabilityTheory.jointCdfPi`: multivariate joint
  survival function and joint cumulative distribution function on `Measure (ι → ℝ)`.
* `ProbabilityTheory.IsPUOD`, `ProbabilityTheory.IsNUOD`, `ProbabilityTheory.IsPLOD`,
  `ProbabilityTheory.IsNLOD`: measure-level positive/negative upper/lower orthant dependence.
* `ProbabilityTheory.IsPUODFun`, `ProbabilityTheory.IsNUODFun`, `ProbabilityTheory.IsPLODFun`,
  `ProbabilityTheory.IsNLODFun`: random-variable orthant dependence predicates and pushforward
  equivalences.
* `ProbabilityTheory.IsPUOD.prod_survivalFun_le_series`,
  `ProbabilityTheory.IsNUOD.series_le_prod_survivalFun`,
  `ProbabilityTheory.IsPLOD.parallel_le_one_sub_prod_cdf`,
  `ProbabilityTheory.IsNLOD.one_sub_prod_cdf_le_parallel`: diagonal series and parallel system
  survival inequalities.
* `ProbabilityTheory.isPUOD_finTwo_iff_isPosQuadrantDep`,
  `ProbabilityTheory.isNUOD_finTwo_iff_isNegQuadrantDep`,
  `ProbabilityTheory.isPLOD_finTwo_iff_isPosQuadrantDep`,
  `ProbabilityTheory.isNLOD_finTwo_iff_isNegQuadrantDep`,
  `ProbabilityTheory.isPUOD_finTwo_iff_isPLOD`, `ProbabilityTheory.isNUOD_finTwo_iff_isNLOD`,
  `ProbabilityTheory.survivalFun_max_finTwo_sub_eq`: bivariate `Fin 2` quadrant equivalences and
  opposite-sign series–parallel duality.
* `ProbabilityTheory.survivalFun_max_eq_sum_powerset`,
  `ProbabilityTheory.measureReal_forall_mem_lt_eq_jointSurvivalPi`,
  `ProbabilityTheory.survivalFun_max_eq_sum_powerset_zero`: Poincaré inclusion–exclusion survival
  formulas for finite parallel systems.
* `ProbabilityTheory.exists_isPUOD_and_isPLOD_not_indep`,
  `ProbabilityTheory.exists_isNUOD_and_isNLOD_not_indep`, `ProbabilityTheory.exists_not_isPUOD`,
  `ProbabilityTheory.orthantDiagWitnessMeasure`,
  `ProbabilityTheory.exists_series_diag_le_and_not_isPUOD`: non-vacuity and strict separation
  witnesses showing diagonal series dominance does not imply `IsPUOD` or `IsPLOD`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Private measurability and bivariate projection helpers -/

section Helpers

private lemma measurable_pi_inf' {ι : Type*} [Fintype ι] [Nonempty ι] :
    Measurable fun z : ι → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty z := by
  simp_rw [Finset.inf'_univ_eq_ciInf]
  exact Measurable.iInf fun i ↦ measurable_pi_apply i

private lemma measurable_pi_sup' {ι : Type*} [Fintype ι] [Nonempty ι] :
    Measurable fun z : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty z := by
  simp_rw [Finset.sup'_univ_eq_ciSup]
  exact Measurable.iSup fun i ↦ measurable_pi_apply i

private lemma measurableSet_pi_Ioi {ι : Type*} [Finite ι] (t : ι → ℝ) :
    MeasurableSet {z : ι → ℝ | ∀ i, t i < z i} := by
  have heq : {z : ι → ℝ | ∀ i, t i < z i} = ⋂ i : ι, (fun z : ι → ℝ ↦ z i) ⁻¹' Set.Ioi (t i) := by
    ext z; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) measurableSet_Ioi

private lemma measurableSet_pi_Iic {ι : Type*} [Finite ι] (t : ι → ℝ) :
    MeasurableSet {z : ι → ℝ | ∀ i, z i ≤ t i} := by
  have heq : {z : ι → ℝ | ∀ i, z i ≤ t i} = ⋂ i : ι, (fun z : ι → ℝ ↦ z i) ⁻¹' Set.Iic (t i) := by
    ext z; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) measurableSet_Iic

private lemma map_eval_pi {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    (Measure.pi μ).map (fun z ↦ z i) = μ i :=
  (measurePreserving_eval μ i).map_eq

private lemma fst_map_piFinTwo (ν : Measure (Fin 2 → ℝ)) :
    (ν.map (MeasurableEquiv.piFinTwo fun _ ↦ ℝ)).fst = ν.map fun z ↦ z 0 := by
  have he : Measurable (MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ) :=
    MeasurableEquiv.measurable _
  rw [Measure.fst, Measure.map_map measurable_fst he]
  rfl

private lemma snd_map_piFinTwo (ν : Measure (Fin 2 → ℝ)) :
    (ν.map (MeasurableEquiv.piFinTwo fun _ ↦ ℝ)).snd = ν.map fun z ↦ z 1 := by
  have he : Measurable (MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ) :=
    MeasurableEquiv.measurable _
  rw [Measure.snd, Measure.map_map measurable_snd he]
  rfl

private lemma survivalFun_map_eval {ι : Type*} (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν]
    (i : ι) (t : ℝ) :
    survivalFun (ν.map fun z ↦ z i) t = ν.real {z : ι → ℝ | t < z i} := by
  rw [survivalFun_eq_measureReal_Ioi,
    map_measureReal_apply (measurable_pi_apply i) measurableSet_Ioi]
  rfl

private lemma survivalFun_map_eval_comp {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ι → ℝ} (hf : AEMeasurable f P) (i : ι) (t : ℝ) :
    survivalFun ((P.map f).map fun z ↦ z i) t = P.real {ω | t < f ω i} := by
  rw [survivalFun_map_eval,
    map_measureReal_apply_of_aemeasurable hf
      (measurableSet_lt measurable_const (measurable_pi_apply i))]
  rfl

end Helpers

/-! ### 1. Multivariate Joint Survival Function and Joint CDF -/

section JointFunctions

/-- The multivariate **joint survival function**
`jointSurvivalPi ν t = ν.real {z : ι → ℝ | ∀ i, t i < z i}` of a measure `ν` on `ι → ℝ`. -/
def jointSurvivalPi {ι : Type*} (ν : Measure (ι → ℝ)) (t : ι → ℝ) : ℝ :=
  ν.real {z : ι → ℝ | ∀ i, t i < z i}

/-- Definitional unfolding of `ProbabilityTheory.jointSurvivalPi`. -/
theorem jointSurvivalPi_def {ι : Type*} (ν : Measure (ι → ℝ)) (t : ι → ℝ) :
    jointSurvivalPi ν t = ν.real {z : ι → ℝ | ∀ i, t i < z i} := (rfl)

/-- The multivariate **joint cumulative distribution function**
`jointCdfPi ν t = ν.real {z : ι → ℝ | ∀ i, z i ≤ t i}` of a measure `ν` on `ι → ℝ`. -/
def jointCdfPi {ι : Type*} (ν : Measure (ι → ℝ)) (t : ι → ℝ) : ℝ :=
  ν.real {z : ι → ℝ | ∀ i, z i ≤ t i}

/-- Definitional unfolding of `ProbabilityTheory.jointCdfPi`. -/
theorem jointCdfPi_def {ι : Type*} (ν : Measure (ι → ℝ)) (t : ι → ℝ) :
    jointCdfPi ν t = ν.real {z : ι → ℝ | ∀ i, z i ≤ t i} := (rfl)

/-- Nonnegativity of `ProbabilityTheory.jointSurvivalPi`. -/
theorem jointSurvivalPi_nonneg {ι : Type*} (ν : Measure (ι → ℝ)) (t : ι → ℝ) :
    0 ≤ jointSurvivalPi ν t := by
  rw [jointSurvivalPi_def]; exact measureReal_nonneg

/-- Nonnegativity of `ProbabilityTheory.jointCdfPi`. -/
theorem jointCdfPi_nonneg {ι : Type*} (ν : Measure (ι → ℝ)) (t : ι → ℝ) :
    0 ≤ jointCdfPi ν t := by
  rw [jointCdfPi_def]; exact measureReal_nonneg

/-- Upper bound `jointSurvivalPi ν t ≤ 1` for a probability measure `ν` on `ι → ℝ`. -/
theorem jointSurvivalPi_le_one {ι : Type*} (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν]
    (t : ι → ℝ) : jointSurvivalPi ν t ≤ 1 := by
  rw [jointSurvivalPi_def]; exact measureReal_le_one

/-- Upper bound `jointCdfPi ν t ≤ 1` for a probability measure `ν` on `ι → ℝ`. -/
theorem jointCdfPi_le_one {ι : Type*} (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν]
    (t : ι → ℝ) : jointCdfPi ν t ≤ 1 := by
  rw [jointCdfPi_def]; exact measureReal_le_one

/-- The multivariate joint survival function of a finite product probability measure `Measure.pi μ`
factors as the product of the marginal survival functions. -/
@[simp]
theorem jointSurvivalPi_pi {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (t : ι → ℝ) :
    jointSurvivalPi (Measure.pi μ) t = ∏ i, survivalFun (μ i) (t i) := by
  have hset : {z : ι → ℝ | ∀ i, t i < z i} = Set.univ.pi fun i ↦ Set.Ioi (t i) := by
    ext z; simp
  rw [jointSurvivalPi_def, hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← measureReal_def, ← survivalFun_eq_measureReal_Ioi]

/-- The multivariate joint CDF of a finite product probability measure `Measure.pi μ` factors as
the product of the marginal CDFs. -/
@[simp]
theorem jointCdfPi_pi {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (t : ι → ℝ) :
    jointCdfPi (Measure.pi μ) t = ∏ i, cdf (μ i) (t i) := by
  have hset : {z : ι → ℝ | ∀ i, z i ≤ t i} = Set.univ.pi fun i ↦ Set.Iic (t i) := by
    ext z; simp [Pi.le_def]
  rw [jointCdfPi_def, hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← measureReal_def, ← cdf_eq_real]

/-- Diagonal evaluation `jointSurvivalPi ν (fun _ ↦ t)` equals the survival function of the
coordinatewise minimum (series system lifetime). -/
theorem jointSurvivalPi_const {ι : Type*} [Fintype ι] [Nonempty ι] (ν : Measure (ι → ℝ))
    [IsProbabilityMeasure ν] (t : ℝ) :
    jointSurvivalPi ν (fun _ ↦ t) =
      survivalFun (ν.map fun z ↦ Finset.univ.inf' Finset.univ_nonempty z) t := by
  rw [survivalFun_eq_measureReal_Ioi, map_measureReal_apply measurable_pi_inf' measurableSet_Ioi,
    jointSurvivalPi_def]
  congr 1; ext z; simp [Finset.lt_inf'_iff]

/-- Diagonal evaluation `jointCdfPi ν (fun _ ↦ t)` equals the CDF of the coordinatewise maximum
(parallel system lifetime). -/
theorem jointCdfPi_const {ι : Type*} [Fintype ι] [Nonempty ι] (ν : Measure (ι → ℝ))
    [IsProbabilityMeasure ν] (t : ℝ) :
    jointCdfPi ν (fun _ ↦ t) =
      cdf (ν.map fun z ↦ Finset.univ.sup' Finset.univ_nonempty z) t := by
  rw [cdf_eq_real, map_measureReal_apply measurable_pi_sup' measurableSet_Iic, jointCdfPi_def]
  congr 1; ext z; simp [Finset.sup'_le_iff]

/-- Identification of `jointSurvivalPi` on `Fin 2 → ℝ` with bivariate `jointSurvival` under
`MeasurableEquiv.piFinTwo`. -/
theorem jointSurvivalPi_finTwo_eq_jointSurvival (ν : Measure (Fin 2 → ℝ)) (t : Fin 2 → ℝ) :
    jointSurvivalPi ν t =
      jointSurvival (ν.map (MeasurableEquiv.piFinTwo fun _ ↦ ℝ)) (t 0) (t 1) := by
  rw [jointSurvival_def,
    map_measureReal_apply (MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ).measurable
      (measurableSet_Ioi.prod measurableSet_Ioi),
    jointSurvivalPi_def]
  congr 1; ext z
  simp [Fin.forall_fin_two]

/-- Identification of `jointCdfPi` on `Fin 2 → ℝ` with bivariate `jointCdf` under
`MeasurableEquiv.piFinTwo`. -/
theorem jointCdfPi_finTwo_eq_jointCdf (ν : Measure (Fin 2 → ℝ)) (t : Fin 2 → ℝ) :
    jointCdfPi ν t =
      jointCdf (ν.map (MeasurableEquiv.piFinTwo fun _ ↦ ℝ)) (t 0) (t 1) := by
  rw [jointCdf_def,
    map_measureReal_apply (MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ).measurable
      (measurableSet_Iic.prod measurableSet_Iic),
    jointCdfPi_def]
  congr 1; ext z
  simp [Fin.forall_fin_two]

/-- Survival function of the minimum of independent product coordinates via
`ProbabilityTheory.survivalFun_min_indep`. -/
theorem survivalFun_min_pi {ι : Type*} [Fintype ι] [Nonempty ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (t : ℝ) :
    survivalFun ((Measure.pi μ).map fun z ↦ Finset.univ.inf' Finset.univ_nonempty z) t =
      ∏ i, survivalFun (μ i) t :=
  survivalFun_min_indep (iIndepFun_pi (μ := μ) fun _ ↦ measurable_id.aemeasurable)
    (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, map_eval_pi μ i⟩) t

/-- CDF of the maximum of independent product coordinates via `TauCeti.Probability.cdf_max_indep`.
-/
theorem cdf_max_pi {ι : Type*} [Fintype ι] [Nonempty ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (t : ℝ) :
    cdf ((Measure.pi μ).map fun z ↦ Finset.univ.sup' Finset.univ_nonempty z) t =
      ∏ i, cdf (μ i) t :=
  TauCeti.Probability.cdf_max_indep (iIndepFun_pi (μ := μ) fun _ ↦ measurable_id.aemeasurable)
    (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, map_eval_pi μ i⟩) t

/-- CDF of the minimum of independent product coordinates via `TauCeti.Probability.cdf_min_indep`.
-/
theorem cdf_min_pi {ι : Type*} [Fintype ι] [Nonempty ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (t : ℝ) :
    cdf ((Measure.pi μ).map fun z ↦ Finset.univ.inf' Finset.univ_nonempty z) t =
      1 - ∏ i, (1 - cdf (μ i) t) :=
  TauCeti.Probability.cdf_min_indep (iIndepFun_pi (μ := μ) fun _ ↦ measurable_id.aemeasurable)
    (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, map_eval_pi μ i⟩) t

/-- Survival function of the maximum of independent product coordinates. -/
theorem survivalFun_max_pi {ι : Type*} [Fintype ι] [Nonempty ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (t : ℝ) :
    survivalFun ((Measure.pi μ).map fun z ↦ Finset.univ.sup' Finset.univ_nonempty z) t =
      1 - ∏ i, cdf (μ i) t := by
  rw [survivalFun_def, cdf_max_pi]

end JointFunctions

/-! ### 2. Multivariate Orthant Dependence, Diagonal Consequences, and Bivariate Duality -/

section OrthantDependence

/-- A Borel probability measure `ν` on `ι → ℝ` is **positively upper orthant dependent** (`PUOD`)
if `∏ i, survivalFun (ν.map fun z ↦ z i) (t i) ≤ jointSurvivalPi ν t` for all `t : ι → ℝ`. -/
def IsPUOD {ι : Type*} [Fintype ι] (ν : Measure (ι → ℝ)) : Prop :=
  ∀ t : ι → ℝ, (∏ i, survivalFun (ν.map fun z ↦ z i) (t i)) ≤ jointSurvivalPi ν t

/-- Pointwise characterization of `ProbabilityTheory.IsPUOD`. -/
@[simp, grind =]
theorem isPUOD_iff {ι : Type*} [Fintype ι] {ν : Measure (ι → ℝ)} :
    IsPUOD ν ↔
      ∀ t : ι → ℝ, (∏ i, survivalFun (ν.map fun z ↦ z i) (t i)) ≤ jointSurvivalPi ν t :=
  Iff.rfl

/-- A Borel probability measure `ν` on `ι → ℝ` is **negatively upper orthant dependent** (`NUOD`)
if `jointSurvivalPi ν t ≤ ∏ i, survivalFun (ν.map fun z ↦ z i) (t i)` for all `t : ι → ℝ`. -/
def IsNUOD {ι : Type*} [Fintype ι] (ν : Measure (ι → ℝ)) : Prop :=
  ∀ t : ι → ℝ, jointSurvivalPi ν t ≤ ∏ i, survivalFun (ν.map fun z ↦ z i) (t i)

/-- Pointwise characterization of `ProbabilityTheory.IsNUOD`. -/
@[simp, grind =]
theorem isNUOD_iff {ι : Type*} [Fintype ι] {ν : Measure (ι → ℝ)} :
    IsNUOD ν ↔
      ∀ t : ι → ℝ, jointSurvivalPi ν t ≤ ∏ i, survivalFun (ν.map fun z ↦ z i) (t i) :=
  Iff.rfl

/-- A Borel probability measure `ν` on `ι → ℝ` is **positively lower orthant dependent** (`PLOD`)
if `∏ i, cdf (ν.map fun z ↦ z i) (t i) ≤ jointCdfPi ν t` for all `t : ι → ℝ`. -/
def IsPLOD {ι : Type*} [Fintype ι] (ν : Measure (ι → ℝ)) : Prop :=
  ∀ t : ι → ℝ, (∏ i, cdf (ν.map fun z ↦ z i) (t i)) ≤ jointCdfPi ν t

/-- Pointwise characterization of `ProbabilityTheory.IsPLOD`. -/
@[simp, grind =]
theorem isPLOD_iff {ι : Type*} [Fintype ι] {ν : Measure (ι → ℝ)} :
    IsPLOD ν ↔ ∀ t : ι → ℝ, (∏ i, cdf (ν.map fun z ↦ z i) (t i)) ≤ jointCdfPi ν t :=
  Iff.rfl

/-- A Borel probability measure `ν` on `ι → ℝ` is **negatively lower orthant dependent** (`NLOD`)
if `jointCdfPi ν t ≤ ∏ i, cdf (ν.map fun z ↦ z i) (t i)` for all `t : ι → ℝ`. -/
def IsNLOD {ι : Type*} [Fintype ι] (ν : Measure (ι → ℝ)) : Prop :=
  ∀ t : ι → ℝ, jointCdfPi ν t ≤ ∏ i, cdf (ν.map fun z ↦ z i) (t i)

/-- Pointwise characterization of `ProbabilityTheory.IsNLOD`. -/
@[simp, grind =]
theorem isNLOD_iff {ι : Type*} [Fintype ι] {ν : Measure (ι → ℝ)} :
    IsNLOD ν ↔ ∀ t : ι → ℝ, jointCdfPi ν t ≤ ∏ i, cdf (ν.map fun z ↦ z i) (t i) :=
  Iff.rfl

/-- A finite family `X : ι → Ω → ℝ` on `(Ω, P)` is **positively upper orthant dependent** if
`∏ i, P.real {ω | t i < X i ω} ≤ P.real {ω | ∀ i, t i < X i ω}` for all `t : ι → ℝ`. -/
def IsPUODFun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (X : ι → Ω → ℝ) (P : Measure Ω) :
    Prop :=
  ∀ t : ι → ℝ, (∏ i, P.real {ω | t i < X i ω}) ≤ P.real {ω | ∀ i, t i < X i ω}

/-- Pointwise upper-orthant characterization of `ProbabilityTheory.IsPUODFun`. -/
@[simp, grind =]
theorem isPUODFun_iff {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {X : ι → Ω → ℝ}
    {P : Measure Ω} :
    IsPUODFun X P ↔
      ∀ t : ι → ℝ, (∏ i, P.real {ω | t i < X i ω}) ≤ P.real {ω | ∀ i, t i < X i ω} :=
  Iff.rfl

/-- A finite family `X : ι → Ω → ℝ` on `(Ω, P)` is **negatively upper orthant dependent** if
`P.real {ω | ∀ i, t i < X i ω} ≤ ∏ i, P.real {ω | t i < X i ω}` for all `t : ι → ℝ`. -/
def IsNUODFun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (X : ι → Ω → ℝ) (P : Measure Ω) :
    Prop :=
  ∀ t : ι → ℝ, P.real {ω | ∀ i, t i < X i ω} ≤ ∏ i, P.real {ω | t i < X i ω}

/-- Pointwise upper-orthant characterization of `ProbabilityTheory.IsNUODFun`. -/
@[simp, grind =]
theorem isNUODFun_iff {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {X : ι → Ω → ℝ}
    {P : Measure Ω} :
    IsNUODFun X P ↔
      ∀ t : ι → ℝ, P.real {ω | ∀ i, t i < X i ω} ≤ ∏ i, P.real {ω | t i < X i ω} :=
  Iff.rfl

/-- A finite family `X : ι → Ω → ℝ` on `(Ω, P)` is **positively lower orthant dependent** if
`∏ i, P.real {ω | X i ω ≤ t i} ≤ P.real {ω | ∀ i, X i ω ≤ t i}` for all `t : ι → ℝ`. -/
def IsPLODFun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (X : ι → Ω → ℝ) (P : Measure Ω) :
    Prop :=
  ∀ t : ι → ℝ, (∏ i, P.real {ω | X i ω ≤ t i}) ≤ P.real {ω | ∀ i, X i ω ≤ t i}

/-- Pointwise lower-orthant characterization of `ProbabilityTheory.IsPLODFun`. -/
@[simp, grind =]
theorem isPLODFun_iff {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {X : ι → Ω → ℝ}
    {P : Measure Ω} :
    IsPLODFun X P ↔
      ∀ t : ι → ℝ, (∏ i, P.real {ω | X i ω ≤ t i}) ≤ P.real {ω | ∀ i, X i ω ≤ t i} :=
  Iff.rfl

/-- A finite family `X : ι → Ω → ℝ` on `(Ω, P)` is **negatively lower orthant dependent** if
`P.real {ω | ∀ i, X i ω ≤ t i} ≤ ∏ i, P.real {ω | X i ω ≤ t i}` for all `t : ι → ℝ`. -/
def IsNLODFun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (X : ι → Ω → ℝ) (P : Measure Ω) :
    Prop :=
  ∀ t : ι → ℝ, P.real {ω | ∀ i, X i ω ≤ t i} ≤ ∏ i, P.real {ω | X i ω ≤ t i}

/-- Pointwise lower-orthant characterization of `ProbabilityTheory.IsNLODFun`. -/
@[simp, grind =]
theorem isNLODFun_iff {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {X : ι → Ω → ℝ}
    {P : Measure Ω} :
    IsNLODFun X P ↔
      ∀ t : ι → ℝ, P.real {ω | ∀ i, X i ω ≤ t i} ≤ ∏ i, P.real {ω | X i ω ≤ t i} :=
  Iff.rfl

private lemma map_eval_map_fun {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {X : ι → Ω → ℝ} {P : Measure Ω} (hX : ∀ i, AEMeasurable (X i) P) (i : ι) :
    (P.map fun ω j ↦ X j ω).map (fun z ↦ z i) = P.map (X i) := by
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable (.of_eval hX)]
  rfl

private lemma jointSurvivalPi_map_fun {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {X : ι → Ω → ℝ} {P : Measure Ω} (hX : ∀ i, AEMeasurable (X i) P) (t : ι → ℝ) :
    jointSurvivalPi (P.map fun ω j ↦ X j ω) t = P.real {ω | ∀ i, t i < X i ω} := by
  rw [jointSurvivalPi_def,
    map_measureReal_apply_of_aemeasurable (.of_eval hX) (measurableSet_pi_Ioi t)]
  rfl

private lemma jointCdfPi_map_fun {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {X : ι → Ω → ℝ} {P : Measure Ω} (hX : ∀ i, AEMeasurable (X i) P) (t : ι → ℝ) :
    jointCdfPi (P.map fun ω j ↦ X j ω) t = P.real {ω | ∀ i, X i ω ≤ t i} := by
  rw [jointCdfPi_def,
    map_measureReal_apply_of_aemeasurable (.of_eval hX) (measurableSet_pi_Iic t)]
  rfl

private lemma survivalFun_map_eq_measureReal_lt {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) (t : ℝ) :
    survivalFun (P.map X) t = P.real {ω | t < X ω} := by
  rw [survivalFun_eq_measureReal_Ioi, map_measureReal_apply_of_aemeasurable hX measurableSet_Ioi]
  rfl

private lemma cdf_map_eq_measureReal_le {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) (t : ℝ) :
    cdf (P.map X) t = P.real {ω | X ω ≤ t} := by
  rw [P.cdf_map X hX t]; rfl

/-- An `AEMeasurable` family `X : ι → Ω → ℝ` on a probability space satisfies `IsPUODFun` iff its
joint law `P.map (fun ω i ↦ X i ω)` satisfies `IsPUOD`. -/
theorem isPUODFun_iff_map {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {X : ι → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) :
    IsPUODFun X P ↔ IsPUOD (P.map fun ω i ↦ X i ω) := by
  rw [isPUODFun_iff, isPUOD_iff]
  refine forall_congr' fun t ↦ ?_
  have hprod : (∏ i, P.real {ω | t i < X i ω}) =
      ∏ i, survivalFun ((P.map fun ω j ↦ X j ω).map fun z ↦ z i) (t i) :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [map_eval_map_fun hX i, survivalFun_map_eq_measureReal_lt (hX i) (t i)]
  rw [jointSurvivalPi_map_fun hX t, hprod]

/-- An `AEMeasurable` family `X : ι → Ω → ℝ` on a probability space satisfies `IsNUODFun` iff its
joint law `P.map (fun ω i ↦ X i ω)` satisfies `IsNUOD`. -/
theorem isNUODFun_iff_map {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {X : ι → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) :
    IsNUODFun X P ↔ IsNUOD (P.map fun ω i ↦ X i ω) := by
  rw [isNUODFun_iff, isNUOD_iff]
  refine forall_congr' fun t ↦ ?_
  have hprod : (∏ i, P.real {ω | t i < X i ω}) =
      ∏ i, survivalFun ((P.map fun ω j ↦ X j ω).map fun z ↦ z i) (t i) :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [map_eval_map_fun hX i, survivalFun_map_eq_measureReal_lt (hX i) (t i)]
  rw [jointSurvivalPi_map_fun hX t, hprod]

/-- An `AEMeasurable` family `X : ι → Ω → ℝ` on a probability space satisfies `IsPLODFun` iff its
joint law `P.map (fun ω i ↦ X i ω)` satisfies `IsPLOD`. -/
theorem isPLODFun_iff_map {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {X : ι → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) :
    IsPLODFun X P ↔ IsPLOD (P.map fun ω i ↦ X i ω) := by
  rw [isPLODFun_iff, isPLOD_iff]
  refine forall_congr' fun t ↦ ?_
  have hprod : (∏ i, P.real {ω | X i ω ≤ t i}) =
      ∏ i, cdf ((P.map fun ω j ↦ X j ω).map fun z ↦ z i) (t i) :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [map_eval_map_fun hX i, cdf_map_eq_measureReal_le (hX i) (t i)]
  rw [jointCdfPi_map_fun hX t, hprod]

/-- An `AEMeasurable` family `X : ι → Ω → ℝ` on a probability space satisfies `IsNLODFun` iff its
joint law `P.map (fun ω i ↦ X i ω)` satisfies `IsNLOD`. -/
theorem isNLODFun_iff_map {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {X : ι → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) :
    IsNLODFun X P ↔ IsNLOD (P.map fun ω i ↦ X i ω) := by
  rw [isNLODFun_iff, isNLOD_iff]
  refine forall_congr' fun t ↦ ?_
  have hprod : (∏ i, P.real {ω | X i ω ≤ t i}) =
      ∏ i, cdf ((P.map fun ω j ↦ X j ω).map fun z ↦ z i) (t i) :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [map_eval_map_fun hX i, cdf_map_eq_measureReal_le (hX i) (t i)]
  rw [jointCdfPi_map_fun hX t, hprod]

/-- A probability measure `ν` on `ι → ℝ` is `IsPUOD` iff the coordinate projections satisfy
`IsPUODFun` under `ν`. -/
theorem isPUOD_iff_isPUODFun {ι : Type*} [Fintype ι] {ν : Measure (ι → ℝ)}
    [IsProbabilityMeasure ν] :
    IsPUOD ν ↔ IsPUODFun (fun i z ↦ z i) ν := by
  rw [isPUODFun_iff_map (fun i ↦ (measurable_pi_apply i).aemeasurable)]
  have hid : (fun (z : ι → ℝ) i ↦ z i) = id := rfl
  rw [hid, Measure.map_id]

/-- A probability measure `ν` on `ι → ℝ` is `IsNUOD` iff the coordinate projections satisfy
`IsNUODFun` under `ν`. -/
theorem isNUOD_iff_isNUODFun {ι : Type*} [Fintype ι] {ν : Measure (ι → ℝ)}
    [IsProbabilityMeasure ν] :
    IsNUOD ν ↔ IsNUODFun (fun i z ↦ z i) ν := by
  rw [isNUODFun_iff_map (fun i ↦ (measurable_pi_apply i).aemeasurable)]
  have hid : (fun (z : ι → ℝ) i ↦ z i) = id := rfl
  rw [hid, Measure.map_id]

/-- A probability measure `ν` on `ι → ℝ` is `IsPLOD` iff the coordinate projections satisfy
`IsPLODFun` under `ν`. -/
theorem isPLOD_iff_isPLODFun {ι : Type*} [Fintype ι] {ν : Measure (ι → ℝ)}
    [IsProbabilityMeasure ν] :
    IsPLOD ν ↔ IsPLODFun (fun i z ↦ z i) ν := by
  rw [isPLODFun_iff_map (fun i ↦ (measurable_pi_apply i).aemeasurable)]
  have hid : (fun (z : ι → ℝ) i ↦ z i) = id := rfl
  rw [hid, Measure.map_id]

/-- A probability measure `ν` on `ι → ℝ` is `IsNLOD` iff the coordinate projections satisfy
`IsNLODFun` under `ν`. -/
theorem isNLOD_iff_isNLODFun {ι : Type*} [Fintype ι] {ν : Measure (ι → ℝ)}
    [IsProbabilityMeasure ν] :
    IsNLOD ν ↔ IsNLODFun (fun i z ↦ z i) ν := by
  rw [isNLODFun_iff_map (fun i ↦ (measurable_pi_apply i).aemeasurable)]
  have hid : (fun (z : ι → ℝ) i ↦ z i) = id := rfl
  rw [hid, Measure.map_id]

/-- Every finite product of probability measures on `ℝ` is positively upper orthant dependent. -/
theorem isPUOD_pi {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] : IsPUOD (Measure.pi μ) := by
  rw [isPUOD_iff]; intro t; simp only [map_eval_pi, jointSurvivalPi_pi, le_rfl]

/-- Every finite product of probability measures on `ℝ` is negatively upper orthant dependent. -/
theorem isNUOD_pi {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] : IsNUOD (Measure.pi μ) := by
  rw [isNUOD_iff]; intro t; simp only [map_eval_pi, jointSurvivalPi_pi, le_rfl]

/-- Every finite product of probability measures on `ℝ` is positively lower orthant dependent. -/
theorem isPLOD_pi {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] : IsPLOD (Measure.pi μ) := by
  rw [isPLOD_iff]; intro t; simp only [map_eval_pi, jointCdfPi_pi, le_rfl]

/-- Every finite product of probability measures on `ℝ` is negatively lower orthant dependent. -/
theorem isNLOD_pi {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] : IsNLOD (Measure.pi μ) := by
  rw [isNLOD_iff]; intro t; simp only [map_eval_pi, jointCdfPi_pi, le_rfl]

/-- Mutually independent `AEMeasurable` real random variables form a `PUOD` family. -/
theorem iIndepFun.isPUODFun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {X : ι → Ω → ℝ}
    {P : Measure Ω} (hind : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) :
    IsPUODFun X P := by
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  rw [isPUODFun_iff_map hX, hind.map_fun_eq_pi_map hX]
  exact isPUOD_pi _

/-- Mutually independent `AEMeasurable` real random variables form an `NUOD` family. -/
theorem iIndepFun.isNUODFun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {X : ι → Ω → ℝ}
    {P : Measure Ω} (hind : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) :
    IsNUODFun X P := by
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  rw [isNUODFun_iff_map hX, hind.map_fun_eq_pi_map hX]
  exact isNUOD_pi _

/-- Mutually independent `AEMeasurable` real random variables form a `PLOD` family. -/
theorem iIndepFun.isPLODFun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {X : ι → Ω → ℝ}
    {P : Measure Ω} (hind : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) :
    IsPLODFun X P := by
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  rw [isPLODFun_iff_map hX, hind.map_fun_eq_pi_map hX]
  exact isPLOD_pi _

/-- Mutually independent `AEMeasurable` real random variables form an `NLOD` family. -/
theorem iIndepFun.isNLODFun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {X : ι → Ω → ℝ}
    {P : Measure Ω} (hind : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) :
    IsNLODFun X P := by
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  rw [isNLODFun_iff_map hX, hind.map_fun_eq_pi_map hX]
  exact isNLOD_pi _

/-- **Series lower bound under `IsPUOD`**: for a positively upper orthant dependent probability
measure on `ι → ℝ`, the product of marginal survivals is bounded above by the series system
survival function. -/
theorem IsPUOD.prod_survivalFun_le_series {ι : Type*} [Fintype ι] [Nonempty ι]
    {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν] (h : IsPUOD ν) (t : ℝ) :
    (∏ i, survivalFun (ν.map fun z ↦ z i) t) ≤
      survivalFun (ν.map fun z ↦ Finset.univ.inf' Finset.univ_nonempty z) t := by
  rw [← jointSurvivalPi_const]; exact h (fun _ ↦ t)

/-- **Series upper bound under `IsNUOD`**: for a negatively upper orthant dependent probability
measure on `ι → ℝ`, the series system survival function is bounded above by the product of
marginal survivals. -/
theorem IsNUOD.series_le_prod_survivalFun {ι : Type*} [Fintype ι] [Nonempty ι]
    {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν] (h : IsNUOD ν) (t : ℝ) :
    survivalFun (ν.map fun z ↦ Finset.univ.inf' Finset.univ_nonempty z) t ≤
      ∏ i, survivalFun (ν.map fun z ↦ z i) t := by
  rw [← jointSurvivalPi_const]; exact h (fun _ ↦ t)

/-- **Parallel upper bound under `IsPLOD`**: for a positively lower orthant dependent probability
measure on `ι → ℝ`, the parallel system survival function is bounded above by `1 - ∏ i, F_i(t)`.
-/
theorem IsPLOD.parallel_le_one_sub_prod_cdf {ι : Type*} [Fintype ι] [Nonempty ι]
    {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν] (h : IsPLOD ν) (t : ℝ) :
    survivalFun (ν.map fun z ↦ Finset.univ.sup' Finset.univ_nonempty z) t ≤
      1 - ∏ i, cdf (ν.map fun z ↦ z i) t := by
  rw [survivalFun_def, ← jointCdfPi_const]; linarith [h (fun _ ↦ t)]

/-- **Parallel lower bound under `IsNLOD`**: for a negatively lower orthant dependent probability
measure on `ι → ℝ`, `1 - ∏ i, F_i(t)` is bounded above by the parallel system survival function.
-/
theorem IsNLOD.one_sub_prod_cdf_le_parallel {ι : Type*} [Fintype ι] [Nonempty ι]
    {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν] (h : IsNLOD ν) (t : ℝ) :
    1 - ∏ i, cdf (ν.map fun z ↦ z i) t ≤
      survivalFun (ν.map fun z ↦ Finset.univ.sup' Finset.univ_nonempty z) t := by
  rw [survivalFun_def, ← jointCdfPi_const]; linarith [h (fun _ ↦ t)]

/-- Under `IsPUOD`, the series system of independent marginals has survival bounded above by the
joint series system survival. -/
theorem IsPUOD.series_pi_le_series {ι : Type*} [Fintype ι] [Nonempty ι]
    {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν] (h : IsPUOD ν) (t : ℝ) :
    survivalFun ((Measure.pi fun i ↦ ν.map fun z ↦ z i).map fun z ↦
        Finset.univ.inf' Finset.univ_nonempty z) t ≤
      survivalFun (ν.map fun z ↦ Finset.univ.inf' Finset.univ_nonempty z) t := by
  rw [survivalFun_min_pi]; exact h.prod_survivalFun_le_series t

/-- Under `IsNUOD`, the joint series system survival is bounded above by the series system of
independent marginals. -/
theorem IsNUOD.series_le_series_pi {ι : Type*} [Fintype ι] [Nonempty ι]
    {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν] (h : IsNUOD ν) (t : ℝ) :
    survivalFun (ν.map fun z ↦ Finset.univ.inf' Finset.univ_nonempty z) t ≤
      survivalFun ((Measure.pi fun i ↦ ν.map fun z ↦ z i).map fun z ↦
        Finset.univ.inf' Finset.univ_nonempty z) t := by
  rw [survivalFun_min_pi]; exact h.series_le_prod_survivalFun t

/-- Under `IsPLOD`, the joint parallel system survival is bounded above by the parallel system of
independent marginals. -/
theorem IsPLOD.parallel_le_parallel_pi {ι : Type*} [Fintype ι] [Nonempty ι]
    {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν] (h : IsPLOD ν) (t : ℝ) :
    survivalFun (ν.map fun z ↦ Finset.univ.sup' Finset.univ_nonempty z) t ≤
      survivalFun ((Measure.pi fun i ↦ ν.map fun z ↦ z i).map fun z ↦
        Finset.univ.sup' Finset.univ_nonempty z) t := by
  rw [survivalFun_max_pi]; exact h.parallel_le_one_sub_prod_cdf t

/-- Under `IsNLOD`, the parallel system of independent marginals has survival bounded above by the
joint parallel system survival. -/
theorem IsNLOD.parallel_pi_le_parallel {ι : Type*} [Fintype ι] [Nonempty ι]
    {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν] (h : IsNLOD ν) (t : ℝ) :
    survivalFun ((Measure.pi fun i ↦ ν.map fun z ↦ z i).map fun z ↦
        Finset.univ.sup' Finset.univ_nonempty z) t ≤
      survivalFun (ν.map fun z ↦ Finset.univ.sup' Finset.univ_nonempty z) t := by
  rw [survivalFun_max_pi]; exact h.one_sub_prod_cdf_le_parallel t

/-- **Bivariate `PUOD`–`PQD` equivalence**: a probability measure `ν` on `Fin 2 → ℝ` is `PUOD` iff
its `ℝ × ℝ` pushforward under `MeasurableEquiv.piFinTwo` is positively quadrant dependent. -/
theorem isPUOD_finTwo_iff_isPosQuadrantDep {ν : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure ν] :
    IsPUOD ν ↔ IsPosQuadrantDep (ν.map (MeasurableEquiv.piFinTwo fun _ ↦ ℝ)) := by
  rw [isPUOD_iff, isPosQuadrantDep_iff_jointSurvival]
  constructor
  · intro h x y
    have ht := h ![x, y]
    rw [Fin.prod_univ_two, jointSurvivalPi_finTwo_eq_jointSurvival] at ht
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      fst_map_piFinTwo, snd_map_piFinTwo, survivalFun_def] using ht
  · intro h t
    have hxy := h (t 0) (t 1)
    rw [Fin.prod_univ_two, jointSurvivalPi_finTwo_eq_jointSurvival]
    simpa only [fst_map_piFinTwo, snd_map_piFinTwo, survivalFun_def] using hxy

/-- **Bivariate `NUOD`–`NQD` equivalence**: a probability measure `ν` on `Fin 2 → ℝ` is `NUOD` iff
its `ℝ × ℝ` pushforward under `MeasurableEquiv.piFinTwo` is negatively quadrant dependent. -/
theorem isNUOD_finTwo_iff_isNegQuadrantDep {ν : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure ν] :
    IsNUOD ν ↔ IsNegQuadrantDep (ν.map (MeasurableEquiv.piFinTwo fun _ ↦ ℝ)) := by
  rw [isNUOD_iff, isNegQuadrantDep_iff_jointSurvival]
  constructor
  · intro h x y
    have ht := h ![x, y]
    rw [Fin.prod_univ_two, jointSurvivalPi_finTwo_eq_jointSurvival] at ht
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      fst_map_piFinTwo, snd_map_piFinTwo, survivalFun_def] using ht
  · intro h t
    have hxy := h (t 0) (t 1)
    rw [Fin.prod_univ_two, jointSurvivalPi_finTwo_eq_jointSurvival]
    simpa only [fst_map_piFinTwo, snd_map_piFinTwo, survivalFun_def] using hxy

/-- **Bivariate `PLOD`–`PQD` equivalence**: a measure `ν` on `Fin 2 → ℝ` is `PLOD` iff its `ℝ × ℝ`
pushforward under `MeasurableEquiv.piFinTwo` is positively quadrant dependent. -/
theorem isPLOD_finTwo_iff_isPosQuadrantDep {ν : Measure (Fin 2 → ℝ)} :
    IsPLOD ν ↔ IsPosQuadrantDep (ν.map (MeasurableEquiv.piFinTwo fun _ ↦ ℝ)) := by
  rw [isPLOD_iff, isPosQuadrantDep_iff]
  constructor
  · intro h x y
    have ht := h ![x, y]
    rw [Fin.prod_univ_two, jointCdfPi_finTwo_eq_jointCdf] at ht
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      fst_map_piFinTwo, snd_map_piFinTwo] using ht
  · intro h t
    have hxy := h (t 0) (t 1)
    rw [Fin.prod_univ_two, jointCdfPi_finTwo_eq_jointCdf]
    simpa only [fst_map_piFinTwo, snd_map_piFinTwo] using hxy

/-- **Bivariate `NLOD`–`NQD` equivalence**: a measure `ν` on `Fin 2 → ℝ` is `NLOD` iff its `ℝ × ℝ`
pushforward under `MeasurableEquiv.piFinTwo` is negatively quadrant dependent. -/
theorem isNLOD_finTwo_iff_isNegQuadrantDep {ν : Measure (Fin 2 → ℝ)} :
    IsNLOD ν ↔ IsNegQuadrantDep (ν.map (MeasurableEquiv.piFinTwo fun _ ↦ ℝ)) := by
  rw [isNLOD_iff, isNegQuadrantDep_iff]
  constructor
  · intro h x y
    have ht := h ![x, y]
    rw [Fin.prod_univ_two, jointCdfPi_finTwo_eq_jointCdf] at ht
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      fst_map_piFinTwo, snd_map_piFinTwo] using ht
  · intro h t
    have hxy := h (t 0) (t 1)
    rw [Fin.prod_univ_two, jointCdfPi_finTwo_eq_jointCdf]
    simpa only [fst_map_piFinTwo, snd_map_piFinTwo] using hxy

/-- On `Fin 2`, `IsPUOD` and `IsPLOD` are equivalent for probability measures. -/
theorem isPUOD_finTwo_iff_isPLOD {ν : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure ν] :
    IsPUOD ν ↔ IsPLOD ν :=
  isPUOD_finTwo_iff_isPosQuadrantDep.trans isPLOD_finTwo_iff_isPosQuadrantDep.symm

/-- On `Fin 2`, `IsNUOD` and `IsNLOD` are equivalent for probability measures. -/
theorem isNUOD_finTwo_iff_isNLOD {ν : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure ν] :
    IsNUOD ν ↔ IsNLOD ν :=
  isNUOD_finTwo_iff_isNegQuadrantDep.trans isNLOD_finTwo_iff_isNegQuadrantDep.symm

/-- **Two-component opposite-sign duality**: for any probability measure `ν` on `Fin 2 → ℝ`, the
parallel-system survival surplus equals the negative of the series-system survival surplus at every
threshold `t : ℝ`. -/
theorem survivalFun_max_finTwo_sub_eq (ν : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure ν]
    (t : ℝ) :
    survivalFun (ν.map fun z ↦ Finset.univ.sup' Finset.univ_nonempty z) t -
        (1 - ∏ i, cdf (ν.map fun z ↦ z i) t) =
      -(survivalFun (ν.map fun z ↦ Finset.univ.inf' Finset.univ_nonempty z) t -
        ∏ i, survivalFun (ν.map fun z ↦ z i) t) := by
  let e := MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ
  have hmax : survivalFun (ν.map fun z ↦ Finset.univ.sup' Finset.univ_nonempty z) t =
      1 - jointCdf (ν.map e) t t := by
    rw [survivalFun_def, ← jointCdfPi_const, jointCdfPi_finTwo_eq_jointCdf]
  have hmin : survivalFun (ν.map fun z ↦ Finset.univ.inf' Finset.univ_nonempty z) t =
      jointSurvival (ν.map e) t t := by
    rw [← jointSurvivalPi_const, jointSurvivalPi_finTwo_eq_jointSurvival]
  have hprod_cdf : (∏ i : Fin 2, cdf (ν.map fun z ↦ z i) t) =
      cdf (ν.map e).fst t * cdf (ν.map e).snd t := by
    rw [Fin.prod_univ_two, fst_map_piFinTwo, snd_map_piFinTwo]
  have hprod_surv : (∏ i : Fin 2, survivalFun (ν.map fun z ↦ z i) t) =
      (1 - cdf (ν.map e).fst t) * (1 - cdf (ν.map e).snd t) := by
    rw [Fin.prod_univ_two, fst_map_piFinTwo, snd_map_piFinTwo, survivalFun_def, survivalFun_def]
  have hdual := jointSurvival_sub_eq_jointCdf_sub (π := ν.map e) t t
  rw [hmax, hmin, hprod_cdf, hprod_surv]
  linarith

end OrthantDependence

/-! ### 3. Parallel System Inclusion–Exclusion (Poincaré Formula) -/

section ParallelPoincare

/-- **Poincaré inclusion–exclusion formula for parallel systems**: for a finite nonempty family on
`ι → ℝ` under a probability measure `ν`, the survival function of the maximum expands as an
alternating sum over nonempty subsets `S ⊆ ι`. -/
theorem survivalFun_max_eq_sum_powerset {ι : Type*} [Fintype ι] [Nonempty ι]
    (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν] (t : ℝ) :
    survivalFun (ν.map fun z ↦ Finset.univ.sup' Finset.univ_nonempty z) t =
      ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter Finset.Nonempty,
        (-1 : ℝ) ^ (S.card - 1) * ν.real {z : ι → ℝ | ∀ i ∈ S, t < z i} := by
  let s (i : ι) : Set (ι → ℝ) := {z : ι → ℝ | t < z i}
  have hs_meas (i : ι) : MeasurableSet (s i) := (measurable_pi_apply i) measurableSet_Ioi
  have hpre : (fun z : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty z) ⁻¹' Set.Ioi t =
      ⋃ i ∈ (Finset.univ : Finset ι), s i := by
    ext z; simp [s, Finset.lt_sup'_iff]
  rw [survivalFun_eq_measureReal_Ioi, map_measureReal_apply measurable_pi_sup' measurableSet_Ioi,
    hpre, measureReal_biUnion_eq_sum_powerset (fun i _ ↦ hs_meas i), Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSne : S.Nonempty := (Finset.mem_filter.mp hS).2
  have hcard : S.card + 1 = (S.card - 1) + 2 := by have := hSne.card_pos; omega
  have hsign : (-1 : ℝ) ^ (S.card + 1) = (-1 : ℝ) ^ (S.card - 1) := by
    rw [hcard, pow_add]; norm_num
  have hinter : (⋂ i ∈ S, s i) = {z : ι → ℝ | ∀ i ∈ S, t < z i} := by ext z; simp [s]
  rw [hsign, hinter]

/-- When every coordinate has zero mass on `(-∞, 0]`, the subset tail probability
`ν.real {z : ι → ℝ | ∀ i ∈ S, t < z i}` agrees with
`jointSurvivalPi ν (fun i ↦ if i ∈ S then t else 0)` for every `t : ℝ` (in particular for
`0 ≤ t`). -/
theorem measureReal_forall_mem_lt_eq_jointSurvivalPi {ι : Type*} [Finite ι] [DecidableEq ι]
    (ν : Measure (ι → ℝ)) (h0 : ∀ i, ν {z : ι → ℝ | z i ≤ 0} = 0)
    (S : Finset ι) (t : ℝ) :
    ν.real {z : ι → ℝ | ∀ i ∈ S, t < z i} =
      jointSurvivalPi ν (fun i ↦ if i ∈ S then t else 0) := by
  let A : Set (ι → ℝ) := {z : ι → ℝ | ∀ i ∈ S, t < z i}
  let B : Set (ι → ℝ) := {z : ι → ℝ | ∀ i, (if i ∈ S then t else 0) < z i}
  have hBA : B ⊆ A := fun z hz i hi ↦ by simpa [hi] using hz i
  have hdiff : A \ B ⊆ ⋃ i : ι, {z : ι → ℝ | z i ≤ 0} := by
    rintro z ⟨hzA, hzB⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    by_contra hpos
    push Not at hpos
    refine hzB fun i ↦ ?_
    by_cases hi : i ∈ S
    · simp [hi, hzA i hi]
    · simp [hi, hpos i]
  have hnull : ν (A \ B) = 0 := measure_mono_null hdiff (measure_iUnion_null h0)
  have hAE : A =ᵐ[ν] B := (ae_subset.mpr hnull).antisymm hBA.eventuallySubset
  rw [jointSurvivalPi_def]
  exact measureReal_congr hAE

/-- **Poincaré formula in joint-survival form for nonnegative lifetimes**: when every coordinate
has zero mass on `(-∞, 0]`, the parallel survival function expands in terms of
`jointSurvivalPi ν (fun i ↦ if i ∈ S then t else 0)` for every `t : ℝ` (in particular for
`0 ≤ t`). -/
theorem survivalFun_max_eq_sum_powerset_zero {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν]
    (h0 : ∀ i, ν {z : ι → ℝ | z i ≤ 0} = 0) (t : ℝ) :
    survivalFun (ν.map fun z ↦ Finset.univ.sup' Finset.univ_nonempty z) t =
      ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter Finset.Nonempty,
        (-1 : ℝ) ^ (S.card - 1) * jointSurvivalPi ν (fun i ↦ if i ∈ S then t else 0) := by
  rw [survivalFun_max_eq_sum_powerset ν t]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [measureReal_forall_mem_lt_eq_jointSurvivalPi ν h0 S t]

end ParallelPoincare

/-! ### 4. Non-Vacuity and Strict Separation Witnesses -/

section Witnesses

private lemma isPosQuadrantDepFun_self {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (P : Measure Ω) [IsProbabilityMeasure P] : IsPosQuadrantDepFun X X P := by
  rw [isPosQuadrantDepFun_iff]; intro x y
  rcases le_total x y with hxy | hyx
  · have heq : {ω | X ω ≤ x ∧ X ω ≤ y} = {ω | X ω ≤ x} := by
      ext ω; exact ⟨And.left, fun hx ↦ ⟨hx, hx.trans hxy⟩⟩
    rw [heq]
    exact mul_le_of_le_one_right measureReal_nonneg measureReal_le_one
  · have heq : {ω | X ω ≤ x ∧ X ω ≤ y} = {ω | X ω ≤ y} := by
      ext ω; exact ⟨And.right, fun hy ↦ ⟨hy.trans hyx, hy⟩⟩
    rw [heq]
    exact mul_le_of_le_one_left measureReal_nonneg measureReal_le_one

private lemma fairBoolMeasure_real_eq (s : Set Bool) :
    fairBoolMeasure.real s =
      (s.indicator (1 : Bool → ℝ) false + s.indicator (1 : Bool → ℝ) true) / 2 := by
  let _ : IsProbabilityMeasure fairBoolMeasure := instIsProbabilityMeasureFairBoolMeasure
  rw [← integral_indicator_one .of_discrete, integral_fairBoolMeasure]

/-- Non-vacuity witness: the comonotone pair on `{1, 2}` is a bivariate probability measure on
`Fin 2 → ℝ` that is simultaneously `IsPUOD` and `IsPLOD`, yet not equal to the product of its
marginals. -/
theorem exists_isPUOD_and_isPLOD_not_indep :
    ∃ ν : Measure (Fin 2 → ℝ), IsProbabilityMeasure ν ∧
      IsPUOD ν ∧ IsPLOD ν ∧ ν ≠ Measure.pi (fun i ↦ ν.map fun z ↦ z i) := by
  let _ : IsProbabilityMeasure fairBoolMeasure := instIsProbabilityMeasureFairBoolMeasure
  let X : Bool → ℝ := fun b ↦ if b then 2 else 1
  let f : Bool → Fin 2 → ℝ := fun b _ ↦ X b
  let ν : Measure (Fin 2 → ℝ) := fairBoolMeasure.map f
  have hprob : IsProbabilityMeasure ν := inferInstance
  have hmap_pi : ν.map (MeasurableEquiv.piFinTwo fun _ ↦ ℝ) =
      fairBoolMeasure.map fun b ↦ (X b, X b) := by
    rw [Measure.map_map (MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ).measurable
      Measurable.of_discrete]
    rfl
  have hpqd : IsPosQuadrantDep (ν.map (MeasurableEquiv.piFinTwo fun _ ↦ ℝ)) := by
    rw [hmap_pi]
    exact (isPosQuadrantDepFun_iff_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable).mp (isPosQuadrantDepFun_self X fairBoolMeasure)
  have hpuod : IsPUOD ν := isPUOD_finTwo_iff_isPosQuadrantDep.mpr hpqd
  have hplod : IsPLOD ν := isPLOD_finTwo_iff_isPosQuadrantDep.mpr hpqd
  have hnot_nuod : ¬ IsNUOD ν := by
    intro hnuod
    have hval := hnuod (fun _ ↦ (1 : ℝ))
    rw [jointSurvivalPi_def,
      map_measureReal_apply Measurable.of_discrete (measurableSet_pi_Ioi _),
      Fin.prod_univ_two, survivalFun_map_eval_comp Measurable.of_discrete.aemeasurable 0,
      survivalFun_map_eval_comp Measurable.of_discrete.aemeasurable 1] at hval
    have hs1 : (f ⁻¹' {z : Fin 2 → ℝ | ∀ i, 1 < z i}) = {true} := by
      ext b; cases b <;> simp [f, X]
    have hs0 : {b : Bool | 1 < f b 0} = {true} := by
      ext b; cases b <;> simp [f, X]
    rw [hs1, hs0, fairBoolMeasure_real_eq] at hval
    norm_num at hval
  refine ⟨ν, hprob, hpuod, hplod, fun heq ↦ hnot_nuod ?_⟩
  rw [heq]
  exact isNUOD_pi _

private def antitheticTwoMeasure : Measure (Fin 2 → ℝ) :=
  fairBoolMeasure.map fun b ↦ ![if b then 1 else 2, if b then 2 else 1]

private instance isProbabilityMeasure_antitheticTwoMeasure :
    IsProbabilityMeasure antitheticTwoMeasure := by
  let _ : IsProbabilityMeasure fairBoolMeasure := instIsProbabilityMeasureFairBoolMeasure
  rw [antitheticTwoMeasure]; infer_instance

private lemma isNLOD_antitheticTwoMeasure : IsNLOD antitheticTwoMeasure := by
  let _ : IsProbabilityMeasure fairBoolMeasure := instIsProbabilityMeasureFairBoolMeasure
  let f : Bool → Fin 2 → ℝ := fun b ↦ ![if b then 1 else 2, if b then 2 else 1]
  rw [isNLOD_iff]; intro t
  rcases le_or_gt 2 (t 0) with ht0 | ht0
  · have hc0 : cdf (antitheticTwoMeasure.map fun z ↦ z 0) (t 0) = 1 := by
      rw [antitheticTwoMeasure, cdf_eq_real,
        map_measureReal_apply (measurable_pi_apply 0) measurableSet_Iic,
        map_measureReal_apply Measurable.of_discrete ((measurable_pi_apply 0) measurableSet_Iic)]
      have huniv : f ⁻¹' ((fun z : Fin 2 → ℝ ↦ z 0) ⁻¹' Set.Iic (t 0)) = Set.univ := by
        ext b; cases b <;> simp [f] <;> linarith
      rw [huniv, probReal_univ]
    have hle1 : jointCdfPi antitheticTwoMeasure t ≤
        cdf (antitheticTwoMeasure.map fun z ↦ z 1) (t 1) := by
      rw [jointCdfPi_def, cdf_eq_real,
        map_measureReal_apply (measurable_pi_apply 1) measurableSet_Iic]
      exact measureReal_mono fun z hz ↦ hz 1
    rw [Fin.prod_univ_two, hc0, one_mul]; exact hle1
  · rcases le_or_gt 2 (t 1) with ht1 | ht1
    · have hc1 : cdf (antitheticTwoMeasure.map fun z ↦ z 1) (t 1) = 1 := by
        rw [antitheticTwoMeasure, cdf_eq_real,
          map_measureReal_apply (measurable_pi_apply 1) measurableSet_Iic,
          map_measureReal_apply Measurable.of_discrete ((measurable_pi_apply 1) measurableSet_Iic)]
        have huniv : f ⁻¹' ((fun z : Fin 2 → ℝ ↦ z 1) ⁻¹' Set.Iic (t 1)) = Set.univ := by
          ext b; cases b <;> simp [f] <;> linarith
        rw [huniv, probReal_univ]
      have hle0 : jointCdfPi antitheticTwoMeasure t ≤
          cdf (antitheticTwoMeasure.map fun z ↦ z 0) (t 0) := by
        rw [jointCdfPi_def, cdf_eq_real,
          map_measureReal_apply (measurable_pi_apply 0) measurableSet_Iic]
        exact measureReal_mono fun z hz ↦ hz 0
      rw [Fin.prod_univ_two, hc1, mul_one]; exact hle0
    · have hemp : f ⁻¹' {z : Fin 2 → ℝ | ∀ i, z i ≤ t i} = ∅ := by
        ext b; cases b <;> simp [f, Fin.forall_fin_two, not_le.mpr ht0, not_le.mpr ht1]
      rw [jointCdfPi_def, antitheticTwoMeasure,
        map_measureReal_apply Measurable.of_discrete (measurableSet_pi_Iic _),
        hemp, measureReal_empty, Fin.prod_univ_two]
      exact mul_nonneg (cdf_nonneg _ _) (cdf_nonneg _ _)

private lemma not_isPUOD_antitheticTwoMeasure : ¬ IsPUOD antitheticTwoMeasure := by
  let _ : IsProbabilityMeasure fairBoolMeasure := instIsProbabilityMeasureFairBoolMeasure
  let f : Bool → Fin 2 → ℝ := fun b ↦ ![if b then 1 else 2, if b then 2 else 1]
  intro hpuod
  have hval := hpuod (fun _ ↦ (1 : ℝ))
  rw [jointSurvivalPi_def, antitheticTwoMeasure,
    map_measureReal_apply Measurable.of_discrete (measurableSet_pi_Ioi _),
    Fin.prod_univ_two, survivalFun_map_eval_comp Measurable.of_discrete.aemeasurable 0,
    survivalFun_map_eval_comp Measurable.of_discrete.aemeasurable 1] at hval
  have hemp : f ⁻¹' {z : Fin 2 → ℝ | ∀ i, 1 < z i} = ∅ := by
    ext b; cases b <;> simp [f, Fin.forall_fin_two]
  have hs0 : {b : Bool | 1 < f b 0} = {false} := by
    ext b; cases b <;> simp [f]
  have hs1 : {b : Bool | 1 < f b 1} = {true} := by
    ext b; cases b <;> simp [f]
  rw [hemp, hs0, hs1, measureReal_empty, fairBoolMeasure_real_eq,
    fairBoolMeasure_real_eq] at hval
  norm_num at hval

/-- Dual non-vacuity witness: the antithetic pair on `{1, 2}` is a bivariate probability measure on
`Fin 2 → ℝ` that is simultaneously `IsNUOD` and `IsNLOD`, yet not equal to the product of its
marginals. -/
theorem exists_isNUOD_and_isNLOD_not_indep :
    ∃ ν : Measure (Fin 2 → ℝ), IsProbabilityMeasure ν ∧
      IsNUOD ν ∧ IsNLOD ν ∧ ν ≠ Measure.pi (fun i ↦ ν.map fun z ↦ z i) :=
  ⟨antitheticTwoMeasure, inferInstance,
    isNUOD_finTwo_iff_isNLOD.mpr isNLOD_antitheticTwoMeasure, isNLOD_antitheticTwoMeasure,
    fun heq ↦ not_isPUOD_antitheticTwoMeasure (by rw [heq]; exact isPUOD_pi _)⟩

/-- Non-tautology witness: the antithetic pair on `{1, 2}` is a probability measure on `Fin 2 → ℝ`
that fails `IsPUOD`. -/
theorem exists_not_isPUOD :
    ∃ ν : Measure (Fin 2 → ℝ), IsProbabilityMeasure ν ∧ ¬ IsPUOD ν :=
  ⟨antitheticTwoMeasure, inferInstance, not_isPUOD_antitheticTwoMeasure⟩

/-- Explicit five-point discrete probability measure
`(1/10) δ_{(1,1)} + (5/10) δ_{(2,2)} + (2/10) δ_{(3,3)} + (1/10) δ_{(1,3)} + (1/10) δ_{(3,1)}`
on `Fin 2 → ℝ` satisfying the diagonal series and parallel inequalities everywhere yet failing both
`IsPUOD` and `IsPLOD`. -/
def orthantDiagWitnessMeasure : Measure (Fin 2 → ℝ) :=
  (10⁻¹ : ℝ≥0∞) • (Measure.dirac ![1, 1] + (5 : ℝ≥0∞) • Measure.dirac ![2, 2] +
    (2 : ℝ≥0∞) • Measure.dirac ![3, 3] + Measure.dirac ![1, 3] + Measure.dirac ![3, 1])

/-- Definitional unfolding of `ProbabilityTheory.orthantDiagWitnessMeasure`. -/
theorem orthantDiagWitnessMeasure_def :
    orthantDiagWitnessMeasure =
      (10⁻¹ : ℝ≥0∞) • (Measure.dirac ![1, 1] + (5 : ℝ≥0∞) • Measure.dirac ![2, 2] +
        (2 : ℝ≥0∞) • Measure.dirac ![3, 3] + Measure.dirac ![1, 3] + Measure.dirac ![3, 1]) :=
  (rfl)

/-- `ProbabilityTheory.orthantDiagWitnessMeasure` is a probability measure on `Fin 2 → ℝ`. -/
instance isProbabilityMeasure_orthantDiagWitnessMeasure :
    IsProbabilityMeasure orthantDiagWitnessMeasure where
  measure_univ := by
    rw [orthantDiagWitnessMeasure_def, smul_apply, add_apply, add_apply, add_apply, add_apply,
      smul_apply, smul_apply, Measure.dirac_apply_of_mem trivial,
      Measure.dirac_apply_of_mem trivial, Measure.dirac_apply_of_mem trivial,
      Measure.dirac_apply_of_mem trivial, Measure.dirac_apply_of_mem trivial, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    have h10 : (1 : ℝ≥0∞) + 5 * 1 + 2 * 1 + 1 + 1 = 10 := by norm_num
    rw [h10]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma dirac_toReal_eq_indicator {α : Type*} [MeasurableSpace α] (x : α)
    {s : Set α} (hs : MeasurableSet s) :
    (Measure.dirac x s).toReal = s.indicator (1 : α → ℝ) x := by
  rw [Measure.dirac_apply' x hs]
  by_cases hx : x ∈ s <;> simp [hx]

private lemma orthantDiagWitnessMeasure_real_eq {s : Set (Fin 2 → ℝ)} (hs : MeasurableSet s) :
    orthantDiagWitnessMeasure.real s =
      (s.indicator (1 : (Fin 2 → ℝ) → ℝ) ![1, 1] +
        5 * s.indicator (1 : (Fin 2 → ℝ) → ℝ) ![2, 2] +
        2 * s.indicator (1 : (Fin 2 → ℝ) → ℝ) ![3, 3] +
        s.indicator (1 : (Fin 2 → ℝ) → ℝ) ![1, 3] +
        s.indicator (1 : (Fin 2 → ℝ) → ℝ) ![3, 1]) / 10 := by
  rw [measureReal_def, orthantDiagWitnessMeasure_def]
  simp only [smul_apply, add_apply, smul_eq_mul]
  have hf1 : Measure.dirac (![1, 1] : Fin 2 → ℝ) s ≠ ⊤ := measure_ne_top _ _
  have hf2 : (5 : ℝ≥0∞) * Measure.dirac (![2, 2] : Fin 2 → ℝ) s ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
  have hf3 : (2 : ℝ≥0∞) * Measure.dirac (![3, 3] : Fin 2 → ℝ) s ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
  have hf4 : Measure.dirac (![1, 3] : Fin 2 → ℝ) s ≠ ⊤ := measure_ne_top _ _
  have hf5 : Measure.dirac (![3, 1] : Fin 2 → ℝ) s ≠ ⊤ := measure_ne_top _ _
  have hf12 : Measure.dirac (![1, 1] : Fin 2 → ℝ) s +
      (5 : ℝ≥0∞) * Measure.dirac (![2, 2] : Fin 2 → ℝ) s ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩
  have hf123 : Measure.dirac (![1, 1] : Fin 2 → ℝ) s +
      (5 : ℝ≥0∞) * Measure.dirac (![2, 2] : Fin 2 → ℝ) s +
      (2 : ℝ≥0∞) * Measure.dirac (![3, 3] : Fin 2 → ℝ) s ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hf12, hf3⟩
  have hf1234 : Measure.dirac (![1, 1] : Fin 2 → ℝ) s +
      (5 : ℝ≥0∞) * Measure.dirac (![2, 2] : Fin 2 → ℝ) s +
      (2 : ℝ≥0∞) * Measure.dirac (![3, 3] : Fin 2 → ℝ) s +
      Measure.dirac (![1, 3] : Fin 2 → ℝ) s ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hf123, hf4⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_add hf1234 hf5, ENNReal.toReal_add hf123 hf4,
    ENNReal.toReal_add hf12 hf3, ENNReal.toReal_add hf1 hf2,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat,
    dirac_toReal_eq_indicator _ hs, dirac_toReal_eq_indicator _ hs,
    dirac_toReal_eq_indicator _ hs, dirac_toReal_eq_indicator _ hs,
    dirac_toReal_eq_indicator _ hs]
  ring

private lemma orthantDiagWitnessMeasure_real_eval_lt (i : Fin 2) (t : ℝ) :
    orthantDiagWitnessMeasure.real {z : Fin 2 → ℝ | t < z i} =
      ((if t < 1 then 2 else 0) + (if t < 2 then 5 else 0) +
        (if t < 3 then 3 else 0)) / 10 := by
  rw [orthantDiagWitnessMeasure_real_eq (measurableSet_lt measurable_const (measurable_pi_apply i))]
  fin_cases i <;>
    by_cases h1 : t < 1 <;> by_cases h2 : t < 2 <;> by_cases h3 : t < 3 <;>
    simp [Set.indicator_apply, h1, h2, h3] <;> norm_num

private lemma orthantDiagWitnessMeasure_real_pi_Ioi (t : Fin 2 → ℝ) :
    orthantDiagWitnessMeasure.real {z : Fin 2 → ℝ | ∀ i, t i < z i} =
      ((if t 0 < 1 ∧ t 1 < 1 then 1 else 0) +
        (if t 0 < 2 ∧ t 1 < 2 then 5 else 0) +
        (if t 0 < 3 ∧ t 1 < 3 then 2 else 0) +
        (if t 0 < 1 ∧ t 1 < 3 then 1 else 0) +
        (if t 0 < 3 ∧ t 1 < 1 then 1 else 0)) / 10 := by
  rw [orthantDiagWitnessMeasure_real_eq (measurableSet_pi_Ioi t)]
  simp [Set.indicator_apply, Fin.forall_fin_two]

/-- `orthantDiagWitnessMeasure` satisfies the diagonal series comparison at every `t : ℝ`. -/
theorem prod_survivalFun_le_series_orthantDiagWitnessMeasure (t : ℝ) :
    (∏ i, survivalFun (orthantDiagWitnessMeasure.map fun z ↦ z i) t) ≤
      survivalFun (orthantDiagWitnessMeasure.map fun z ↦ Finset.univ.inf' Finset.univ_nonempty z)
        t := by
  rw [← jointSurvivalPi_const, jointSurvivalPi_def, Fin.prod_univ_two,
    survivalFun_map_eval, survivalFun_map_eval,
    orthantDiagWitnessMeasure_real_eval_lt 0 t, orthantDiagWitnessMeasure_real_eval_lt 1 t,
    orthantDiagWitnessMeasure_real_pi_Ioi]
  rcases lt_or_ge t 1 with ht1 | ht1
  · have ht2 : t < 2 := lt_trans ht1 (by norm_num)
    have ht3 : t < 3 := lt_trans ht1 (by norm_num)
    simp [ht1, ht2, ht3]; norm_num
  · rcases lt_or_ge t 2 with ht2 | ht2
    · have ht3 : t < 3 := lt_trans ht2 (by norm_num)
      simp [not_lt.mpr ht1, ht2, ht3]; norm_num
    · rcases lt_or_ge t 3 with ht3 | ht3
      · have ht1' : ¬ t < 1 := not_lt.mpr (le_trans (by norm_num) ht2)
        simp [ht1', not_lt.mpr ht2, ht3]; norm_num
      · have ht1' : ¬ t < 1 := not_lt.mpr (le_trans (by norm_num) ht3)
        have ht2' : ¬ t < 2 := not_lt.mpr (le_trans (by norm_num) ht3)
        simp [ht1', ht2', not_lt.mpr ht3]

/-- `orthantDiagWitnessMeasure` satisfies the diagonal parallel comparison at every `t : ℝ`. -/
theorem parallel_le_one_sub_prod_cdf_orthantDiagWitnessMeasure (t : ℝ) :
    survivalFun (orthantDiagWitnessMeasure.map fun z ↦ Finset.univ.sup' Finset.univ_nonempty z)
        t ≤
      1 - ∏ i, cdf (orthantDiagWitnessMeasure.map fun z ↦ z i) t := by
  have hser := prod_survivalFun_le_series_orthantDiagWitnessMeasure t
  have hdual := survivalFun_max_finTwo_sub_eq orthantDiagWitnessMeasure t
  linarith

/-- `orthantDiagWitnessMeasure` fails `IsPUOD` at `(1, 2)`. -/
theorem not_isPUOD_orthantDiagWitnessMeasure : ¬ IsPUOD orthantDiagWitnessMeasure := by
  intro hpuod
  have hval := hpuod ![1, 2]
  rw [Fin.prod_univ_two, survivalFun_map_eval, survivalFun_map_eval, jointSurvivalPi_def,
    orthantDiagWitnessMeasure_real_eval_lt 0 _, orthantDiagWitnessMeasure_real_eval_lt 1 _,
    orthantDiagWitnessMeasure_real_pi_Ioi] at hval
  simp at hval
  norm_num at hval

/-- `orthantDiagWitnessMeasure` fails `IsPLOD` at `(1, 2)`. -/
theorem not_isPLOD_orthantDiagWitnessMeasure : ¬ IsPLOD orthantDiagWitnessMeasure :=
  fun hplod ↦ not_isPUOD_orthantDiagWitnessMeasure (isPUOD_finTwo_iff_isPLOD.mpr hplod)

/-- **Strictness of diagonal comparison vs. orthant dependence**: there exists a probability
measure on `Fin 2 → ℝ` satisfying both the diagonal series and diagonal parallel comparisons for
all `t : ℝ`, yet failing both `IsPUOD` and `IsPLOD`. -/
theorem exists_series_diag_le_and_not_isPUOD :
    ∃ ν : Measure (Fin 2 → ℝ), IsProbabilityMeasure ν ∧
      (∀ t : ℝ, (∏ i, survivalFun (ν.map fun z ↦ z i) t) ≤
        survivalFun (ν.map fun z ↦ Finset.univ.inf' Finset.univ_nonempty z) t) ∧
      (∀ t : ℝ, survivalFun (ν.map fun z ↦ Finset.univ.sup' Finset.univ_nonempty z) t ≤
        1 - ∏ i, cdf (ν.map fun z ↦ z i) t) ∧
      ¬ IsPUOD ν ∧ ¬ IsPLOD ν :=
  ⟨orthantDiagWitnessMeasure, inferInstance,
    prod_survivalFun_le_series_orthantDiagWitnessMeasure,
    parallel_le_one_sub_prod_cdf_orthantDiagWitnessMeasure,
    not_isPUOD_orthantDiagWitnessMeasure, not_isPLOD_orthantDiagWitnessMeasure⟩

end Witnesses

end ProbabilityTheory

end

end
