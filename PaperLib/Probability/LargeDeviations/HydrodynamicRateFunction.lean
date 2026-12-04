/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Calculus.VectorCalculus.Operators
public import PaperLib.Analysis.PDE.RelativeEntropySkeleton
public import PaperLib.MeasureTheory.Measure.PolishVagueMeasure
public import PaperLib.Probability.SkorokhodSpace.CompactInterval

import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import PaperLib.Topology.Semicontinuity.Envelope

/-!
# Hydrodynamic Large Deviation Rate Functions on Vague Measure Path Spaces

Path-space definitions, spacetime Lebesgue densities, the skeleton rate function $\mathcal{I}$,
the variational upper-bound rate function $\mathcal{I}^{\mathrm{up}}$, the smooth Fokker--Planck
fluctuation class $\mathcal{S}$, and the lower-bound rate function $\mathcal{I}^{\mathrm{lo}}$ on
the Skorokhod space $D([0, T], \mathcal{M}(\mathbb{R}^d))$ of vaguely continuous/càdlàg
trajectories of locally finite nonnegative Borel measures on $\mathbb{R}^d$.

## Main declarations

* `PaperLib.ProbabilityTheory.VagueMeasureSpace`,
  `PaperLib.ProbabilityTheory.MeasureSkorokhodSpace`:
  the vague-topology state space $\mathcal{M}(\mathbb{R}^d)$ of locally finite nonnegative Borel
  measures and the compact-interval Skorokhod path space $D([0, T], \mathcal{M}(\mathbb{R}^d))$.
* `PaperLib.ProbabilityTheory.IsContinuousMeasurePath`,
  `PaperLib.ProbabilityTheory.HasDensityPath`,
  `PaperLib.ProbabilityTheory.HasDensityPath.ae_eq`,
  `PaperLib.ProbabilityTheory.IsAbsContMeasurePath`,
  `PaperLib.ProbabilityTheory.TendstoStrongL1Loc`:
  path regularity, spacetime Lebesgue densities, almost-everywhere uniqueness of densities, and
  local $L^1(\mathbb{R}^d)$ convergence.
* `PaperLib.ProbabilityTheory.skeletonControlEnergy`,
  `PaperLib.ProbabilityTheory.hydrodynamicRateFunction`,
  `PaperLib.ProbabilityTheory.hydrodynamicRateFunction_const_one_eq_zero`:
  quadratic $L^2([0, T] \times \mathbb{R}^d; \mathbb{R}^d)$ control energy and the hydrodynamic
  skeleton rate function $\mathcal{I}(\pi)$, vanishing at the constant unit-density trajectory.
* `PaperLib.ProbabilityTheory.upperRateTestFunctional`,
  `PaperLib.ProbabilityTheory.IsUpperRateTestFunction`,
  `PaperLib.ProbabilityTheory.hydrodynamicUpperRateFunction`,
  `PaperLib.ProbabilityTheory.IsSmoothCompactControl`,
  `PaperLib.ProbabilityTheory.IsSmoothFokkerPlanckFluctuation`,
  `PaperLib.ProbabilityTheory.smoothFluctuationAction`,
  `PaperLib.ProbabilityTheory.hydrodynamicLowerRateFunction`,
  `PaperLib.ProbabilityTheory.lowerSemicontinuous_hydrodynamicLowerRateFunction`:
  variational upper rate function $\mathcal{I}^{\mathrm{up}}$, smooth fluctuation class
  $\mathcal{S}$, and lower semicontinuous envelope rate function $\mathcal{I}^{\mathrm{lo}}$.
* `PaperLib.ProbabilityTheory.not_isAbsContMeasurePath_const_dirac_zero`,
  `PaperLib.ProbabilityTheory.hydrodynamicRateFunction_const_dirac_zero_eq_top`:
  sharpness witness showing that a constant Dirac mass trajectory in dimension $d > 0$ is not
  absolutely continuous with respect to Lebesgue measure and has infinite rate $\mathcal{I} = \top$.

## References

* C. Kipnis and C. Landim, *Scaling Limits of Interacting Particle Systems*, Springer, 1999,
  DOI `10.1007/978-3-662-03752-2`.
* D. A. Dawson and J. Gärtner, *Large deviations from the McKean-Vlasov limit for weakly
  interacting diffusions*, Stochastics 20 (1987), 247–308,
  DOI `10.1080/17442508708833446`.

All theorems in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Filter
open ProbabilityTheory (SkorokhodIcc)
open scoped ENNReal NNReal ContDiff Topology Distributions

namespace PaperLib.ProbabilityTheory

/-! ### 1. Vague Measure Path Spaces, Densities, and Local $L^1$ Convergence -/

/-- The space $\mathcal{M}(\mathbb{R}^d)$ of locally finite nonnegative Borel measures on
$\mathbb{R}^d$, equipped with the vague topology. -/
abbrev VagueMeasureSpace (d : ℕ) : Type :=
  MeasureTheory.LocallyFiniteMeasure (EuclideanSpace ℝ (Fin d))

/-- Scoped vague metric structure on `LocallyFiniteMeasure (EuclideanSpace ℝ (Fin d))`, inducing
the vague topology and the Skorokhod $J_1$ topology on `MeasureSkorokhodSpace d T`. -/
scoped instance instMetricSpaceVagueMeasureSpace {d : ℕ} :
    MetricSpace (MeasureTheory.LocallyFiniteMeasure (EuclideanSpace ℝ (Fin d))) :=
  MeasureTheory.LocallyFiniteMeasure.vagueMetricSpace.replaceTopology
    MeasureTheory.LocallyFiniteMeasure.vagueMetricSpace_toTopologicalSpace_eq.symm

/-- The compact-interval Skorokhod $J_1$ path space $D([0, T], \mathcal{M}(\mathbb{R}^d))$ of
càdlàg trajectories taking values in locally finite nonnegative Borel measures on $\mathbb{R}^d$. -/
abbrev MeasureSkorokhodSpace (d : ℕ) (T : ℝ≥0) : Type :=
  SkorokhodIcc T (VagueMeasureSpace d)

/-- A measure trajectory $\pi \in D([0, T], \mathcal{M}(\mathbb{R}^d))$ is continuous in the
vague topology ($\pi \in \mathcal{C}$). -/
@[expose] def IsContinuousMeasurePath {d : ℕ} {T : ℝ≥0} (π : MeasureSkorokhodSpace d T) : Prop :=
  SkorokhodIcc.IsContinuousPath π

/-- Definitional unfolding of `IsContinuousMeasurePath`. -/
theorem isContinuousMeasurePath_def {d : ℕ} {T : ℝ≥0} :
    IsContinuousMeasurePath (d := d) (T := T) =
      fun π : MeasureSkorokhodSpace d T ↦ SkorokhodIcc.IsContinuousPath π :=
  rfl

/-- Equivalence characterization of `IsContinuousMeasurePath`. -/
@[simp, grind =]
theorem isContinuousMeasurePath_iff {d : ℕ} {T : ℝ≥0} {π : MeasureSkorokhodSpace d T} :
    IsContinuousMeasurePath π ↔ SkorokhodIcc.IsContinuousPath π :=
  Iff.rfl

/-- Every constant measure trajectory is continuous in the vague topology. -/
theorem isContinuousMeasurePath_const {d : ℕ} {T : ℝ≥0} (μ : VagueMeasureSpace d) :
    IsContinuousMeasurePath (SkorokhodIcc.const (T := T) μ) :=
  continuous_const

/-- A measure trajectory $\pi \in D([0, T], \mathcal{M}(\mathbb{R}^d))$ admits a spacetime
Lebesgue density $\rho : \mathbb{R} \to \mathbb{R}^d \to \mathbb{R}$ if at every time
$t \in [0, T]$, $\rho(t, \cdot)$ is almost everywhere nonnegative, locally integrable, and
represents $\pi_t = \rho(t, x)\,dx$. -/
@[expose] def HasDensityPath {d : ℕ} {T : ℝ≥0} (π : MeasureSkorokhodSpace d T)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (T : ℝ)),
    (∀ᵐ x ∂volume, 0 ≤ ρ t x) ∧
    LocallyIntegrable (ρ t) volume ∧
    (π ⟨t, ht⟩ : Measure (EuclideanSpace ℝ (Fin d))) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (ρ t x))

/-- Definitional unfolding of `HasDensityPath`. -/
theorem hasDensityPath_def {d : ℕ} {T : ℝ≥0} (π : MeasureSkorokhodSpace d T)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    HasDensityPath π ρ =
      (∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (T : ℝ)),
        (∀ᵐ x ∂volume, 0 ≤ ρ t x) ∧
        LocallyIntegrable (ρ t) volume ∧
        (π ⟨t, ht⟩ : Measure (EuclideanSpace ℝ (Fin d))) =
          volume.withDensity (fun x ↦ ENNReal.ofReal (ρ t x))) :=
  rfl

/-- Equivalence characterization of `HasDensityPath`. -/
theorem hasDensityPath_iff {d : ℕ} {T : ℝ≥0} {π : MeasureSkorokhodSpace d T}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    HasDensityPath π ρ ↔
      ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (T : ℝ)),
        (∀ᵐ x ∂volume, 0 ≤ ρ t x) ∧
        LocallyIntegrable (ρ t) volume ∧
        (π ⟨t, ht⟩ : Measure (EuclideanSpace ℝ (Fin d))) =
          volume.withDensity (fun x ↦ ENNReal.ofReal (ρ t x)) :=
  Iff.rfl

/-- Extract almost-everywhere nonnegativity at time `t ∈ [0, T]` from `HasDensityPath`. -/
theorem HasDensityPath.nonneg_ae {d : ℕ} {T : ℝ≥0} {π : MeasureSkorokhodSpace d T}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (h : HasDensityPath π ρ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (T : ℝ)) :
    ∀ᵐ x ∂volume, 0 ≤ ρ t x :=
  (h t ht).1

/-- Extract local integrability at time `t ∈ [0, T]` from `HasDensityPath`. -/
theorem HasDensityPath.locallyIntegrable {d : ℕ} {T : ℝ≥0} {π : MeasureSkorokhodSpace d T}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (h : HasDensityPath π ρ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (T : ℝ)) :
    LocallyIntegrable (ρ t) volume :=
  (h t ht).2.1

/-- Extract the density measure identity at time `t ∈ [0, T]` from `HasDensityPath`. -/
theorem HasDensityPath.toMeasure_eq {d : ℕ} {T : ℝ≥0} {π : MeasureSkorokhodSpace d T}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (h : HasDensityPath π ρ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (T : ℝ)) :
    (π ⟨t, ht⟩ : Measure (EuclideanSpace ℝ (Fin d))) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (ρ t x)) :=
  (h t ht).2.2

/-- Almost-everywhere uniqueness of spacetime densities representing the same measure path
`π ∈ D([0, T], 𝓜(ℝ^d))` at every time `t ∈ [0, T]`. -/
theorem HasDensityPath.ae_eq {d : ℕ} {T : ℝ≥0} {π : MeasureSkorokhodSpace d T}
    {ρ₁ ρ₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : HasDensityPath π ρ₁) (h₂ : HasDensityPath π ρ₂)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (T : ℝ)) :
    ρ₁ t =ᵐ[volume] ρ₂ t := by
  have hwd :
      volume.withDensity (fun x ↦ ENNReal.ofReal (ρ₁ t x)) =
        volume.withDensity (fun x ↦ ENNReal.ofReal (ρ₂ t x)) := by
    rw [← h₁.toMeasure_eq ht, ← h₂.toMeasure_eq ht]
  have hball : ∀ n : ℕ,
      ρ₁ t =ᵐ[volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n)] ρ₂ t := by
    intro n
    set B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n
    have hwdB :
        (volume.restrict B).withDensity (fun x ↦ ENNReal.ofReal (ρ₁ t x)) =
          (volume.restrict B).withDensity (fun x ↦ ENNReal.ofReal (ρ₂ t x)) := by
      rw [← restrict_withDensity measurableSet_closedBall,
        ← restrict_withDensity measurableSet_closedBall, hwd]
    have hint1 : IntegrableOn (ρ₁ t) B volume :=
      (h₁.locallyIntegrable ht).integrableOn_isCompact (isCompact_closedBall 0 (n : ℝ))
    have hfin1 : ∫⁻ x, ENNReal.ofReal (ρ₁ t x) ∂(volume.restrict B) ≠ ⊤ := by
      refine ne_top_of_le_ne_top hint1.2.ne ?_
      refine lintegral_mono fun x ↦ ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (le_abs_self (ρ₁ t x))
    have hm1 : AEMeasurable (fun x ↦ ENNReal.ofReal (ρ₁ t x)) (volume.restrict B) :=
      (h₁.locallyIntegrable ht).aestronglyMeasurable.aemeasurable.ennreal_ofReal.restrict
    have hm2 : AEMeasurable (fun x ↦ ENNReal.ofReal (ρ₂ t x)) (volume.restrict B) :=
      (h₂.locallyIntegrable ht).aestronglyMeasurable.aemeasurable.ennreal_ofReal.restrict
    have haeB := (withDensity_eq_iff hm1 hm2 hfin1).mp hwdB
    have hnn1 : ∀ᵐ x ∂volume.restrict B, 0 ≤ ρ₁ t x :=
      (h₁.nonneg_ae ht).filter_mono ae_restrict_le
    have hnn2 : ∀ᵐ x ∂volume.restrict B, 0 ≤ ρ₂ t x :=
      (h₂.nonneg_ae ht).filter_mono ae_restrict_le
    filter_upwards [haeB, hnn1, hnn2] with x hx hx₁ hx₂
    exact (ENNReal.ofReal_eq_ofReal_iff hx₁ hx₂).mp hx
  rw [Filter.EventuallyEq, ae_iff]
  have huniv :
      {x : EuclideanSpace ℝ (Fin d) | ¬ ρ₁ t x = ρ₂ t x} =
        ⋃ n : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n ∩
          {x : EuclideanSpace ℝ (Fin d) | ¬ ρ₁ t x = ρ₂ t x} := by
    rw [← Set.iUnion_inter, Metric.iUnion_closedBall_nat, Set.univ_inter]
  rw [huniv]
  refine measure_iUnion_null fun n ↦ ?_
  have hn := hball n
  rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_closedBall,
    Set.inter_comm] at hn
  exact hn

/-- A constant trajectory at `LocallyFiniteMeasure.ofDensity volume f hf` (for `0 ≤ᵐ[volume] f`)
admits the time-independent density `fun _ ↦ f`. -/
theorem hasDensityPath_const_ofDensity {d : ℕ} {T : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LocallyIntegrable f volume)
    (hf_nn : ∀ᵐ x ∂volume, 0 ≤ f x) :
    HasDensityPath
      (SkorokhodIcc.const (T := T) (MeasureTheory.LocallyFiniteMeasure.ofDensity volume f hf))
      (fun _ ↦ f) := by
  intro t _
  refine ⟨hf_nn, hf, ?_⟩
  simp [SkorokhodIcc.const_apply, MeasureTheory.LocallyFiniteMeasure.toMeasure_ofDensity]

/-- A measure trajectory $\pi \in D([0, T], \mathcal{M}(\mathbb{R}^d))$ lies in the absolutely
continuous subspace $\mathbb{D}_{\mathrm{a.c.}}$ if it admits a spacetime Lebesgue density on
$[0, T]$. -/
@[expose] def IsAbsContMeasurePath {d : ℕ} {T : ℝ≥0} (π : MeasureSkorokhodSpace d T) : Prop :=
  ∃ ρ, HasDensityPath π ρ

/-- Definitional unfolding of `IsAbsContMeasurePath`. -/
theorem isAbsContMeasurePath_def {d : ℕ} {T : ℝ≥0} (π : MeasureSkorokhodSpace d T) :
    IsAbsContMeasurePath π = (∃ ρ, HasDensityPath π ρ) :=
  rfl

/-- Equivalence characterization of `IsAbsContMeasurePath`. -/
theorem isAbsContMeasurePath_iff {d : ℕ} {T : ℝ≥0} {π : MeasureSkorokhodSpace d T} :
    IsAbsContMeasurePath π ↔ ∃ ρ, HasDensityPath π ρ :=
  Iff.rfl

/-- Any path with a density witness lies in `IsAbsContMeasurePath`. -/
theorem HasDensityPath.isAbsContMeasurePath {d : ℕ} {T : ℝ≥0} {π : MeasureSkorokhodSpace d T}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (h : HasDensityPath π ρ) :
    IsAbsContMeasurePath π :=
  ⟨ρ, h⟩

/-- A constant trajectory at `LocallyFiniteMeasure.ofDensity volume f hf` (with `0 ≤ᵐ[volume] f`)
lies in `IsAbsContMeasurePath`. -/
theorem isAbsContMeasurePath_const_ofDensity {d : ℕ} {T : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LocallyIntegrable f volume)
    (hf_nn : ∀ᵐ x ∂volume, 0 ≤ f x) :
    IsAbsContMeasurePath
      (SkorokhodIcc.const (T := T) (MeasureTheory.LocallyFiniteMeasure.ofDensity volume f hf)) :=
  (hasDensityPath_const_ofDensity hf hf_nn).isAbsContMeasurePath

/-- Strong local $L^1(\mathbb{R}^d)$ convergence `u i → v` along a filter `l`: `v` is locally
integrable, `u i` is eventually locally integrable along `l`, and on every closed ball
$\overline{B(0, R)}$ of radius $R > 0$, $\int_{|x| \le R} |u_i(x) - v(x)|\,dx \to 0$ in
$[0, \infty]$. -/
@[expose] def TendstoStrongL1Loc {d : ℕ} {ι : Type*} (l : Filter ι)
    (u : ι → EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ᶠ i in l, LocallyIntegrable (u i) volume) ∧
  LocallyIntegrable v volume ∧
  ∀ R : ℝ, 0 < R →
    Filter.Tendsto
      (fun i ↦ ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖u i x - v x‖ₑ)
      l (𝓝 0)

/-- Definitional unfolding of `TendstoStrongL1Loc`. -/
theorem tendstoStrongL1Loc_def {d : ℕ} {ι : Type*} (l : Filter ι)
    (u : ι → EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    TendstoStrongL1Loc l u v =
      ((∀ᶠ i in l, LocallyIntegrable (u i) volume) ∧
      LocallyIntegrable v volume ∧
      ∀ R : ℝ, 0 < R →
        Filter.Tendsto
          (fun i ↦ ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖u i x - v x‖ₑ)
          l (𝓝 0)) :=
  rfl

/-- Equivalence characterization of `TendstoStrongL1Loc`. -/
theorem tendstoStrongL1Loc_iff {d : ℕ} {ι : Type*} {l : Filter ι}
    {u : ι → EuclideanSpace ℝ (Fin d) → ℝ} {v : EuclideanSpace ℝ (Fin d) → ℝ} :
    TendstoStrongL1Loc l u v ↔
      (∀ᶠ i in l, LocallyIntegrable (u i) volume) ∧
      LocallyIntegrable v volume ∧
      ∀ R : ℝ, 0 < R →
        Filter.Tendsto
          (fun i ↦ ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖u i x - v x‖ₑ)
          l (𝓝 0) :=
  Iff.rfl

/-- Locally integrable constant families converge in `TendstoStrongL1Loc`. -/
theorem tendstoStrongL1Loc_const {d : ℕ} {ι : Type*} (l : Filter ι)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : LocallyIntegrable v volume) :
    TendstoStrongL1Loc l (fun _ ↦ v) v := by
  refine ⟨Filter.Eventually.of_forall fun _ ↦ hv, hv, fun R _ ↦ ?_⟩
  simp [tendsto_const_nhds]

/-- Strong local $L^1(\mathbb{R}^d)$ convergence implies convergence of the Bochner ball
integrals $\int_{|x| \le R} |u_i(x) - v(x)|\,dx \to 0$ for every radius $R > 0$. -/
theorem TendstoStrongL1Loc.tendsto_integral_abs_sub {d : ℕ} {ι : Type*} {l : Filter ι}
    {u : ι → EuclideanSpace ℝ (Fin d) → ℝ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : TendstoStrongL1Loc l u v) {R : ℝ} (hR : 0 < R) :
    Filter.Tendsto
      (fun i ↦ ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, |u i x - v x|)
      l (𝓝 0) := by
  have hle : Filter.Tendsto
      (fun i ↦
        (∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖u i x - v x‖ₑ).toReal)
      l (𝓝 (0 : ℝ≥0∞).toReal) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (h.2.2 R hR)
  simp only [ENNReal.toReal_zero] at hle
  refine hle.congr' ?_
  filter_upwards [h.1] with i hi
  have hm : AEStronglyMeasurable (fun x ↦ u i x - v x)
      (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    (hi.sub h.2.1).aestronglyMeasurable.restrict
  simpa [Real.norm_eq_abs] using (MeasureTheory.integral_norm_eq_lintegral_eNorm hm).symm

/-! ### 2. Hydrodynamic Skeleton Rate Function $\mathcal{I}(\pi)$ -/

/-- The quadratic $L^2([0, T] \times \mathbb{R}^d; \mathbb{R}^d)$ kinetic control energy
$\frac{1}{2} \int_0^T \int_{\mathbb{R}^d} \|g(s, x)\|^2\,dx\,ds$ of a skeleton drift control
$g : \mathbb{R} \to \mathbb{R}^d \to \mathbb{R}^d$. -/
@[expose] def skeletonControlEnergy {d : ℕ} (T : ℝ≥0)
    (g : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) *
    ∫⁻ s in Set.Icc (0 : ℝ) (T : ℝ), ∫⁻ x, ‖g s x‖ₑ ^ (2 : ℕ) ∂volume ∂volume

/-- Definitional unfolding of `skeletonControlEnergy`. -/
theorem skeletonControlEnergy_def {d : ℕ} (T : ℝ≥0)
    (g : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    skeletonControlEnergy T g =
      (1 / 2 : ℝ≥0∞) *
        ∫⁻ s in Set.Icc (0 : ℝ) (T : ℝ), ∫⁻ x, ‖g s x‖ₑ ^ (2 : ℕ) ∂volume ∂volume :=
  rfl

/-- The zero control has zero skeleton control energy. -/
@[simp]
theorem skeletonControlEnergy_zero {d : ℕ} (T : ℝ≥0) :
    skeletonControlEnergy T (0 : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [skeletonControlEnergy_def]

/-- The hydrodynamic large deviation rate function $\mathcal{I}(\pi)$ on
$D([0, T], \mathcal{M}(\mathbb{R}^d))$: equal to
$\mathcal{H}_\Phi(\rho_0 \mid \gamma) + \inf \left\{ \frac{1}{2} \|g\|_{L^2_{t,x}}^2 :
\partial_t \rho = \Delta \Phi(\rho) - \nabla \cdot (\sqrt{\Phi(\rho)} g) \right\}$
when $\pi$ admits a density $\rho$ with finite entropy dissipation
$\int_0^T \mathcal{D}_\Phi(\rho_t)\,dt < \infty$, and $\top$ otherwise. -/
@[expose] def hydrodynamicRateFunction {d : ℕ} (T : ℝ≥0) (Φ : ℝ → ℝ) (γ : ℝ)
    (π : MeasureSkorokhodSpace d T) : ℝ≥0∞ :=
  by
    classical
    exact if h : ∃ ρ, HasDensityPath π ρ ∧
        (∫⁻ t in Set.Icc (0 : ℝ) (T : ℝ), PDE.entropyDissipation Φ (ρ t) ∂volume < ⊤) then
      let ρ := Classical.choose h
      PDE.relativeEntropyIntegral Φ γ (ρ 0) +
        ⨅ (g : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          (_ : PDE.IsSkeletonWeakSolution T Φ γ (ρ 0) g ρ),
          skeletonControlEnergy T g
    else
      ⊤

/-- Definitional unfolding of `hydrodynamicRateFunction`. -/
theorem hydrodynamicRateFunction_def {d : ℕ} (T : ℝ≥0) (Φ : ℝ → ℝ) (γ : ℝ)
    (π : MeasureSkorokhodSpace d T) :
    hydrodynamicRateFunction T Φ γ π =
      by
        classical
        exact if h : ∃ ρ, HasDensityPath π ρ ∧
            (∫⁻ t in Set.Icc (0 : ℝ) (T : ℝ), PDE.entropyDissipation Φ (ρ t) ∂volume < ⊤) then
          let ρ := Classical.choose h
          PDE.relativeEntropyIntegral Φ γ (ρ 0) +
            ⨅ (g : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
              (_ : PDE.IsSkeletonWeakSolution T Φ γ (ρ 0) g ρ),
              skeletonControlEnergy T g
        else
          ⊤ :=
  rfl

/-- Outside the absolutely continuous subspace $\mathbb{D}_{\mathrm{a.c.}}$, the hydrodynamic
rate function evaluates to $\top$. -/
theorem hydrodynamicRateFunction_eq_top_of_not_isAbsCont {d : ℕ} (T : ℝ≥0) (Φ : ℝ → ℝ) (γ : ℝ)
    {π : MeasureSkorokhodSpace d T} (h : ¬ IsAbsContMeasurePath π) :
    hydrodynamicRateFunction T Φ γ π = ⊤ := by
  classical
  have hneg : ¬ ∃ ρ, HasDensityPath π ρ ∧
      (∫⁻ t in Set.Icc (0 : ℝ) (T : ℝ), PDE.entropyDissipation Φ (ρ t) ∂volume < ⊤) := by
    rintro ⟨ρ, hρ, _⟩
    exact h ⟨ρ, hρ⟩
  rw [hydrodynamicRateFunction_def]
  exact dite_eq_right fun hpos ↦ (hneg hpos).elim

/-- If no density representative of $\pi$ has finite entropy dissipation on $[0, T]$, then
`hydrodynamicRateFunction T Φ γ π = ⊤`. -/
theorem hydrodynamicRateFunction_eq_top_of_not_finite_dissipation {d : ℕ} (T : ℝ≥0) (Φ : ℝ → ℝ)
    (γ : ℝ) {π : MeasureSkorokhodSpace d T}
    (h : ¬ ∃ ρ, HasDensityPath π ρ ∧
      (∫⁻ t in Set.Icc (0 : ℝ) (T : ℝ), PDE.entropyDissipation Φ (ρ t) ∂volume < ⊤)) :
    hydrodynamicRateFunction T Φ γ π = ⊤ := by
  classical
  rw [hydrodynamicRateFunction_def]
  exact dite_eq_right fun hpos ↦ (h hpos).elim

private lemma hasL2WeakGradient_congr_ae {d : ℕ} {u u' : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : u =ᵐ[volume] u') (hg : PDE.HasL2WeakGradient u g) :
    PDE.HasL2WeakGradient u' g := by
  refine ⟨hg.hasWeakFDerivOn.congr_ae ?_, hg.memLp⟩
  simpa using hu

private lemma isSkeletonWeakSolution_congr_ae {d : ℕ} {T : ℝ≥0} {Φ : ℝ → ℝ} {γ : ℝ}
    {ρ₀ ρ₀' : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ ρ' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ₀ : ρ₀ =ᵐ[volume] ρ₀')
    (hρ : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ρ t =ᵐ[volume] ρ' t)
    (hsol : PDE.IsSkeletonWeakSolution T Φ γ ρ₀ g ρ) :
    PDE.IsSkeletonWeakSolution T Φ γ ρ₀' g ρ' := by
  rcases hsol with ⟨hnonneg, hcont, gradSqrtPhi, hgrad, hdiss, gradRho, _, hweak⟩
  refine ⟨?_, ?_, gradSqrtPhi, ?_, hdiss, 0, fun hne ↦ absurd rfl hne, ?_⟩
  · intro t ht
    filter_upwards [hnonneg t ht, hρ t ht] with x hx hxeq
    exact hxeq ▸ hx
  · rw [PDE.hasStrongL1LocContinuity_iff] at hcont ⊢
    refine ⟨fun t ht ↦ (hcont.1 t ht).congr (hρ t ht), ?_⟩
    intro R hR t ht
    have hfun :
        (fun s : Set.Icc (0 : ℝ) (T : ℝ) ↦
          ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, |ρ' s x - ρ' t x|) =
        (fun s : Set.Icc (0 : ℝ) (T : ℝ) ↦
          ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, |ρ s x - ρ t x|) := by
      ext s
      refine MeasureTheory.setIntegral_congr_ae measurableSet_closedBall ?_
      filter_upwards [hρ s s.2, hρ t ht] with x hxs hxt _
      rw [hxs, hxt]
    rw [hfun]
    exact hcont.2 R hR t ht
  · have hae_mem : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) (T : ℝ)),
        t ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [hgrad, hae_mem] with t hgt ht
    refine hasL2WeakGradient_congr_ae ?_ hgt
    filter_upwards [hρ t ht] with x hx
    rw [hx]
  · intro ψ t ht
    have hlhs : ∫ x, ρ' t x * ψ x = ∫ x, ρ t x * ψ x := by
      refine integral_congr_ae ?_
      filter_upwards [hρ t ht] with x hx
      rw [hx]
    have hinit : ∫ x, ρ₀' x * ψ x = ∫ x, ρ₀ x * ψ x := by
      refine integral_congr_ae ?_
      filter_upwards [hρ₀] with x hx
      rw [hx]
    have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) (T : ℝ) := by
      rw [Set.uIcc_of_le ht.1]
      exact Set.Icc_subset_Icc_right ht.2
    have hdiff_int :
        (∫ s in (0 : ℝ)..t,
          ∫ x, inner ℝ ((2 * Real.sqrt (Φ (ρ' s x))) • gradSqrtPhi s x)
            (gradient (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x)) =
        (∫ s in (0 : ℝ)..t,
          ∫ x, inner ℝ ((2 * Real.sqrt (Φ (ρ s x))) • gradSqrtPhi s x)
            (gradient (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      refine integral_congr_ae ?_
      filter_upwards [hρ s (hsub hs)] with x hx
      rw [hx]
    have hctrl_int :
        (∫ s in (0 : ℝ)..t,
          ∫ x, inner ℝ (Real.sqrt (Φ (ρ' s x)) • g s x)
            (gradient (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x)) =
        (∫ s in (0 : ℝ)..t,
          ∫ x, inner ℝ (Real.sqrt (Φ (ρ s x)) • g s x)
            (gradient (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      refine integral_congr_ae ?_
      filter_upwards [hρ s (hsub hs)] with x hx
      rw [hx]
    rw [hlhs, hinit, hdiff_int, hctrl_int]
    simpa using hweak ψ t ht

/-- Upper bound on `hydrodynamicRateFunction` from any density witness `ρ` with finite entropy
dissipation and any skeleton weak solution control `g`. -/
theorem hydrodynamicRateFunction_le_of_isSkeletonWeakSolution {d : ℕ} {T : ℝ≥0} {Φ : ℝ → ℝ}
    {γ : ℝ} {π : MeasureSkorokhodSpace d T}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hρ : HasDensityPath π ρ)
    (hdiss : ∫⁻ t in Set.Icc (0 : ℝ) (T : ℝ), PDE.entropyDissipation Φ (ρ t) ∂volume < ⊤)
    (hsol : PDE.IsSkeletonWeakSolution T Φ γ (ρ 0) g ρ) :
    hydrodynamicRateFunction T Φ γ π ≤
      PDE.relativeEntropyIntegral Φ γ (ρ 0) + skeletonControlEnergy T g := by
  classical
  have hex : ∃ ρ', HasDensityPath π ρ' ∧
      (∫⁻ t in Set.Icc (0 : ℝ) (T : ℝ), PDE.entropyDissipation Φ (ρ' t) ∂volume < ⊤) :=
    ⟨ρ, hρ, hdiss⟩
  rw [hydrodynamicRateFunction_def, dite_eq_left hex]
  set ρ' := Classical.choose hex
  have hρ' : HasDensityPath π ρ' := (Classical.choose_spec hex).1
  have hae : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ρ t =ᵐ[volume] ρ' t :=
    fun t ht ↦ hρ.ae_eq hρ' ht
  have h0 : 0 ∈ Set.Icc (0 : ℝ) (T : ℝ) := Set.left_mem_Icc.mpr T.coe_nonneg
  have hent : PDE.relativeEntropyIntegral Φ γ (ρ' 0) =
      PDE.relativeEntropyIntegral Φ γ (ρ 0) := by
    rw [PDE.relativeEntropyIntegral_def, PDE.relativeEntropyIntegral_def]
    refine lintegral_congr_ae ?_
    filter_upwards [hae 0 h0] with x hx
    rw [hx]
  have hsol' : PDE.IsSkeletonWeakSolution T Φ γ (ρ' 0) g ρ' :=
    isSkeletonWeakSolution_congr_ae (hae 0 h0) hae hsol
  dsimp only
  rw [hent]
  exact add_le_add_right (iInf₂_le g hsol') _

/-- At the stationary equilibrium path `π_t ≡ 1 dx` with `Φ = id` and `γ = 1`, the hydrodynamic
rate function vanishes: `hydrodynamicRateFunction T id 1 π = 0`. -/
theorem hydrodynamicRateFunction_const_one_eq_zero {d : ℕ} (T : ℝ≥0) :
    hydrodynamicRateFunction T id 1
      (SkorokhodIcc.const (T := T)
        (MeasureTheory.LocallyFiniteMeasure.ofDensity volume
          (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (locallyIntegrable_const 1))) = 0 := by
  let ρ₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 1
  have hρ₁ : HasDensityPath
      (SkorokhodIcc.const (T := T)
        (MeasureTheory.LocallyFiniteMeasure.ofDensity volume
          (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (locallyIntegrable_const 1))) ρ₁ :=
    hasDensityPath_const_ofDensity (locallyIntegrable_const 1)
      (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
  have hdiss :
      ∫⁻ t in Set.Icc (0 : ℝ) (T : ℝ), PDE.entropyDissipation id (ρ₁ t) ∂volume < ⊤ := by
    have hzero :
        (fun t : ℝ ↦ PDE.entropyDissipation id (ρ₁ t)) = fun _ ↦ 0 := by
      ext t
      exact PDE.entropyDissipation_id_one
    rw [hzero]
    simp
  have hle :=
    hydrodynamicRateFunction_le_of_isSkeletonWeakSolution (γ := 1) (g := 0)
      hρ₁ hdiss (PDE.isSkeletonWeakSolution_const_one T)
  have hrhs :
      PDE.relativeEntropyIntegral id 1 (ρ₁ 0) + skeletonControlEnergy T
        (0 : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = 0 := by
    rw [PDE.relativeEntropyIntegral_const, skeletonControlEnergy_zero, add_zero]
  rw [hrhs] at hle
  exact le_antisymm hle bot_le

/-! ### 3. Upper and Lower Rate Functions $\mathcal{I}^{\mathrm{up}},
  \mathcal{I}^{\mathrm{lo}}$ and Smooth Fluctuations $\mathcal{S}$ -/

/-- The variational upper-bound functional $J(H, \rho)$:
$$J(H, \rho) :=
  \int_{\mathbb{R}^d} H_T \rho_T - \int_{\mathbb{R}^d} H_0 \rho_0 -
    \int_0^T \int_{\mathbb{R}^d} (\partial_t H_s) \rho_s -
      \int_0^T \int_{\mathbb{R}^d} \Phi(\rho_s)\Delta H_s -
        \frac{1}{2} \int_0^T \int_{\mathbb{R}^d} \Phi(\rho_s)\|\nabla H_s\|^2.$$ -/
@[expose] def upperRateTestFunctional {d : ℕ} (T : ℝ≥0) (Φ : ℝ → ℝ)
    (H : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x, H (T : ℝ) x * ρ (T : ℝ) x) -
  (∫ x, H 0 x * ρ 0 x) -
  (∫ s in (0 : ℝ)..(T : ℝ), ∫ x, deriv (fun r ↦ H r x) s * ρ s x) -
  (∫ s in (0 : ℝ)..(T : ℝ), ∫ x, Φ (ρ s x) * EuclideanSpace.laplacian (H s) x) -
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(T : ℝ), ∫ x,
    Φ (ρ s x) * ‖gradient (H s) x‖ ^ (2 : ℕ)

/-- Definitional unfolding of `upperRateTestFunctional`. -/
theorem upperRateTestFunctional_def {d : ℕ} (T : ℝ≥0) (Φ : ℝ → ℝ)
    (H : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    upperRateTestFunctional T Φ H ρ =
      (∫ x, H (T : ℝ) x * ρ (T : ℝ) x) -
      (∫ x, H 0 x * ρ 0 x) -
      (∫ s in (0 : ℝ)..(T : ℝ), ∫ x, deriv (fun r ↦ H r x) s * ρ s x) -
      (∫ s in (0 : ℝ)..(T : ℝ), ∫ x, Φ (ρ s x) * EuclideanSpace.laplacian (H s) x) -
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(T : ℝ), ∫ x,
        Φ (ρ s x) * ‖gradient (H s) x‖ ^ (2 : ℕ) :=
  rfl

/-- Evaluating `upperRateTestFunctional` at `H = 0` gives `0`. -/
@[simp]
theorem upperRateTestFunctional_zero_left {d : ℕ} (T : ℝ≥0) (Φ : ℝ → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    upperRateTestFunctional T Φ 0 ρ = 0 := by
  simp [upperRateTestFunctional_def]

/-- The class $C^\infty_c(\mathbb{R} \times \mathbb{R}^d)$ of spacetime test functions for
`upperRateTestFunctional`: jointly smooth in $(t, x)$ and compactly supported. -/
@[expose] def IsUpperRateTestFunction {d : ℕ} (H : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry H) ∧
  HasCompactSupport (Function.uncurry H)

/-- Definitional unfolding of `IsUpperRateTestFunction`. -/
theorem isUpperRateTestFunction_def {d : ℕ} (H : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsUpperRateTestFunction H =
      (ContDiff ℝ ∞ (Function.uncurry H) ∧
      HasCompactSupport (Function.uncurry H)) :=
  rfl

/-- Equivalence characterization of `IsUpperRateTestFunction`. -/
theorem isUpperRateTestFunction_iff {d : ℕ} {H : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsUpperRateTestFunction H ↔
      ContDiff ℝ ∞ (Function.uncurry H) ∧
      HasCompactSupport (Function.uncurry H) :=
  Iff.rfl

/-- The zero function belongs to `IsUpperRateTestFunction`. -/
theorem isUpperRateTestFunction_zero {d : ℕ} :
    IsUpperRateTestFunction (0 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) := by
  refine ⟨?_, ?_⟩
  · have h0 : Function.uncurry (0 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) = fun _ ↦ 0 := rfl
    rw [h0]
    exact contDiff_const
  · have h0 : Function.uncurry (0 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) = 0 := rfl
    rw [h0]
    exact HasCompactSupport.zero

/-- Every spacetime test function in `IsUpperRateTestFunction` is jointly continuous. -/
theorem IsUpperRateTestFunction.continuous {d : ℕ}
    {H : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hH : IsUpperRateTestFunction H) :
    Continuous (Function.uncurry H) :=
  hH.1.continuous

/-- Every spacetime test function in `IsUpperRateTestFunction` is spatially smooth at each time. -/
theorem IsUpperRateTestFunction.contDiff_space {d : ℕ}
    {H : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hH : IsUpperRateTestFunction H) (s : ℝ) :
    ContDiff ℝ ∞ (H s) :=
  hH.1.comp (contDiff_const.prodMk contDiff_id)

/-- The time derivative $\partial_t H(t, x)$ of any `H ∈ IsUpperRateTestFunction` is jointly
continuous on $\mathbb{R} \times \mathbb{R}^d$. -/
theorem IsUpperRateTestFunction.continuous_timeDeriv {d : ℕ}
    {H : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hH : IsUpperRateTestFunction H) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun r ↦ H r p.2) p.1) := by
  have h1 : ContDiff ℝ 1 (Function.uncurry H) := hH.1.of_le (by simp)
  have hdiff : Differentiable ℝ (Function.uncurry H) := h1.differentiable one_ne_zero
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun r ↦ H r p.2) p.1) =
      fun p ↦ fderiv ℝ (Function.uncurry H) p (1, 0) := by
    funext p
    have hp : HasDerivAt (fun r : ℝ ↦ (r, p.2)) (1, (0 : EuclideanSpace ℝ (Fin d))) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact ((hdiff p).hasFDerivAt.comp_hasDerivAt p.1 hp).deriv
  rw [heq]
  exact (h1.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- The spatial gradient $\nabla H(t, x)$ of any `H ∈ IsUpperRateTestFunction` is jointly
continuous on $\mathbb{R} \times \mathbb{R}^d$. -/
theorem IsUpperRateTestFunction.continuous_gradient {d : ℕ}
    {H : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hH : IsUpperRateTestFunction H) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient (H p.1) p.2) := by
  have h1 : ContDiff ℝ 1 (Function.uncurry H) := hH.1.of_le (by simp)
  have hdiff : Differentiable ℝ (Function.uncurry H) := h1.differentiable one_ne_zero
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient (H p.1) p.2) =
      fun p ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        ((fderiv ℝ (Function.uncurry H) p).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) := by
    funext p
    have hcomp : HasFDerivAt ((Function.uncurry H) ∘ fun y ↦ (p.1, y))
        ((fderiv ℝ (Function.uncurry H) p).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) p.2 :=
      (hdiff p).hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (fderiv ℝ ((Function.uncurry H) ∘ fun y ↦ (p.1, y)) p.2) = _
    rw [hcomp.fderiv]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp
    ((h1.continuous_fderiv one_ne_zero).clm_comp continuous_const)

/-- The spatial Laplacian $\Delta H(t, x)$ of any `H ∈ IsUpperRateTestFunction` is jointly
continuous on $\mathbb{R} \times \mathbb{R}^d$. -/
theorem IsUpperRateTestFunction.continuous_laplacian {d : ℕ}
    {H : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hH : IsUpperRateTestFunction H) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ EuclideanSpace.laplacian (H p.1) p.2) := by
  have h2 : ContDiff ℝ 2 (Function.uncurry H) := hH.1.of_le (by simp)
  have h1 : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry H)) := h2.fderiv_right (by norm_num)
  have hderiv2 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fderiv ℝ (Function.uncurry H)) p) :=
    h1.continuous_fderiv one_ne_zero
  have hdiff0 : Differentiable ℝ (Function.uncurry H) := h2.differentiable (by norm_num)
  have hdiff1 : Differentiable ℝ (fderiv ℝ (Function.uncurry H)) := h1.differentiable one_ne_zero
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ EuclideanSpace.laplacian (H p.1) p.2) =
      fun p ↦ ∑ i : Fin d, fderiv ℝ (fderiv ℝ (Function.uncurry H)) p
        (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single i 1) := by
    funext p
    rw [EuclideanSpace.laplacian_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hslice : EuclideanSpace.coordPartialDeriv i (H p.1) =
        fun y ↦ fderiv ℝ (Function.uncurry H) (p.1, y) (0, EuclideanSpace.single i 1) := by
      funext y
      rw [EuclideanSpace.coordPartialDeriv_def]
      have hc : HasFDerivAt ((Function.uncurry H) ∘ fun z ↦ (p.1, z))
          ((fderiv ℝ (Function.uncurry H) (p.1, y)).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) y :=
        (hdiff0 (p.1, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right p.1 y)
      change (fderiv ℝ ((Function.uncurry H) ∘ fun z ↦ (p.1, z)) y)
        (EuclideanSpace.single i 1) = _
      rw [hc.fderiv]
      rfl
    rw [EuclideanSpace.coordPartialDeriv_def, hslice]
    have hc1 : HasFDerivAt ((fderiv ℝ (Function.uncurry H)) ∘ fun z ↦ (p.1, z))
        ((fderiv ℝ (fderiv ℝ (Function.uncurry H)) p).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) p.2 :=
      (hdiff1 p).hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
    have hc2 := hc1.clm_apply (hasFDerivAt_const ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) p.2)
    change (fderiv ℝ (fun y ↦ ((fderiv ℝ (Function.uncurry H) ∘ fun z ↦ (p.1, z)) y)
      (0, EuclideanSpace.single i 1)) p.2) (EuclideanSpace.single i 1) = _
    rw [hc2.fderiv]
    simp
  rw [heq]
  classical
  refine Finset.induction_on (Finset.univ : Finset (Fin d)) continuous_const fun a s ha hs ↦ ?_
  have hterm : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fderiv ℝ (Function.uncurry H)) p
        (0, EuclideanSpace.single a 1) (0, EuclideanSpace.single a 1)) :=
    (hderiv2.clm_apply continuous_const).clm_apply continuous_const
  have hsum : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∑ i ∈ insert a s, fderiv ℝ (fderiv ℝ (Function.uncurry H)) p
        (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single i 1)) =
      fun p ↦ fderiv ℝ (fderiv ℝ (Function.uncurry H)) p
        (0, EuclideanSpace.single a 1) (0, EuclideanSpace.single a 1) +
        ∑ i ∈ s, fderiv ℝ (fderiv ℝ (Function.uncurry H)) p
          (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single i 1) := by
    funext p; exact Finset.sum_insert ha
  rw [hsum]
  exact hterm.add hs

/-- The variational upper-bound rate function $\mathcal{I}^{\mathrm{up}}(\pi)$: equal to
$\mathcal{H}_\Phi(\rho_0 \mid \gamma) + \sup_{H \in C^\infty_c(\mathbb{R} \times \mathbb{R}^d)}
J(H, \rho)$ when $\pi$ admits a density $\rho$ with finite entropy dissipation
$\int_0^T \mathcal{D}_\Phi(\rho_t)\,dt < \infty$, and $\top$ otherwise. -/
@[expose] def hydrodynamicUpperRateFunction {d : ℕ} (T : ℝ≥0) (Φ : ℝ → ℝ) (γ : ℝ)
    (π : MeasureSkorokhodSpace d T) : ℝ≥0∞ :=
  by
    classical
    exact if h : ∃ ρ, HasDensityPath π ρ ∧
        (∫⁻ t in Set.Icc (0 : ℝ) (T : ℝ), PDE.entropyDissipation Φ (ρ t) ∂volume < ⊤) then
      let ρ := Classical.choose h
      PDE.relativeEntropyIntegral Φ γ (ρ 0) +
        ⨆ (H : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (_ : IsUpperRateTestFunction H),
          ENNReal.ofReal (upperRateTestFunctional T Φ H ρ)
    else
      ⊤

/-- Definitional unfolding of `hydrodynamicUpperRateFunction`. -/
theorem hydrodynamicUpperRateFunction_def {d : ℕ} (T : ℝ≥0) (Φ : ℝ → ℝ) (γ : ℝ)
    (π : MeasureSkorokhodSpace d T) :
    hydrodynamicUpperRateFunction T Φ γ π =
      by
        classical
        exact if h : ∃ ρ, HasDensityPath π ρ ∧
            (∫⁻ t in Set.Icc (0 : ℝ) (T : ℝ), PDE.entropyDissipation Φ (ρ t) ∂volume < ⊤) then
          let ρ := Classical.choose h
          PDE.relativeEntropyIntegral Φ γ (ρ 0) +
            ⨆ (H : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (_ : IsUpperRateTestFunction H),
              ENNReal.ofReal (upperRateTestFunctional T Φ H ρ)
        else
          ⊤ :=
  rfl

/-- Outside $\mathbb{D}_{\mathrm{a.c.}}$, the upper rate function evaluates to $\top$. -/
theorem hydrodynamicUpperRateFunction_eq_top_of_not_isAbsCont {d : ℕ} (T : ℝ≥0) (Φ : ℝ → ℝ)
    (γ : ℝ) {π : MeasureSkorokhodSpace d T} (h : ¬ IsAbsContMeasurePath π) :
    hydrodynamicUpperRateFunction T Φ γ π = ⊤ := by
  classical
  have hneg : ¬ ∃ ρ, HasDensityPath π ρ ∧
      (∫⁻ t in Set.Icc (0 : ℝ) (T : ℝ), PDE.entropyDissipation Φ (ρ t) ∂volume < ⊤) := by
    rintro ⟨ρ, hρ, _⟩
    exact h ⟨ρ, hρ⟩
  rw [hydrodynamicUpperRateFunction_def]
  exact dite_eq_right fun hpos ↦ (hneg hpos).elim

/-- The class $C^\infty_c((0, T) \times \mathbb{R}^d)$ of smooth compactly supported drift
potentials driving smooth Fokker--Planck fluctuations. -/
@[expose] def IsSmoothCompactControl {d : ℕ} (T : ℝ≥0)
    (H : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsUpperRateTestFunction H ∧
  tsupport (Function.uncurry H) ⊆ Set.Ioo (0 : ℝ) (T : ℝ) ×ˢ Set.univ

/-- Definitional unfolding of `IsSmoothCompactControl`. -/
theorem isSmoothCompactControl_def {d : ℕ} (T : ℝ≥0) (H : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSmoothCompactControl T H =
      (IsUpperRateTestFunction H ∧
      tsupport (Function.uncurry H) ⊆ Set.Ioo (0 : ℝ) (T : ℝ) ×ˢ Set.univ) :=
  rfl

/-- Equivalence characterization of `IsSmoothCompactControl`. -/
theorem isSmoothCompactControl_iff {d : ℕ} {T : ℝ≥0} {H : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSmoothCompactControl T H ↔
      IsUpperRateTestFunction H ∧
      tsupport (Function.uncurry H) ⊆ Set.Ioo (0 : ℝ) (T : ℝ) ×ˢ Set.univ :=
  Iff.rfl

/-- The zero potential belongs to `IsSmoothCompactControl T`. -/
theorem isSmoothCompactControl_zero {d : ℕ} (T : ℝ≥0) :
    IsSmoothCompactControl T (0 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) := by
  refine ⟨isUpperRateTestFunction_zero, ?_⟩
  have h0 : Function.uncurry (0 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) = 0 := rfl
  rw [h0, tsupport_zero]
  exact Set.empty_subset _

/-- The smooth Fokker--Planck fluctuation class $\mathcal{S} \subseteq \mathcal{C}$: continuous
measure trajectories $\pi$ admitting a density $\rho$ solving the driven skeleton equation
$\partial_t \rho = \Delta \Phi(\rho) - \nabla \cdot (\Phi(\rho) \nabla H)$ with control
$g = \sqrt{\Phi(\rho)} \nabla H$ for some $H \in C^\infty_c((0, T) \times \mathbb{R}^d)$ and
strictly positive initial datum $\rho_0 \in C^\infty_{c,\gamma}(\mathbb{R}^d)$. -/
@[expose] def IsSmoothFokkerPlanckFluctuation {d : ℕ} (T : ℝ≥0) (Φ : ℝ → ℝ) (γ : ℝ)
    (π : MeasureSkorokhodSpace d T) : Prop :=
  IsContinuousMeasurePath π ∧
  ∃ (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
    HasDensityPath π ρ ∧
    ContDiff ℝ ∞ ρ₀ ∧
    HasCompactSupport (fun x ↦ ρ₀ x - γ) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), 0 < ρ₀ x) ∧
    IsSmoothCompactControl T H ∧
    PDE.IsSkeletonWeakSolution T Φ γ ρ₀
      (fun s x ↦ Real.sqrt (Φ (ρ s x)) • gradient (H s) x) ρ

/-- Definitional unfolding of `IsSmoothFokkerPlanckFluctuation`. -/
theorem isSmoothFokkerPlanckFluctuation_def {d : ℕ} (T : ℝ≥0) (Φ : ℝ → ℝ) (γ : ℝ)
    (π : MeasureSkorokhodSpace d T) :
    IsSmoothFokkerPlanckFluctuation T Φ γ π =
      (IsContinuousMeasurePath π ∧
      ∃ (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
        (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
        (H : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
        HasDensityPath π ρ ∧
        ContDiff ℝ ∞ ρ₀ ∧
        HasCompactSupport (fun x ↦ ρ₀ x - γ) ∧
        (∀ x : EuclideanSpace ℝ (Fin d), 0 < ρ₀ x) ∧
        IsSmoothCompactControl T H ∧
        PDE.IsSkeletonWeakSolution T Φ γ ρ₀
          (fun s x ↦ Real.sqrt (Φ (ρ s x)) • gradient (H s) x) ρ) :=
  rfl

/-- Equivalence characterization of `IsSmoothFokkerPlanckFluctuation`. -/
theorem isSmoothFokkerPlanckFluctuation_iff {d : ℕ} {T : ℝ≥0} {Φ : ℝ → ℝ} {γ : ℝ}
    {π : MeasureSkorokhodSpace d T} :
    IsSmoothFokkerPlanckFluctuation T Φ γ π ↔
      IsContinuousMeasurePath π ∧
      ∃ (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
        (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
        (H : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
        HasDensityPath π ρ ∧
        ContDiff ℝ ∞ ρ₀ ∧
        HasCompactSupport (fun x ↦ ρ₀ x - γ) ∧
        (∀ x : EuclideanSpace ℝ (Fin d), 0 < ρ₀ x) ∧
        IsSmoothCompactControl T H ∧
        PDE.IsSkeletonWeakSolution T Φ γ ρ₀
          (fun s x ↦ Real.sqrt (Φ (ρ s x)) • gradient (H s) x) ρ :=
  Iff.rfl

/-- Every smooth Fokker--Planck fluctuation path is vaguely continuous. -/
theorem IsSmoothFokkerPlanckFluctuation.isContinuousMeasurePath {d : ℕ} {T : ℝ≥0} {Φ : ℝ → ℝ}
    {γ : ℝ} {π : MeasureSkorokhodSpace d T}
    (h : IsSmoothFokkerPlanckFluctuation T Φ γ π) :
    IsContinuousMeasurePath π :=
  h.1

/-- Every smooth Fokker--Planck fluctuation path lies in $\mathbb{D}_{\mathrm{a.c.}}$. -/
theorem IsSmoothFokkerPlanckFluctuation.isAbsContMeasurePath {d : ℕ} {T : ℝ≥0} {Φ : ℝ → ℝ}
    {γ : ℝ} {π : MeasureSkorokhodSpace d T}
    (h : IsSmoothFokkerPlanckFluctuation T Φ γ π) :
    IsAbsContMeasurePath π := by
  rcases h with ⟨_, ρ, _, _, hρ, _⟩
  exact ⟨ρ, hρ⟩

/-- The stationary unit-density path belongs to `IsSmoothFokkerPlanckFluctuation T id 1`. -/
theorem isSmoothFokkerPlanckFluctuation_const_one {d : ℕ} (T : ℝ≥0) :
    IsSmoothFokkerPlanckFluctuation T id 1
      (SkorokhodIcc.const (T := T)
        (MeasureTheory.LocallyFiniteMeasure.ofDensity volume
          (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (locallyIntegrable_const 1))) := by
  refine ⟨isContinuousMeasurePath_const _, fun _ _ ↦ 1, fun _ ↦ 1, 0, ?_, contDiff_const, ?_,
    fun _ ↦ zero_lt_one, isSmoothCompactControl_zero T, ?_⟩
  · exact hasDensityPath_const_ofDensity (locallyIntegrable_const 1)
      (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
  · have hsub : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) - 1) = 0 := by
      ext _; exact sub_self 1
    rw [hsub]
    exact HasCompactSupport.zero
  · have hg :
        (fun (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) ↦
          Real.sqrt (id ((fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin d)) ↦ (1 : ℝ)) s x)) •
            gradient ((0 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) s) x) = 0 := by
      ext s x
      simp
    rw [hg]
    exact PDE.isSkeletonWeakSolution_const_one T

/-- The skeleton rate functional restricted to the smooth fluctuation class $\mathcal{S}$
(taking the value $\top$ outside $\mathcal{S}$). -/
@[expose] def smoothFluctuationAction {d : ℕ} (T : ℝ≥0) (Φ : ℝ → ℝ) (γ : ℝ)
    (π : MeasureSkorokhodSpace d T) : ℝ≥0∞ :=
  ⨅ (_ : IsSmoothFokkerPlanckFluctuation T Φ γ π), hydrodynamicRateFunction T Φ γ π

/-- Definitional unfolding of `smoothFluctuationAction`. -/
theorem smoothFluctuationAction_def {d : ℕ} (T : ℝ≥0) (Φ : ℝ → ℝ) (γ : ℝ)
    (π : MeasureSkorokhodSpace d T) :
    smoothFluctuationAction T Φ γ π =
      ⨅ (_ : IsSmoothFokkerPlanckFluctuation T Φ γ π), hydrodynamicRateFunction T Φ γ π :=
  rfl

/-- On smooth fluctuations $\pi \in \mathcal{S}$, `smoothFluctuationAction` agrees with
`hydrodynamicRateFunction`. -/
theorem smoothFluctuationAction_eq_of_isSmoothFokkerPlanckFluctuation {d : ℕ} {T : ℝ≥0}
    {Φ : ℝ → ℝ} {γ : ℝ} {π : MeasureSkorokhodSpace d T}
    (h : IsSmoothFokkerPlanckFluctuation T Φ γ π) :
    smoothFluctuationAction T Φ γ π = hydrodynamicRateFunction T Φ γ π :=
  iInf_pos h

/-- Outside smooth fluctuations $\mathcal{S}$, `smoothFluctuationAction` evaluates to $\top$. -/
theorem smoothFluctuationAction_eq_top_of_not {d : ℕ} {T : ℝ≥0} {Φ : ℝ → ℝ} {γ : ℝ}
    {π : MeasureSkorokhodSpace d T} (h : ¬ IsSmoothFokkerPlanckFluctuation T Φ γ π) :
    smoothFluctuationAction T Φ γ π = ⊤ :=
  iInf_neg h

/-- `hydrodynamicRateFunction` is bounded above by `smoothFluctuationAction` everywhere. -/
theorem hydrodynamicRateFunction_le_smoothFluctuationAction {d : ℕ} (T : ℝ≥0) (Φ : ℝ → ℝ)
    (γ : ℝ) (π : MeasureSkorokhodSpace d T) :
    hydrodynamicRateFunction T Φ γ π ≤ smoothFluctuationAction T Φ γ π :=
  le_iInf fun _ ↦ le_rfl

/-- The lower-bound large deviation rate function $\mathcal{I}^{\mathrm{lo}}(\pi)$, defined as
the lower semicontinuous envelope of `smoothFluctuationAction T Φ γ` on
$D([0, T], \mathcal{M}(\mathbb{R}^d))$. -/
@[expose] def hydrodynamicLowerRateFunction {d : ℕ} (T : ℝ≥0) (Φ : ℝ → ℝ) (γ : ℝ)
    (π : MeasureSkorokhodSpace d T) : ℝ≥0∞ :=
  ⨆ U ∈ 𝓝 π, ⨅ π' ∈ U, smoothFluctuationAction T Φ γ π'

/-- Definitional unfolding of `hydrodynamicLowerRateFunction`. -/
theorem hydrodynamicLowerRateFunction_def {d : ℕ} (T : ℝ≥0) (Φ : ℝ → ℝ) (γ : ℝ)
    (π : MeasureSkorokhodSpace d T) :
    hydrodynamicLowerRateFunction T Φ γ π =
      ⨆ U ∈ 𝓝 π, ⨅ π' ∈ U, smoothFluctuationAction T Φ γ π' :=
  rfl

/-- `hydrodynamicLowerRateFunction T Φ γ` is the greatest lower semicontinuous minorant of
`smoothFluctuationAction T Φ γ`. -/
theorem isGreatest_hydrodynamicLowerRateFunction {d : ℕ} (T : ℝ≥0) (Φ : ℝ → ℝ) (γ : ℝ) :
    IsGreatest
      {v : MeasureSkorokhodSpace d T → ℝ≥0∞ |
        LowerSemicontinuous v ∧ v ≤ smoothFluctuationAction T Φ γ}
      (hydrodynamicLowerRateFunction T Φ γ) :=
  isGreatest_iSup_iInf_nhds (smoothFluctuationAction T Φ γ)

/-- Lower semicontinuity of `hydrodynamicLowerRateFunction T Φ γ` on
$D([0, T], \mathcal{M}(\mathbb{R}^d))$. -/
theorem lowerSemicontinuous_hydrodynamicLowerRateFunction {d : ℕ} (T : ℝ≥0) (Φ : ℝ → ℝ)
    (γ : ℝ) :
    LowerSemicontinuous (hydrodynamicLowerRateFunction (d := d) T Φ γ) :=
  (isGreatest_hydrodynamicLowerRateFunction T Φ γ).1.1

/-- `hydrodynamicLowerRateFunction` lies below `smoothFluctuationAction` pointwise. -/
theorem hydrodynamicLowerRateFunction_le_smoothFluctuationAction {d : ℕ} (T : ℝ≥0) (Φ : ℝ → ℝ)
    (γ : ℝ) (π : MeasureSkorokhodSpace d T) :
    hydrodynamicLowerRateFunction T Φ γ π ≤ smoothFluctuationAction T Φ γ π :=
  (isGreatest_hydrodynamicLowerRateFunction T Φ γ).1.2 π

/-- On smooth fluctuations $\pi \in \mathcal{S}$, `hydrodynamicLowerRateFunction` is bounded above
by `hydrodynamicRateFunction`. -/
theorem hydrodynamicLowerRateFunction_le_of_isSmoothFokkerPlanckFluctuation {d : ℕ} {T : ℝ≥0}
    {Φ : ℝ → ℝ} {γ : ℝ} {π : MeasureSkorokhodSpace d T}
    (h : IsSmoothFokkerPlanckFluctuation T Φ γ π) :
    hydrodynamicLowerRateFunction T Φ γ π ≤ hydrodynamicRateFunction T Φ γ π :=
  (hydrodynamicLowerRateFunction_le_smoothFluctuationAction T Φ γ π).trans
    (smoothFluctuationAction_eq_of_isSmoothFokkerPlanckFluctuation h).le

/-- At the stationary unit-density path `π_t ≡ 1 dx` with `Φ = id` and `γ = 1`, the lower rate
function vanishes: `hydrodynamicLowerRateFunction T id 1 π = 0`. -/
theorem hydrodynamicLowerRateFunction_const_one_eq_zero {d : ℕ} (T : ℝ≥0) :
    hydrodynamicLowerRateFunction T id 1
      (SkorokhodIcc.const (T := T)
        (MeasureTheory.LocallyFiniteMeasure.ofDensity volume
          (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (locallyIntegrable_const 1))) = 0 := by
  have hle :=
    (hydrodynamicLowerRateFunction_le_of_isSmoothFokkerPlanckFluctuation
      (isSmoothFokkerPlanckFluctuation_const_one (d := d) T)).trans
      (hydrodynamicRateFunction_const_one_eq_zero (d := d) T).le
  exact le_antisymm hle bot_le

/-! ### 4. Negative Witness: Singular Dirac Trajectory -/

private lemma nontrivial_euclideanSpace_of_pos {d : ℕ} (hd : 0 < d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) := by
  refine ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⟨0, hd⟩) h
  simp at h0

/-- In positive spatial dimension `0 < d`, the constant Dirac measure path `π_t ≡ δ_0` is not
absolutely continuous with respect to Lebesgue measure (`¬ IsAbsContMeasurePath π`). -/
theorem not_isAbsContMeasurePath_const_dirac_zero {d : ℕ} (hd : 0 < d) (T : ℝ≥0) :
    ¬ IsAbsContMeasurePath
      (SkorokhodIcc.const (T := T)
        (MeasureTheory.LocallyFiniteMeasure.dirac (0 : EuclideanSpace ℝ (Fin d)))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_pos hd
  rintro ⟨ρ, hρ⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := Set.left_mem_Icc.mpr T.coe_nonneg
  have hmeas := hρ.toMeasure_eq h0
  have heval := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦
    μ ({(0 : EuclideanSpace ℝ (Fin d))} : Set (EuclideanSpace ℝ (Fin d)))) hmeas
  simp only [SkorokhodIcc.const_apply, MeasureTheory.LocallyFiniteMeasure.toMeasure_dirac,
    Measure.dirac_apply' _ (measurableSet_singleton _), Set.mem_singleton_iff, Set.indicator_of_mem,
    Pi.one_apply, withDensity_apply _ (measurableSet_singleton _)] at heval
  have hvol0 : volume ({(0 : EuclideanSpace ℝ (Fin d))} : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
    MeasureTheory.measure_singleton (0 : EuclideanSpace ℝ (Fin d))
  rw [Measure.restrict_eq_zero.mpr hvol0, lintegral_zero_measure] at heval
  exact one_ne_zero heval

/-- In positive spatial dimension `0 < d`, the hydrodynamic rate function evaluates to `⊤` on
the constant Dirac measure path `π_t ≡ δ_0`. -/
theorem hydrodynamicRateFunction_const_dirac_zero_eq_top {d : ℕ} (hd : 0 < d) (T : ℝ≥0)
    (Φ : ℝ → ℝ) (γ : ℝ) :
    hydrodynamicRateFunction T Φ γ
      (SkorokhodIcc.const (T := T)
        (MeasureTheory.LocallyFiniteMeasure.dirac (0 : EuclideanSpace ℝ (Fin d)))) = ⊤ :=
  hydrodynamicRateFunction_eq_top_of_not_isAbsCont T Φ γ
    (not_isAbsContMeasurePath_const_dirac_zero hd T)

/-- In positive spatial dimension `0 < d`, the upper hydrodynamic rate function evaluates to `⊤`
on the constant Dirac measure path `π_t ≡ δ_0`. -/
theorem hydrodynamicUpperRateFunction_const_dirac_zero_eq_top {d : ℕ} (hd : 0 < d) (T : ℝ≥0)
    (Φ : ℝ → ℝ) (γ : ℝ) :
    hydrodynamicUpperRateFunction T Φ γ
      (SkorokhodIcc.const (T := T)
        (MeasureTheory.LocallyFiniteMeasure.dirac (0 : EuclideanSpace ℝ (Fin d)))) = ⊤ :=
  hydrodynamicUpperRateFunction_eq_top_of_not_isAbsCont T Φ γ
    (not_isAbsContMeasurePath_const_dirac_zero hd T)

end PaperLib.ProbabilityTheory
