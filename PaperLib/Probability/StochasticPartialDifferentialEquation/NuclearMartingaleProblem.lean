module

public import PaperLib.Analysis.LocallyConvex.Nuclear
public import PaperLib.Probability.SkorokhodSpace.IntervalUniform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.SPDE.NuclearOUCharacteristic
import PaperLib.Probability.SPDE.NuclearOUExistence
import PaperLib.Probability.SPDE.NuclearOUUniqueness
import PaperLib.Probability.SPDE.NuclearDualPaths
import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-!
# The Generalized Ornstein–Uhlenbeck Martingale Problem on Nuclear Dual Spaces

Formalizes the dual cylinder filtration, generalized Ornstein–Uhlenbeck drift and quadratic
martingale functionals, the Holley–Stroock martingale problem on $D([0, T], N')$
(`SkorokhodIcc T (StrongDual ℝ N)`) for a real nuclear Fréchet space $N$, its well-posedness,
continuous-path concentration, and conditional characteristic function theorems, Gaussian one-time
marginals, and zero-noise and negative-variance sharpness theorems under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.dualCylinderFiltration`, `ProbabilityTheory.measurable_evalDual_at`,
  `ProbabilityTheory.stronglyMeasurable_evalDual_at`,
  `ProbabilityTheory.martingale_dualCylinderFiltration_iff`,
  `ProbabilityTheory.martingale_of_forall_dualCylinder_integral_eq_zero`.
- `ProbabilityTheory.IsNuclearTestSemigroup`, `ProbabilityTheory.IsSymmetricNonnegBilin`,
  `ProbabilityTheory.ouDriftMartingale`, `ProbabilityTheory.ouQuadMartingale`,
  `ProbabilityTheory.isClosed_range_ofContinuous_strongDual`,
  `ProbabilityTheory.stronglyMeasurable_integral_iccExtend_evalDual`,
  `ProbabilityTheory.stronglyAdapted_ouDriftMartingale`,
  `ProbabilityTheory.stronglyAdapted_ouQuadMartingale`,
  `ProbabilityTheory.IsGeneralizedOUMartingaleLaw`,
  `ProbabilityTheory.IsGeneralizedOUMartingaleLaw.integral_eval_zero_mul`.
- `ProbabilityTheory.holleyStroock_existsUnique_generalizedOUMartingaleLaw`,
  `ProbabilityTheory.holleyStroock_continuous_generalizedOUMartingaleLaw`,
  `ProbabilityTheory.holleyStroock_condExp_cexp_generalizedOUMartingaleLaw`,
  `ProbabilityTheory.existsUnique_isGeneralizedOUMartingaleLaw`,
  `ProbabilityTheory.generalizedOULaw`,
  `ProbabilityTheory.isGeneralizedOUMartingaleLaw_generalizedOULaw`,
  `ProbabilityTheory.eq_generalizedOULaw_of_isGeneralizedOUMartingaleLaw`,
  `ProbabilityTheory.IsGeneralizedOUMartingaleLaw.measure_range_ofContinuous`,
  `ProbabilityTheory.IsGeneralizedOUMartingaleLaw.condExp_cexp_eval`,
  `ProbabilityTheory.IsGeneralizedOUMartingaleLaw.map_eval_eq_gaussianReal`,
  `ProbabilityTheory.map_eval_generalizedOULaw_eq_gaussianReal`.
- `ProbabilityTheory.isGeneralizedOUMartingaleLaw_dirac_zero`,
  `ProbabilityTheory.existsUnique_isGeneralizedOUMartingaleLaw_zero`,
  `ProbabilityTheory.not_exists_isGeneralizedOUMartingaleLaw_of_neg`.

##
(R. Holley and D. W. Stroock, *Publ. Res. Inst. Math. Sci.* **14**(3) (1978), 741–788; C. Kipnis
and C. Landim, *Scaling Limits of Interacting Particle Systems*, Springer, 1999):
- `\label{def:spde-nuclear-ou-filtration}`: `ProbabilityTheory.dualCylinderFiltration`,
  `ProbabilityTheory.measurable_evalDual_at`, `ProbabilityTheory.stronglyMeasurable_evalDual_at`.
- `\label{thm:spde-nuclear-ou-cylinder-martingale}`:
  `ProbabilityTheory.martingale_dualCylinderFiltration_iff`,
  `ProbabilityTheory.martingale_of_forall_dualCylinder_integral_eq_zero`.
- `\label{def:spde-nuclear-ou-martingale-problem}`: `ProbabilityTheory.IsNuclearTestSemigroup`,
  `ProbabilityTheory.isNuclearTestSemigroup_zero_const_id`,
  `ProbabilityTheory.IsSymmetricNonnegBilin`, `ProbabilityTheory.isSymmetricNonnegBilin_zero`,
  `ProbabilityTheory.ouDriftMartingale`, `ProbabilityTheory.ouQuadMartingale`,
  `ProbabilityTheory.IsGeneralizedOUMartingaleLaw`.
- `\label{prop:spde-nuclear-ou-adapted-polarization}`:
  `ProbabilityTheory.isClosed_range_ofContinuous_strongDual`,
  `ProbabilityTheory.stronglyMeasurable_integral_iccExtend_evalDual`,
  `ProbabilityTheory.stronglyMeasurable_ouDriftMartingale`,
  `ProbabilityTheory.stronglyAdapted_ouDriftMartingale`,
  `ProbabilityTheory.stronglyMeasurable_ouQuadMartingale`,
  `ProbabilityTheory.stronglyAdapted_ouQuadMartingale`,
  `ProbabilityTheory.IsGeneralizedOUMartingaleLaw.evalDual_mem_range_ofContinuous`,
  `ProbabilityTheory.IsGeneralizedOUMartingaleLaw.map_eval_zero`,
  `ProbabilityTheory.IsGeneralizedOUMartingaleLaw.martingale_ouDriftMartingale`,
  `ProbabilityTheory.IsGeneralizedOUMartingaleLaw.martingale_ouQuadMartingale`,
  `ProbabilityTheory.IsGeneralizedOUMartingaleLaw.integral_eval_zero`,
  `ProbabilityTheory.IsGeneralizedOUMartingaleLaw.integral_eval_zero_sq`,
  `ProbabilityTheory.IsGeneralizedOUMartingaleLaw.integral_eval_zero_mul`.
- `\label{thm:spde-holley-stroock-ou}`:
  `ProbabilityTheory.holleyStroock_existsUnique_generalizedOUMartingaleLaw`,
  `ProbabilityTheory.holleyStroock_continuous_generalizedOUMartingaleLaw`,
  `ProbabilityTheory.holleyStroock_condExp_cexp_generalizedOUMartingaleLaw`.
- `\label{cor:spde-nuclear-ou-law-marginals}`:
  `ProbabilityTheory.existsUnique_isGeneralizedOUMartingaleLaw`,
  `ProbabilityTheory.generalizedOULaw`,
  `ProbabilityTheory.isGeneralizedOUMartingaleLaw_generalizedOULaw`,
  `ProbabilityTheory.eq_generalizedOULaw_of_isGeneralizedOUMartingaleLaw`,
  `ProbabilityTheory.IsGeneralizedOUMartingaleLaw.measure_range_ofContinuous`,
  `ProbabilityTheory.IsGeneralizedOUMartingaleLaw.condExp_cexp_eval`,
  `ProbabilityTheory.IsGeneralizedOUMartingaleLaw.map_eval_eq_gaussianReal`,
  `ProbabilityTheory.map_eval_generalizedOULaw_eq_gaussianReal`.
- `\label{thm:spde-nuclear-ou-zero-sharpness}`:
  `ProbabilityTheory.isGeneralizedOUMartingaleLaw_dirac_zero`,
  `ProbabilityTheory.existsUnique_isGeneralizedOUMartingaleLaw_zero`,
  `ProbabilityTheory.not_exists_isGeneralizedOUMartingaleLaw_of_neg`.
-/

@[expose] public section

open Filter Set MeasureTheory TopologicalSpace BoundedContinuousFunction
open scoped NNReal ENNReal Topology Uniformity

namespace ProbabilityTheory

/-! ### Part 1: Dual Cylinder Filtration and Cylinder Martingale Characterization -/

/-- The canonical dual cylinder filtration $\mathcal{F}_t = \sigma(Y_s(x) : s \le t,\; x \in N)$ on
`SkorokhodIcc T (StrongDual ℝ N)`. -/
noncomputable def dualCylinderFiltration (T : ℝ) (N : Type*) [AddCommGroup N] [Module ℝ N]
    [TopologicalSpace N] [ContinuousSMul ℝ N] :
    Filtration (Icc (0 : ℝ) T)
      (inferInstance : MeasurableSpace (SkorokhodIcc T (StrongDual ℝ N))) where
  seq t := ⨆ (s : Icc (0 : ℝ) T) (_ : s ≤ t) (x : N),
    MeasurableSpace.comap (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y s x) inferInstance
  mono' _ _ hst := biSup_mono fun _ hs ↦ hs.trans hst
  le' _ := iSup₂_le fun s _ ↦ iSup_le fun x ↦
    ((SkorokhodIcc.measurable_eval s).comp (SkorokhodIcc.measurable_evalDual x)).comap_le

lemma dualCylinderFiltration_def (T : ℝ) (N : Type*) [AddCommGroup N] [Module ℝ N]
    [TopologicalSpace N] [ContinuousSMul ℝ N] (t : Icc (0 : ℝ) T) :
    dualCylinderFiltration T N t = ⨆ (s : Icc (0 : ℝ) T) (_ : s ≤ t) (x : N),
      MeasurableSpace.comap (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y s x) inferInstance := rfl

section DualCylinderFiltration

variable {T : ℝ} {N : Type*} [AddCommGroup N] [Module ℝ N] [TopologicalSpace N]
  [ContinuousSMul ℝ N]

@[simp, grind =]
lemma dualCylinderFiltration_apply (t : Icc (0 : ℝ) T) :
    dualCylinderFiltration T N t = ⨆ (s : Icc (0 : ℝ) T) (_ : s ≤ t) (x : N),
      MeasurableSpace.comap (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y s x) inferInstance := rfl

/-- For $s \le t$ in $[0, T]$ and $x \in N$, $Y \mapsto Y_s(x)$ is measurable with respect to
`dualCylinderFiltration T N t`. -/
theorem measurable_evalDual_at {s t : Icc (0 : ℝ) T} (hst : s ≤ t) (x : N) :
    Measurable[dualCylinderFiltration T N t] (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y s x) :=
  Measurable.of_comap_le <| le_iSup₂_of_le s hst <| le_iSup (fun v : N ↦
    MeasurableSpace.comap (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y s v) inferInstance) x

/-- For $s \le t$ in $[0, T]$ and $x \in N$, $Y \mapsto Y_s(x)$ is strongly measurable with respect
to `dualCylinderFiltration T N t`. -/
theorem stronglyMeasurable_evalDual_at {s t : Icc (0 : ℝ) T} (hst : s ≤ t) (x : N) :
    StronglyMeasurable[dualCylinderFiltration T N t]
      (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y s x) :=
  (measurable_evalDual_at hst x).stronglyMeasurable

private def closedDualCylinderSets (s : Icc (0 : ℝ) T) :
    Set (Set (SkorokhodIcc T (StrongDual ℝ N))) :=
  {S | ∃ (m : ℕ) (τ : Fin m → Icc (0 : ℝ) T) (_ : ∀ i, τ i ≤ s) (v : Fin m → N)
    (F : Set (Fin m → ℝ)),
      IsClosed F ∧ S = {Y : SkorokhodIcc T (StrongDual ℝ N) | (fun i ↦ Y (τ i) (v i)) ∈ F}}

omit [ContinuousSMul ℝ N] in
private lemma isPiSystem_closedDualCylinderSets (s : Icc (0 : ℝ) T) :
    IsPiSystem (closedDualCylinderSets (N := N) s) := by
  rintro S₁ ⟨m₁, τ₁, hτ₁, v₁, F₁, hF₁, rfl⟩ S₂ ⟨m₂, τ₂, hτ₂, v₂, F₂, hF₂, rfl⟩ _
  refine ⟨m₁ + m₂, Fin.append τ₁ τ₂,
    Fin.addCases (fun i ↦ by simpa using hτ₁ i) (fun j ↦ by simpa using hτ₂ j),
    Fin.append v₁ v₂, {z : Fin (m₁ + m₂) → ℝ | (fun i ↦ z (Fin.castAdd m₂ i)) ∈ F₁ ∧
      (fun j ↦ z (Fin.natAdd m₁ j)) ∈ F₂},
    (hF₁.preimage (continuous_pi fun _ ↦ continuous_apply _)).inter
      (hF₂.preimage (continuous_pi fun _ ↦ continuous_apply _)), ?_⟩
  ext Y; simp only [mem_inter_iff, mem_ofPred_eq, Fin.append_left, Fin.append_right]

private lemma generateFrom_closedDualCylinderSets_eq (s : Icc (0 : ℝ) T) :
    MeasurableSpace.generateFrom (closedDualCylinderSets (N := N) s) =
      dualCylinderFiltration T N s := by
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) (iSup₂_le fun r hrs ↦ iSup_le fun x ↦ ?_)
  · rintro _ ⟨m, τ, hτ, v, F, hF, rfl⟩
    exact (@Measurable.of_eval _ (Fin m) (fun _ ↦ ℝ) (dualCylinderFiltration T N s) _ _
      fun i ↦ measurable_evalDual_at (hτ i) (v i)) hF.measurableSet
  · rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_isClosed,
      MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨K, hK, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom ⟨1, fun _ ↦ r, fun _ ↦ hrs, fun _ ↦ x,
      {z : Fin 1 → ℝ | z 0 ∈ K}, hK.preimage (continuous_apply 0), by ext Y; simp⟩

private lemma setIntegral_closedDualCylinder_eq_zero
    {μ : Measure (SkorokhodIcc T (StrongDual ℝ N))}
    {g : SkorokhodIcc T (StrongDual ℝ N) → ℝ} (hg : Integrable g μ) {s : Icc (0 : ℝ) T}
    (horth : ∀ (m : ℕ) (τ : Fin m → Icc (0 : ℝ) T), (∀ i, τ i ≤ s) →
      ∀ (v : Fin m → N) (Ψ : (Fin m → ℝ) →ᵇ ℝ), ∫ Y, Ψ (fun i ↦ Y (τ i) (v i)) * g Y ∂μ = 0)
    {S : Set (SkorokhodIcc T (StrongDual ℝ N))} (hS : S ∈ closedDualCylinderSets (N := N) s) :
    ∫ Y in S, g Y ∂μ = 0 := by
  rcases hS with ⟨m, τ, hτ, v, F, hF, rfl⟩
  let proj : SkorokhodIcc T (StrongDual ℝ N) → (Fin m → ℝ) := fun Y i ↦ Y (τ i) (v i)
  have hproj : Measurable proj := Measurable.of_eval fun i ↦
    (SkorokhodIcc.measurable_eval (τ i)).comp (SkorokhodIcc.measurable_evalDual (v i))
  change ∫ Y in proj ⁻¹' F, g Y ∂μ = 0
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · simp
  · let rawFn : ℕ → (Fin m → ℝ) → ℝ := fun k z ↦ max 0 (1 - ((k : ℝ) + 1) * Metric.infDist z F)
    have hraw_nn : ∀ k z, 0 ≤ rawFn k z := fun _ _ ↦ le_max_left _ _
    have hraw_le : ∀ k z, rawFn k z ≤ 1 := fun k z ↦
      max_le zero_le_one (sub_le_self 1 (mul_nonneg (by positivity) Metric.infDist_nonneg))
    let ψ : ℕ → (Fin m → ℝ) →ᵇ ℝ := fun k ↦ BoundedContinuousFunction.mkOfBound
      ⟨rawFn k, continuous_const.max
        (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt F)))⟩ 1
      (fun x y ↦ abs_sub_le_iff.mpr
        ⟨by simp only [ContinuousMap.coe_mk]; linarith [hraw_le k x, hraw_nn k y],
          by simp only [ContinuousMap.coe_mk]; linarith [hraw_le k y, hraw_nn k x]⟩)
    have hpt : ∀ Y, Tendsto (fun k ↦ ψ k (proj Y) * g Y) atTop
        (𝓝 ((proj ⁻¹' F).indicator g Y)) := fun Y ↦ by
      by_cases hY : proj Y ∈ F
      · have heq : (fun k ↦ ψ k (proj Y) * g Y) = fun _ ↦ g Y := by
          ext k; change rawFn k (proj Y) * g Y = g Y; simp [rawFn, Metric.infDist_zero_of_mem hY]
        rw [heq, indicator_of_mem (show Y ∈ proj ⁻¹' F from hY)]; exact tendsto_const_nhds
      · have hd_pos : 0 < Metric.infDist (proj Y) F := (hF.notMem_iff_infDist_pos hFne).mp hY
        rw [indicator_of_notMem (show Y ∉ proj ⁻¹' F from hY)]
        obtain ⟨K, hK⟩ := exists_nat_gt (1 / Metric.infDist (proj Y) F)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop K] with k hk
        have h1 : 1 < (K : ℝ) * Metric.infDist (proj Y) F := (div_lt_iff₀ hd_pos).mp hK
        have h2 : (K : ℝ) * Metric.infDist (proj Y) F ≤
            ((k : ℝ) + 1) * Metric.infDist (proj Y) F := by
          gcongr; exact (Nat.cast_le.mpr hk).trans (by linarith)
        change 0 = max 0 (1 - ((k : ℝ) + 1) * Metric.infDist (proj Y) F) * g Y
        rw [max_eq_left (by linarith), zero_mul]
    have hmeas : ∀ k, AEStronglyMeasurable (fun Y ↦ ψ k (proj Y) * g Y) μ := fun k ↦
      (((ψ k).continuous.measurable.comp hproj).aestronglyMeasurable).mul hg.aestronglyMeasurable
    have hbound : ∀ k, ∀ᵐ Y ∂μ, ‖ψ k (proj Y) * g Y‖ ≤ ‖g Y‖ := fun k ↦
      Eventually.of_forall fun Y ↦ by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (hraw_le k (proj Y))
    have hlim := tendsto_integral_of_dominated_convergence (fun Y ↦ ‖g Y‖) hmeas hg.norm hbound
      (Eventually.of_forall hpt)
    rw [show (fun k ↦ ∫ Y, ψ k (proj Y) * g Y ∂μ) = fun _ ↦ 0 from
      funext fun k ↦ horth m τ hτ v (ψ k), integral_indicator (hproj hF.measurableSet)] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- **Cylinder characterization of martingales for `dualCylinderFiltration`**: under a finite
measure $\mu$, a process $Z$ on `SkorokhodIcc T (StrongDual ℝ N)` is a
`dualCylinderFiltration T N`-martingale if and only if $Z$ is strongly adapted, integrable at every
time, and orthogonal to all bounded continuous finite-dimensional dual cylinder functions supported
on $[0, s]$. -/
theorem martingale_dualCylinderFiltration_iff
    {μ : Measure (SkorokhodIcc T (StrongDual ℝ N))} [IsFiniteMeasure μ]
    {Z : Icc (0 : ℝ) T → SkorokhodIcc T (StrongDual ℝ N) → ℝ} :
    Martingale Z (dualCylinderFiltration T N) μ ↔
      StronglyAdapted (dualCylinderFiltration T N) Z ∧ (∀ t, Integrable (Z t) μ) ∧
      ∀ (s t : Icc (0 : ℝ) T), s ≤ t →
        ∀ (m : ℕ) (τ : Fin m → Icc (0 : ℝ) T), (∀ i, τ i ≤ s) →
          ∀ (v : Fin m → N) (Ψ : (Fin m → ℝ) →ᵇ ℝ),
            ∫ Y, Ψ (fun i ↦ Y (τ i) (v i)) * (Z t Y - Z s Y) ∂μ = 0 := by
  refine ⟨fun hZ ↦ ⟨hZ.stronglyAdapted, fun t ↦ hZ.integrable t, ?_⟩, ?_⟩
  · intro s t hst m τ hτ v Ψ
    let Φ : SkorokhodIcc T (StrongDual ℝ N) → ℝ := fun Y ↦ Ψ (fun i ↦ Y (τ i) (v i))
    have hΦ_meas : StronglyMeasurable[dualCylinderFiltration T N s] Φ :=
      Ψ.continuous.comp_stronglyMeasurable <| Measurable.stronglyMeasurable <|
        @Measurable.of_eval _ (Fin m) (fun _ ↦ ℝ) (dualCylinderFiltration T N s) _ _
          fun i ↦ measurable_evalDual_at (hτ i) (v i)
    have hΦ_ae : AEStronglyMeasurable Φ μ :=
      (hΦ_meas.mono ((dualCylinderFiltration T N).le s)).aestronglyMeasurable
    have hΦ_bdd : ∀ᵐ Y ∂μ, ‖Φ Y‖ ≤ ‖Ψ‖ := Eventually.of_forall fun _ ↦ Ψ.norm_coe_le_norm _
    have hint_t : Integrable (fun Y ↦ Φ Y * Z t Y) μ := (hZ.integrable t).bdd_mul hΦ_ae hΦ_bdd
    have hint_s : Integrable (fun Y ↦ Φ Y * Z s Y) μ := (hZ.integrable s).bdd_mul hΦ_ae hΦ_bdd
    rw [show (fun Y ↦ Φ Y * (Z t Y - Z s Y)) = fun Y ↦ Φ Y * Z t Y - Φ Y * Z s Y by ext Y; ring,
      integral_sub hint_t hint_s, sub_eq_zero,
      ← integral_condExp ((dualCylinderFiltration T N).le s) (f := fun Y ↦ Φ Y * Z t Y)]
    refine integral_congr_ae ?_
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hΦ_meas hint_t (hZ.integrable t),
      hZ.condExp_ae_eq hst] with Y h1 h2
    exact h1.trans (by dsimp only [Pi.mul_apply]; rw [h2])
  · rintro ⟨hAdapt, hInt, horth⟩
    refine ⟨hAdapt, fun s t hst ↦ ?_⟩
    let g : SkorokhodIcc T (StrongDual ℝ N) → ℝ := fun Y ↦ Z t Y - Z s Y
    have hg : Integrable g μ := (hInt t).sub (hInt s)
    have huniv : ∫ Y, g Y ∂μ = 0 := by
      simpa [g] using horth s t hst 0 Fin.elim0 (fun i ↦ i.elim0) Fin.elim0
        (BoundedContinuousFunction.const (Fin 0 → ℝ) (1 : ℝ))
    have hset_zero : ∀ E : Set (SkorokhodIcc T (StrongDual ℝ N)),
        MeasurableSet[dualCylinderFiltration T N s] E → ∫ Y in E, g Y ∂μ = 0 := fun E hE ↦
      MeasurableSpace.induction_on_inter (C := fun A _ ↦ ∫ Y in A, g Y ∂μ = 0)
        (generateFrom_closedDualCylinderSets_eq (T := T) (N := N) s).symm
        (isPiSystem_closedDualCylinderSets s) (by simp)
        (fun _ hA ↦ setIntegral_closedDualCylinder_eq_zero hg (horth s t hst) hA)
        (fun A hA hA0 ↦ by
          linarith [integral_add_compl ((dualCylinderFiltration T N).le s A hA) hg])
        (fun f hdisj hf hf0 ↦ by
          rw [integral_iUnion (fun n ↦ (dualCylinderFiltration T N).le s (f n) (hf n))
            hdisj hg.integrableOn]; simp [hf0]) E hE
    refine (ae_eq_condExp_of_forall_setIntegral_eq ((dualCylinderFiltration T N).le s)
      (hInt t) (fun _ _ _ ↦ (hInt s).integrableOn) (fun E hE _ ↦ ?_)
      (hAdapt s).aestronglyMeasurable).symm
    have h0 := hset_zero E hE; dsimp only [g] at h0
    rwa [integral_sub (hInt t).integrableOn (hInt s).integrableOn, sub_eq_zero, eq_comm] at h0

/-- Sufficient condition for `Martingale Z (dualCylinderFiltration T N) μ` stated directly with
bare continuous uniformly bounded cylinder functions $\Psi : (\mathrm{Fin}\,m \to \mathbb{R}) \to
\mathbb{R}$. -/
theorem martingale_of_forall_dualCylinder_integral_eq_zero
    {μ : Measure (SkorokhodIcc T (StrongDual ℝ N))} [IsFiniteMeasure μ]
    {Z : Icc (0 : ℝ) T → SkorokhodIcc T (StrongDual ℝ N) → ℝ}
    (hAdapt : StronglyAdapted (dualCylinderFiltration T N) Z) (hInt : ∀ t, Integrable (Z t) μ)
    (horth : ∀ (s t : Icc (0 : ℝ) T), s ≤ t →
      ∀ (m : ℕ) (τ : Fin m → Icc (0 : ℝ) T), (∀ i, τ i ≤ s) →
        ∀ (v : Fin m → N) (Ψ : (Fin m → ℝ) → ℝ), Continuous Ψ → (∃ C : ℝ, ∀ z, |Ψ z| ≤ C) →
          ∫ Y, Ψ (fun i ↦ Y (τ i) (v i)) * (Z t Y - Z s Y) ∂μ = 0) :
    Martingale Z (dualCylinderFiltration T N) μ :=
  martingale_dualCylinderFiltration_iff.mpr ⟨hAdapt, hInt, fun s t hst m τ hτ v Ψ ↦
    horth s t hst m τ hτ v Ψ Ψ.continuous ⟨‖Ψ‖, fun z ↦ Ψ.norm_coe_le_norm z⟩⟩

end DualCylinderFiltration

/-! ### Part 2: Test Semigroups, Martingale Functionals, and Adaptedness -/

section AlgebraicDefs

variable {N : Type*} [AddCommGroup N] [Module ℝ N] [TopologicalSpace N]

/-- A strongly continuous operator semigroup $(S_t)_{t \ge 0}$ on $N$ with continuous linear
generator $A : N \to_L N$ satisfying $S_0 = \mathrm{id}_N$, $S_{s + t} = S_s \circ S_t$, continuity
of $t \mapsto S_t x$ on $[0, \infty)$, commutation $S_t(A x) = A(S_t x)$, and the weak Duhamel
identity $\varphi(S_t x) - \varphi(x) = \int_0^t \varphi(S_r(A x))\,\mathrm{d}r$ for all
$\varphi \in N'$. -/
def IsNuclearTestSemigroup (A : N →L[ℝ] N) (S : ℝ → N →L[ℝ] N) : Prop :=
  S 0 = ContinuousLinearMap.id ℝ N ∧
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = (S s).comp (S t)) ∧
    (∀ x : N, ContinuousOn (fun t : ℝ ↦ S t x) (Ici 0)) ∧
    (∀ (x : N) (t : ℝ), 0 ≤ t → S t (A x) = A (S t x)) ∧
    (∀ (x : N) (φ : StrongDual ℝ N) (t : ℝ), 0 ≤ t →
      φ (S t x) - φ x = ∫ r in (0 : ℝ)..t, φ (S r (A x)))

lemma isNuclearTestSemigroup_def (A : N →L[ℝ] N) (S : ℝ → N →L[ℝ] N) :
    IsNuclearTestSemigroup A S = (S 0 = ContinuousLinearMap.id ℝ N ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = (S s).comp (S t)) ∧
      (∀ x : N, ContinuousOn (fun t : ℝ ↦ S t x) (Ici 0)) ∧
      (∀ (x : N) (t : ℝ), 0 ≤ t → S t (A x) = A (S t x)) ∧
      (∀ (x : N) (φ : StrongDual ℝ N) (t : ℝ), 0 ≤ t →
        φ (S t x) - φ x = ∫ r in (0 : ℝ)..t, φ (S r (A x)))) := rfl

@[simp, grind =]
lemma isNuclearTestSemigroup_iff {A : N →L[ℝ] N} {S : ℝ → N →L[ℝ] N} :
    IsNuclearTestSemigroup A S ↔ S 0 = ContinuousLinearMap.id ℝ N ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = (S s).comp (S t)) ∧
      (∀ x : N, ContinuousOn (fun t : ℝ ↦ S t x) (Ici 0)) ∧
      (∀ (x : N) (t : ℝ), 0 ≤ t → S t (A x) = A (S t x)) ∧
      (∀ (x : N) (φ : StrongDual ℝ N) (t : ℝ), 0 ≤ t →
        φ (S t x) - φ x = ∫ r in (0 : ℝ)..t, φ (S r (A x))) := Iff.rfl

/-- The constant identity semigroup $S_t = \mathrm{id}_N$ is a nuclear test semigroup with
$A = 0$. -/
theorem isNuclearTestSemigroup_zero_const_id :
    IsNuclearTestSemigroup (0 : N →L[ℝ] N) (fun _ : ℝ ↦ ContinuousLinearMap.id ℝ N) :=
  ⟨rfl, fun _ _ _ _ ↦ rfl, fun _ ↦ continuousOn_const, fun _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩

/-- A continuous bilinear form $Q : N \to_L N \to_L \mathbb{R}$ is symmetric and nonnegative
definite (`IsSymmetricNonnegBilin Q`) if $Q(x, y) = Q(y, x)$ and $0 \le Q(x, x)$ for all
$x, y \in N$. -/
def IsSymmetricNonnegBilin (Q : N →L[ℝ] N →L[ℝ] ℝ) : Prop :=
  (∀ x y : N, Q x y = Q y x) ∧ ∀ x : N, 0 ≤ Q x x

lemma isSymmetricNonnegBilin_def (Q : N →L[ℝ] N →L[ℝ] ℝ) :
    IsSymmetricNonnegBilin Q = ((∀ x y : N, Q x y = Q y x) ∧ ∀ x : N, 0 ≤ Q x x) := rfl

@[simp, grind =]
lemma isSymmetricNonnegBilin_iff {Q : N →L[ℝ] N →L[ℝ] ℝ} :
    IsSymmetricNonnegBilin Q ↔ (∀ x y : N, Q x y = Q y x) ∧ ∀ x : N, 0 ≤ Q x x := Iff.rfl

lemma IsSymmetricNonnegBilin.symm {Q : N →L[ℝ] N →L[ℝ] ℝ} (hQ : IsSymmetricNonnegBilin Q)
    (x y : N) : Q x y = Q y x := hQ.1 x y

lemma IsSymmetricNonnegBilin.apply_self_nonneg {Q : N →L[ℝ] N →L[ℝ] ℝ}
    (hQ : IsSymmetricNonnegBilin Q) (x : N) : 0 ≤ Q x x := hQ.2 x

/-- The zero continuous bilinear form is symmetric and nonnegative definite. -/
theorem isSymmetricNonnegBilin_zero : IsSymmetricNonnegBilin (0 : N →L[ℝ] N →L[ℝ] ℝ) :=
  ⟨fun _ _ ↦ rfl, fun _ ↦ le_rfl⟩

/-- The linear Ornstein–Uhlenbeck drift martingale functional
$M_t(x)(Y) = Y_t(x) - Y_0(x) - \int_0^t Y_s(A x)\,\mathrm{d}s$ on
`SkorokhodIcc T (StrongDual ℝ N)`. -/
noncomputable def ouDriftMartingale {T : ℝ} (A : N →L[ℝ] N) (x : N) (t : Icc (0 : ℝ) T)
    (Y : SkorokhodIcc T (StrongDual ℝ N)) : ℝ :=
  Y t x - Y ⟨0, le_rfl, t.2.1.trans t.2.2⟩ x -
    ∫ s in (0 : ℝ)..(t : ℝ), IccExtend (t.2.1.trans t.2.2) (fun r ↦ Y r (A x)) s

lemma ouDriftMartingale_def {T : ℝ} (A : N →L[ℝ] N) (x : N) (t : Icc (0 : ℝ) T)
    (Y : SkorokhodIcc T (StrongDual ℝ N)) :
    ouDriftMartingale A x t Y = Y t x - Y ⟨0, le_rfl, t.2.1.trans t.2.2⟩ x -
      ∫ s in (0 : ℝ)..(t : ℝ), IccExtend (t.2.1.trans t.2.2) (fun r ↦ Y r (A x)) s := rfl

@[simp, grind =]
lemma ouDriftMartingale_zero_time {T : ℝ} (hz : (0 : ℝ) ∈ Icc (0 : ℝ) T) (A : N →L[ℝ] N) (x : N)
    (Y : SkorokhodIcc T (StrongDual ℝ N)) :
    ouDriftMartingale A x ⟨0, hz⟩ Y = 0 := by simp [ouDriftMartingale]

@[simp, grind =]
lemma ouDriftMartingale_zero_gen {T : ℝ} (x : N) (t : Icc (0 : ℝ) T)
    (Y : SkorokhodIcc T (StrongDual ℝ N)) :
    ouDriftMartingale (0 : N →L[ℝ] N) x t Y = Y t x - Y ⟨0, le_rfl, t.2.1.trans t.2.2⟩ x := by
  simp [ouDriftMartingale, IccExtend_apply]

@[simp, grind =]
lemma ouDriftMartingale_zero_path {T : ℝ} (A : N →L[ℝ] N) (x : N) (t : Icc (0 : ℝ) T) :
    ouDriftMartingale A x t (0 : SkorokhodIcc T (StrongDual ℝ N)) = 0 := by
  simp [ouDriftMartingale, IccExtend_apply]

/-- The compensated quadratic Ornstein–Uhlenbeck martingale functional
$N_t(x)(Y) = M_t(x)(Y)^2 - t\,B(x, x)$ on `SkorokhodIcc T (StrongDual ℝ N)`. -/
noncomputable def ouQuadMartingale {T : ℝ} (A : N →L[ℝ] N) (B : N →L[ℝ] N →L[ℝ] ℝ) (x : N)
    (t : Icc (0 : ℝ) T) (Y : SkorokhodIcc T (StrongDual ℝ N)) : ℝ :=
  ouDriftMartingale A x t Y ^ 2 - (t : ℝ) * B x x

lemma ouQuadMartingale_def {T : ℝ} (A : N →L[ℝ] N) (B : N →L[ℝ] N →L[ℝ] ℝ) (x : N)
    (t : Icc (0 : ℝ) T) (Y : SkorokhodIcc T (StrongDual ℝ N)) :
    ouQuadMartingale A B x t Y = ouDriftMartingale A x t Y ^ 2 - (t : ℝ) * B x x := rfl

@[simp, grind =]
lemma ouQuadMartingale_zero_time {T : ℝ} (hz : (0 : ℝ) ∈ Icc (0 : ℝ) T) (A : N →L[ℝ] N)
    (B : N →L[ℝ] N →L[ℝ] ℝ) (x : N) (Y : SkorokhodIcc T (StrongDual ℝ N)) :
    ouQuadMartingale A B x ⟨0, hz⟩ Y = 0 := by simp [ouQuadMartingale]

@[simp, grind =]
lemma ouQuadMartingale_zero_noise {T : ℝ} (A : N →L[ℝ] N) (x : N) (t : Icc (0 : ℝ) T)
    (Y : SkorokhodIcc T (StrongDual ℝ N)) :
    ouQuadMartingale A (0 : N →L[ℝ] N →L[ℝ] ℝ) x t Y = ouDriftMartingale A x t Y ^ 2 := by
  simp [ouQuadMartingale]

@[simp, grind =]
lemma ouQuadMartingale_zero_path {T : ℝ} (A : N →L[ℝ] N) (B : N →L[ℝ] N →L[ℝ] ℝ) (x : N)
    (t : Icc (0 : ℝ) T) :
    ouQuadMartingale A B x t (0 : SkorokhodIcc T (StrongDual ℝ N)) = -(t : ℝ) * B x x := by
  simp [ouQuadMartingale]

end AlgebraicDefs

private lemma isClosed_range_ofContinuous_aux {T : ℝ} {E : Type*} [UniformSpace E] :
    IsClosed (range (SkorokhodIcc.ofContinuous : C(Icc (0 : ℝ) T, E) → SkorokhodIcc T E)) := by
  rw [← closure_subset_iff_isClosed]; intro y hy
  suffices hcont : Continuous ⇑y from ⟨⟨y, hcont⟩, rfl⟩
  rw [continuous_iff_continuousAt]; intro t₀
  rw [ContinuousAt]; conv_rhs => rw [nhds_eq_comap_uniformity]
  rw [tendsto_comap_iff]; intro U hU
  rcases comp_symm_of_uniformity hU with ⟨V₁, hV₁, _, hV₁U⟩
  rcases comp_symm_of_uniformity hV₁ with ⟨V, hV, hVsymm, hVV₁⟩
  rcases (mem_closure_iff_nhds_basis (SkorokhodIcc.nhds_hasBasis y)).mp hy (1, V)
    ⟨zero_lt_one, hV⟩ with ⟨_, ⟨f, rfl⟩, γ, -, hγV⟩
  rw [mem_map]
  filter_upwards [(f.continuous.comp γ.symm.continuous).continuousAt
    (mem_nhds_left (f (γ.symm t₀)) hV)] with t ht
  exact hV₁U ⟨f (γ.symm t), hVV₁ ⟨f (γ.symm t₀),
    by simpa [γ.apply_symm_apply] using hγV (γ.symm t₀), ht⟩,
    hVV₁ ⟨f (γ.symm t), refl_mem_uniformity hV,
      hVsymm (by simpa [γ.apply_symm_apply] using hγV (γ.symm t))⟩⟩

/-- The canonical image of $C([0, T], N')$ in `SkorokhodIcc T (StrongDual ℝ N)` is closed in the
Skorokhod $J_1$ topology. -/
theorem isClosed_range_ofContinuous_strongDual (T : ℝ) (N : Type*) [AddCommGroup N] [Module ℝ N]
    [TopologicalSpace N] :
    IsClosed (range (SkorokhodIcc.ofContinuous :
      C(Icc (0 : ℝ) T, StrongDual ℝ N) → SkorokhodIcc T (StrongDual ℝ N))) :=
  isClosed_range_ofContinuous_aux

/-! #### Right-endpoint Riemann-sum approximation and adaptedness of càdlàg time integrals -/

section CadlagRiemannAdapted

private noncomputable def rightGridPt {T : ℝ} (t : Icc (0 : ℝ) T) (n : ℕ) (j : Fin (n + 1)) :
    Icc (0 : ℝ) T :=
  ⟨(((j : ℕ) : ℝ) + 1) * (t : ℝ) / ((n : ℝ) + 1),
    div_nonneg (mul_nonneg (by positivity) t.2.1) (by positivity),
    (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr <| by
      have hj_le : (((j : ℕ) : ℝ) + 1) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_of_lt j.2
      exact (mul_le_mul_of_nonneg_right hj_le t.2.1).trans
        ((mul_le_mul_of_nonneg_left t.2.2 (by positivity)).trans_eq (mul_comm _ _))⟩

private lemma rightGridPt_le {T : ℝ} (t : Icc (0 : ℝ) T) (n : ℕ) (j : Fin (n + 1)) :
    rightGridPt t n j ≤ t := by
  change (((j : ℕ) : ℝ) + 1) * (t : ℝ) / ((n : ℝ) + 1) ≤ (t : ℝ)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hj_le : (((j : ℕ) : ℝ) + 1) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_of_lt j.2
  exact (mul_le_mul_of_nonneg_right hj_le t.2.1).trans_eq (mul_comm _ _)

private lemma tendsto_rightRiemannSum_iccExtend_of_isCadlag {T : ℝ} {g : Icc (0 : ℝ) T → ℝ}
    (hg : IsCadlag g) (t : Icc (0 : ℝ) T) :
    Tendsto
      (fun n : ℕ ↦ ((t : ℝ) / ((n : ℝ) + 1)) * ∑ j : Fin (n + 1), g (rightGridPt t n j))
      atTop (𝓝 (∫ s in (0 : ℝ)..(t : ℝ), IccExtend (t.2.1.trans t.2.2) g s)) := by
  have hT0 : 0 ≤ T := t.2.1.trans t.2.2
  rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos
  · simp [show (t : ℝ) = 0 from ht0.symm]
  · obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ u : Icc (0 : ℝ) T, ‖g u‖ ≤ B := by
      rcases (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
        (isBounded_image_of_isCadlag_of_isCompact hg isCompact_univ) with ⟨B, hB⟩
      exact ⟨B, fun u ↦ by simpa [Real.norm_eq_abs, Real.dist_eq] using hB ⟨u, mem_univ u, rfl⟩⟩
    let cell : ∀ n : ℕ, Fin (n + 1) → Set ℝ := fun n j ↦
      Ico (((j : ℕ) : ℝ) * (t : ℝ) / ((n : ℝ) + 1))
        ((((j : ℕ) : ℝ) + 1) * (t : ℝ) / ((n : ℝ) + 1))
    let stepFn : ℕ → ℝ → ℝ := fun n s ↦
      ∑ j : Fin (n + 1), (cell n j).indicator (fun _ ↦ g (rightGridPt t n j)) s
    have hcell_sub : ∀ n (j : Fin (n + 1)), cell n j ⊆ Ico (0 : ℝ) (t : ℝ) := fun n j s hs ↦
      ⟨(div_nonneg (mul_nonneg (Nat.cast_nonneg _) ht_pos.le) (by positivity)).trans hs.1,
        hs.2.trans_le (rightGridPt_le t n j)⟩
    have hcell_disj : ∀ n {i j : Fin (n + 1)}, i ≠ j → Disjoint (cell n i) (cell n j) := by
      intro n i j hij
      wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
      · exact (this hij.symm (Nat.lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hij.symm))).symm
      refine Set.disjoint_left.mpr fun s hsi hsj ↦ not_lt_of_ge (le_trans ?_ hsj.1) hsi.2
      have hij_le : (((i : ℕ) : ℝ) + 1) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hij_le ht_pos.le) (by positivity)
    have hstep_val : ∀ n {s : ℝ}, s ∈ Ico (0 : ℝ) (t : ℝ) →
        ∃ j : Fin (n + 1), s ∈ cell n j ∧ stepFn n s = g (rightGridPt t n j) := fun n {s} hs ↦ by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      let q : ℝ := ((n : ℝ) + 1) * s / (t : ℝ)
      have hq0 : 0 ≤ q := div_nonneg (mul_nonneg hn1.le hs.1) ht_pos.le
      have hq_lt : q < (n : ℝ) + 1 := (div_lt_iff₀ ht_pos).mpr (mul_lt_mul_of_pos_left hs.2 hn1)
      have hfl_lt : ⌊q⌋₊ < n + 1 := by
        by_contra hge
        have h1 : (n : ℝ) + 1 ≤ (⌊q⌋₊ : ℝ) := by exact_mod_cast not_lt.mp hge
        exact not_lt_of_ge (h1.trans (Nat.floor_le hq0)) hq_lt
      let j : Fin (n + 1) := ⟨⌊q⌋₊, hfl_lt⟩
      have hmem : s ∈ cell n j := by
        refine ⟨(div_le_iff₀ hn1).mpr ?_, (lt_div_iff₀ hn1).mpr ?_⟩
        · have h1 := (le_div_iff₀ ht_pos).mp (Nat.floor_le hq0); dsimp [j] at *; linarith
        · have h1 := (div_lt_iff₀ ht_pos).mp (Nat.lt_floor_add_one q); dsimp [j] at *; linarith
      refine ⟨j, hmem, ?_⟩
      dsimp only [stepFn]
      rw [Finset.sum_eq_single j (fun i _ hij ↦
        indicator_of_notMem (Set.disjoint_left.mp (hcell_disj n hij.symm) hmem) _)
        (fun hj ↦ (hj (Finset.mem_univ j)).elim), indicator_of_mem hmem]
    have hpt : ∀ s ∈ Ico (0 : ℝ) (t : ℝ),
        Tendsto (fun n ↦ stepFn n s) atTop (𝓝 (IccExtend hT0 g s)) := fun s hs ↦ by
      have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans t.2.2⟩
      rw [IccExtend_of_mem hT0 g hsIcc]
      choose j hj_mem hj_eq using fun n ↦ hstep_val n hs
      simp_rw [hj_eq]
      refine (hg.isRightContinuous ⟨s, hsIcc⟩).tendsto.comp <|
        tendsto_nhdsWithin_iff.mpr
          ⟨tendsto_subtype_rng.mpr (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_),
            Eventually.of_forall fun n ↦ (hj_mem n).2⟩
      obtain ⟨M, hM⟩ := exists_nat_gt ((t : ℝ) / ε)
      refine ⟨M, fun n hn ↦ ?_⟩
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hle : (rightGridPt t n (j n) : ℝ) - s ≤ (t : ℝ) / ((n : ℝ) + 1) := by
        have h1 : (((j n : ℕ) : ℝ) * (t : ℝ) / ((n : ℝ) + 1)) ≤ s := (hj_mem n).1
        change (((j n : ℕ) : ℝ) + 1) * (t : ℝ) / ((n : ℝ) + 1) - s ≤ (t : ℝ) / ((n : ℝ) + 1)
        have hsplit : (((j n : ℕ) : ℝ) + 1) * (t : ℝ) / ((n : ℝ) + 1) =
            ((j n : ℕ) : ℝ) * (t : ℝ) / ((n : ℝ) + 1) + (t : ℝ) / ((n : ℝ) + 1) := by ring
        linarith
      have hgt : s < (rightGridPt t n (j n) : ℝ) := (hj_mem n).2
      change |(rightGridPt t n (j n) : ℝ) - s| < ε
      rw [abs_of_pos (sub_pos.mpr hgt)]
      refine hle.trans_lt ((div_lt_iff₀ hn1).mpr ?_)
      have hM' : (t : ℝ) < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
      have hMn : (M : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hn
      nlinarith
    have hstep_meas :
        ∀ n, AEStronglyMeasurable (stepFn n) (volume.restrict (Ico (0 : ℝ) (t : ℝ))) :=
      fun n ↦ (Finset.measurable_sum Finset.univ fun _ _ ↦
        measurable_const.indicator measurableSet_Ico).aestronglyMeasurable
    have hstep_bdd : ∀ n, ∀ᵐ s ∂volume.restrict (Ico (0 : ℝ) (t : ℝ)), ‖stepFn n s‖ ≤ B :=
      fun n ↦ (ae_restrict_mem measurableSet_Ico).mono fun s hs ↦ by
        rcases hstep_val n hs with ⟨j, -, hj⟩; rw [hj]; exact hB (rightGridPt t n j)
    have hdct := tendsto_integral_of_dominated_convergence (fun _ ↦ B) hstep_meas
      (integrableOn_const (by simp)) hstep_bdd ((ae_restrict_mem measurableSet_Ico).mono hpt)
    have hstep_int : ∀ n : ℕ, ∫ s in Ico (0 : ℝ) (t : ℝ), stepFn n s =
        ((t : ℝ) / ((n : ℝ) + 1)) * ∑ j : Fin (n + 1), g (rightGridPt t n j) := fun n ↦ by
      dsimp only [stepFn]
      rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
        (integrableOn_const (by simp)).indicator measurableSet_Ico, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
        Set.inter_eq_self_of_subset_left (hcell_sub n j), setIntegral_const, Measure.real_def,
        Real.volume_Ico]
      have hlen : (((j : ℕ) : ℝ) + 1) * (t : ℝ) / ((n : ℝ) + 1) -
          ((j : ℕ) : ℝ) * (t : ℝ) / ((n : ℝ) + 1) = (t : ℝ) / ((n : ℝ) + 1) := by ring
      rw [hlen, ENNReal.toReal_ofReal (div_nonneg ht_pos.le (by positivity)), smul_eq_mul]
    simp_rw [hstep_int] at hdct
    rwa [intervalIntegral.integral_of_le ht_pos.le, integral_Ioc_eq_integral_Ioo,
      ← integral_Ico_eq_integral_Ioo]

variable {T : ℝ} {N : Type*} [AddCommGroup N] [Module ℝ N] [TopologicalSpace N]
  [ContinuousSMul ℝ N]

/-- For every $t \in [0, T]$ and $v \in N$, $Y \mapsto \int_0^t Y_s(v)\,\mathrm{d}s$ on
`SkorokhodIcc T (StrongDual ℝ N)` is strongly measurable with respect to
`dualCylinderFiltration T N t`. -/
theorem stronglyMeasurable_integral_iccExtend_evalDual (v : N) (t : Icc (0 : ℝ) T) :
    StronglyMeasurable[dualCylinderFiltration T N t]
      (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦
        ∫ s in (0 : ℝ)..(t : ℝ), IccExtend (t.2.1.trans t.2.2) (fun r ↦ Y r v) s) :=
  stronglyMeasurable_of_tendsto atTop
    (f := fun (n : ℕ) (Y : SkorokhodIcc T (StrongDual ℝ N)) ↦
      ((t : ℝ) / ((n : ℝ) + 1)) * ∑ j : Fin (n + 1), Y (rightGridPt t n j) v)
    (fun n ↦ (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      stronglyMeasurable_evalDual_at (rightGridPt_le t n j) v).const_mul _)
    (tendsto_pi_nhds.mpr fun Y ↦
      tendsto_rightRiemannSum_iccExtend_of_isCadlag (SkorokhodIcc.evalDual v Y).isCadlag t)

/-- For every $x \in N$ and $t \in [0, T]$, `ouDriftMartingale A x t` is strongly measurable with
respect to `dualCylinderFiltration T N t`. -/
theorem stronglyMeasurable_ouDriftMartingale (A : N →L[ℝ] N) (x : N) (t : Icc (0 : ℝ) T) :
    StronglyMeasurable[dualCylinderFiltration T N t] (ouDriftMartingale A x t) :=
  ((stronglyMeasurable_evalDual_at le_rfl x).sub
    (stronglyMeasurable_evalDual_at
      (show (⟨0, le_rfl, t.2.1.trans t.2.2⟩ : Icc 0 T) ≤ t from t.2.1) x)).sub
    (stronglyMeasurable_integral_iccExtend_evalDual (A x) t)

/-- The Ornstein–Uhlenbeck drift functional `ouDriftMartingale A x` is strongly adapted to
`dualCylinderFiltration T N`. -/
theorem stronglyAdapted_ouDriftMartingale (A : N →L[ℝ] N) (x : N) :
    StronglyAdapted (dualCylinderFiltration T N) (ouDriftMartingale A x) :=
  stronglyMeasurable_ouDriftMartingale A x

/-- For every $x \in N$ and $t \in [0, T]$, `ouQuadMartingale A B x t` is strongly measurable with
respect to `dualCylinderFiltration T N t`. -/
theorem stronglyMeasurable_ouQuadMartingale (A : N →L[ℝ] N) (B : N →L[ℝ] N →L[ℝ] ℝ) (x : N)
    (t : Icc (0 : ℝ) T) :
    StronglyMeasurable[dualCylinderFiltration T N t] (ouQuadMartingale A B x t) :=
  ((stronglyMeasurable_ouDriftMartingale A x t).pow 2).sub stronglyMeasurable_const

/-- The Ornstein–Uhlenbeck compensated quadratic functional `ouQuadMartingale A B x` is strongly
adapted to `dualCylinderFiltration T N`. -/
theorem stronglyAdapted_ouQuadMartingale (A : N →L[ℝ] N) (B : N →L[ℝ] N →L[ℝ] ℝ) (x : N) :
    StronglyAdapted (dualCylinderFiltration T N) (ouQuadMartingale A B x) :=
  stronglyMeasurable_ouQuadMartingale A B x

end CadlagRiemannAdapted

/-! ### Part 3: Generalized OU Martingale Laws and Initial Covariance Polarization -/

section MartingaleLaw

variable {N : Type*} [AddCommGroup N] [Module ℝ N] [TopologicalSpace N] [ContinuousSMul ℝ N]

/-- A Borel probability measure $\nu$ on $D([0, T], N')$ ($T > 0$) solves the **generalized
Ornstein–Uhlenbeck martingale problem** (`IsGeneralizedOUMartingaleLaw T hT A B Q₀ ν`) with
generator $A$, noise covariance $B$, and initial covariance $Q_0$ if every coordinate projection
$\mathrm{ev}_x(Y)$ concentrates on $C([0, T], \mathbb{R}) \subseteq D([0, T], \mathbb{R})$, every
initial evaluation $Y_0(x)$ has centered Gaussian law $\mathcal{N}(0, Q_0(x, x))$, and for every
$x \in N$ both `ouDriftMartingale A x` and `ouQuadMartingale A B x` are
`dualCylinderFiltration T N`-martingales under $\nu$. -/
def IsGeneralizedOUMartingaleLaw (T : ℝ) (hT : 0 < T) (A : N →L[ℝ] N)
    (B Q₀ : N →L[ℝ] N →L[ℝ] ℝ) (ν : ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N))) :
    Prop :=
  (∀ x : N, (ν.toMeasure.map (SkorokhodIcc.evalDual x))
    (range (SkorokhodIcc.ofContinuous : C(Icc (0 : ℝ) T, ℝ) → SkorokhodIcc T ℝ)) = 1) ∧
  (∀ x : N, ν.toMeasure.map (fun Y ↦ Y ⟨0, le_rfl, hT.le⟩ x) =
    gaussianReal 0 (Real.toNNReal (Q₀ x x))) ∧
  (∀ x : N, Martingale (ouDriftMartingale A x) (dualCylinderFiltration T N) ν.toMeasure ∧
    Martingale (ouQuadMartingale A B x) (dualCylinderFiltration T N) ν.toMeasure)

lemma isGeneralizedOUMartingaleLaw_def (T : ℝ) (hT : 0 < T) (A : N →L[ℝ] N)
    (B Q₀ : N →L[ℝ] N →L[ℝ] ℝ) (ν : ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N))) :
    IsGeneralizedOUMartingaleLaw T hT A B Q₀ ν =
      ((∀ x : N, (ν.toMeasure.map (SkorokhodIcc.evalDual x))
        (range (SkorokhodIcc.ofContinuous : C(Icc (0 : ℝ) T, ℝ) → SkorokhodIcc T ℝ)) = 1) ∧
      (∀ x : N, ν.toMeasure.map (fun Y ↦ Y ⟨0, le_rfl, hT.le⟩ x) =
        gaussianReal 0 (Real.toNNReal (Q₀ x x))) ∧
      (∀ x : N, Martingale (ouDriftMartingale A x) (dualCylinderFiltration T N) ν.toMeasure ∧
        Martingale (ouQuadMartingale A B x) (dualCylinderFiltration T N) ν.toMeasure)) := rfl

@[simp, grind =]
lemma isGeneralizedOUMartingaleLaw_iff {T : ℝ} {hT : 0 < T} {A : N →L[ℝ] N}
    {B Q₀ : N →L[ℝ] N →L[ℝ] ℝ} {ν : ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N))} :
    IsGeneralizedOUMartingaleLaw T hT A B Q₀ ν ↔
      (∀ x : N, (ν.toMeasure.map (SkorokhodIcc.evalDual x))
        (range (SkorokhodIcc.ofContinuous : C(Icc (0 : ℝ) T, ℝ) → SkorokhodIcc T ℝ)) = 1) ∧
      (∀ x : N, ν.toMeasure.map (fun Y ↦ Y ⟨0, le_rfl, hT.le⟩ x) =
        gaussianReal 0 (Real.toNNReal (Q₀ x x))) ∧
      (∀ x : N, Martingale (ouDriftMartingale A x) (dualCylinderFiltration T N) ν.toMeasure ∧
        Martingale (ouQuadMartingale A B x) (dualCylinderFiltration T N) ν.toMeasure) := Iff.rfl

namespace IsGeneralizedOUMartingaleLaw

variable {T : ℝ} {hT : 0 < T} {A : N →L[ℝ] N} {B Q₀ : N →L[ℝ] N →L[ℝ] ℝ}
  {ν : ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N))}

/-- Coordinate-projection continuous-path concentration of a generalized OU martingale law. -/
theorem evalDual_mem_range_ofContinuous (hν : IsGeneralizedOUMartingaleLaw T hT A B Q₀ ν)
    (x : N) :
    (ν.toMeasure.map (SkorokhodIcc.evalDual x))
      (range (SkorokhodIcc.ofContinuous : C(Icc (0 : ℝ) T, ℝ) → SkorokhodIcc T ℝ)) = 1 := hν.1 x

/-- Centered Gaussian initial marginal distribution of $Y_0(x)$ under a generalized OU martingale
law. -/
theorem map_eval_zero (hν : IsGeneralizedOUMartingaleLaw T hT A B Q₀ ν) (x : N) :
    ν.toMeasure.map (fun Y ↦ Y ⟨0, le_rfl, hT.le⟩ x) =
      gaussianReal 0 (Real.toNNReal (Q₀ x x)) := hν.2.1 x

/-- Martingale property of `ouDriftMartingale A x` under a generalized OU martingale law. -/
theorem martingale_ouDriftMartingale (hν : IsGeneralizedOUMartingaleLaw T hT A B Q₀ ν) (x : N) :
    Martingale (ouDriftMartingale A x) (dualCylinderFiltration T N) ν.toMeasure := (hν.2.2 x).1

/-- Martingale property of `ouQuadMartingale A B x` under a generalized OU martingale law. -/
theorem martingale_ouQuadMartingale (hν : IsGeneralizedOUMartingaleLaw T hT A B Q₀ ν) (x : N) :
    Martingale (ouQuadMartingale A B x) (dualCylinderFiltration T N) ν.toMeasure := (hν.2.2 x).2

private lemma memLp_eval_zero (hν : IsGeneralizedOUMartingaleLaw T hT A B Q₀ ν) (x : N)
    (p : ℝ≥0) :
    MemLp (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y ⟨0, le_rfl, hT.le⟩ x) p ν.toMeasure := by
  have hm : Measurable (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y ⟨0, le_rfl, hT.le⟩ x) :=
    (SkorokhodIcc.measurable_eval _).comp (SkorokhodIcc.measurable_evalDual x)
  have hlp : MemLp id p (ν.toMeasure.map (fun Y ↦ Y ⟨0, le_rfl, hT.le⟩ x)) := by
    rw [hν.map_eval_zero x]; exact memLp_id_gaussianReal p
  exact (memLp_map_measure_iff hlp.aestronglyMeasurable hm.aemeasurable).mp hlp

/-- Every initial evaluation $Y_0(x)$ has mean zero under a generalized OU martingale law. -/
theorem integral_eval_zero (hν : IsGeneralizedOUMartingaleLaw T hT A B Q₀ ν) (x : N) :
    ∫ Y, Y ⟨0, le_rfl, hT.le⟩ x ∂ν.toMeasure = 0 := by
  have hm : Measurable (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y ⟨0, le_rfl, hT.le⟩ x) :=
    (SkorokhodIcc.measurable_eval _).comp (SkorokhodIcc.measurable_evalDual x)
  have hmap := integral_map hm.aemeasurable
    (aestronglyMeasurable_id (μ := ν.toMeasure.map (fun Y ↦ Y ⟨0, le_rfl, hT.le⟩ x)))
  simpa [hν.map_eval_zero x] using hmap.symm

/-- Under a symmetric nonnegative definite initial covariance form $Q_0$, the initial second moment
$\int Y_0(x)^2\,\mathrm{d}\nu$ equals $Q_0(x, x)$. -/
theorem integral_eval_zero_sq (hν : IsGeneralizedOUMartingaleLaw T hT A B Q₀ ν)
    (hQ₀ : IsSymmetricNonnegBilin Q₀) (x : N) :
    ∫ Y, (Y ⟨0, le_rfl, hT.le⟩ x) ^ 2 ∂ν.toMeasure = Q₀ x x := by
  have hm : Measurable (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y ⟨0, le_rfl, hT.le⟩ x) :=
    (SkorokhodIcc.measurable_eval _).comp (SkorokhodIcc.measurable_evalDual x)
  have hcont : Continuous (fun u : ℝ ↦ (u - 0) ^ 2) := by fun_prop
  have hmap := integral_map hm.aemeasurable hcont.aestronglyMeasurable (μ := ν.toMeasure)
  have hvar : Var[fun u : ℝ ↦ u; gaussianReal 0 (Real.toNNReal (Q₀ x x))] =
      (Real.toNNReal (Q₀ x x) : ℝ) := variance_fun_id_gaussianReal
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  calc ∫ Y, (Y ⟨0, le_rfl, hT.le⟩ x) ^ 2 ∂ν.toMeasure
      = ∫ u, (u - 0) ^ 2 ∂(ν.toMeasure.map (fun Y ↦ Y ⟨0, le_rfl, hT.le⟩ x)) := by
        simpa [sub_zero] using hmap.symm
    _ = (Real.toNNReal (Q₀ x x) : ℝ) := by rw [hν.map_eval_zero x, hvar]
    _ = Q₀ x x := Real.coe_toNNReal (Q₀ x x) (hQ₀.apply_self_nonneg x)

/-- **Initial covariance polarization**: under a symmetric nonnegative definite initial covariance
form $Q_0$, every generalized OU martingale law satisfies
$\int Y_0(x_1) Y_0(x_2)\,\mathrm{d}\nu = Q_0(x_1, x_2)$ for all $x_1, x_2 \in N$. -/
theorem integral_eval_zero_mul (hν : IsGeneralizedOUMartingaleLaw T hT A B Q₀ ν)
    (hQ₀ : IsSymmetricNonnegBilin Q₀) (x₁ x₂ : N) :
    ∫ Y, Y ⟨0, le_rfl, hT.le⟩ x₁ * Y ⟨0, le_rfl, hT.le⟩ x₂ ∂ν.toMeasure = Q₀ x₁ x₂ := by
  let z0 : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  have hsq : ∀ x : N, Integrable (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ (Y z0 x) ^ 2)
      ν.toMeasure := fun x ↦ (hν.memLp_eval_zero x 2).integrable_sq
  have hpol : (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y z0 x₁ * Y z0 x₂) =
      fun Y ↦ ((Y z0 (x₁ + x₂)) ^ 2 - ((Y z0 x₁) ^ 2 + (Y z0 x₂) ^ 2)) / 2 := by
    ext Y; simp only [map_add]; ring
  have hadd := integral_add (hsq x₁) (hsq x₂)
  have hsub := integral_sub (hsq (x₁ + x₂)) ((hsq x₁).add (hsq x₂))
  dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
  rw [hpol, integral_div, hsub, hadd, hν.integral_eval_zero_sq hQ₀ (x₁ + x₂),
    hν.integral_eval_zero_sq hQ₀ x₁, hν.integral_eval_zero_sq hQ₀ x₂]
  simp only [map_add, add_apply, hQ₀.symm x₂ x₁]; ring

end IsGeneralizedOUMartingaleLaw

end MartingaleLaw

/-! ### Part 4: Holley–Stroock Well-Posedness, Continuity, and Gaussian Marginals -/

section HolleyStroockWellPosedness

/-- **Holley–Stroock continuous-path concentration for the generalized Ornstein–Uhlenbeck
martingale problem on nuclear dual spaces** (R. Holley and D. W. Stroock, *Publ. Res. Inst. Math.
Sci.* **14**(3) (1978), 741–788, Theorem 1.4; C. Kipnis and C. Landim, *Scaling Limits of
Interacting Particle Systems*, Springer, 1999, Chapter 11): on the strong dual $N'$ of any real
nuclear Fréchet space $N$, every Borel probability measure $\nu$ on $D([0, T], N')$ ($T > 0$)
solving `IsGeneralizedOUMartingaleLaw T hT A B Q₀ ν` concentrates with full measure $1$ on
$C([0, T], N') \hookrightarrow D([0, T], N')$. -/
theorem holleyStroock_continuous_generalizedOUMartingaleLaw
    {N : Type*} [AddCommGroup N] [Module ℝ N] [UniformSpace N]
    [IsFrechetSpace ℝ N] [IsNuclearSpace ℝ N]
    {T : ℝ} (hT : 0 < T) {A : N →L[ℝ] N} {S : ℝ → N →L[ℝ] N} (_hS : IsNuclearTestSemigroup A S)
    {B Q₀ : N →L[ℝ] N →L[ℝ] ℝ} (_hB : IsSymmetricNonnegBilin B)
    (_hQ₀ : IsSymmetricNonnegBilin Q₀)
    {ν : ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N))}
    (hν : IsGeneralizedOUMartingaleLaw T hT A B Q₀ ν) :
    ν.toMeasure (range (SkorokhodIcc.ofContinuous :
      C(Icc (0 : ℝ) T, StrongDual ℝ N) → SkorokhodIcc T (StrongDual ℝ N))) = 1 :=
  PaperLib.ProbabilityTheory.SkorokhodIcc.measure_range_ofContinuous_eq_one_of_evalDual hν.1

/-- **Holley–Stroock conditional characteristic function for the generalized Ornstein–Uhlenbeck
martingale problem on nuclear dual spaces** (R. Holley and D. W. Stroock, *Publ. Res. Inst. Math.
Sci.* **14**(3) (1978), 741–788, Theorem 1.4; C. Kipnis and C. Landim, *Scaling Limits of
Interacting Particle Systems*, Springer, 1999, Chapter 11): on the strong dual $N'$ of any real
nuclear Fréchet space $N$, for any law $\nu$ solving `IsGeneralizedOUMartingaleLaw T hT A B Q₀ ν`,
every $x \in N$, $0 \le s \le t \le T$, and $\xi \in \mathbb{R}$, the conditional characteristic
function of $Y_t(x)$ given `dualCylinderFiltration T N s` equals
$\exp\!\bigl(i \xi Y_s(S_{t - s} x) - \frac{\xi^2}{2} \int_0^{t - s} B(S_r x, S_r x)\,
\mathrm{d}r\bigr)$ $\nu$-almost everywhere. -/
theorem holleyStroock_condExp_cexp_generalizedOUMartingaleLaw
    {N : Type*} [AddCommGroup N] [Module ℝ N] [UniformSpace N]
    [IsFrechetSpace ℝ N] [IsNuclearSpace ℝ N]
    {T : ℝ} (hT : 0 < T) {A : N →L[ℝ] N} {S : ℝ → N →L[ℝ] N} (hS : IsNuclearTestSemigroup A S)
    {B Q₀ : N →L[ℝ] N →L[ℝ] ℝ} (hB : IsSymmetricNonnegBilin B)
    (hQ₀ : IsSymmetricNonnegBilin Q₀)
    {ν : ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N))}
    (hν : IsGeneralizedOUMartingaleLaw T hT A B Q₀ ν)
    (x : N) {s t : Icc (0 : ℝ) T} (hst : (s : ℝ) ≤ (t : ℝ)) (ξ : ℝ) :
    ν.toMeasure[fun Y ↦ Complex.exp (Complex.I * (ξ : ℂ) * (Y t x : ℂ)) |
      dualCylinderFiltration T N s] =ᵐ[ν.toMeasure]
      fun Y ↦ Complex.exp
        (Complex.I * (ξ : ℂ) * (Y s (S ((t : ℝ) - (s : ℝ)) x) : ℂ) -
          ((ξ : ℂ) ^ 2 / 2) *
            Complex.ofReal (∫ r in (0 : ℝ)..((t : ℝ) - (s : ℝ)), B (S r x) (S r x))) :=
  PaperLib.ProbabilityTheory.condExp_cexp_nuclearOU_of_martingale hT hS.1 hS.2.1 hS.2.2.1
    hS.2.2.2.1 hS.2.2.2.2 hB.2
    (fun _ _ huv y ↦ stronglyMeasurable_evalDual_at huv y)
    (holleyStroock_continuous_generalizedOUMartingaleLaw hT hS hB hQ₀ hν)
    (fun y ↦ hν.2.2 y) x hst ξ

/-- **Holley–Stroock existence and uniqueness for the generalized Ornstein–Uhlenbeck martingale
problem on nuclear dual spaces** (R. Holley and D. W. Stroock, *Publ. Res. Inst. Math. Sci.*
**14**(3) (1978), 741–788, Theorem 1.4; C. Kipnis and C. Landim, *Scaling Limits of Interacting
Particle Systems*, Springer, 1999, Chapter 11, Theorem 11.0.3): on the strong dual $N'$ of any
real nuclear Fréchet space $N$, for every horizon $T > 0$, nuclear test semigroup $(A, S)$, and
symmetric nonnegative definite continuous bilinear forms $B, Q_0$ on $N$, there exists a unique
Borel probability measure $\nu$ on $D([0, T], N')$ satisfying
`IsGeneralizedOUMartingaleLaw T hT A B Q₀ ν`. -/
theorem holleyStroock_existsUnique_generalizedOUMartingaleLaw
    {N : Type*} [AddCommGroup N] [Module ℝ N] [UniformSpace N]
    [IsFrechetSpace ℝ N] [IsNuclearSpace ℝ N]
    {T : ℝ} (hT : 0 < T) {A : N →L[ℝ] N} {S : ℝ → N →L[ℝ] N} (hS : IsNuclearTestSemigroup A S)
    {B Q₀ : N →L[ℝ] N →L[ℝ] ℝ} (hB : IsSymmetricNonnegBilin B)
    (hQ₀ : IsSymmetricNonnegBilin Q₀) :
    ∃! ν : ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N)),
      IsGeneralizedOUMartingaleLaw T hT A B Q₀ ν := by
  obtain ⟨ν, hcont, h0, hint, horth⟩ :=
    PaperLib.ProbabilityTheory.exists_nuclearOU_law hT hS.1 hS.2.2.1 hS.2.2.2.2 hB.1 hB.2 hQ₀.1
      hQ₀.2
  have hlaw : IsGeneralizedOUMartingaleLaw T hT A B Q₀ ν := by
    refine ⟨fun x ↦ ?_, h0, fun x ↦ ⟨?_, ?_⟩⟩
    · have hC_meas : MeasurableSet
          (range (SkorokhodIcc.ofContinuous : C(Icc (0 : ℝ) T, ℝ) → SkorokhodIcc T ℝ)) :=
        isClosed_range_ofContinuous_aux.measurableSet
      rw [Measure.map_apply (SkorokhodIcc.measurable_evalDual x) hC_meas]
      have hsub : range (SkorokhodIcc.ofContinuous :
          C(Icc (0 : ℝ) T, StrongDual ℝ N) → SkorokhodIcc T (StrongDual ℝ N)) ⊆
          (SkorokhodIcc.evalDual x) ⁻¹'
            range (SkorokhodIcc.ofContinuous : C(Icc (0 : ℝ) T, ℝ) → SkorokhodIcc T ℝ) := by
        rintro _ ⟨f, rfl⟩
        exact ⟨⟨fun t ↦ f t x, (SkorokhodIcc.strongDualEvalCLM x).continuous.comp f.continuous⟩,
          SkorokhodIcc.ext fun _ ↦ rfl⟩
      exact le_antisymm
        (by simpa [measure_univ] using measure_mono (μ := ν.toMeasure) (subset_univ _))
        (hcont ▸ measure_mono hsub)
    · exact martingale_dualCylinderFiltration_iff.mpr
        ⟨stronglyAdapted_ouDriftMartingale A x, fun t ↦ (hint x t).1,
          fun s t hst m τ hτ v Ψ ↦ (horth x s t hst m τ hτ v Ψ).1⟩
    · exact martingale_dualCylinderFiltration_iff.mpr
        ⟨stronglyAdapted_ouQuadMartingale A B x, fun t ↦ (hint x t).2,
          fun s t hst m τ hτ v Ψ ↦ (horth x s t hst m τ hτ v Ψ).2⟩
  refine ⟨ν, hlaw, fun ν' hν' ↦
    PaperLib.ProbabilityTheory.unique_nuclearOU_law_of_condExp_cexp hT
    (fun _ _ huv y ↦ stronglyMeasurable_evalDual_at huv y)
    (holleyStroock_continuous_generalizedOUMartingaleLaw hT hS hB hQ₀ hν')
    (holleyStroock_continuous_generalizedOUMartingaleLaw hT hS hB hQ₀ hlaw)
    hν'.2.1 hlaw.2.1
    (fun x {_ _} hst ξ ↦
      holleyStroock_condExp_cexp_generalizedOUMartingaleLaw hT hS hB hQ₀ hν' x hst ξ)
    (fun x {_ _} hst ξ ↦
      holleyStroock_condExp_cexp_generalizedOUMartingaleLaw hT hS hB hQ₀ hlaw x hst ξ)⟩

section Corollaries

variable {N : Type*} [AddCommGroup N] [Module ℝ N] [UniformSpace N]
  [IsFrechetSpace ℝ N] [IsNuclearSpace ℝ N]

/-- Existence and uniqueness of the generalized Ornstein–Uhlenbeck martingale law on
`SkorokhodIcc T (StrongDual ℝ N)`. -/
theorem existsUnique_isGeneralizedOUMartingaleLaw {T : ℝ} (hT : 0 < T) {A : N →L[ℝ] N}
    {S : ℝ → N →L[ℝ] N} (hS : IsNuclearTestSemigroup A S) {B Q₀ : N →L[ℝ] N →L[ℝ] ℝ}
    (hB : IsSymmetricNonnegBilin B) (hQ₀ : IsSymmetricNonnegBilin Q₀) :
    ∃! ν : ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N)),
      IsGeneralizedOUMartingaleLaw T hT A B Q₀ ν :=
  holleyStroock_existsUnique_generalizedOUMartingaleLaw hT hS hB hQ₀

/-- The canonical generalized Ornstein–Uhlenbeck law on `SkorokhodIcc T (StrongDual ℝ N)`
determined by $(A, S, B, Q_0)$. -/
noncomputable def generalizedOULaw {T : ℝ} (hT : 0 < T) {A : N →L[ℝ] N} {S : ℝ → N →L[ℝ] N}
    (hS : IsNuclearTestSemigroup A S) {B Q₀ : N →L[ℝ] N →L[ℝ] ℝ}
    (hB : IsSymmetricNonnegBilin B) (hQ₀ : IsSymmetricNonnegBilin Q₀) :
    ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N)) :=
  (existsUnique_isGeneralizedOUMartingaleLaw hT hS hB hQ₀).choose

/-- `generalizedOULaw` satisfies `IsGeneralizedOUMartingaleLaw`. -/
theorem isGeneralizedOUMartingaleLaw_generalizedOULaw {T : ℝ} (hT : 0 < T) {A : N →L[ℝ] N}
    {S : ℝ → N →L[ℝ] N} (hS : IsNuclearTestSemigroup A S) {B Q₀ : N →L[ℝ] N →L[ℝ] ℝ}
    (hB : IsSymmetricNonnegBilin B) (hQ₀ : IsSymmetricNonnegBilin Q₀) :
    IsGeneralizedOUMartingaleLaw T hT A B Q₀ (generalizedOULaw hT hS hB hQ₀) :=
  (existsUnique_isGeneralizedOUMartingaleLaw hT hS hB hQ₀).choose_spec.1

/-- Uniqueness: any probability measure solving `IsGeneralizedOUMartingaleLaw T hT A B Q₀ ν`
coincides with `generalizedOULaw hT hS hB hQ₀`. -/
theorem eq_generalizedOULaw_of_isGeneralizedOUMartingaleLaw {T : ℝ} (hT : 0 < T) {A : N →L[ℝ] N}
    {S : ℝ → N →L[ℝ] N} (hS : IsNuclearTestSemigroup A S) {B Q₀ : N →L[ℝ] N →L[ℝ] ℝ}
    (hB : IsSymmetricNonnegBilin B) (hQ₀ : IsSymmetricNonnegBilin Q₀)
    {ν : ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N))}
    (hν : IsGeneralizedOUMartingaleLaw T hT A B Q₀ ν) :
    ν = generalizedOULaw hT hS hB hQ₀ :=
  (existsUnique_isGeneralizedOUMartingaleLaw hT hS hB hQ₀).choose_spec.2 ν hν

/-- Every generalized OU martingale law concentrates with full measure $1$ on $C([0, T], N')$
inside $D([0, T], N')$. -/
theorem IsGeneralizedOUMartingaleLaw.measure_range_ofContinuous {T : ℝ} {hT : 0 < T}
    {A : N →L[ℝ] N} {S : ℝ → N →L[ℝ] N} (hS : IsNuclearTestSemigroup A S)
    {B Q₀ : N →L[ℝ] N →L[ℝ] ℝ} (hB : IsSymmetricNonnegBilin B) (hQ₀ : IsSymmetricNonnegBilin Q₀)
    {ν : ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N))}
    (hν : IsGeneralizedOUMartingaleLaw T hT A B Q₀ ν) :
    ν.toMeasure (range (SkorokhodIcc.ofContinuous :
      C(Icc (0 : ℝ) T, StrongDual ℝ N) → SkorokhodIcc T (StrongDual ℝ N))) = 1 :=
  holleyStroock_continuous_generalizedOUMartingaleLaw hT hS hB hQ₀ hν

/-- Conditional characteristic function of $Y_t(x)$ given `dualCylinderFiltration T N s` ($s \le
t$) under any generalized OU martingale law. -/
theorem IsGeneralizedOUMartingaleLaw.condExp_cexp_eval {T : ℝ} {hT : 0 < T} {A : N →L[ℝ] N}
    {S : ℝ → N →L[ℝ] N} (hS : IsNuclearTestSemigroup A S) {B Q₀ : N →L[ℝ] N →L[ℝ] ℝ}
    (hB : IsSymmetricNonnegBilin B) (hQ₀ : IsSymmetricNonnegBilin Q₀)
    {ν : ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N))}
    (hν : IsGeneralizedOUMartingaleLaw T hT A B Q₀ ν)
    (x : N) {s t : Icc (0 : ℝ) T} (hst : (s : ℝ) ≤ (t : ℝ)) (ξ : ℝ) :
    ν.toMeasure[fun Y ↦ Complex.exp (Complex.I * (ξ : ℂ) * (Y t x : ℂ)) |
      dualCylinderFiltration T N s] =ᵐ[ν.toMeasure]
      fun Y ↦ Complex.exp
        (Complex.I * (ξ : ℂ) * (Y s (S ((t : ℝ) - (s : ℝ)) x) : ℂ) -
          ((ξ : ℂ) ^ 2 / 2) *
            Complex.ofReal (∫ r in (0 : ℝ)..((t : ℝ) - (s : ℝ)), B (S r x) (S r x))) :=
  holleyStroock_condExp_cexp_generalizedOUMartingaleLaw hT hS hB hQ₀ hν x hst ξ

/-- **One-time Gaussian marginal distribution**: under any generalized OU martingale law, for every
$t \in [0, T]$ and $x \in N$, $Y \mapsto Y_t(x)$ has centered Gaussian distribution with variance
$Q_0(S_t x, S_t x) + \int_0^t B(S_r x, S_r x)\,\mathrm{d}r$. -/
theorem IsGeneralizedOUMartingaleLaw.map_eval_eq_gaussianReal {T : ℝ} {hT : 0 < T}
    {A : N →L[ℝ] N} {S : ℝ → N →L[ℝ] N} (hS : IsNuclearTestSemigroup A S)
    {B Q₀ : N →L[ℝ] N →L[ℝ] ℝ} (hB : IsSymmetricNonnegBilin B) (hQ₀ : IsSymmetricNonnegBilin Q₀)
    {ν : ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N))}
    (hν : IsGeneralizedOUMartingaleLaw T hT A B Q₀ ν) (x : N) (t : Icc (0 : ℝ) T) :
    ν.toMeasure.map (fun Y ↦ Y t x) = gaussianReal 0 (Real.toNNReal
      (Q₀ (S (t : ℝ) x) (S (t : ℝ) x) + ∫ r in (0 : ℝ)..(t : ℝ), B (S r x) (S r x))) := by
  let z0 : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  have hmt : Measurable (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y t x) :=
    (SkorokhodIcc.measurable_eval t).comp (SkorokhodIcc.measurable_evalDual x)
  have hm0 : Measurable (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y z0 (S (t : ℝ) x)) :=
    (SkorokhodIcc.measurable_eval z0).comp (SkorokhodIcc.measurable_evalDual (S (t : ℝ) x))
  have : IsProbabilityMeasure (ν.toMeasure.map (fun Y ↦ Y t x)) :=
    (Measure.isProbabilityMeasure_map_iff hmt.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun <| funext fun ξ ↦ ?_
  have hcf_lhs : charFun (ν.toMeasure.map (fun Y ↦ Y t x)) ξ =
      ∫ Y, Complex.exp (Complex.I * (ξ : ℂ) * (Y t x : ℂ)) ∂ν.toMeasure := by
    rw [charFun, integral_map hmt.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun Y ↦ ?_)
    dsimp only; congr 1; simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]; ring
  have hcond := hν.condExp_cexp_eval hS hB hQ₀ x (s := z0) (t := t) t.2.1 ξ
  have hint_cond : ∫ Y, Complex.exp (Complex.I * (ξ : ℂ) * (Y t x : ℂ)) ∂ν.toMeasure =
      ∫ Y, Complex.exp (Complex.I * (ξ : ℂ) * (Y z0 (S (t : ℝ) x) : ℂ)) *
        Complex.exp (-((ξ : ℂ) ^ 2 / 2) *
          Complex.ofReal (∫ r in (0 : ℝ)..(t : ℝ), B (S r x) (S r x))) ∂ν.toMeasure := by
    rw [← integral_condExp ((dualCylinderFiltration T N).le z0)]
    refine integral_congr_ae (hcond.mono fun Y hY ↦ ?_)
    dsimp only at hY ⊢
    rw [hY, show (t : ℝ) - (z0 : ℝ) = (t : ℝ) from sub_zero _, sub_eq_add_neg, Complex.exp_add]
    congr 2; ring
  have hcf0 : ∫ Y, Complex.exp (Complex.I * (ξ : ℂ) * (Y z0 (S (t : ℝ) x) : ℂ)) ∂ν.toMeasure =
      charFun (gaussianReal 0 (Real.toNNReal (Q₀ (S (t : ℝ) x) (S (t : ℝ) x)))) ξ := by
    rw [← hν.map_eval_zero (S (t : ℝ) x), charFun, integral_map hm0.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun Y ↦ ?_)
    dsimp only; congr 1; simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]; ring
  have hQ : 0 ≤ Q₀ (S (t : ℝ) x) (S (t : ℝ) x) := hQ₀.apply_self_nonneg (S (t : ℝ) x)
  have hB' : 0 ≤ ∫ r in (0 : ℝ)..(t : ℝ), B (S r x) (S r x) :=
    intervalIntegral.integral_nonneg t.2.1 fun r _ ↦ hB.apply_self_nonneg (S r x)
  rw [hcf_lhs, hint_cond, integral_mul_const, hcf0, charFun_gaussianReal, charFun_gaussianReal,
    ← Complex.exp_add]
  congr 1; simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Real.coe_toNNReal _ hQ,
    Real.coe_toNNReal _ (add_nonneg hQ hB'), Complex.ofReal_add]; ring

/-- Centered Gaussian marginal distribution of `generalizedOULaw` at time $t \in [0, T]$ and test
vector $x \in N$. -/
theorem map_eval_generalizedOULaw_eq_gaussianReal {T : ℝ} (hT : 0 < T) {A : N →L[ℝ] N}
    {S : ℝ → N →L[ℝ] N} (hS : IsNuclearTestSemigroup A S) {B Q₀ : N →L[ℝ] N →L[ℝ] ℝ}
    (hB : IsSymmetricNonnegBilin B) (hQ₀ : IsSymmetricNonnegBilin Q₀) (x : N)
    (t : Icc (0 : ℝ) T) :
    (generalizedOULaw hT hS hB hQ₀).toMeasure.map (fun Y ↦ Y t x) = gaussianReal 0
      (Real.toNNReal (Q₀ (S (t : ℝ) x) (S (t : ℝ) x) +
        ∫ r in (0 : ℝ)..(t : ℝ), B (S r x) (S r x))) :=
  (isGeneralizedOUMartingaleLaw_generalizedOULaw hT hS hB hQ₀).map_eval_eq_gaussianReal
    hS hB hQ₀ x t

end Corollaries

end HolleyStroockWellPosedness

/-! ### Part 5: Unconditional Zero-Noise Base Case and Negative-Variance Sharpness -/

section StandardAxiomWitnesses

private lemma ae_dirac_eq {α β : Type*} [MeasurableSpace α] [TopologicalSpace β] [T2Space β]
    [MeasurableSpace β] [BorelSpace β] [SecondCountableTopology β] {f g : α → β}
    (hf : Measurable f) (hg : Measurable g) {a : α} (h : f a = g a) :
    f =ᵐ[Measure.dirac a] g := by
  rw [EventuallyEq, ae_dirac_iff (measurableSet_eq_fun hf hg)]; exact h

private theorem separableSpace_of_isFrechet_isNuclear {N : Type*} [AddCommGroup N] [Module ℝ N]
    [UniformSpace N] [IsFrechetSpace ℝ N] [IsNuclearSpace ℝ N] : SeparableSpace N := by
  have : IsTopologicalAddGroup N := PolynormableSpace.isTopologicalAddGroup ℝ N
  obtain ⟨p, hp_mono, hp⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := ℝ) (E := N)
  choose q _ hpq hcomp using fun n : ℕ ↦
    IsNuclearSpace.toIsSchwartzSpace.exists_le_isCompactOperator (p n) (hp.continuous_seminorm n)
  have happrox : ∀ n k m : ℕ, ∃ G : Set N, G.Finite ∧
      ∀ x : N, q n x ≤ (k : ℝ) → ∃ y ∈ G, p n (y - x) < 1 / ((m : ℝ) + 1) := fun n k m ↦ by
    let Img : Set (p n).LocalCompletion := (p n).toLocalCompletion '' {x : N | q n x ≤ (k : ℝ)}
    have htot : TotallyBounded Img :=
      ((hcomp n).totallyBounded_image_closedBall (k : ℝ)).subset <| by
        rintro _ ⟨x, hx, hzx⟩
        exact ⟨(q n).toLocalCompletion x, by
          rwa [Metric.mem_closedBall, dist_zero_right, Seminorm.norm_toLocalCompletion],
          (Seminorm.localLinkingOfLe_apply_toLocalCompletion (hpq n) x).trans hzx⟩
    obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ :=
      Metric.finite_approx_of_totallyBounded htot (1 / ((m : ℝ) + 1)) (by positivity)
    choose liftFn _ hlift_eq using fun z : F ↦ hF_sub z.2
    have : Finite F := hF_fin.to_subtype
    refine ⟨range liftFn, finite_range liftFn, fun x hx ↦ ?_⟩
    obtain ⟨z, hzF, hxz⟩ := mem_iUnion₂.mp (hF_cov ⟨x, hx, rfl⟩)
    refine ⟨liftFn ⟨z, hzF⟩, ⟨⟨z, hzF⟩, rfl⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hxz
    rwa [← Seminorm.norm_toLocalCompletion (p n), map_sub, hlift_eq ⟨z, hzF⟩, norm_sub_rev]
  choose G hG_fin hG_approx using happrox
  refine ⟨⟨⋃ (n : ℕ) (k : ℕ) (m : ℕ), G n k m, countable_iUnion fun n ↦ countable_iUnion fun k ↦
    countable_iUnion fun m ↦ (hG_fin n k m).countable, fun x ↦ ?_⟩⟩
  choose y hyG hy_lt using fun n : ℕ ↦ hG_approx n ⌈q n x⌉₊ n x (Nat.le_ceil (q n x))
  refine mem_closure_of_tendsto (b := atTop) ?_ (Eventually.of_forall fun n ↦
    mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⌈q n x⌉₊, mem_iUnion.mpr ⟨n, hyG n⟩⟩⟩)
  rw [hp.tendsto_nhds_atTop y x]; intro i ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  refine ⟨max i M, fun n hn ↦ ((hp_mono (le_of_max_le_left hn) _).trans_lt (hy_lt n)).trans ?_⟩
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hM' : 1 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
  have hMn : (M : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le (le_of_max_le_right hn)
  nlinarith

/-- **Unconditional base case (existence)**: for $(A, B, Q_0) = (0, 0, 0)$ on any real topological
vector space $N$, the Dirac probability measure $\delta_0$ on $D([0, T], N')$ ($T > 0$) satisfies
`IsGeneralizedOUMartingaleLaw`, concentrates on $C([0, T], N')$, and satisfies the Holley–Stroock
conditional characteristic function identity with $S_t = \mathrm{id}_N$ under standard Lean
axioms. -/
theorem isGeneralizedOUMartingaleLaw_dirac_zero {N : Type*} [AddCommGroup N] [Module ℝ N]
    [TopologicalSpace N] [ContinuousSMul ℝ N] {T : ℝ} (hT : 0 < T) :
    let δ₀ : ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N)) :=
      ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
    IsGeneralizedOUMartingaleLaw T hT 0 0 0 δ₀ ∧
      δ₀.toMeasure (range (SkorokhodIcc.ofContinuous :
        C(Icc (0 : ℝ) T, StrongDual ℝ N) → SkorokhodIcc T (StrongDual ℝ N))) = 1 ∧
      ∀ (x : N) (s t : Icc (0 : ℝ) T) (ξ : ℝ), (s : ℝ) ≤ (t : ℝ) →
        δ₀.toMeasure[fun Y ↦ Complex.exp (Complex.I * (ξ : ℂ) * (Y t x : ℂ)) |
          dualCylinderFiltration T N s] =ᵐ[Measure.dirac 0]
          fun Y ↦ Complex.exp (Complex.I * (ξ : ℂ) * (Y s x : ℂ)) := by
  let δ₀ : ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N)) :=
    ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
  have hm0 : Measurable (fun _ : SkorokhodIcc T (StrongDual ℝ N) ↦ (0 : ℝ)) := measurable_const
  have hlaw : IsGeneralizedOUMartingaleLaw T hT 0 0 0 δ₀ := by
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ⟨?_, ?_⟩⟩
    · change ((Measure.dirac (0 : SkorokhodIcc T (StrongDual ℝ N))).map
        (SkorokhodIcc.evalDual x)) _ = 1
      rw [Measure.map_dirac' (SkorokhodIcc.measurable_evalDual x) 0, map_zero]
      exact Measure.dirac_apply_of_mem ⟨0, rfl⟩
    · change (Measure.dirac (0 : SkorokhodIcc T (StrongDual ℝ N))).map
        (fun Y ↦ Y ⟨0, le_rfl, hT.le⟩ x) = _
      have hm : Measurable (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y ⟨0, le_rfl, hT.le⟩ x) :=
        (SkorokhodIcc.measurable_eval _).comp (SkorokhodIcc.measurable_evalDual x)
      rw [Measure.map_dirac' hm 0]; simp
    · refine (martingale_zero ℝ (dualCylinderFiltration T N) (Measure.dirac 0)).congr
        (stronglyAdapted_ouDriftMartingale 0 x) fun t ↦ ae_dirac_eq hm0
        ((stronglyMeasurable_ouDriftMartingale 0 x t).measurable.mono
          ((dualCylinderFiltration T N).le t) le_rfl) (by simp)
    · refine (martingale_zero ℝ (dualCylinderFiltration T N) (Measure.dirac 0)).congr
        (stronglyAdapted_ouQuadMartingale 0 0 x) fun t ↦ ae_dirac_eq hm0
        ((stronglyMeasurable_ouQuadMartingale 0 0 x t).measurable.mono
          ((dualCylinderFiltration T N).le t) le_rfl) (by simp)
  refine ⟨hlaw, Measure.dirac_apply_of_mem ⟨0, rfl⟩, fun x s t ξ _ ↦ ?_⟩
  have hm1 : Measurable (fun _ : SkorokhodIcc T (StrongDual ℝ N) ↦ (1 : ℂ)) := measurable_const
  have hcf : ∀ u : Icc (0 : ℝ) T, Measurable (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦
      Complex.exp (Complex.I * (ξ : ℂ) * (Y u x : ℂ))) := fun u ↦
    Complex.continuous_exp.measurable.comp <| measurable_const.mul <|
      Complex.continuous_ofReal.measurable.comp <|
        (SkorokhodIcc.measurable_eval u).comp (SkorokhodIcc.measurable_evalDual x)
  change (Measure.dirac (0 : SkorokhodIcc T (StrongDual ℝ N)))[fun Y ↦
    Complex.exp (Complex.I * (ξ : ℂ) * (Y t x : ℂ)) | dualCylinderFiltration T N s] =ᵐ[_] _
  refine (condExp_congr_ae (ae_dirac_eq (hcf t) hm1 (by simp))).trans ?_
  rw [condExp_const ((dualCylinderFiltration T N).le s) (1 : ℂ)]
  exact ae_dirac_eq hm1 (hcf s) (by simp)

/-- **Unconditional base case (well-posedness)**: on the strong dual of any real nuclear Fréchet
space $N$, for $T > 0$ and $(A, B, Q_0) = (0, 0, 0)$, the Dirac probability measure $\delta_0$ is
the unique solution of `IsGeneralizedOUMartingaleLaw T hT 0 0 0` under standard Lean axioms. -/
theorem existsUnique_isGeneralizedOUMartingaleLaw_zero {N : Type*} [AddCommGroup N] [Module ℝ N]
    [UniformSpace N] [IsFrechetSpace ℝ N] [IsNuclearSpace ℝ N] {T : ℝ} (hT : 0 < T) :
    ∃! ν : ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N)),
      IsGeneralizedOUMartingaleLaw T hT 0 0 0 ν := by
  let δ₀ : ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N)) :=
    ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
  refine ⟨δ₀, (isGeneralizedOUMartingaleLaw_dirac_zero hT).1, fun ν hν ↦ ?_⟩
  let z0 : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  have hpt_zero : ∀ (x : N) (t : Icc (0 : ℝ) T), ∀ᵐ Y ∂ν.toMeasure, Y t x = 0 := fun x t ↦ by
    have h0_sq : ∫ Y, (Y z0 x) ^ 2 ∂ν.toMeasure = 0 := by
      simpa using hν.integral_eval_zero_sq isSymmetricNonnegBilin_zero x
    have h0_ae : ∀ᵐ Y ∂ν.toMeasure, Y z0 x = 0 :=
      ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (hν.memLp_eval_zero x 2).integrable_sq).mp h0_sq).mono fun _ hY ↦ sq_eq_zero_iff.mp hY
    have hmart := hν.martingale_ouQuadMartingale x
    have hquad_eq := hmart.setIntegral_eq (i := z0) (j := t) t.2.1 MeasurableSet.univ
    rw [Measure.restrict_univ] at hquad_eq
    have heq : (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ (Y t x - Y z0 x) ^ 2) =
        ouQuadMartingale 0 0 x t := by ext Y; simp [z0]
    have hquad_t : ∫ Y, (Y t x - Y z0 x) ^ 2 ∂ν.toMeasure = 0 := by
      rw [heq, ← hquad_eq]; simp [z0]
    filter_upwards [h0_ae, (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (heq ▸ hmart.integrable t)).mp hquad_t] with Y hY0 hYd
    linarith [sq_eq_zero_iff.mp hYd]
  have : Nonempty (Icc (0 : ℝ) T) := ⟨z0⟩
  let τSeq : ℕ → Icc (0 : ℝ) T := TopologicalSpace.denseSeq (Icc (0 : ℝ) T)
  have hτ_dense : DenseRange τSeq := TopologicalSpace.denseRange_denseSeq (Icc (0 : ℝ) T)
  have heval_zero : ∀ x : N, ∀ᵐ Y ∂ν.toMeasure, SkorokhodIcc.evalDual x Y = 0 := fun x ↦ by
    have hC_meas : MeasurableSet
        (range (SkorokhodIcc.ofContinuous : C(Icc (0 : ℝ) T, ℝ) → SkorokhodIcc T ℝ)) :=
      isClosed_range_ofContinuous_aux.measurableSet
    have hmap1 := hν.evalDual_mem_range_ofContinuous x
    rw [Measure.map_apply (SkorokhodIcc.measurable_evalDual x) hC_meas] at hmap1
    have hcompl0 :=
      (prob_compl_eq_zero_iff (hC_meas.preimage (SkorokhodIcc.measurable_evalDual x))).mpr hmap1
    have hcont_ae : ∀ᵐ Y ∂ν.toMeasure, Continuous ⇑(SkorokhodIcc.evalDual x Y) := by
      rw [ae_iff]; refine measure_mono_null ?_ hcompl0
      rintro Y hY ⟨f, hf⟩
      simp only [mem_ofPred_eq] at hY; exact hY (hf ▸ f.continuous)
    filter_upwards [hcont_ae, ae_all_iff.mpr fun m ↦ hpt_zero x (τSeq m)] with Y hcont hzero
    ext t; exact congr_fun (hτ_dense.equalizer hcont continuous_const (funext hzero)) t
  have : SeparableSpace N := separableSpace_of_isFrechet_isNuclear
  have : Nonempty N := ⟨0⟩
  let vSeq : ℕ → N := TopologicalSpace.denseSeq N
  have hv_dense : DenseRange vSeq := TopologicalSpace.denseRange_denseSeq N
  have hnull : ν.toMeasure {Y | Y ≠ 0} = 0 := ae_iff.mp <| by
    filter_upwards [ae_all_iff.mpr fun k ↦ heval_zero (vSeq k)] with Y hY
    ext t x
    exact congr_fun (hv_dense.equalizer (Y t).continuous continuous_const
      (funext fun k ↦ DFunLike.congr_fun (hY k) t)) x
  apply ProbabilityMeasure.toMeasure_injective
  refine Measure.ext fun S hS ↦ ?_
  change ν.toMeasure S = Measure.dirac 0 S
  by_cases h0S : (0 : SkorokhodIcc T (StrongDual ℝ N)) ∈ S
  · rw [(prob_compl_eq_zero_iff hS).mp
      (measure_mono_null (fun _ hYS ↦ by by_contra hne; exact hYS ((not_ne_iff.mp hne) ▸ h0S))
        hnull),
      Measure.dirac_apply_of_mem h0S]
  · rw [measure_mono_null (fun _ hYS ↦ by by_contra hne; exact h0S ((not_ne_iff.mp hne) ▸ hYS))
      hnull, Measure.dirac_apply' 0 hS, indicator_of_notMem h0S]

/-- **Sharpness of noise nonnegativity**: if $B(x, x) < 0$ for some test vector $x \in N$ and
$T > 0$, then no Borel probability measure on `SkorokhodIcc T (StrongDual ℝ N)` satisfies
`IsGeneralizedOUMartingaleLaw T hT A B Q₀`. -/
theorem not_exists_isGeneralizedOUMartingaleLaw_of_neg {N : Type*} [AddCommGroup N] [Module ℝ N]
    [TopologicalSpace N] [ContinuousSMul ℝ N] {T : ℝ} (hT : 0 < T) (A : N →L[ℝ] N)
    (B Q₀ : N →L[ℝ] N →L[ℝ] ℝ) (hneg : ∃ x : N, B x x < 0) :
    ¬ ∃ ν : ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N)),
      IsGeneralizedOUMartingaleLaw T hT A B Q₀ ν := by
  rintro ⟨ν, hν⟩
  rcases hneg with ⟨x, hx⟩
  let z0 : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  let zT : Icc (0 : ℝ) T := ⟨T, hT.le, le_rfl⟩
  have hmart := hν.martingale_ouQuadMartingale x
  have heq := hmart.setIntegral_eq (i := z0) (j := zT) hT.le MeasurableSet.univ
  rw [Measure.restrict_univ] at heq
  have hz0 : ∫ Y, ouQuadMartingale A B x z0 Y ∂ν.toMeasure = 0 := by
    simp [z0, ouQuadMartingale, ouDriftMartingale]
  have hle : ∫ _ : SkorokhodIcc T (StrongDual ℝ N), (-T * B x x) ∂ν.toMeasure ≤
      ∫ Y, ouQuadMartingale A B x zT Y ∂ν.toMeasure :=
    integral_mono (integrable_const _) (hmart.integrable zT) fun Y ↦ by
      change -T * B x x ≤ ouDriftMartingale A x zT Y ^ 2 - T * B x x
      linarith [sq_nonneg (ouDriftMartingale A x zT Y)]
  rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, ← heq,
    hz0] at hle
  nlinarith

end StandardAxiomWitnesses

end ProbabilityTheory
