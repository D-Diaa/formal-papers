/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PaperLib.Probability.StochasticGeometry.PoissonLineProcess.Basic
public import PaperLib.Probability.RandomMeasure.CoxProcess

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.RandomMeasure.Superposition

/-!
# Planar Poisson Line Processes and Poisson Line Cox Processes

This module develops homogeneous planar Poisson line processes (`IsPoissonLineProcess`) on the
normal-offset parameter cylinder $\mathcal{D} = [0, 2\pi) \times (0, \infty)$ and homogeneous /
independently marked Poisson line Cox processes on `EuclideanSpace ℝ (Fin 2)` and
`EuclideanSpace ℝ (Fin 2) × M`:

- `PaperLib.ProbabilityTheory.plpParameterDomain`,
  `PaperLib.ProbabilityTheory.plpIntensityMeasure`,
  `PaperLib.ProbabilityTheory.IsPoissonLineProcess`: parameter space
  $\mathcal{D} = [0, 2\pi) \times (0, \infty)$, σ-finite intensity measure
  $\lambda_{\mathrm{L}}\,\mu_{\mathcal{D}}$, and the homogeneous Poisson line process predicate.
- `PaperLib.ProbabilityTheory.planarLineMeasure`,
  `PaperLib.ProbabilityTheory.plcpDirectedMeasure`,
  `PaperLib.ProbabilityTheory.markedPlcpDirectedMeasure`: arc-length pushforward measure
  $\sigma_{\theta, r} = (\gamma_{\theta, r})_\# \lambda_1$ and line-directed intensity measures on
  $\mathbb{R}^2$ and $\mathbb{R}^2 \times M$.
- `PaperLib.ProbabilityTheory.lintegral_totalChordLength_poissonLineProcess`,
  `PaperLib.ProbabilityTheory.integral_totalChordLength_poissonLineProcess`: Campbell expectation of
  the total chord length $\sum_{(\theta, r)} \ell_S(\theta, r) = \pi\,\lambda_{\mathrm{L}}\,
  \mathrm{Area}(S)$.
- `PaperLib.ProbabilityTheory.exists_isCoxProcess_markedPlcp`,
  `PaperLib.ProbabilityTheory.exists_isCoxProcess_plcp`,
  `PaperLib.ProbabilityTheory.lintegral_expNeg_markedPlcp`: global directed Cox process realization
  on $\mathbb{R}^2 \times M$ and $\mathbb{R}^2$, together with the closed-form double-exponential
  Laplace functional of a marked Poisson line Cox process.

## References

- R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008,
  DOI `10.1007/978-3-540-78859-1`.
- G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2017,
  DOI `10.1017/9781316104477`.
- S. N. Chiu, D. Stoyan, W. S. Kendall, and J. Mecke, *Stochastic Geometry and its Applications*,
  Wiley, 2013, DOI `10.1002/9781118658222`.
- F. Papangelou, *The conditional intensity of general point processes and an application to line
  processes*, Z. Wahrscheinlichkeitstheorie Verw. Geb. 28 (1974), 207–226,
  DOI `10.1007/bf00533242`.
- R. E. Miles, *Random Polygons Determined by Random Lines in a Plane, II*, PNAS 52 (1964),
  1157–1160, DOI `10.1073/pnas.52.5.1157`, and *The various aggregates of random polygons
  determined by random lines in a plane*, Adv. Math. 10 (1973), 256–290,
  DOI `10.1016/0001-8708(73)90110-2`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

section LineProcessDefs

/-- Normal-offset parameter cylinder $\mathcal{D} = [0, 2\pi) \times (0, \infty)$ for planar
lines. -/
@[expose] def plpParameterDomain : Set (ℝ × ℝ) :=
  Set.Ico 0 (2 * Real.pi) ×ˢ Set.Ioi 0

/-- Definitional equation for `PaperLib.ProbabilityTheory.plpParameterDomain`. -/
lemma plpParameterDomain_def :
    plpParameterDomain = Set.Ico 0 (2 * Real.pi) ×ˢ Set.Ioi 0 := rfl

/-- `PaperLib.ProbabilityTheory.plpParameterDomain` is Borel measurable in
$\mathbb{R} \times \mathbb{R}$. -/
@[measurability]
theorem measurableSet_plpParameterDomain : MeasurableSet plpParameterDomain :=
  measurableSet_Ico.prod measurableSet_Ioi

/-- Homogeneous Poisson line process intensity measure
$\lambda_{\mathrm{L}} \cdot (\lambda_1|_{[0, 2\pi)} \otimes \lambda_1|_{(0, \infty)})$ on
$\mathbb{R} \times \mathbb{R}$. -/
@[expose] def plpIntensityMeasure (lamL : ℝ) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal lamL • (volume.prod volume).restrict plpParameterDomain

/-- Definitional equation for `PaperLib.ProbabilityTheory.plpIntensityMeasure`. -/
lemma plpIntensityMeasure_def (lamL : ℝ) :
    plpIntensityMeasure lamL =
      ENNReal.ofReal lamL • (volume.prod volume).restrict plpParameterDomain := rfl

/-- `PaperLib.ProbabilityTheory.plpIntensityMeasure lamL` is σ-finite for every
$\lambda_{\mathrm{L}} \in \mathbb{R}$. -/
instance instSigmaFinitePlpIntensityMeasure (lamL : ℝ) :
    SigmaFinite (plpIntensityMeasure lamL) := by
  have heq : plpIntensityMeasure lamL =
      Real.toNNReal lamL • (volume.prod volume).restrict plpParameterDomain := by
    ext s _
    rw [plpIntensityMeasure_def, smul_apply, smul_apply, smul_eq_mul]
    rfl
  rw [heq]
  infer_instance

/-- A random measure `Φ_L` under `P` is a **homogeneous planar Poisson line process** of intensity
`lamL` if `Φ_L` is a Poisson random measure on $\mathbb{R} \times \mathbb{R}$ with intensity
`PaperLib.ProbabilityTheory.plpIntensityMeasure lamL`. -/
@[expose] def IsPoissonLineProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Φ_L : Ω → Measure (ℝ × ℝ)) (lamL : ℝ) : Prop :=
  TauCeti.Probability.IsPoissonRandomMeasure P Φ_L (plpIntensityMeasure lamL)

/-- Definitional equation for `PaperLib.ProbabilityTheory.IsPoissonLineProcess`. -/
theorem isPoissonLineProcess_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Φ_L : Ω → Measure (ℝ × ℝ)) (lamL : ℝ) :
    IsPoissonLineProcess P Φ_L lamL =
      TauCeti.Probability.IsPoissonRandomMeasure P Φ_L (plpIntensityMeasure lamL) := rfl

/-- Logical characterization of `PaperLib.ProbabilityTheory.IsPoissonLineProcess`. -/
theorem isPoissonLineProcess_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lamL : ℝ} :
    IsPoissonLineProcess P Φ_L lamL ↔
      TauCeti.Probability.IsPoissonRandomMeasure P Φ_L (plpIntensityMeasure lamL) := Iff.rfl

/-- The underlying measure `P` of a homogeneous Poisson line process is a probability measure. -/
theorem IsPoissonLineProcess.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lamL : ℝ}
    (h : IsPoissonLineProcess P Φ_L lamL) : IsProbabilityMeasure P :=
  TauCeti.Probability.IsPoissonRandomMeasure.isProbabilityMeasure h

/-- A homogeneous Poisson line process `Φ_L` is Giry-measurable. -/
@[fun_prop]
theorem IsPoissonLineProcess.measurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lamL : ℝ}
    (h : IsPoissonLineProcess P Φ_L lamL) : Measurable Φ_L :=
  TauCeti.Probability.IsPoissonRandomMeasure.measurable h

/-- One-dimensional arc-length measure $\sigma_{\theta, r} = (\gamma_{\theta, r})_\# \lambda_1$
supported on `PaperLib.Geometry.planarLineCarrier θ r`. -/
@[expose] def planarLineMeasure (p : ℝ × ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.map (PaperLib.Geometry.planarLineParam p.1 p.2)

/-- Definitional equation for `PaperLib.ProbabilityTheory.planarLineMeasure`. -/
lemma planarLineMeasure_def (p : ℝ × ℝ) :
    planarLineMeasure p = volume.map (PaperLib.Geometry.planarLineParam p.1 p.2) := rfl

/-- Evaluating `PaperLib.ProbabilityTheory.planarLineMeasure p` on a Borel set
$S \subseteq \mathbb{R}^2$ returns `PaperLib.Geometry.planarChordLengthENN S p.1 p.2`. -/
@[simp, grind =]
theorem planarLineMeasure_apply (p : ℝ × ℝ) {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) :
    planarLineMeasure p S = PaperLib.Geometry.planarChordLengthENN S p.1 p.2 := by
  rw [planarLineMeasure_def, Measure.map_apply
    (PaperLib.Geometry.isometry_planarLineParam p.1 p.2).continuous.measurable hS,
    PaperLib.Geometry.planarChordLengthENN_def]

/-- Integration against `PaperLib.ProbabilityTheory.planarLineMeasure p` reduces to one-dimensional
Lebesgue integration along `PaperLib.Geometry.planarLineParam p.1 p.2`. -/
@[simp, grind =]
theorem lintegral_planarLineMeasure (p : ℝ × ℝ)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂planarLineMeasure p =
      ∫⁻ v : ℝ, f (PaperLib.Geometry.planarLineParam p.1 p.2 v) := by
  rw [planarLineMeasure_def,
    lintegral_map hf (PaperLib.Geometry.isometry_planarLineParam p.1 p.2).continuous.measurable]

/-- The arc-length measure map $p \mapsto \sigma_p$ is Giry-measurable. -/
@[fun_prop]
theorem measurable_planarLineMeasure : Measurable planarLineMeasure :=
  TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry
    (f := fun p : ℝ × ℝ ↦ PaperLib.Geometry.planarLineParam p.1 p.2)
    (PaperLib.Geometry.measurable_planarLineParam.comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))

/-- `PaperLib.ProbabilityTheory.planarLineMeasure p` is σ-finite for every
$p \in \mathbb{R} \times \mathbb{R}$. -/
instance instSigmaFinitePlanarLineMeasure (p : ℝ × ℝ) : SigmaFinite (planarLineMeasure p) :=
  (PaperLib.Geometry.isometry_planarLineParam p.1 p.2).isClosedEmbedding
    |>.measurableEmbedding.sigmaFinite_map

/-- Line-directed Poisson intensity measure $\Lambda_{\mathrm{L}}(\lambda_{\mathrm{P}}, \mu_L) =
\lambda_{\mathrm{P}} \int \sigma_p \,\mu_L(dp)$ on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def plcpDirectedMeasure (lamP : ℝ) (μ_L : Measure (ℝ × ℝ)) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  ENNReal.ofReal lamP • μ_L.bind planarLineMeasure

/-- Definitional equation for `PaperLib.ProbabilityTheory.plcpDirectedMeasure`. -/
lemma plcpDirectedMeasure_def (lamP : ℝ) (μ_L : Measure (ℝ × ℝ)) :
    plcpDirectedMeasure lamP μ_L = ENNReal.ofReal lamP • μ_L.bind planarLineMeasure := rfl

/-- Evaluating `PaperLib.ProbabilityTheory.plcpDirectedMeasure lamP μ_L` on a Borel set
$S \subseteq \mathbb{R}^2$ integrates chord lengths against $\mu_L$. -/
@[simp, grind =]
theorem plcpDirectedMeasure_apply (lamP : ℝ) (μ_L : Measure (ℝ × ℝ))
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S) :
    plcpDirectedMeasure lamP μ_L S =
      ENNReal.ofReal lamP *
        ∫⁻ p : ℝ × ℝ, PaperLib.Geometry.planarChordLengthENN S p.1 p.2 ∂μ_L := by
  rw [plcpDirectedMeasure_def, smul_apply, smul_eq_mul,
    Measure.bind_apply hS measurable_planarLineMeasure.aemeasurable]
  simp_rw [planarLineMeasure_apply _ hS]

/-- `PaperLib.ProbabilityTheory.plcpDirectedMeasure lamP` is Giry-measurable. -/
@[fun_prop]
theorem measurable_plcpDirectedMeasure (lamP : ℝ) : Measurable (plcpDirectedMeasure lamP) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  simp_rw [plcpDirectedMeasure_apply _ _ hS]
  exact (Measure.measurable_lintegral
    (PaperLib.Geometry.measurable_planarChordLengthENN hS)).const_mul _

/-- Integration against `PaperLib.ProbabilityTheory.plcpDirectedMeasure lamP μ_L` expands along
lines. -/
@[simp, grind =]
theorem lintegral_plcpDirectedMeasure (lamP : ℝ) (μ_L : Measure (ℝ × ℝ))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂plcpDirectedMeasure lamP μ_L =
      ENNReal.ofReal lamP *
        ∫⁻ p : ℝ × ℝ, (∫⁻ v : ℝ, f (PaperLib.Geometry.planarLineParam p.1 p.2 v)) ∂μ_L := by
  rw [plcpDirectedMeasure_def, lintegral_smul_measure, smul_eq_mul,
    Measure.lintegral_bind measurable_planarLineMeasure.aemeasurable hf.aemeasurable]
  simp_rw [lintegral_planarLineMeasure _ hf]

/-- Marked line-directed Poisson intensity measure on `EuclideanSpace ℝ (Fin 2) × M`, attaching
independent marks drawn from `ν` to each point along every line. -/
@[expose] def markedPlcpDirectedMeasure {M : Type*} [MeasurableSpace M] (lamP : ℝ) (ν : Measure M)
    (μ_L : Measure (ℝ × ℝ)) : Measure (EuclideanSpace ℝ (Fin 2) × M) :=
  ENNReal.ofReal lamP • μ_L.bind (fun p ↦ (planarLineMeasure p).prod ν)

/-- Definitional equation for `PaperLib.ProbabilityTheory.markedPlcpDirectedMeasure`. -/
lemma markedPlcpDirectedMeasure_def {M : Type*} [MeasurableSpace M] (lamP : ℝ) (ν : Measure M)
    (μ_L : Measure (ℝ × ℝ)) :
    markedPlcpDirectedMeasure lamP ν μ_L =
      ENNReal.ofReal lamP • μ_L.bind (fun p ↦ (planarLineMeasure p).prod ν) := rfl

private lemma measurable_planarLineMeasure_prod {M : Type*} [MeasurableSpace M]
    (ν : Measure M) [SFinite ν] :
    Measurable (fun p : ℝ × ℝ ↦ (planarLineMeasure p).prod ν) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have hsec : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ ν (Prod.mk x ⁻¹' A) :=
    measurable_measure_prodMk_left hA
  have hcomp : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
      ν (Prod.mk (PaperLib.Geometry.planarLineParam q.1.1 q.1.2 q.2) ⁻¹' A)) :=
    hsec.comp (PaperLib.Geometry.measurable_planarLineParam.comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have heq : (fun p : ℝ × ℝ ↦ ((planarLineMeasure p).prod ν) A) = fun p : ℝ × ℝ ↦
      ∫⁻ v : ℝ, ν (Prod.mk (PaperLib.Geometry.planarLineParam p.1 p.2 v) ⁻¹' A) := by
    ext p
    rw [Measure.prod_apply hA, lintegral_planarLineMeasure p hsec]
  exact heq ▸ hcomp.lintegral_prod_right'

/-- `PaperLib.ProbabilityTheory.markedPlcpDirectedMeasure lamP ν` is Giry-measurable whenever `ν`
is s-finite. -/
@[fun_prop]
theorem measurable_markedPlcpDirectedMeasure {M : Type*} [MeasurableSpace M]
    (lamP : ℝ) (ν : Measure M) [SFinite ν] :
    Measurable (markedPlcpDirectedMeasure lamP ν) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have heval : (fun μ : Measure (ℝ × ℝ) ↦ markedPlcpDirectedMeasure lamP ν μ A) =
      fun μ ↦ ENNReal.ofReal lamP * (μ.bind (fun p ↦ (planarLineMeasure p).prod ν)) A := by
    ext μ
    rw [markedPlcpDirectedMeasure_def, smul_apply, smul_eq_mul]
  rw [heval]
  exact ((Measure.measurable_coe hA).comp
    (Measure.measurable_bind' (measurable_planarLineMeasure_prod ν))).const_mul _

/-- Integration of a measurable nonnegative function against
`PaperLib.ProbabilityTheory.markedPlcpDirectedMeasure lamP ν μ_L`. -/
@[simp, grind =]
theorem lintegral_markedPlcpDirectedMeasure {M : Type*} [MeasurableSpace M]
    (lamP : ℝ) (ν : Measure M) [SFinite ν] (μ_L : Measure (ℝ × ℝ))
    {f : EuclideanSpace ℝ (Fin 2) × M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂markedPlcpDirectedMeasure lamP ν μ_L =
      ENNReal.ofReal lamP *
        ∫⁻ p : ℝ × ℝ,
          (∫⁻ v : ℝ, ∫⁻ m : M, f (PaperLib.Geometry.planarLineParam p.1 p.2 v, m) ∂ν) ∂μ_L := by
  rw [markedPlcpDirectedMeasure_def, lintegral_smul_measure, smul_eq_mul,
    Measure.lintegral_bind (measurable_planarLineMeasure_prod ν).aemeasurable hf.aemeasurable]
  congr 1
  refine lintegral_congr fun p ↦ ?_
  rw [lintegral_prod _ hf.aemeasurable]
  exact lintegral_planarLineMeasure p hf.lintegral_prod_right'

end LineProcessDefs

section CampbellAndCox

/-- **Campbell chord-length identity for a homogeneous Poisson line process** (extended-real form):
if `Φ_L` is a homogeneous Poisson line process of intensity $\lambda_{\mathrm{L}} \ge 0$ under `P`,
then for every Borel set $S \subseteq \mathbb{R}^2$,
$\mathbb{E}[\int \ell_S(\theta, r)\,\Phi_{\mathrm{L}}(d(\theta, r))] =
\pi\,\lambda_{\mathrm{L}}\,\lambda_2(S)$. -/
theorem lintegral_totalChordLength_poissonLineProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lamL : ℝ} (hlam : 0 ≤ lamL)
    (hPLP : IsPoissonLineProcess P Φ_L lamL) {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) :
    ∫⁻ ω, ∫⁻ p : ℝ × ℝ, PaperLib.Geometry.planarChordLengthENN S p.1 p.2 ∂Φ_L ω ∂P =
      ENNReal.ofReal (Real.pi * lamL) * volume S := by
  rw [TauCeti.Probability.IsPoissonRandomMeasure.lintegral_lintegral_eq hPLP
      (PaperLib.Geometry.measurable_planarChordLengthENN hS),
    plpIntensityMeasure_def, lintegral_smul_measure, smul_eq_mul, plpParameterDomain_def,
    ← Measure.prod_restrict,
    lintegral_prod _ (PaperLib.Geometry.measurable_planarChordLengthENN hS).aemeasurable,
    PaperLib.Geometry.lintegral_planarChordLengthENN hS, ← mul_assoc,
    ← ENNReal.ofReal_mul hlam, mul_comm lamL Real.pi]

/-- **Campbell chord-length identity for a homogeneous Poisson line process** (real-valued form):
for a finite-volume Borel set $S \subseteq \mathbb{R}^2$,
$\mathbb{E}[(\int \ell_S(\theta, r)\,\Phi_{\mathrm{L}}(d(\theta, r))).\mathrm{toReal}] =
\pi\,\lambda_{\mathrm{L}}\,\lambda_2^{\mathbb{R}}(S)$. -/
theorem integral_totalChordLength_poissonLineProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lamL : ℝ} (hlam : 0 ≤ lamL)
    (hPLP : IsPoissonLineProcess P Φ_L lamL) {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) (hfin : volume S ≠ ⊤) :
    ∫ ω, (∫⁻ p : ℝ × ℝ, PaperLib.Geometry.planarChordLengthENN S p.1 p.2 ∂Φ_L ω).toReal ∂P =
      Real.pi * lamL * volume.real S := by
  have hm : Measurable
      (fun ω ↦ ∫⁻ p : ℝ × ℝ, PaperLib.Geometry.planarChordLengthENN S p.1 p.2 ∂Φ_L ω) :=
    (Measure.measurable_lintegral (PaperLib.Geometry.measurable_planarChordLengthENN hS)).comp
      (TauCeti.Probability.IsPoissonRandomMeasure.measurable hPLP)
  have hlt :
      (∫⁻ ω, ∫⁻ p : ℝ × ℝ, PaperLib.Geometry.planarChordLengthENN S p.1 p.2 ∂Φ_L ω ∂P) ≠ ⊤ := by
    rw [lintegral_totalChordLength_poissonLineProcess hlam hPLP hS]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  rw [integral_toReal hm.aemeasurable (MeasureTheory.ae_lt_top hm hlt),
    lintegral_totalChordLength_poissonLineProcess hlam hPLP hS, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le hlam), measureReal_def]

private lemma isCoxProcess_compProd_partition
    {Ω₀ Y : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Y]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Λ₀ : Ω₀ → Measure Y} (hΛ₀ : Measurable Λ₀)
    {E : ℕ → Set Y} (hE_meas : ∀ n, MeasurableSet (E n))
    (hE_disj : Pairwise (Disjoint on E)) (hE_union : ⋃ n, E n = Set.univ)
    (hfin : ∀ᵐ ω₀ ∂P₀, ∀ n : ℕ, Λ₀ ω₀ (E n) < ⊤) :
    ∃ (κ : Kernel Ω₀ (Measure Y)),
      IsMarkovKernel κ ∧ IsCoxProcess (P₀.compProd κ) Prod.snd (Λ₀ ∘ Prod.fst) := by
  let piece (n : ℕ) (ω₀ : Ω₀) : Measure (Measure Y) :=
    ((Λ₀ ω₀).restrict (E n)).finitePoissonLawOf
  have hpiece_meas (n : ℕ) : Measurable (piece n) :=
    Measure.measurable_finitePoissonLawOf.comp
      ((Measure.measurable_restrict_const (hE_meas n)).comp hΛ₀)
  have hpiece_prob (n : ℕ) (ω₀ : Ω₀) : IsProbabilityMeasure (piece n ω₀) :=
    Measure.instIsProbabilityMeasureFinitePoissonLawOf _
  let pieceProb (n : ℕ) (ω₀ : Ω₀) : ProbabilityMeasure (Measure Y) :=
    ⟨piece n ω₀, hpiece_prob n ω₀⟩
  have hpieceProb_meas : Measurable (fun (ω₀ : Ω₀) (n : ℕ) ↦ pieceProb n ω₀) :=
    Measurable.of_eval fun n ↦ (hpiece_meas n).subtype_mk
  let κ_fun : Ω₀ → Measure (Measure Y) := fun ω₀ ↦
    (Measure.infinitePi fun n ↦ piece n ω₀).map Measure.sum
  have hκ_meas : Measurable κ_fun :=
    (Measure.measurable_map Measure.sum Measure.measurable_sum).comp
      (TauCeti.MeasureTheory.measurable_infinitePi.comp hpieceProb_meas)
  have hκ_markov : IsMarkovKernel (⟨κ_fun, hκ_meas⟩ : Kernel Ω₀ (Measure Y)) :=
    ⟨fun ω₀ ↦ ⟨by
      have huniv : (Set.univ : Set (ℕ → Measure Y)) =
          Set.pi (∅ : Finset ℕ) (fun _ ↦ Set.univ) := by simp
      dsimp only [Kernel.coe_mk, κ_fun]
      rw [Measure.map_apply Measure.measurable_sum .univ, Set.preimage_univ, huniv,
        Measure.infinitePi_pi _ (fun _ h ↦ False.elim (Finset.notMem_empty _ h)),
        Finset.prod_empty]⟩⟩
  refine ⟨⟨κ_fun, hκ_meas⟩, hκ_markov, ?_⟩
  refine isCoxProcess_iff.mpr ⟨inferInstance, measurable_snd, hΛ₀.comp measurable_fst, ?_⟩
  intro h hh f hf
  have hmL : Measurable fun p : Ω₀ × Measure Y ↦
      h (Λ₀ p.1) * (ENNReal.expNeg (∫⁻ y, f y ∂p.2) : ℝ≥0∞) := by fun_prop
  have hmR : Measurable fun p : Ω₀ × Measure Y ↦
      h (Λ₀ p.1) * (ENNReal.expNeg (∫⁻ y, 1 - (ENNReal.expNeg (f y) : ℝ≥0∞) ∂Λ₀ p.1) : ℝ≥0∞) := by
    fun_prop
  dsimp only [Function.comp_apply]
  rw [Measure.lintegral_compProd hmL, Measure.lintegral_compProd hmR]
  refine lintegral_congr_ae (hfin.mono fun ω₀ hω₀ ↦ ?_)
  dsimp only [Kernel.coe_mk, κ_fun]
  rw [lintegral_const_mul _ (Measure.measurable_expNeg_lintegral (N := fun ξ ↦ ξ) measurable_id hf),
    lintegral_const, measure_univ, mul_one]
  congr 1
  have hL (n : ℕ) :
      (Measure.infinitePi fun k ↦ piece k ω₀).laplaceFunctional (fun ξ ↦ ξ n) f =
        (ENNReal.expNeg (∫⁻ y, 1 - (ENNReal.expNeg (f y) : ℝ≥0∞)
          ∂((Λ₀ ω₀).restrict (E n))) : ℝ≥0∞) := by
    have _ : IsFiniteMeasure ((Λ₀ ω₀).restrict (E n)) :=
      isFiniteMeasure_restrict.mpr (hω₀ n).ne
    calc
      _ = (piece n ω₀).laplaceFunctional id f := by
        simpa only [Measure.laplaceFunctional_def, Function.comp_apply, id_eq] using
          (measurePreserving_eval_infinitePi (fun k ↦ piece k ω₀) n).lintegral_comp
            (Measure.measurable_expNeg_lintegral measurable_id hf)
      _ = _ := Measure.laplaceFunctional_finitePoissonLawOf _ hf
  have hsum := (iIndepFun_infinitePi (fun _ : ℕ ↦ measurable_id)).laplaceFunctional_sum_eq_expNeg
    (fun n ↦ measurable_pi_apply n) hf hL
  have hmeas_sum : Measure.sum (fun n ↦ (Λ₀ ω₀).restrict (E n)) = Λ₀ ω₀ := by
    ext A hA
    rw [Measure.sum_apply _ hA]
    simp_rw [Measure.restrict_apply hA]
    rw [← measure_iUnion (fun i j hij ↦ (hE_disj hij).mono inf_le_right inf_le_right)
      (fun n ↦ hA.inter (hE_meas n)), ← Set.inter_iUnion, hE_union, Set.inter_univ]
  rw [hmeas_sum] at hsum
  have hmap_lap : ((Measure.infinitePi fun k ↦ piece k ω₀).map Measure.sum).laplaceFunctional id f =
      (Measure.infinitePi fun k ↦ piece k ω₀).laplaceFunctional Measure.sum f :=
    Measure.laplaceFunctional_map _ Measure.measurable_sum measurable_id hf
  rw [Measure.laplaceFunctional_def] at hmap_lap
  simpa only [id_eq] using hmap_lap.trans hsum

universe u

/-- **Global realization of a marked Poisson line Cox process:** for any $\lambda_{\mathrm{L}}
\ge 0$, $\lambda_{\mathrm{P}} \ge 0$, and probability mark measure `ν` on `M`, there exist a
probability space `(Ω, P)` and random measures `(Φ_L, Φ)` such that `Φ_L` is a homogeneous
Poisson line process of intensity $\lambda_{\mathrm{L}}$ and `(Φ, markedPlcpDirectedMeasure lamP ν
∘ Φ_L)` is a directed Cox process on `EuclideanSpace ℝ (Fin 2) × M`. -/
theorem exists_isCoxProcess_markedPlcp {M : Type u} [MeasurableSpace M]
    {lamL lamP : ℝ} (hlamL : 0 ≤ lamL) (ν : Measure M) [IsProbabilityMeasure ν] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Φ_L : Ω → Measure (ℝ × ℝ)) (Φ : Ω → Measure (EuclideanSpace ℝ (Fin 2) × M)),
      IsPoissonLineProcess P Φ_L lamL ∧
        IsCoxProcess P Φ (fun ω ↦ markedPlcpDirectedMeasure lamP ν (Φ_L ω)) := by
  let Ω₀ := Measure (ℝ × ℝ)
  let P₀ : Measure Ω₀ := (plpIntensityMeasure lamL).poissonLaw
  have hPLP₀ : IsPoissonLineProcess P₀ id lamL :=
    TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (plpIntensityMeasure lamL)
  let Y := EuclideanSpace ℝ (Fin 2) × M
  let Λ₀ : Ω₀ → Measure Y := fun ω₀ ↦ markedPlcpDirectedMeasure lamP ν ω₀
  have hΛ₀ : Measurable Λ₀ := measurable_markedPlcpDirectedMeasure lamP ν
  let S : ℕ → Set Y := fun n ↦
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (n + 1 : ℝ) ×ˢ Set.univ
  have hS_meas : ∀ n, MeasurableSet (S n) :=
    fun n ↦ measurableSet_closedBall.prod MeasurableSet.univ
  let E : ℕ → Set Y := disjointed S
  have hE_meas : ∀ n, MeasurableSet (E n) := MeasurableSet.disjointed hS_meas
  have hE_disj : Pairwise (Disjoint on E) := disjoint_disjointed S
  have hE_union : ⋃ n, E n = Set.univ := by
    rw [iUnion_disjointed, Set.eq_univ_iff_forall]
    rintro ⟨x, m⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    refine Set.mem_iUnion.mpr ⟨n, ⟨?_, Set.mem_univ _⟩⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hltS (n : ℕ) : ∀ᵐ ω₀ ∂P₀, Λ₀ ω₀ (S n) < ⊤ := by
    refine MeasureTheory.ae_lt_top ((Measure.measurable_coe (hS_meas n)).comp hΛ₀) ?_
    have heval : (fun ω₀ : Ω₀ ↦ Λ₀ ω₀ (S n)) = fun ω₀ : Ω₀ ↦
        ENNReal.ofReal lamP * ∫⁻ p : ℝ × ℝ,
          PaperLib.Geometry.planarChordLengthENN
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (n + 1 : ℝ)) p.1 p.2 ∂ω₀ := by
      ext ω₀
      rw [← lintegral_indicator_one (hS_meas n), lintegral_markedPlcpDirectedMeasure lamP ν ω₀
        (measurable_one.indicator (hS_meas n))]
      congr 1
      refine lintegral_congr fun p ↦ ?_
      have h1 : ∀ v : ℝ, (∫⁻ m : M, (S n).indicator 1
          (PaperLib.Geometry.planarLineParam p.1 p.2 v, m) ∂ν) =
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (n + 1 : ℝ)).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) (PaperLib.Geometry.planarLineParam p.1 p.2 v) := fun v ↦ by
        by_cases hv : PaperLib.Geometry.planarLineParam p.1 p.2 v ∈
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (n + 1 : ℝ)
        · have h2 : (∫⁻ m : M, (S n).indicator 1
              (PaperLib.Geometry.planarLineParam p.1 p.2 v, m) ∂ν) =
              ∫⁻ _ : M, (1 : ℝ≥0∞) ∂ν :=
            lintegral_congr fun m ↦ Set.indicator_of_mem (Set.mk_mem_prod hv (Set.mem_univ m)) _
          rw [h2, lintegral_const, measure_univ, one_mul, Set.indicator_of_mem hv]
        · have h2 : (∫⁻ m : M, (S n).indicator 1
              (PaperLib.Geometry.planarLineParam p.1 p.2 v, m) ∂ν) =
              ∫⁻ _ : M, (0 : ℝ≥0∞) ∂ν :=
            lintegral_congr fun m ↦ Set.indicator_of_notMem (fun h ↦ hv (Set.mem_prod.mp h).1) _
          rw [h2, lintegral_zero, Set.indicator_of_notMem hv]
      simp_rw [h1]
      have hlen : (∫⁻ v : ℝ,
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (n + 1 : ℝ)).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) (PaperLib.Geometry.planarLineParam p.1 p.2 v)) =
          PaperLib.Geometry.planarChordLengthENN
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (n + 1 : ℝ)) p.1 p.2 := by
        rw [PaperLib.Geometry.planarChordLengthENN_def,
          ← lintegral_indicator_one
            ((PaperLib.Geometry.isometry_planarLineParam p.1 p.2).continuous.measurable
              measurableSet_closedBall)]
        refine lintegral_congr fun v ↦ ?_
        by_cases hv : PaperLib.Geometry.planarLineParam p.1 p.2 v ∈
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (n + 1 : ℝ)
        · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (Set.mem_preimage.mpr hv)]
          rfl
        · rw [Set.indicator_of_notMem hv,
            Set.indicator_of_notMem (fun h ↦ hv (Set.mem_preimage.mp h))]
      rw [hlen]
    have htot := lintegral_totalChordLength_poissonLineProcess hlamL hPLP₀
      (measurableSet_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (ε := (n + 1 : ℝ)))
    dsimp only [id_eq] at htot
    have hmeas_len : Measurable (fun ω₀ : Ω₀ ↦ ∫⁻ p : ℝ × ℝ,
        PaperLib.Geometry.planarChordLengthENN
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (n + 1 : ℝ)) p.1 p.2 ∂ω₀) :=
      Measure.measurable_lintegral
        (PaperLib.Geometry.measurable_planarChordLengthENN measurableSet_closedBall)
    rw [heval, lintegral_const_mul (ENNReal.ofReal lamP) hmeas_len, htot,
      EuclideanSpace.volume_closedBall_fin_two 0 (n + 1 : ℝ)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top))
  have hfin : ∀ᵐ ω₀ ∂P₀, ∀ n : ℕ, Λ₀ ω₀ (E n) < ⊤ := by
    rw [ae_all_iff]
    intro n
    filter_upwards [hltS n] with ω₀ hω₀
    exact lt_of_le_of_lt (measure_mono (disjointed_subset S n)) hω₀
  obtain ⟨κ, hκ, hCox⟩ := isCoxProcess_compProd_partition hΛ₀ hE_meas hE_disj hE_union hfin
  refine ⟨Ω₀ × Measure Y, inferInstance, P₀.compProd κ, Prod.fst, Prod.snd, ?_, hCox⟩
  exact TauCeti.Probability.IsPoissonRandomMeasure.of_identDistrib hPLP₀ measurable_fst
    ⟨measurable_id.aemeasurable, measurable_fst.aemeasurable, by
      rw [Measure.map_id]; exact (Measure.fst_compProd P₀ κ).symm⟩

/-- **Global realization of an unmarked homogeneous Poisson line Cox process** on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_isCoxProcess_plcp {lamL lamP : ℝ} (hlamL : 0 ≤ lamL) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Φ_L : Ω → Measure (ℝ × ℝ)) (Φ : Ω → Measure (EuclideanSpace ℝ (Fin 2))),
      IsPoissonLineProcess P Φ_L lamL ∧
        IsCoxProcess P Φ (fun ω ↦ plcpDirectedMeasure lamP (Φ_L ω)) := by
  classical
  let ν : Measure Unit := Measure.dirac ()
  obtain ⟨Ω, instΩ, P, Φ_L, Φm, hPLP, hCox⟩ :=
    exists_isCoxProcess_markedPlcp (lamP := lamP) hlamL ν
  refine ⟨Ω, instΩ, P, Φ_L, fun ω ↦ (Φm ω).map Prod.fst, hPLP, ?_⟩
  have hmap : (fun ω ↦ (markedPlcpDirectedMeasure lamP ν (Φ_L ω)).map Prod.fst) =
      fun ω ↦ plcpDirectedMeasure lamP (Φ_L ω) := by
    ext ω S hS
    rw [Measure.map_apply measurable_fst hS, markedPlcpDirectedMeasure_def, smul_apply,
      smul_eq_mul, Measure.bind_apply (measurable_fst hS)
        (measurable_planarLineMeasure_prod ν).aemeasurable,
      plcpDirectedMeasure_apply _ _ hS]
    congr 1
    refine lintegral_congr fun p ↦ ?_
    rw [Measure.prod_apply (measurable_fst hS)]
    have hpre : ∀ x : EuclideanSpace ℝ (Fin 2), (Prod.mk (β := Unit) x) ⁻¹' (Prod.fst ⁻¹' S) =
        if x ∈ S then Set.univ else ∅ := fun x ↦ by
      by_cases hx : x ∈ S <;> ext u <;> simp [hx]
    simp_rw [hpre]
    have h1 : (∫⁻ x : EuclideanSpace ℝ (Fin 2),
        ν (if x ∈ S then Set.univ else ∅) ∂planarLineMeasure p) =
        ∫⁻ x : EuclideanSpace ℝ (Fin 2),
          S.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) x ∂planarLineMeasure p := by
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ S <;> simp [hx, ν]
    rw [h1, lintegral_indicator_one hS, planarLineMeasure_apply p hS]
  simpa only [hmap] using hCox.map measurable_fst

/-- **Laplace functional of a marked homogeneous Poisson line Cox process:** for any
`IsPoissonLineProcess P Φ_L lamL` ($\lambda_{\mathrm{L}} \ge 0$), $\lambda_{\mathrm{P}} \ge 0$,
probability mark law `ν`, and directed Cox process `(Φ, markedPlcpDirectedMeasure lamP ν ∘ Φ_L)`,
the Laplace functional at any measurable $f : \mathbb{R}^2 \times M \to [0, \infty]$ equals
$$\exp\!\left(-\lambda_{\mathrm{L}} \int_{[0, 2\pi)} \int_{(0, \infty)} \left(1 -
\exp\!\left(-\lambda_{\mathrm{P}} \int_{\mathbb{R}} \int_M
(1 - e^{-f(\gamma_{\theta, r}(v), m)})\,\nu(dm)\,dv\right)\right)\,dr\,d\theta\right).$$ -/
theorem lintegral_expNeg_markedPlcp {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)}
    {Φ : Ω → Measure (EuclideanSpace ℝ (Fin 2) × M)} {lamL lamP : ℝ}
    {ν : Measure M} [IsProbabilityMeasure ν]
    (hPLP : IsPoissonLineProcess P Φ_L lamL)
    (hCox : IsCoxProcess P Φ (fun ω ↦ markedPlcpDirectedMeasure lamP ν (Φ_L ω)))
    {f : EuclideanSpace ℝ (Fin 2) × M → ℝ≥0∞} (hf : Measurable f) :
    P.laplaceFunctional Φ f =
      (ENNReal.expNeg (ENNReal.ofReal lamL *
        ∫⁻ θ in Set.Ico 0 (2 * Real.pi), ∫⁻ r in Set.Ioi 0,
          (1 - (ENNReal.expNeg (ENNReal.ofReal lamP *
            ∫⁻ v : ℝ, ∫⁻ m : M,
              (1 - (ENNReal.expNeg (f (PaperLib.Geometry.planarLineParam θ r v, m)) : ℝ≥0∞)) ∂ν) :
            ℝ≥0∞))) : ℝ≥0∞) := by
  rw [hCox.laplaceFunctional_eq hf]
  let g_line : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal lamP *
    ∫⁻ v : ℝ, ∫⁻ m : M,
      (1 - (ENNReal.expNeg (f (PaperLib.Geometry.planarLineParam p.1 p.2 v, m)) : ℝ≥0∞)) ∂ν
  have hf_sub : Measurable (fun q : EuclideanSpace ℝ (Fin 2) × M ↦
      1 - (ENNReal.expNeg (f q) : ℝ≥0∞)) :=
    measurable_const.sub (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hf))
  have hg_line : Measurable g_line := by
    have hf1 : Measurable (fun q : ((ℝ × ℝ) × ℝ) × M ↦
        1 - (ENNReal.expNeg
          (f (PaperLib.Geometry.planarLineParam q.1.1.1 q.1.1.2 q.1.2, q.2)) : ℝ≥0∞)) :=
      hf_sub.comp ((PaperLib.Geometry.measurable_planarLineParam.comp
        ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
            (measurable_snd.comp measurable_fst)))).prodMk measurable_snd)
    exact (hf1.lintegral_prod_right'.lintegral_prod_right').const_mul _
  have hg_sub :
      Measurable (fun a : ℝ × ℝ ↦ 1 - (ENNReal.expNeg (g_line a) : ℝ≥0∞)) :=
    measurable_const.sub
      (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hg_line))
  have hinner (ω : Ω) :
      (∫⁻ q : EuclideanSpace ℝ (Fin 2) × M,
          1 - (ENNReal.expNeg (f q) : ℝ≥0∞) ∂markedPlcpDirectedMeasure lamP ν (Φ_L ω)) =
        ∫⁻ p : ℝ × ℝ, g_line p ∂Φ_L ω := by
    rw [lintegral_markedPlcpDirectedMeasure lamP ν (Φ_L ω) hf_sub]
    have hg1 : Measurable (fun p : ℝ × ℝ ↦ ∫⁻ v : ℝ, ∫⁻ m : M,
        1 - (ENNReal.expNeg
          (f (PaperLib.Geometry.planarLineParam p.1 p.2 v, m)) : ℝ≥0∞) ∂ν) := by
      have hf1 : Measurable (fun q : ((ℝ × ℝ) × ℝ) × M ↦
          1 - (ENNReal.expNeg
            (f (PaperLib.Geometry.planarLineParam q.1.1.1 q.1.1.2 q.1.2, q.2)) : ℝ≥0∞)) :=
        hf_sub.comp ((PaperLib.Geometry.measurable_planarLineParam.comp
          ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
            ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
              (measurable_snd.comp measurable_fst)))).prodMk measurable_snd)
      exact hf1.lintegral_prod_right'.lintegral_prod_right'
    rw [← lintegral_const_mul _ hg1]
  simp_rw [hinner]
  rw [← Measure.laplaceFunctional_def (N := Φ_L) (f := g_line),
    TauCeti.Probability.IsPoissonRandomMeasure.laplaceFunctional_eq_expNeg hPLP hg_line,
    plpIntensityMeasure_def, lintegral_smul_measure, smul_eq_mul,
    plpParameterDomain_def, ← Measure.prod_restrict,
    lintegral_prod _ hg_sub.aemeasurable]

/- **Positive intended-domain witness:** unit-intensity marked PLCP with unit-rate exponential
marks on `EuclideanSpace ℝ (Fin 2) × ℝ`, verifying `IsCoxProcess` and evaluating the expected
total line length in the unit disk $\overline{B}(0, 1)$ to $\pi^2$. -/
private theorem exists_isCoxProcess_plcp_real :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Φ_L : Ω → Measure (ℝ × ℝ)) (Φ : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)),
      IsPoissonLineProcess P Φ_L 1 ∧
        IsCoxProcess P Φ
          (fun ω ↦ markedPlcpDirectedMeasure 1 (TauCeti.Probability.nnrealExpMeasure 1 |>.map
            (NNReal.toReal : ℝ≥0 → ℝ)) (Φ_L ω)) ∧
        ∫⁻ ω, ∫⁻ p : ℝ × ℝ,
          PaperLib.Geometry.planarChordLengthENN
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) p.1 p.2
            ∂Φ_L ω ∂P = ENNReal.ofReal (Real.pi ^ 2) := by
  let ν : Measure ℝ :=
    (TauCeti.Probability.nnrealExpMeasure 1).map (NNReal.toReal : ℝ≥0 → ℝ)
  have hprob_nn : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have hprob : IsProbabilityMeasure ν := inferInstance
  obtain ⟨Ω, instΩ, P, Φ_L, Φ, hPLP, hCox⟩ := exists_isCoxProcess_markedPlcp zero_le_one ν
  refine ⟨Ω, instΩ, P, Φ_L, Φ, hPLP, hCox, ?_⟩
  rw [lintegral_totalChordLength_poissonLineProcess zero_le_one hPLP measurableSet_closedBall,
    EuclideanSpace.volume_closedBall_fin_two 0 1, mul_comm]
  simp [← ENNReal.ofReal_mul Real.pi_pos.le, sq]

/- **Negative witness:** the deterministic zero point configuration $\delta_0$ on
$\mathbb{R} \times \mathbb{R}$ is not a homogeneous Poisson line process of intensity $1$. -/
private theorem not_isPoissonLineProcess_dirac_zero :
    ¬ IsPoissonLineProcess (Measure.dirac (0 : Measure (ℝ × ℝ))) id 1 := by
  intro hPLP
  have hA : MeasurableSet (Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc (0 : ℝ) 1) :=
    measurableSet_Ico.prod measurableSet_Ioc
  have hvoid := hPLP.voidProb_eq hA
  have hmeas_void : MeasurableSet {ω : Measure (ℝ × ℝ) |
      id ω (Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc (0 : ℝ) 1) = 0} :=
    measurableSet_eq_fun (Measure.measurable_coe hA) measurable_const
  have hlhs : (Measure.dirac (0 : Measure (ℝ × ℝ))).voidProb id
      (Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc (0 : ℝ) 1) = 1 := by
    rw [Measure.voidProb_def, Measure.dirac_apply' _ hmeas_void]
    simp
  have hrhs : plpIntensityMeasure 1 (Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc (0 : ℝ) 1) =
      ENNReal.ofReal (2 * Real.pi) := by
    have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Ioi 0 = Set.Ioc 0 1 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi, and_iff_left_iff_imp]
      exact fun h ↦ h.1
    rw [plpIntensityMeasure_def, ENNReal.ofReal_one, one_smul, plpParameterDomain_def,
      Measure.restrict_apply hA, Set.prod_inter_prod, Set.inter_self, hinter,
      Measure.prod_prod, Real.volume_Ico, Real.volume_Ioc, sub_zero, sub_zero,
      ENNReal.ofReal_one, mul_one]
  rw [hlhs, hrhs] at hvoid
  have hne : (ENNReal.expNeg (ENNReal.ofReal (2 * Real.pi)) : ℝ≥0∞) ≠ 1 := by
    intro heq
    have hpos : ENNReal.ofReal (2 * Real.pi) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
    have hlt := ENNReal.expNeg_lt_one hpos
    rw [heq] at hlt
    exact lt_irrefl 1 hlt
  exact hne hvoid.symm

end CampbellAndCox

end PaperLib.ProbabilityTheory
