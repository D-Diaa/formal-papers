module

public import PaperLib.Dynamics.Flow.BowenPotential.Pressure
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Data.EReal.Operations

/-!
# Flow Pressure Duality, Equilibrium Existence, Upper LDP Bounds, and Birkhoff Smoothing

Reusable thermodynamic-formalism infrastructure on compact spaces and continuous-time flows:
(1) generalized Fenchel–Legendre duality (`shiftedPressure`, `fenchelRate`, `fenchelEntropy` in
`EReal`, unconditional duality, weak* semicontinuity, convexity/concavity, tangent-functional zero
set, 1-Lipschitz and line-convexity pressure laws); (2) upper semicontinuity, Walters equilibrium
attainment, and weak* approximation stability (`probFreeEnergy`, `IsEquilibriumStateOn`);
(3) compact finite-open-cover upper large-deviation bound (Giry measurability, `ℝ≥0∞` exponential
Markov, abstract/closed/continuous-time upper LDP); (4) flow cohomology and Birkhoff smoothing
(`birkhoffAvgPotential`, `birkhoffSmoothingTransfer`, $C^1$ orbit smoothing, exact coboundary
identity, sharp bound `M * |T| / 2`, joint continuity, `IsFlowCohomologousOn`); (5) non-vacuous
`Fin 2` Gibbs/Shannon witnesses (`binaryGibbsPressure`, `binaryShannonEntropy`).

## Main declarations

* Duality: `shiftedPressure`, `fenchelRate`, `fenchelEntropy`, `fenchelRate_eq_sub_fenchelEntropy`,
  `fenchelRate_add_integral_add_fenchelEntropy`, `lowerSemicontinuous_fenchelRate`,
  `upperSemicontinuous_fenchelEntropy`, `fenchelRate_convexComb_le`, `le_fenchelEntropy_convexComb`,
  `le_fenchelEntropy_of_freeEnergy_le`, `fenchelRate_eq_of_fenchelEntropy_eq`,
  `fenchelRate_eq_zero_iff`, `fenchelRate_eq_zero_iff_fenchelEntropy_eq`,
  `abs_sub_le_norm_of_mono_add_const`, `lipschitzWith_one_of_mono_add_const`,
  `convexOn_line_of_convexOn`, `convexOn_ray_of_convexOn`.
* Equilibrium: `probFreeEnergy`, `IsEquilibriumStateOn`, `upperSemicontinuousOn_probFreeEnergy`,
  `exists_isEquilibriumStateOn_of_isCompact`, `isEquilibriumStateOn_of_mapClusterPt_ge`,
  `isEquilibriumStateOn_of_mapClusterPt_tendsto`,
  `exists_mapClusterPt_and_isEquilibriumStateOn_of_isCompact`,
  `exists_mapClusterPt_and_isEquilibriumStateOn_of_isClosed`.
* Upper LDP: `exists_finset_subset_iUnion_fenchelRate`,
  `exists_finset_subset_iUnion_fenchelRate_of_isClosed`, `measurable_integral_continuousMap`,
  `exp_mul_measure_gt_le_lintegral`, `limsup_inv_mul_log_le_neg_iInf_fenchelRate_of_isCompact`,
  `limsup_inv_mul_log_le_neg_iInf_fenchelRate_of_isClosed`,
  `limsup_inv_mul_log_atTop_le_neg_iInf_fenchelRate`.
* Smoothing: `birkhoffAvgPotential`, `birkhoffSmoothingTransfer`,
  `hasDerivAt_birkhoffAvgPotential_orbit`, `isOrbitContinuous_birkhoffAvgPotential`,
  `flowBirkhoffIntegral_birkhoffAvgPotential_sub`, `abs_birkhoffSmoothingTransfer_le`,
  `isFlowCohomologousOn_birkhoffAvgPotential`, `continuous_birkhoffAvgPotential`,
  `continuous_birkhoffSmoothingTransfer`, `isFlowCohomologousOn_birkhoffAvgPotential_flow`.
* Witnesses: `binaryGibbsPressure`, `binaryShannonEntropy`, `binaryUniformProb`,
  `binaryDiracZeroProb`, `fenchelEntropy_binaryGibbsPressure`,
  `fenchelRate_binaryGibbsPressure_zero_uniform`, `fenchelRate_binaryGibbsPressure_zero_diracZero`,
  `fenchelRate_binaryGibbsPressure_zero_diracZero_pos`, `isEquilibriumStateOn_binaryUniformProb`,
  `not_isEquilibriumStateOn_binaryDiracZeroProb`.
-/

@[expose] public section
open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
namespace Dynamics

private lemma ereal_coe_mul_le_mul_left {a : ℝ} (ha : 0 ≤ a) {x y : EReal} (hxy : x ≤ y) :
    ((a : ℝ) : EReal) * x ≤ ((a : ℝ) : EReal) * y := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simp
  · cases x with
    | bot => simp [EReal.coe_mul_bot_of_pos hpos]
    | top => rw [top_le_iff.mp hxy]
    | coe rx => cases y with
      | bot => exact absurd hxy (not_le_of_gt (EReal.bot_lt_coe rx))
      | top => simp [EReal.coe_mul_top_of_pos hpos]
      | coe ry =>
        rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hxy) hpos.le

private lemma ereal_le_coe_of_forall_pos {x : EReal} {a : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ ((a + ε : ℝ) : EReal)) : x ≤ ((a : ℝ) : EReal) := by
  cases x with
  | bot => exact bot_le
  | top => exact absurd (top_le_iff.mp (h 1 zero_lt_one)) (EReal.coe_ne_top _)
  | coe r =>
    exact EReal.coe_le_coe_iff.mpr <| le_of_forall_pos_le_add fun δ hδ ↦
      EReal.coe_le_coe_iff.mp (h δ hδ)

private lemma hasDerivAt_zero_integral_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ r in (0 : ℝ)..t, f r) (f u) u :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 u)
    (hf.stronglyMeasurableAtFilter volume (𝓝 u)) hf.continuousAt

/-! ### 1. Generalized Fenchel–Legendre Duality on `ProbabilityMeasure X` -/

section ShiftedPressure
variable {X : Type*} [TopologicalSpace X]

/-- Shifted pressure $Q_\varphi(\psi) = P(\varphi + \psi) - P(\varphi)$. -/
def shiftedPressure (P : C(X, ℝ) → ℝ) (φ ψ : C(X, ℝ)) : ℝ := P (φ + ψ) - P φ

lemma shiftedPressure_def (P : C(X, ℝ) → ℝ) (φ ψ : C(X, ℝ)) :
    shiftedPressure P φ ψ = P (φ + ψ) - P φ := rfl

@[simp, grind =] theorem shiftedPressure_zero (P : C(X, ℝ) → ℝ) (φ : C(X, ℝ)) :
    shiftedPressure P φ 0 = 0 := by simp [shiftedPressure_def]

/-- Cocycle decomposition of `Dynamics.shiftedPressure` under sequential perturbations. -/
theorem shiftedPressure_add (P : C(X, ℝ) → ℝ) (φ ψ₁ ψ₂ : C(X, ℝ)) :
    shiftedPressure P φ (ψ₁ + ψ₂) =
      shiftedPressure P φ ψ₁ + shiftedPressure P (φ + ψ₁) ψ₂ := by
  simp only [shiftedPressure_def, add_assoc]; ring

/-- Restricting a convex pressure functional on `C(X, ℝ)` to an affine line is convex. -/
theorem convexOn_line_of_convexOn {P : C(X, ℝ) → ℝ} (hP : ConvexOn ℝ Set.univ P)
    (φ ψ : C(X, ℝ)) : ConvexOn ℝ Set.univ (fun t : ℝ ↦ P (φ + t • ψ)) := by
  refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
  have hcomb : φ + (a * s + b * t) • ψ = a • (φ + s • ψ) + b • (φ + t • ψ) := by
    ext x; simp [smul_eq_mul]; linarith [show (a + b) * φ x = φ x by rw [hab, one_mul]]
  simpa [smul_eq_mul, hcomb] using hP.2 (mem_univ (φ + s • ψ)) (mem_univ (φ + t • ψ)) ha hb hab

/-- Restricting a convex pressure functional to a ray $t \mapsto t \varphi$ is convex. -/
theorem convexOn_ray_of_convexOn {P : C(X, ℝ) → ℝ} (hP : ConvexOn ℝ Set.univ P) (φ : C(X, ℝ)) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ P (t • φ)) := by
  simpa using convexOn_line_of_convexOn hP 0 φ
end ShiftedPressure

section PressureLipschitz
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- A monotone, translation-equivariant functional on `C(X, ℝ)` is 1-Lipschitz in sup-norm. -/
theorem abs_sub_le_norm_of_mono_add_const {P : C(X, ℝ) → ℝ} (hmono : Monotone P)
    (hshift : ∀ (φ : C(X, ℝ)) (c : ℝ), P (φ + ContinuousMap.const X c) = P φ + c)
    (φ ψ : C(X, ℝ)) : |P φ - P ψ| ≤ ‖φ - ψ‖ := by
  have hle : ∀ u v : C(X, ℝ), P u ≤ P v + ‖u - v‖ := fun u v ↦
    (hmono fun x ↦ by
      have hx : |u x - v x| ≤ ‖u - v‖ := by
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (u - v) x
      change u x ≤ v x + ‖u - v‖; linarith [(abs_le.mp hx).2]).trans_eq (hshift v ‖u - v‖)
  exact abs_le.mpr ⟨by linarith [hle ψ φ, norm_sub_rev φ ψ], by linarith [hle φ ψ]⟩

/-- Bundled `LipschitzWith 1` continuity for a monotone, translation-equivariant functional. -/
theorem lipschitzWith_one_of_mono_add_const {P : C(X, ℝ) → ℝ} (hmono : Monotone P)
    (hshift : ∀ (φ : C(X, ℝ)) (c : ℝ), P (φ + ContinuousMap.const X c) = P φ + c) :
    LipschitzWith 1 P :=
  LipschitzWith.of_dist_le_mul fun φ ψ ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using abs_sub_le_norm_of_mono_add_const hmono hshift φ ψ
end PressureLipschitz

section FenchelDefs
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Fenchel–Legendre rate $I_{P,\varphi}(\mu) = \sup_\psi (\int \psi\,d\mu - Q_\varphi(\psi))$. -/
noncomputable def fenchelRate (P : C(X, ℝ) → ℝ) (φ : C(X, ℝ)) (μ : ProbabilityMeasure X) : EReal :=
  ⨆ ψ : C(X, ℝ), ((∫ x, ψ x ∂μ - shiftedPressure P φ ψ : ℝ) : EReal)

lemma fenchelRate_def (P : C(X, ℝ) → ℝ) (φ : C(X, ℝ)) (μ : ProbabilityMeasure X) :
    fenchelRate P φ μ = ⨆ ψ : C(X, ℝ), ((∫ x, ψ x ∂μ - shiftedPressure P φ ψ : ℝ) : EReal) := rfl

/-- Set-supremum expression for `Dynamics.fenchelRate`. -/
theorem fenchelRate_eq_sSup (P : C(X, ℝ) → ℝ) (φ : C(X, ℝ)) (μ : ProbabilityMeasure X) :
    fenchelRate P φ μ =
      sSup {r : EReal | ∃ ψ : C(X, ℝ), r = ((∫ x, ψ x ∂μ - (P (φ + ψ) - P φ) : ℝ) : EReal)} := by
  rw [fenchelRate_def, ← sSup_range]; congr 1; ext r; simp [shiftedPressure_def, eq_comm]

lemma le_fenchelRate (P : C(X, ℝ) → ℝ) (φ ψ : C(X, ℝ)) (μ : ProbabilityMeasure X) :
    ((∫ x, ψ x ∂μ - shiftedPressure P φ ψ : ℝ) : EReal) ≤ fenchelRate P φ μ :=
  le_iSup (fun χ : C(X, ℝ) ↦ ((∫ x, χ x ∂μ - shiftedPressure P φ χ : ℝ) : EReal)) ψ

@[simp, grind =] lemma fenchelRate_le_iff {P : C(X, ℝ) → ℝ} {φ : C(X, ℝ)} {μ : ProbabilityMeasure X}
    {r : EReal} : fenchelRate P φ μ ≤ r ↔
      ∀ ψ : C(X, ℝ), ((∫ x, ψ x ∂μ - shiftedPressure P φ ψ : ℝ) : EReal) ≤ r := iSup_le_iff

/-- `Dynamics.fenchelRate` is always nonnegative (witnessed by $\psi = 0$). -/
theorem fenchelRate_nonneg (P : C(X, ℝ) → ℝ) (φ : C(X, ℝ)) (μ : ProbabilityMeasure X) :
    0 ≤ fenchelRate P φ μ := by simpa using le_fenchelRate P φ 0 μ

/-- `Dynamics.fenchelRate` never takes the value `⊥`. -/
theorem fenchelRate_ne_bot (P : C(X, ℝ) → ℝ) (φ : C(X, ℝ)) (μ : ProbabilityMeasure X) :
    fenchelRate P φ μ ≠ ⊥ :=
  ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (fenchelRate_nonneg P φ μ))

/-- Dual generalized entropy $\hat{h}_P(\mu) = \inf_\psi (P(\psi) - \int \psi\,d\mu)$. -/
noncomputable def fenchelEntropy (P : C(X, ℝ) → ℝ) (μ : ProbabilityMeasure X) : EReal :=
  ⨅ ψ : C(X, ℝ), ((P ψ - ∫ x, ψ x ∂μ : ℝ) : EReal)

lemma fenchelEntropy_def (P : C(X, ℝ) → ℝ) (μ : ProbabilityMeasure X) :
    fenchelEntropy P μ = ⨅ ψ : C(X, ℝ), ((P ψ - ∫ x, ψ x ∂μ : ℝ) : EReal) := rfl

/-- Set-infimum expression for `Dynamics.fenchelEntropy`. -/
theorem fenchelEntropy_eq_sInf (P : C(X, ℝ) → ℝ) (μ : ProbabilityMeasure X) :
    fenchelEntropy P μ =
      sInf {r : EReal | ∃ ψ : C(X, ℝ), r = ((P ψ - ∫ x, ψ x ∂μ : ℝ) : EReal)} := by
  rw [fenchelEntropy_def, ← sInf_range]; congr 1; ext r; simp [eq_comm]

lemma fenchelEntropy_le (P : C(X, ℝ) → ℝ) (ψ : C(X, ℝ)) (μ : ProbabilityMeasure X) :
    fenchelEntropy P μ ≤ ((P ψ - ∫ x, ψ x ∂μ : ℝ) : EReal) :=
  iInf_le (fun χ : C(X, ℝ) ↦ ((P χ - ∫ x, χ x ∂μ : ℝ) : EReal)) ψ

@[simp, grind =] lemma le_fenchelEntropy_iff {P : C(X, ℝ) → ℝ} {μ : ProbabilityMeasure X}
    {r : EReal} : r ≤ fenchelEntropy P μ ↔
      ∀ ψ : C(X, ℝ), r ≤ ((P ψ - ∫ x, ψ x ∂μ : ℝ) : EReal) := le_iInf_iff

/-- `Dynamics.fenchelEntropy` is bounded above by $P(0)$ and therefore never equals `⊤`. -/
theorem fenchelEntropy_ne_top (P : C(X, ℝ) → ℝ) (μ : ProbabilityMeasure X) :
    fenchelEntropy P μ ≠ ⊤ :=
  ne_of_lt (lt_of_le_of_lt (by simpa using fenchelEntropy_le P 0 μ) (EReal.coe_lt_top (P 0)))

/-- If $h(\mu) + \int \psi\,d\mu \le P(\psi)$ for all $\psi$, then $h(\mu) \le \hat{h}_P(\mu)$. -/
theorem le_fenchelEntropy_of_freeEnergy_le {P : C(X, ℝ) → ℝ} {h : ProbabilityMeasure X → ℝ}
    {μ : ProbabilityMeasure X} (hle : ∀ ψ : C(X, ℝ), h μ + ∫ x, ψ x ∂μ ≤ P ψ) :
    ((h μ : ℝ) : EReal) ≤ fenchelEntropy P μ :=
  le_fenchelEntropy_iff.mpr fun ψ ↦ EReal.coe_le_coe_iff.mpr (le_sub_iff_add_le.mpr (hle ψ))

/-- Tangent-functional law: $I_{P,\varphi}(\mu) = 0$ iff $\int \psi\,d\mu \le Q_\varphi(\psi)$. -/
theorem fenchelRate_eq_zero_iff (P : C(X, ℝ) → ℝ) (φ : C(X, ℝ)) (μ : ProbabilityMeasure X) :
    fenchelRate P φ μ = 0 ↔ ∀ ψ : C(X, ℝ), ∫ x, ψ x ∂μ ≤ shiftedPressure P φ ψ :=
  ⟨fun h0 ψ ↦ by
      have h := (le_fenchelRate P φ ψ μ).trans_eq h0
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at h; linarith,
    fun hle ↦ le_antisymm (fenchelRate_le_iff.mpr fun ψ ↦ by
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; linarith [hle ψ]) (fenchelRate_nonneg P φ μ)⟩
end FenchelDefs

section FenchelCompactDuality
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma integrable_continuousMap (μ : ProbabilityMeasure X) (f : C(X, ℝ)) :
    Integrable (fun x ↦ f x) (μ : Measure X) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integral_convexComb_continuousMap {a b : ℝ≥0∞} (hab : a + b = 1)
    (μ ν : ProbabilityMeasure X) (f : C(X, ℝ)) :
    ∫ x, f x ∂(ProbabilityMeasure.convexComb hab μ ν) =
      a.toReal * ∫ x, f x ∂μ + b.toReal * ∫ x, f x ∂ν := by
  have ⟨ha, hb⟩ := ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)
  rw [ProbabilityMeasure.toMeasure_convexComb,
    integral_add_measure ((integrable_continuousMap μ f).smul_measure ha)
      ((integrable_continuousMap ν f).smul_measure hb),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]

private lemma toReal_add_eq_one {a b : ℝ≥0∞} (hab : a + b = 1) : a.toReal + b.toReal = 1 := by
  have ⟨ha, hb⟩ := ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)
  rw [← ENNReal.toReal_add ha hb, hab, ENNReal.toReal_one]

/-- Exact duality: $I_{P,\varphi}(\mu) = P(\varphi) - \int \varphi\,d\mu - \hat{h}_P(\mu)$. -/
theorem fenchelRate_eq_sub_fenchelEntropy (P : C(X, ℝ) → ℝ) (φ : C(X, ℝ))
    (μ : ProbabilityMeasure X) :
    fenchelRate P φ μ =
      ((P φ : ℝ) : EReal) - ((∫ x, φ x ∂μ : ℝ) : EReal) - fenchelEntropy P μ := by
  have hreidx : (⨆ ψ : C(X, ℝ), ((∫ x, ψ x ∂μ - shiftedPressure P φ ψ : ℝ) : EReal)) =
      ⨆ χ : C(X, ℝ), (((P φ - ∫ x, φ x ∂μ : ℝ) : EReal) -
        ((P χ - ∫ x, χ x ∂μ : ℝ) : EReal)) := by
    refine le_antisymm (iSup_le fun ψ ↦ le_iSup_of_le (φ + ψ) (le_of_eq ?_))
      (iSup_le fun χ ↦ le_iSup_of_le (χ - φ) (le_of_eq ?_))
    · rw [← EReal.coe_sub]; congr 1
      have hadd : ∫ x, (φ + ψ) x ∂μ = ∫ x, φ x ∂μ + ∫ x, ψ x ∂μ :=
        integral_add (integrable_continuousMap μ φ) (integrable_continuousMap μ ψ)
      rw [shiftedPressure_def, hadd]; ring
    · rw [← EReal.coe_sub]; congr 1
      have hsub : ∫ x, (χ - φ) x ∂μ = ∫ x, χ x ∂μ - ∫ x, φ x ∂μ :=
        integral_sub (integrable_continuousMap μ χ) (integrable_continuousMap μ φ)
      rw [shiftedPressure_def, add_sub_cancel, hsub]; ring
  have hsub_iInf (r : ℝ) (g : C(X, ℝ) → EReal) :
      (⨆ χ : C(X, ℝ), ((r : EReal) - g χ)) = (r : EReal) - ⨅ χ : C(X, ℝ), g χ := by
    have hneg : (⨆ χ : C(X, ℝ), -g χ) = -⨅ χ : C(X, ℝ), g χ := le_antisymm
      (iSup_le fun χ ↦ EReal.neg_le_neg_iff.mpr (iInf_le g χ))
      (by rw [← neg_neg (⨆ χ, -g χ), EReal.neg_le_neg_iff]
          exact le_iInf fun χ ↦ by simpa using EReal.neg_le_neg_iff.mpr (le_iSup (fun η ↦ -g η) χ))
    have hstep (x : EReal) : ((r : ℝ) : EReal) - x = -x - ((-r : ℝ) : EReal) := by
      rw [sub_eq_add_neg, add_comm, sub_eq_add_neg, EReal.coe_neg, neg_neg]
    simp_rw [hstep, EReal.iSup_sub_coe, hneg]
  rw [fenchelRate_def, hreidx, hsub_iInf, ← fenchelEntropy_def, EReal.coe_sub]

/-- Finiteness duality: `fenchelEntropy P μ = ⊥` iff `fenchelRate P φ μ = ⊤`. -/
theorem fenchelEntropy_eq_bot_iff_fenchelRate_eq_top (P : C(X, ℝ) → ℝ) (φ : C(X, ℝ))
    (μ : ProbabilityMeasure X) : fenchelEntropy P μ = ⊥ ↔ fenchelRate P φ μ = ⊤ := by
  rw [fenchelRate_eq_sub_fenchelEntropy, ← EReal.coe_sub]
  refine ⟨fun h ↦ by rw [h, EReal.coe_sub_bot], fun h ↦ ?_⟩
  cases he : fenchelEntropy P μ with
  | bot => rfl
  | top => exact absurd he (fenchelEntropy_ne_top P μ)
  | coe c => rw [he, ← EReal.coe_sub] at h; exact absurd h (EReal.coe_ne_top _)

/-- Additive duality: $I_{P,\varphi}(\mu) + \int \varphi\,d\mu + \hat{h}_P(\mu) = P(\varphi)$. -/
theorem fenchelRate_add_integral_add_fenchelEntropy (P : C(X, ℝ) → ℝ) (φ : C(X, ℝ))
    (μ : ProbabilityMeasure X) (hbot : fenchelEntropy P μ ≠ ⊥) :
    fenchelRate P φ μ + ((∫ x, φ x ∂μ : ℝ) : EReal) + fenchelEntropy P μ =
      ((P φ : ℝ) : EReal) := by
  cases he : fenchelEntropy P μ with
  | bot => exact absurd he hbot
  | top => exact absurd he (fenchelEntropy_ne_top P μ)
  | coe c =>
    rw [fenchelRate_eq_sub_fenchelEntropy, he, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add,
      ← EReal.coe_add]; congr 1; ring

/-- When `fenchelEntropy P μ = h μ`, `fenchelRate P φ μ = P φ - (h μ + ∫ φ dμ)`. -/
theorem fenchelRate_eq_of_fenchelEntropy_eq {P : C(X, ℝ) → ℝ} {h : ProbabilityMeasure X → ℝ}
    {φ : C(X, ℝ)} {μ : ProbabilityMeasure X} (heq : fenchelEntropy P μ = ((h μ : ℝ) : EReal)) :
    fenchelRate P φ μ = ((P φ - (h μ + ∫ x, φ x ∂μ) : ℝ) : EReal) := by
  rw [fenchelRate_eq_sub_fenchelEntropy, heq, ← EReal.coe_sub, ← EReal.coe_sub]; congr 1; ring

/-- $I_{P,\varphi}(\mu) = 0$ iff $\hat{h}_P(\mu) = P(\varphi) - \int \varphi\,d\mu$. -/
theorem fenchelRate_eq_zero_iff_fenchelEntropy_eq (P : C(X, ℝ) → ℝ) (φ : C(X, ℝ))
    (μ : ProbabilityMeasure X) :
    fenchelRate P φ μ = 0 ↔ fenchelEntropy P μ = ((P φ - ∫ x, φ x ∂μ : ℝ) : EReal) := by
  rw [fenchelRate_eq_sub_fenchelEntropy, ← EReal.coe_sub]
  cases he : fenchelEntropy P μ with
  | bot =>
    rw [EReal.coe_sub_bot]
    exact ⟨fun h ↦ absurd h EReal.top_ne_zero, fun h ↦ absurd h.symm (EReal.coe_ne_bot _)⟩
  | top => exact absurd he (fenchelEntropy_ne_top P μ)
  | coe c =>
    rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_eq_coe_iff, EReal.coe_eq_coe_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- `Dynamics.fenchelRate P φ` is weak* lower semicontinuous on `ProbabilityMeasure X`. -/
theorem lowerSemicontinuous_fenchelRate (P : C(X, ℝ) → ℝ) (φ : C(X, ℝ)) :
    LowerSemicontinuous (fenchelRate P φ) :=
  lowerSemicontinuous_iSup fun ψ ↦
    (continuous_coe_real_ereal.comp ((ProbabilityMeasure.continuous_integral_continuousMap ψ).sub
      continuous_const)).lowerSemicontinuous

/-- `Dynamics.fenchelEntropy P` is weak* upper semicontinuous on `ProbabilityMeasure X`. -/
theorem upperSemicontinuous_fenchelEntropy (P : C(X, ℝ) → ℝ) :
    UpperSemicontinuous (fenchelEntropy P) :=
  upperSemicontinuous_iInf fun ψ ↦
    (continuous_coe_real_ereal.comp (continuous_const.sub
      (ProbabilityMeasure.continuous_integral_continuousMap ψ))).upperSemicontinuous

/-- Convexity of `Dynamics.fenchelRate` under convex combinations of probability measures. -/
theorem fenchelRate_convexComb_le (P : C(X, ℝ) → ℝ) (φ : C(X, ℝ))
    {a b : ℝ≥0∞} (hab : a + b = 1) (μ ν : ProbabilityMeasure X) :
    fenchelRate P φ (ProbabilityMeasure.convexComb hab μ ν) ≤
      ((a.toReal : ℝ) : EReal) * fenchelRate P φ μ +
        ((b.toReal : ℝ) : EReal) * fenchelRate P φ ν :=
  fenchelRate_le_iff.mpr fun ψ ↦ by
    rw [show ∫ x, ψ x ∂(ProbabilityMeasure.convexComb hab μ ν) - shiftedPressure P φ ψ =
        a.toReal * (∫ x, ψ x ∂μ - shiftedPressure P φ ψ) +
          b.toReal * (∫ x, ψ x ∂ν - shiftedPressure P φ ψ) by
      rw [integral_convexComb_continuousMap hab μ ν ψ]
      linarith [show (a.toReal + b.toReal) * shiftedPressure P φ ψ = shiftedPressure P φ ψ by
        rw [toReal_add_eq_one hab, one_mul]], EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
    exact add_le_add (ereal_coe_mul_le_mul_left ENNReal.toReal_nonneg (le_fenchelRate P φ ψ μ))
      (ereal_coe_mul_le_mul_left ENNReal.toReal_nonneg (le_fenchelRate P φ ψ ν))

/-- Concavity of `Dynamics.fenchelEntropy` under convex combinations of probability measures. -/
theorem le_fenchelEntropy_convexComb (P : C(X, ℝ) → ℝ)
    {a b : ℝ≥0∞} (hab : a + b = 1) (μ ν : ProbabilityMeasure X) :
    ((a.toReal : ℝ) : EReal) * fenchelEntropy P μ +
        ((b.toReal : ℝ) : EReal) * fenchelEntropy P ν ≤
      fenchelEntropy P (ProbabilityMeasure.convexComb hab μ ν) :=
  le_fenchelEntropy_iff.mpr fun ψ ↦ by
    rw [show P ψ - ∫ x, ψ x ∂(ProbabilityMeasure.convexComb hab μ ν) =
        a.toReal * (P ψ - ∫ x, ψ x ∂μ) + b.toReal * (P ψ - ∫ x, ψ x ∂ν) by
      rw [integral_convexComb_continuousMap hab μ ν ψ]
      linarith [show (a.toReal + b.toReal) * P ψ = P ψ by rw [toReal_add_eq_one hab, one_mul]],
      EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
    exact add_le_add (ereal_coe_mul_le_mul_left ENNReal.toReal_nonneg (fenchelEntropy_le P ψ μ))
      (ereal_coe_mul_le_mul_left ENNReal.toReal_nonneg (fenchelEntropy_le P ψ ν))
end FenchelCompactDuality

/-! ### 2. Upper Semicontinuity and Existence of Equilibrium States -/

section EquilibriumExistence
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Free energy $h(\mu) + \int \varphi\,\mathrm{d}\mu$ of $\mu \in \mathcal{P}(X)$. -/
noncomputable def probFreeEnergy (h : ProbabilityMeasure X → ℝ) (φ : C(X, ℝ))
    (μ : ProbabilityMeasure X) : ℝ := h μ + ∫ x, φ x ∂μ

lemma probFreeEnergy_def (h : ProbabilityMeasure X → ℝ) (φ : C(X, ℝ)) (μ : ProbabilityMeasure X) :
    probFreeEnergy h φ μ = h μ + ∫ x, φ x ∂μ := rfl

@[simp, grind =] theorem probFreeEnergy_zero (h : ProbabilityMeasure X → ℝ)
    (μ : ProbabilityMeasure X) : probFreeEnergy h 0 μ = h μ := by simp [probFreeEnergy_def]

@[simp] theorem probFreeEnergy_const (h : ProbabilityMeasure X → ℝ) (c : ℝ)
    (μ : ProbabilityMeasure X) : probFreeEnergy h (ContinuousMap.const X c) μ = h μ + c := by
  simp [probFreeEnergy_def, integral_const, smul_eq_mul]

/-- Equilibrium state on $M$ for $(h, \varphi)$: $\mu \in M$ maximizing `probFreeEnergy h φ`. -/
def IsEquilibriumStateOn (M : Set (ProbabilityMeasure X)) (h : ProbabilityMeasure X → ℝ)
    (φ : C(X, ℝ)) (μ : ProbabilityMeasure X) : Prop :=
  μ ∈ M ∧ IsMaxOn (probFreeEnergy h φ) M μ

lemma isEquilibriumStateOn_def (M : Set (ProbabilityMeasure X)) (h : ProbabilityMeasure X → ℝ)
    (φ : C(X, ℝ)) (μ : ProbabilityMeasure X) :
    IsEquilibriumStateOn M h φ μ = (μ ∈ M ∧ IsMaxOn (probFreeEnergy h φ) M μ) := rfl
section ImplicitEquilibria
variable {M : Set (ProbabilityMeasure X)} {h : ProbabilityMeasure X → ℝ}

@[simp, grind =] lemma isEquilibriumStateOn_iff {φ : C(X, ℝ)} {μ : ProbabilityMeasure X} :
    IsEquilibriumStateOn M h φ μ ↔ μ ∈ M ∧ IsMaxOn (probFreeEnergy h φ) M μ := Iff.rfl

/-- Characterization of `IsEquilibriumStateOn` via `sSup` when free energy is bounded above. -/
theorem isEquilibriumStateOn_iff_eq_sSup {φ : C(X, ℝ)} {μ : ProbabilityMeasure X}
    (hbdd : BddAbove (probFreeEnergy h φ '' M)) :
    IsEquilibriumStateOn M h φ μ ↔
      μ ∈ M ∧ probFreeEnergy h φ μ = sSup (probFreeEnergy h φ '' M) :=
  ⟨fun ⟨hμ, hmax⟩ ↦ ⟨hμ, le_antisymm (le_csSup hbdd ⟨μ, hμ, rfl⟩)
      (csSup_le ⟨_, ⟨μ, hμ, rfl⟩⟩ fun _ ⟨_, hν, hr⟩ ↦ hr ▸ hmax hν)⟩,
    fun ⟨hμ, heq⟩ ↦ ⟨hμ, fun ν hν ↦ heq ▸ le_csSup hbdd ⟨ν, hν, rfl⟩⟩⟩

variable [CompactSpace X] [OpensMeasurableSpace X]

/-- Upper semicontinuity of `h` on `M` implies upper semicontinuity of `probFreeEnergy h φ`. -/
theorem upperSemicontinuousOn_probFreeEnergy (hh : UpperSemicontinuousOn h M) (φ : C(X, ℝ)) :
    UpperSemicontinuousOn (probFreeEnergy h φ) M :=
  hh.add (ProbabilityMeasure.continuous_integral_continuousMap φ).continuousOn.upperSemicontinuousOn

/-- Existence of an equilibrium state (Walters Theorem 8.2) on a nonempty compact set `M`. -/
theorem exists_isEquilibriumStateOn_of_isCompact (hne : M.Nonempty) (hM : IsCompact M)
    (hh : UpperSemicontinuousOn h M) (φ : C(X, ℝ)) :
    ∃ μ, IsEquilibriumStateOn M h φ μ ∧
      probFreeEnergy h φ μ = sSup (probFreeEnergy h φ '' M) := by
  have husc := upperSemicontinuousOn_probFreeEnergy hh φ
  obtain ⟨μ, hμM, hmax⟩ := husc.exists_isMaxOn hne hM
  exact ⟨μ, ⟨hμM, hmax⟩,
    ((isEquilibriumStateOn_iff_eq_sSup (husc.bddAbove_of_isCompact hM)).mp ⟨hμM, hmax⟩).2⟩

/-- Weak* cluster point optimality under lower-bound approximations `Ps → sSup`. -/
theorem isEquilibriumStateOn_of_mapClusterPt_ge {ι : Type*} {l : Filter ι} {φ : C(X, ℝ)}
    {μs : ι → ProbabilityMeasure X} {Ps : ι → ℝ} {μ : ProbabilityMeasure X}
    (hμM : μ ∈ M) (hh : UpperSemicontinuousOn h M) (hbdd : BddAbove (probFreeEnergy h φ '' M))
    (hmem : ∀ᶠ i in l, μs i ∈ M) (hge : ∀ᶠ i in l, Ps i ≤ probFreeEnergy h φ (μs i))
    (hlim : Tendsto Ps l (𝓝 (sSup (probFreeEnergy h φ '' M))))
    (hclus : MapClusterPt μ l μs) : IsEquilibriumStateOn M h φ μ := by
  rw [isEquilibriumStateOn_iff_eq_sSup hbdd]
  refine ⟨hμM, le_antisymm (le_csSup hbdd ⟨μ, hμM, rfl⟩) ?_⟩
  by_contra hlt; push Not at hlt
  set S := sSup (probFreeEnergy h φ '' M)
  have husc : {ν | ν ∈ M → probFreeEnergy h φ ν < (probFreeEnergy h φ μ + S) / 2} ∈ 𝓝 μ :=
    eventually_nhdsWithin_iff.mp
      ((upperSemicontinuousOn_probFreeEnergy hh φ) μ hμM _ (by linarith))
  have hfreq := mapClusterPt_iff_frequently.mp hclus _ husc
  have hev_lt : ∀ᶠ i in l, (probFreeEnergy h φ μ + S) / 2 < probFreeEnergy h φ (μs i) :=
    (hlim.eventually (Ioi_mem_nhds (by linarith))).mp (hge.mono fun _ h1 h2 ↦ lt_of_lt_of_le h2 h1)
  exact ((hfreq.and_eventually (hmem.and hev_lt)).exists).elim fun _ ⟨h1, h2, h3⟩ ↦
    not_lt_of_ge (h1 h2).le h3

/-- Weak* cluster point optimality for a net with `probFreeEnergy h φ (μs i) → sSup`. -/
theorem isEquilibriumStateOn_of_mapClusterPt_tendsto {ι : Type*} {l : Filter ι} {φ : C(X, ℝ)}
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμM : μ ∈ M) (hh : UpperSemicontinuousOn h M) (hbdd : BddAbove (probFreeEnergy h φ '' M))
    (hmem : ∀ᶠ i in l, μs i ∈ M)
    (hlim : Tendsto (fun i ↦ probFreeEnergy h φ (μs i)) l (𝓝 (sSup (probFreeEnergy h φ '' M))))
    (hclus : MapClusterPt μ l μs) : IsEquilibriumStateOn M h φ μ :=
  isEquilibriumStateOn_of_mapClusterPt_ge hμM hh hbdd hmem (Eventually.of_forall fun _ ↦ le_rfl)
    hlim hclus

/-- Weak* approximation stability on a compact set `M`: existence of a weak* cluster point and
optimality of every weak* cluster point in `M`. -/
theorem exists_mapClusterPt_and_isEquilibriumStateOn_of_isCompact {φ : C(X, ℝ)}
    {μs : ℕ → ProbabilityMeasure X} {Ps : ℕ → ℝ} (hM : IsCompact M)
    (hh : UpperSemicontinuousOn h M) (hmem : ∀ n, μs n ∈ M)
    (hge : ∀ n, Ps n ≤ probFreeEnergy h φ (μs n))
    (hlim : Tendsto Ps atTop (𝓝 (sSup (probFreeEnergy h φ '' M)))) :
    (∃ μ ∈ M, MapClusterPt μ atTop μs ∧ IsEquilibriumStateOn M h φ μ) ∧
      (∀ μ ∈ M, MapClusterPt μ atTop μs → IsEquilibriumStateOn M h φ μ) := by
  have hall : ∀ μ ∈ M, MapClusterPt μ atTop μs → IsEquilibriumStateOn M h φ μ := fun μ hμM hc ↦
    isEquilibriumStateOn_of_mapClusterPt_ge hμM hh
      ((upperSemicontinuousOn_probFreeEnergy hh φ).bddAbove_of_isCompact hM)
      (Eventually.of_forall hmem) (Eventually.of_forall hge) hlim hc
  obtain ⟨μ, hμM, hclus⟩ := hM.exists_clusterPt (f := map μs atTop)
    (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall hmem)))
  exact ⟨⟨μ, hμM, hclus, hall μ hμM hclus⟩, hall⟩

/-- Prokhorov specialization: on compact Hausdorff Borel `X`, every closed `M` is compact and
contains all weak* cluster points of sequences in `M`. -/
theorem exists_mapClusterPt_and_isEquilibriumStateOn_of_isClosed [T2Space X] [BorelSpace X]
    {φ : C(X, ℝ)} {μs : ℕ → ProbabilityMeasure X} {Ps : ℕ → ℝ} (hM : IsClosed M)
    (hh : UpperSemicontinuousOn h M) (hmem : ∀ n, μs n ∈ M)
    (hge : ∀ n, Ps n ≤ probFreeEnergy h φ (μs n))
    (hlim : Tendsto Ps atTop (𝓝 (sSup (probFreeEnergy h φ '' M)))) :
    (∃ μ, MapClusterPt μ atTop μs ∧ IsEquilibriumStateOn M h φ μ) ∧
      (∀ μ, MapClusterPt μ atTop μs → IsEquilibriumStateOn M h φ μ) := by
  obtain ⟨⟨μ₀, _, hc₀, heq₀⟩, hall⟩ :=
    exists_mapClusterPt_and_isEquilibriumStateOn_of_isCompact hM.isCompact hh hmem hge hlim
  exact ⟨⟨μ₀, hc₀, heq₀⟩, fun μ hc ↦ hall μ (hM.closure_eq ▸ mem_closure_iff_clusterPt.mpr
    (ClusterPt.mono hc (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall hmem))))) hc⟩
end ImplicitEquilibria
end EquilibriumExistence

/-! ### 3. Compact Finite-Open-Cover Upper Large-Deviation Bound -/

section UpperLDP
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The evaluation functional $\mu \mapsto \int \psi\,\mathrm{d}\mu$ is Giry-measurable. -/
theorem measurable_integral_continuousMap (ψ : C(X, ℝ)) :
    Measurable (fun μ : ProbabilityMeasure X ↦ ∫ x, ψ x ∂μ) := by
  have hmeas (g : C(X, ℝ)) : Measurable (fun μ : ProbabilityMeasure X ↦
      (∫⁻ x, ENNReal.ofReal (g x) ∂(μ : Measure X)).toReal) :=
    ENNReal.measurable_toReal.comp
      ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp g.continuous.measurable)).comp
        measurable_subtype_coe)
  have heq : (fun μ : ProbabilityMeasure X ↦ ∫ x, ψ x ∂μ) = fun μ : ProbabilityMeasure X ↦
      (∫⁻ x, ENNReal.ofReal (ψ x) ∂(μ : Measure X)).toReal -
        (∫⁻ x, ENNReal.ofReal ((-ψ) x) ∂(μ : Measure X)).toReal :=
    funext fun μ ↦ integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (integrable_continuousMap μ ψ)
  rw [heq]; exact (hmeas ψ).sub (hmeas (-ψ))

/-- Exponential Markov inequality on `ProbabilityMeasure X` in `ℝ≥0∞` (no integrability needed). -/
theorem exp_mul_measure_gt_le_lintegral (ν : Measure (ProbabilityMeasure X))
    (ψ : C(X, ℝ)) {T : ℝ} (hT : 0 ≤ T) (a : ℝ) :
    ENNReal.ofReal (Real.exp (T * a)) * ν {μ : ProbabilityMeasure X | a < ∫ x, ψ x ∂μ} ≤
      ∫⁻ μ, ENNReal.ofReal (Real.exp (T * ∫ x, ψ x ∂μ)) ∂ν :=
  (mul_le_mul_right (measure_mono fun _ hμ ↦ ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hμ) hT))) _).trans
    (mul_meas_ge_le_lintegral (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_integral_continuousMap ψ)))) _)

variable {P : C(X, ℝ) → ℝ} {φ : C(X, ℝ)} {F : Set (ProbabilityMeasure X)}

/-- Finite open cover lemma for `Dynamics.fenchelRate` on compact `F ⊆ ProbabilityMeasure X`. -/
theorem exists_finset_subset_iUnion_fenchelRate (hF : IsCompact F) {c : ℝ}
    (hc : ∀ μ ∈ F, ((c : ℝ) : EReal) < fenchelRate P φ μ) :
    ∃ s : Finset C(X, ℝ),
      F ⊆ ⋃ ψ ∈ s, {μ : ProbabilityMeasure X | c < ∫ x, ψ x ∂μ - shiftedPressure P φ ψ} :=
  hF.elim_finite_subcover _
    (fun ψ ↦ isOpen_lt continuous_const
      ((ProbabilityMeasure.continuous_integral_continuousMap ψ).sub continuous_const))
    fun μ hμ ↦ by
      obtain ⟨ψ, hψ⟩ := lt_iSup_iff.mp (hc μ hμ)
      exact mem_iUnion.mpr ⟨ψ, EReal.coe_lt_coe_iff.mp hψ⟩

/-- Closed-set specialization of `exists_finset_subset_iUnion_fenchelRate` via Prokhorov. -/
theorem exists_finset_subset_iUnion_fenchelRate_of_isClosed [T2Space X] [BorelSpace X]
    (hF : IsClosed F) {c : ℝ} (hc : ∀ μ ∈ F, ((c : ℝ) : EReal) < fenchelRate P φ μ) :
    ∃ s : Finset C(X, ℝ),
      F ⊆ ⋃ ψ ∈ s, {μ : ProbabilityMeasure X | c < ∫ x, ψ x ∂μ - shiftedPressure P φ ψ} :=
  exists_finset_subset_iUnion_fenchelRate hF.isCompact hc

private lemma scale_log_mul_exp {T a : ℝ} (hT : 0 < T) (m : ℝ≥0∞) :
    ((T⁻¹ : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (Real.exp (T * a)) * m) =
      (a : EReal) + ((T⁻¹ : ℝ) : EReal) * ENNReal.log m := by
  rw [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr (inv_pos.mpr hT).le)
      (EReal.coe_ne_top _), ← EReal.coe_mul, show T⁻¹ * (T * a) = a by field_simp]

private lemma inv_mul_log_le_of_finset_cover {ν : Measure (ProbabilityMeasure X)} {c : ℝ}
    {s : Finset C(X, ℝ)}
    (hcov : F ⊆ ⋃ ψ ∈ s, {μ : ProbabilityMeasure X | c < ∫ x, ψ x ∂μ - shiftedPressure P φ ψ})
    {T : ℝ} (hT : 0 < T) {ε : ℝ}
    (hmgf : ∀ ψ ∈ s, ((T⁻¹ : ℝ) : EReal) * ENNReal.log (∫⁻ μ,
        ENNReal.ofReal (Real.exp (T * ∫ x, ψ x ∂μ)) ∂ν) ≤
        ((shiftedPressure P φ ψ + ε : ℝ) : EReal)) :
    ((T⁻¹ : ℝ) : EReal) * ENNReal.log (ν F) ≤
      ((T⁻¹ : ℝ) : EReal) * ENNReal.log (s.card : ℝ≥0∞) + (((-c + ε : ℝ) : EReal)) := by
  have hTinv : 0 < T⁻¹ := inv_pos.mpr hT
  have hsingle : ∀ ψ ∈ s,
      ν {μ | c < ∫ x, ψ x ∂μ - shiftedPressure P φ ψ} ≤ ENNReal.ofReal (Real.exp (T * (-c + ε))) :=
    fun ψ hψ ↦ by
      rw [show {μ : ProbabilityMeasure X | c < ∫ x, ψ x ∂μ - shiftedPressure P φ ψ} =
        {μ : ProbabilityMeasure X | c + shiftedPressure P φ ψ < ∫ x, ψ x ∂μ} by
          ext μ; exact lt_sub_iff_add_lt]
      have hmul := (ereal_coe_mul_le_mul_left hTinv.le (ENNReal.log_monotone
        (exp_mul_measure_gt_le_lintegral ν ψ hT.le (c + shiftedPressure P φ ψ)))).trans (hmgf ψ hψ)
      rw [scale_log_mul_exp hT] at hmul
      refine ENNReal.log_strictMono.le_iff_le.mp ?_
      rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
      cases hL : ENNReal.log (ν {μ | c + shiftedPressure P φ ψ < ∫ x, ψ x ∂μ}) with
      | bot => exact bot_le
      | top =>
        rw [hL, EReal.coe_mul_top_of_pos hTinv, EReal.coe_add_top] at hmul
        exact absurd (top_le_iff.mp hmul) (EReal.coe_ne_top _)
      | coe r =>
        rw [hL, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmul
        exact EReal.coe_le_coe_iff.mpr <| (show r = T * (T⁻¹ * r) by field_simp).trans_le
          (mul_le_mul_of_nonneg_left (by linarith) hT.le)
  have hF_le : ν F ≤ ENNReal.ofReal (Real.exp (T * (-c + ε))) * (s.card : ℝ≥0∞) := by
    rw [mul_comm]
    exact (measure_mono hcov).trans <| (measure_biUnion_finset_le s _).trans <|
      (Finset.sum_le_sum hsingle).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  simpa [add_comm] using (ereal_coe_mul_le_mul_left hTinv.le (ENNReal.log_monotone hF_le)).trans_eq
    (scale_log_mul_exp hT _)

/-- Abstract compact finite-cover upper LDP bound (Kifer / Gelfert–Schapira Sec. 6):
if `limsup ((scale i)⁻¹ : ℝ) * log (∫⁻ exp(scale i * ∫ ψ dμ) dν_i) ≤ Q_φ(ψ)` for all `ψ`, then
`limsup ((scale i)⁻¹ : ℝ) * log (ν i F) ≤ -⨅ μ ∈ F, fenchelRate P φ μ` for compact `F`. -/
theorem limsup_inv_mul_log_le_neg_iInf_fenchelRate_of_isCompact
    {ι : Type*} {l : Filter ι} {scale : ι → ℝ} (hscale : Tendsto scale l atTop)
    {ν : ι → Measure (ProbabilityMeasure X)}
    (hmgf : ∀ ψ : C(X, ℝ), limsup (fun i ↦ (((scale i)⁻¹ : ℝ) : EReal) *
        ENNReal.log (∫⁻ μ, ENNReal.ofReal (Real.exp (scale i * ∫ x, ψ x ∂μ)) ∂(ν i))) l ≤
        ((shiftedPressure P φ ψ : ℝ) : EReal))
    (hF : IsCompact F) :
    limsup (fun i ↦ (((scale i)⁻¹ : ℝ) : EReal) * ENNReal.log (ν i F)) l ≤
      -(⨅ μ ∈ F, fenchelRate P φ μ) := by
  set L := limsup (fun i ↦ (((scale i)⁻¹ : ℝ) : EReal) * ENNReal.log (ν i F)) l
  have hle_neg_coe (c : ℝ) (hc : ∀ μ ∈ F, ((c : ℝ) : EReal) < fenchelRate P φ μ) :
      L ≤ ((-c : ℝ) : EReal) := by
    obtain ⟨s, hcov⟩ := exists_finset_subset_iUnion_fenchelRate hF hc
    by_cases hs : s.Nonempty
    · refine ereal_le_coe_of_forall_pos fun ε hε ↦ limsup_le_of_le (by isBoundedDefault) ?_
      have hev_all : ∀ᶠ i in l, ∀ ψ ∈ s, (((scale i)⁻¹ : ℝ) : EReal) * ENNReal.log
          (∫⁻ μ, ENNReal.ofReal (Real.exp (scale i * ∫ x, ψ x ∂μ)) ∂(ν i)) ≤
          ((shiftedPressure P φ ψ + ε / 2 : ℝ) : EReal) :=
        (eventually_all_finset s).mpr fun ψ _ ↦ (eventually_lt_of_limsup_lt
          (lt_of_le_of_lt (hmgf ψ) (EReal.coe_lt_coe_iff.mpr (by linarith)))).mono fun _ h ↦ h.le
      have hclog : ENNReal.log (s.card : ℝ≥0∞) = ((Real.log (s.card : ℝ) : ℝ) : EReal) := by
        rw [show (s.card : ℝ≥0∞) = ENNReal.ofReal (s.card : ℝ) by simp,
          ENNReal.log_ofReal_of_pos (by exact_mod_cast hs.card_pos)]
      have hlim0 : Tendsto (fun i ↦ (scale i)⁻¹ * Real.log (s.card : ℝ)) l (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp hscale).mul_const (Real.log (s.card : ℝ))
      have hev_card : ∀ᶠ i in l, (((scale i)⁻¹ : ℝ) : EReal) *
          ENNReal.log (s.card : ℝ≥0∞) ≤ ((ε / 2 : ℝ) : EReal) :=
        (hlim0.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2))).mono fun i hi ↦ by
          rw [hclog, ← EReal.coe_mul, EReal.coe_le_coe_iff]; exact hi.le
      filter_upwards [hscale.eventually (Ioi_mem_atTop 0), hev_all, hev_card] with i hpos h1 h2
      exact (inv_mul_log_le_of_finset_cover hcov hpos h1).trans <|
        (add_le_add h2 le_rfl).trans_eq (by rw [← EReal.coe_add]; congr 1; ring)
    · have hFempty : F = ∅ := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hs] at hcov
        exact subset_empty_iff.mp (by simpa using hcov)
      exact limsup_le_of_le (by isBoundedDefault) <|
        (hscale.eventually (Ioi_mem_atTop 0)).mono fun i hi ↦ by
          rw [hFempty, measure_empty, ENNReal.log_zero, EReal.coe_mul_bot_of_pos (inv_pos.mpr hi)]
          exact bot_le
  cases hI : (⨅ ν ∈ F, fenchelRate P φ ν) with
  | bot =>
    exact absurd (hI ▸ (le_iInf fun μ ↦ le_iInf fun _ ↦ fenchelRate_nonneg P φ μ :
      (0 : EReal) ≤ _)) (not_le_of_gt (EReal.bot_lt_coe 0))
  | top =>
    rw [EReal.neg_top]
    cases hL : L with
    | bot => rfl
    | top =>
      exact absurd (top_le_iff.mp (hL ▸ hle_neg_coe 0 fun μ hμ ↦
        lt_of_lt_of_le (EReal.coe_lt_top 0) (hI ▸ iInf₂_le μ hμ))) (EReal.coe_ne_top _)
    | coe r =>
      have hlt := hle_neg_coe (1 - r) fun μ hμ ↦
        lt_of_lt_of_le (EReal.coe_lt_top _) (hI ▸ iInf₂_le μ hμ)
      rw [hL, EReal.coe_le_coe_iff] at hlt; linarith
  | coe r =>
    rw [← EReal.coe_neg]; refine ereal_le_coe_of_forall_pos fun δ hδ ↦ ?_
    have h := hle_neg_coe (r - δ) fun μ hμ ↦
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) (hI ▸ iInf₂_le μ hμ)
    rwa [show -(r - δ) = -r + δ by ring] at h

/-- Closed-set specialization of the upper LDP bound via Prokhorov compactness. -/
theorem limsup_inv_mul_log_le_neg_iInf_fenchelRate_of_isClosed [T2Space X] [BorelSpace X]
    {ι : Type*} {l : Filter ι} {scale : ι → ℝ} (hscale : Tendsto scale l atTop)
    {ν : ι → Measure (ProbabilityMeasure X)}
    (hmgf : ∀ ψ : C(X, ℝ), limsup (fun i ↦ (((scale i)⁻¹ : ℝ) : EReal) *
        ENNReal.log (∫⁻ μ, ENNReal.ofReal (Real.exp (scale i * ∫ x, ψ x ∂μ)) ∂(ν i))) l ≤
        ((shiftedPressure P φ ψ : ℝ) : EReal))
    (hF : IsClosed F) :
    limsup (fun i ↦ (((scale i)⁻¹ : ℝ) : EReal) * ENNReal.log (ν i F)) l ≤
      -(⨅ μ ∈ F, fenchelRate P φ μ) :=
  limsup_inv_mul_log_le_neg_iInf_fenchelRate_of_isCompact hscale hmgf hF.isCompact

/-- Continuous-time specialization (`T → ∞` in `ℝ`) of the closed-set upper LDP bound. -/
theorem limsup_inv_mul_log_atTop_le_neg_iInf_fenchelRate [T2Space X] [BorelSpace X]
    {ν : ℝ → Measure (ProbabilityMeasure X)}
    (hmgf : ∀ ψ : C(X, ℝ), limsup (fun T : ℝ ↦ ((T⁻¹ : ℝ) : EReal) *
        ENNReal.log (∫⁻ μ, ENNReal.ofReal (Real.exp (T * ∫ x, ψ x ∂μ)) ∂(ν T))) atTop ≤
        ((shiftedPressure P φ ψ : ℝ) : EReal))
    (hF : IsClosed F) :
    limsup (fun T : ℝ ↦ ((T⁻¹ : ℝ) : EReal) * ENNReal.log (ν T F)) atTop ≤
      -(⨅ μ ∈ F, fenchelRate P φ μ) :=
  limsup_inv_mul_log_le_neg_iInf_fenchelRate_of_isClosed tendsto_id hmgf hF
end UpperLDP

/-! ### 4. Continuous-Time Flow Cohomology and Birkhoff Smoothing -/

section BirkhoffSmoothing
variable {X : Type*}

/-- Time-$T$ Birkhoff average $\varphi_T(x) = T^{-1}\int_0^T \varphi(g^s x)\,\mathrm{d}s$. -/
noncomputable def birkhoffAvgPotential (g : ℝ → X → X) (φ : X → ℝ) (T : ℝ) (x : X) : ℝ :=
  T⁻¹ * flowBirkhoffIntegral g φ T x

lemma birkhoffAvgPotential_def (g : ℝ → X → X) (φ : X → ℝ) (T : ℝ) (x : X) :
    birkhoffAvgPotential g φ T x = T⁻¹ * flowBirkhoffIntegral g φ T x := rfl

@[simp, grind =] theorem birkhoffAvgPotential_zero_potential (g : ℝ → X → X) (T : ℝ) (x : X) :
    birkhoffAvgPotential g 0 T x = 0 := by simp [birkhoffAvgPotential_def]

@[simp] theorem birkhoffAvgPotential_const (g : ℝ → X → X) (c : ℝ) {T : ℝ} (hT : T ≠ 0) (x : X) :
    birkhoffAvgPotential g (fun _ ↦ c) T x = c := by
  rw [birkhoffAvgPotential_def, flowBirkhoffIntegral_const]; field_simp

@[simp, grind =] theorem birkhoffAvgPotential_smul (g : ℝ → X → X) (a : ℝ) (φ : X → ℝ) (T : ℝ)
    (x : X) : birkhoffAvgPotential g (a • φ) T x = a * birkhoffAvgPotential g φ T x := by
  rw [birkhoffAvgPotential_def, birkhoffAvgPotential_def, flowBirkhoffIntegral_smul]; ring

@[simp, grind =] theorem birkhoffAvgPotential_neg_potential (g : ℝ → X → X) (φ : X → ℝ) (T : ℝ)
    (x : X) : birkhoffAvgPotential g (-φ) T x = -birkhoffAvgPotential g φ T x := by
  rw [birkhoffAvgPotential_def, birkhoffAvgPotential_def, flowBirkhoffIntegral_neg_potential]; ring

theorem birkhoffAvgPotential_add_potential {g : ℝ → X → X} {φ ψ : X → ℝ}
    (hφ : IsOrbitContinuous g φ) (hψ : IsOrbitContinuous g ψ) (T : ℝ) (x : X) :
    birkhoffAvgPotential g (φ + ψ) T x =
      birkhoffAvgPotential g φ T x + birkhoffAvgPotential g ψ T x := by
  simp only [birkhoffAvgPotential_def, flowBirkhoffIntegral_add_potential hφ hψ]; ring

/-- Explicit smoothing transfer function $\eta_T(x) = T^{-1}\int_0^T \varphi^s(x)\,\mathrm{d}s$. -/
noncomputable def birkhoffSmoothingTransfer (g : ℝ → X → X) (φ : X → ℝ) (T : ℝ) (x : X) : ℝ :=
  T⁻¹ * ∫ s in (0 : ℝ)..T, flowBirkhoffIntegral g φ s x

lemma birkhoffSmoothingTransfer_def (g : ℝ → X → X) (φ : X → ℝ) (T : ℝ) (x : X) :
    birkhoffSmoothingTransfer g φ T x = T⁻¹ * ∫ s in (0 : ℝ)..T, flowBirkhoffIntegral g φ s x := rfl

@[simp, grind =] theorem birkhoffSmoothingTransfer_zero_potential (g : ℝ → X → X) (T : ℝ) (x : X) :
    birkhoffSmoothingTransfer g 0 T x = 0 := by simp [birkhoffSmoothingTransfer_def]

section BirkhoffOrbit
variable {g : ℝ → X → X} {φ : X → ℝ}

/-- Along any orbit, $t \mapsto \varphi_T(g^t x)$ has derivative
$T^{-1}(\varphi(g^{t+T} x) - \varphi(g^t x))$. -/
theorem hasDerivAt_birkhoffAvgPotential_orbit (hadd : ∀ s t x, g (s + t) x = g s (g t x))
    (hφ : IsOrbitContinuous g φ) (T t : ℝ) (x : X) :
    HasDerivAt (fun r : ℝ ↦ birkhoffAvgPotential g φ T (g r x))
      (T⁻¹ * (φ (g (t + T) x) - φ (g t x))) t := by
  let F : ℝ → ℝ := fun u ↦ flowBirkhoffIntegral g φ u x
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (φ (g u x)) u :=
    hasDerivAt_zero_integral_of_continuous (hφ x)
  rw [show (fun r ↦ birkhoffAvgPotential g φ T (g r x)) = fun r ↦ T⁻¹ * (F (r + T) - F r) from
    funext fun r ↦ by
      rw [birkhoffAvgPotential_def]; congr 1; linarith [flowBirkhoffIntegral_add hadd hφ r T x]]
  exact (((hF_deriv (t + T)).comp_add_const t T).sub (hF_deriv t)).const_mul T⁻¹

/-- Smoothing preserves orbit-wise continuity (producing $C^1$ orbits). -/
theorem isOrbitContinuous_birkhoffAvgPotential (hadd : ∀ s t x, g (s + t) x = g s (g t x))
    (hφ : IsOrbitContinuous g φ) (T : ℝ) : IsOrbitContinuous g (birkhoffAvgPotential g φ T) :=
  fun x ↦ continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_birkhoffAvgPotential_orbit hadd hφ T t x).continuousAt

/-- Exact Birkhoff-smoothing coboundary identity for orbit-continuous $\varphi$ and $T \neq 0$:
$\varphi_T^t(x) - \varphi^t(x) = \eta_T(g^t x) - \eta_T(x)$. -/
theorem flowBirkhoffIntegral_birkhoffAvgPotential_sub (hadd : ∀ s t x, g (s + t) x = g s (g t x))
    (hφ : IsOrbitContinuous g φ) {T : ℝ} (hT : T ≠ 0) (t : ℝ) (x : X) :
    flowBirkhoffIntegral g (birkhoffAvgPotential g φ T) t x - flowBirkhoffIntegral g φ t x =
      birkhoffSmoothingTransfer g φ T (g t x) - birkhoffSmoothingTransfer g φ T x := by
  let F : ℝ → ℝ := fun u ↦ flowBirkhoffIntegral g φ u x
  have hF_deriv : ∀ u, HasDerivAt F (φ (g u x)) u := hasDerivAt_zero_integral_of_continuous (hφ x)
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun u ↦ (hF_deriv u).continuousAt
  let PF : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, F s
  have hPF_deriv := hasDerivAt_zero_integral_of_continuous hF_cont
  have hcoc (r s : ℝ) : flowBirkhoffIntegral g φ s (g r x) = F (r + s) - F r := by
    linarith [flowBirkhoffIntegral_add hadd hφ r s x]
  let G : ℝ → ℝ := fun r ↦ T⁻¹ * (PF (r + T) - PF r) - F r
  have hG_deriv (r : ℝ) : HasDerivAt G (birkhoffAvgPotential g φ T (g r x) - φ (g r x)) r := by
    have h1 := ((((hPF_deriv (r + T)).comp_add_const r T).sub (hPF_deriv r)).const_mul T⁻¹).sub
      (hF_deriv r)
    rwa [show T⁻¹ * (F (r + T) - F r) = birkhoffAvgPotential g φ T (g r x) by
      rw [birkhoffAvgPotential_def, hcoc r T]] at h1
  have hG_eq (r : ℝ) : G r = birkhoffSmoothingTransfer g φ T (g r x) := by
    have hshift : ∫ s in (0 : ℝ)..T, F (r + s) = PF (r + T) - PF r := by
      have h1 : ∫ s in (0 : ℝ)..T, F (r + s) = ∫ u in r..(r + T), F u := by
        simpa only [add_zero] using intervalIntegral.integral_comp_add_left F r (a := 0) (b := T)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hF_cont.intervalIntegrable (μ := volume) 0 r)
        (hF_cont.intervalIntegrable (μ := volume) r (r + T))
      change PF r + ∫ u in r..(r + T), F u = PF (r + T) at h2; linarith
    have hsub := intervalIntegral.integral_sub (f := fun s ↦ F (r + s)) (g := fun _ ↦ F r)
      ((hF_cont.comp (continuous_const.add continuous_id)).intervalIntegrable (μ := volume) 0 T)
      (continuous_const.intervalIntegrable (μ := volume) 0 T)
    rw [birkhoffSmoothingTransfer_def, intervalIntegral.integral_congr fun s _ ↦ hcoc r s,
      hsub, hshift, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_sub,
      show T⁻¹ * (T * F r) = F r by field_simp]
  have hG_zero : G 0 = birkhoffSmoothingTransfer g φ T x := by
    simp only [G, zero_add, show PF 0 = 0 from intervalIntegral.integral_same,
      show F 0 = 0 from intervalIntegral.integral_same, sub_zero]; rfl
  rw [← flowBirkhoffIntegral_sub_potential
    (isOrbitContinuous_birkhoffAvgPotential hadd hφ T) hφ t x, flowBirkhoffIntegral_def]
  change ∫ r in (0 : ℝ)..t, (birkhoffAvgPotential g φ T (g r x) - φ (g r x)) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hG_deriv r)
    ((isOrbitContinuous_birkhoffAvgPotential hadd hφ T).sub hφ |>.intervalIntegrable x 0 t),
    hG_eq t, hG_zero]

/-- Sharp uniform bound $|\eta_T(x)| \le \frac{1}{2} M |T|$ for $T \neq 0$. -/
theorem abs_birkhoffSmoothingTransfer_le {T M : ℝ} (hT : T ≠ 0) {x : X}
    (hbdd : ∀ r ∈ Set.uIcc 0 T, |φ (g r x)| ≤ M) :
    |birkhoffSmoothingTransfer g φ T x| ≤ M * |T| / 2 := by
  have hinner (s : ℝ) (hs : s ∈ Set.uIcc 0 T) : |flowBirkhoffIntegral g φ s x| ≤ M * |s| := by
    simpa [flowBirkhoffIntegral_def, Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := M)
        (f := fun r ↦ φ (g r x)) fun r hr ↦ by
          rw [Real.norm_eq_abs]
          exact hbdd r (Set.uIcc_subset_uIcc Set.left_mem_uIcc hs (Set.uIoc_subset_uIcc hr))
  have houter : |∫ s in (0 : ℝ)..T, flowBirkhoffIntegral g φ s x| ≤ M * T ^ 2 / 2 := by
    by_cases hT0 : 0 ≤ T
    · refine ((Real.norm_eq_abs _).symm.trans_le <|
        intervalIntegral.norm_integral_le_of_norm_le (g := fun s ↦ M * s) hT0
          (Eventually.of_forall fun s hs ↦ by
            rw [Real.norm_eq_abs]
            simpa [abs_of_nonneg hs.1.le] using
              hinner s (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc hs))
          ((by fun_prop : Continuous fun s : ℝ ↦ M * s).intervalIntegrable 0 T)).trans_eq ?_
      rw [intervalIntegral.integral_const_mul, integral_id]; ring
    · push Not at hT0
      refine ((by rw [intervalIntegral.integral_symm, ← Real.norm_eq_abs, norm_neg] :
          |∫ s in (0 : ℝ)..T, flowBirkhoffIntegral g φ s x| =
            ‖∫ s in T..(0 : ℝ), flowBirkhoffIntegral g φ s x‖).trans_le <|
        intervalIntegral.norm_integral_le_of_norm_le (g := fun s ↦ (-M) * s) hT0.le
          (Eventually.of_forall fun s hs ↦ by
            rw [Real.norm_eq_abs]
            have h1 := hinner s (Set.uIcc_comm (a := 0) (b := T) ▸
              Set.Icc_subset_uIcc (Set.Ioc_subset_Icc_self hs))
            rw [abs_of_nonpos hs.2] at h1; linarith)
          ((by fun_prop : Continuous fun s : ℝ ↦ (-M) * s).intervalIntegrable T 0)).trans_eq ?_
      rw [intervalIntegral.integral_const_mul, integral_id]; ring
  rw [birkhoffSmoothingTransfer_def, abs_mul, abs_inv]
  exact (mul_le_mul_of_nonneg_left houter (inv_nonneg.mpr (abs_nonneg T))).trans_eq
    (by rw [← sq_abs T]; have := abs_pos.mpr hT; field_simp)

/-- Bounded flow cohomology of a Birkhoff-smoothed potential on $\Lambda$. -/
theorem isFlowCohomologousOn_birkhoffAvgPotential (hadd : ∀ s t x, g (s + t) x = g s (g t x))
    {Λ : Set X} (hφ : IsOrbitContinuous g φ) {T : ℝ} (hT : T ≠ 0)
    (hbdd : ∃ M : ℝ, ∀ u ∈ Λ, ∀ r ∈ Set.uIcc 0 T, |φ (g r u)| ≤ M) :
    IsFlowCohomologousOn g Λ (birkhoffAvgPotential g φ T) φ :=
  hbdd.elim fun M hbound ↦ ⟨birkhoffSmoothingTransfer g φ T, M * |T| / 2,
    fun u hu ↦ abs_birkhoffSmoothingTransfer_le hT (hbound u hu),
    fun t v _ ↦ flowBirkhoffIntegral_birkhoffAvgPotential_sub hadd hφ hT t v⟩
end BirkhoffOrbit

section ContinuousFlow
variable [TopologicalSpace X]

/-- Continuity of `Dynamics.birkhoffAvgPotential` along `ϕ : Flow ℝ X`. -/
theorem continuous_birkhoffAvgPotential (ϕ : Flow ℝ X) {φ : X → ℝ} (hφ : Continuous φ) (T : ℝ) :
    Continuous (birkhoffAvgPotential ϕ φ T) :=
  continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x (t : ℝ) ↦ φ (ϕ t x)) (hφ.comp (ϕ.continuous continuous_snd continuous_fst)) 0 T)

/-- Continuity of `Dynamics.birkhoffSmoothingTransfer` along `ϕ : Flow ℝ X`. -/
theorem continuous_birkhoffSmoothingTransfer (ϕ : Flow ℝ X) {φ : X → ℝ} (hφ : Continuous φ)
    (T : ℝ) : Continuous (birkhoffSmoothingTransfer ϕ φ T) :=
  continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : X × ℝ) (r : ℝ) ↦ φ (ϕ r p.1))
      (hφ.comp (ϕ.continuous continuous_snd (continuous_fst.comp continuous_fst))) continuous_snd)
    0 T)

/-- Global bounded flow cohomology of continuous $\varphi$ with its time-$T$ Birkhoff smoothing. -/
theorem isFlowCohomologousOn_birkhoffAvgPotential_flow [CompactSpace X]
    (ϕ : Flow ℝ X) (φ : C(X, ℝ)) {T : ℝ} (hT : T ≠ 0) :
    IsFlowCohomologousOn ϕ Set.univ (birkhoffAvgPotential ϕ φ T) φ :=
  isFlowCohomologousOn_birkhoffAvgPotential ϕ.map_add (φ.continuous.isOrbitContinuous ϕ) hT
    ⟨‖φ‖, fun u _ r _ ↦ by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm φ (ϕ r u)⟩
end ContinuousFlow
end BirkhoffSmoothing

/-! ### 5. Non-Vacuous Concrete Witnesses on `Fin 2` -/

section BinaryWitness
/-- Binary Gibbs / Bernoulli pressure on `Fin 2`: $P(\psi) = \log(e^{\psi(0)} + e^{\psi(1)})$. -/
noncomputable def binaryGibbsPressure (ψ : C(Fin 2, ℝ)) : ℝ :=
  Real.log (Real.exp (ψ 0) + Real.exp (ψ 1))

lemma binaryGibbsPressure_def (ψ : C(Fin 2, ℝ)) :
    binaryGibbsPressure ψ = Real.log (Real.exp (ψ 0) + Real.exp (ψ 1)) := rfl

@[simp, grind =] theorem binaryGibbsPressure_zero : binaryGibbsPressure 0 = Real.log 2 := by
  simp [binaryGibbsPressure_def, one_add_one_eq_two]

/-- Monotonicity of `binaryGibbsPressure`. -/
theorem monotone_binaryGibbsPressure : Monotone binaryGibbsPressure := fun _ _ h ↦
  Real.log_le_log (add_pos (Real.exp_pos _) (Real.exp_pos _))
    (add_le_add (Real.exp_le_exp.mpr (h 0)) (Real.exp_le_exp.mpr (h 1)))

/-- Translation equivariance of `binaryGibbsPressure`. -/
theorem binaryGibbsPressure_add_const (φ : C(Fin 2, ℝ)) (c : ℝ) :
    binaryGibbsPressure (φ + ContinuousMap.const (Fin 2) c) = binaryGibbsPressure φ + c := by
  change Real.log (Real.exp (φ 0 + c) + Real.exp (φ 1 + c)) =
    Real.log (Real.exp (φ 0) + Real.exp (φ 1)) + c
  rw [Real.exp_add, Real.exp_add, ← add_mul,
    Real.log_mul (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne' (Real.exp_pos c).ne', Real.log_exp]

/-- Binary Shannon entropy $H(\mu) = -p \log p - (1-p)\log(1-p)$ on `Fin 2`. -/
noncomputable def binaryShannonEntropy (μ : ProbabilityMeasure (Fin 2)) : ℝ :=
  Real.negMulLog (((μ : Measure (Fin 2)) {0}).toReal) +
    Real.negMulLog (((μ : Measure (Fin 2)) {1}).toReal)

lemma binaryShannonEntropy_def (μ : ProbabilityMeasure (Fin 2)) :
    binaryShannonEntropy μ = Real.negMulLog (((μ : Measure (Fin 2)) {0}).toReal) +
      Real.negMulLog (((μ : Measure (Fin 2)) {1}).toReal) := rfl

private lemma fin2_prob_weights (μ : ProbabilityMeasure (Fin 2)) :
    0 ≤ ((μ : Measure (Fin 2)) {0}).toReal ∧ 0 ≤ ((μ : Measure (Fin 2)) {1}).toReal ∧
      ((μ : Measure (Fin 2)) {0}).toReal + ((μ : Measure (Fin 2)) {1}).toReal = 1 := by
  have hadd : (μ : Measure (Fin 2)) {0} + (μ : Measure (Fin 2)) {1} = 1 := by
    rw [← measure_union (by simp) (measurableSet_singleton _),
      ← (show (Set.univ : Set (Fin 2)) = {0} ∪ {1} by ext i; fin_cases i <;> simp), measure_univ]
  exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg, by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hadd, ENNReal.toReal_one]⟩

private lemma fin2_integral_eq (μ : ProbabilityMeasure (Fin 2)) (ψ : C(Fin 2, ℝ)) :
    ∫ x, ψ x ∂μ =
      ((μ : Measure (Fin 2)) {0}).toReal * ψ 0 + ((μ : Measure (Fin 2)) {1}).toReal * ψ 1 := by
  rw [integral_fintype (integrable_continuousMap μ ψ), Fin.sum_univ_two]
  simp [Measure.real, smul_eq_mul]

private lemma negMulLog_add_le_log_sum_exp (p q a b : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) :
    Real.negMulLog p + Real.negMulLog q ≤ Real.log (Real.exp a + Real.exp b) - (p * a + q * b) := by
  set Z := Real.exp a + Real.exp b; have hZ : 0 < Z := add_pos (Real.exp_pos a) (Real.exp_pos b)
  have hterm (x r : ℝ) (hx : 0 ≤ x) (hr : 0 < r) : x * Real.log r - x * Real.log x ≤ r - x := by
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · simpa using hr.le
    · have h1 := Real.log_le_sub_one_of_pos (div_pos hr hxpos)
      rw [Real.log_div hr.ne' hxpos.ne'] at h1
      nlinarith [mul_le_mul_of_nonneg_left h1 hxpos.le, show x * (r / x - 1) = r - x by field_simp]
  have h0 := hterm p (Real.exp a / Z) hp (div_pos (Real.exp_pos a) hZ)
  have h1 := hterm q (Real.exp b / Z) hq (div_pos (Real.exp_pos b) hZ)
  rw [Real.log_div (Real.exp_pos a).ne' hZ.ne', Real.log_exp] at h0
  rw [Real.log_div (Real.exp_pos b).ne' hZ.ne', Real.log_exp] at h1
  simp only [Real.negMulLog]
  linarith [show Real.exp a / Z + Real.exp b / Z = 1 by rw [← add_div, div_self hZ.ne'],
    show (p + q) * Real.log Z = Real.log Z by rw [hpq, one_mul]]

private lemma fenchelEntropy_le_zero_of_atom (μ : ProbabilityMeasure (Fin 2))
    (h : ((μ : Measure (Fin 2)) {0}).toReal = 0 ∨ ((μ : Measure (Fin 2)) {1}).toReal = 0) :
    fenchelEntropy binaryGibbsPressure μ ≤ 0 := by
  refine ereal_le_coe_of_forall_pos fun ε hε ↦ ?_
  have hexp : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  rcases h with hp0 | hq0
  · refine (fenchelEntropy_le binaryGibbsPressure
      ⟨![Real.log (Real.exp ε - 1), 0], continuous_of_discreteTopology⟩ μ).trans_eq (congrArg _ ?_)
    rw [binaryGibbsPressure_def, fin2_integral_eq, hp0]; simp [Real.exp_log hexp]
  · refine (fenchelEntropy_le binaryGibbsPressure
      ⟨![0, Real.log (Real.exp ε - 1)], continuous_of_discreteTopology⟩ μ).trans_eq (congrArg _ ?_)
    rw [binaryGibbsPressure_def, fin2_integral_eq, hq0]; simp [Real.exp_log hexp]

/-- Exact Fenchel entropy identity on `Fin 2`: `fenchelEntropy binaryGibbsPressure μ` equals
`binaryShannonEntropy μ` for every `μ : ProbabilityMeasure (Fin 2)`. -/
theorem fenchelEntropy_binaryGibbsPressure (μ : ProbabilityMeasure (Fin 2)) :
    fenchelEntropy binaryGibbsPressure μ = ((binaryShannonEntropy μ : ℝ) : EReal) := by
  obtain ⟨hp, hq, hpq⟩ := fin2_prob_weights μ
  refine le_antisymm ?_ (le_fenchelEntropy_iff.mpr fun ψ ↦ by
    rw [EReal.coe_le_coe_iff, binaryShannonEntropy_def, binaryGibbsPressure_def, fin2_integral_eq]
    exact negMulLog_add_le_log_sum_exp _ _ (ψ 0) (ψ 1) hp hq hpq)
  rcases eq_or_lt_of_le hp with hp0 | hppos
  · rw [show binaryShannonEntropy μ = 0 by rw [binaryShannonEntropy_def, ← hp0,
        show ((μ : Measure (Fin 2)) {1}).toReal = 1 by linarith]; simp, EReal.coe_zero]
    exact fenchelEntropy_le_zero_of_atom μ (Or.inl hp0.symm)
  · rcases eq_or_lt_of_le hq with hq0 | hqpos
    · rw [show binaryShannonEntropy μ = 0 by rw [binaryShannonEntropy_def, ← hq0,
          show ((μ : Measure (Fin 2)) {0}).toReal = 1 by linarith]; simp, EReal.coe_zero]
      exact fenchelEntropy_le_zero_of_atom μ (Or.inr hq0.symm)
    · let ψ : C(Fin 2, ℝ) := ⟨![Real.log (((μ : Measure (Fin 2)) {0}).toReal),
        Real.log (((μ : Measure (Fin 2)) {1}).toReal)], continuous_of_discreteTopology⟩
      refine (fenchelEntropy_le binaryGibbsPressure ψ μ).trans_eq (congrArg _ ?_)
      rw [binaryGibbsPressure_def, fin2_integral_eq, binaryShannonEntropy_def]
      change Real.log (Real.exp (Real.log _) + Real.exp (Real.log _)) - _ = _
      rw [Real.exp_log hppos, Real.exp_log hqpos, hpq, Real.log_one]
      simp only [ψ, ContinuousMap.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.negMulLog]; ring

/-- The Dirac probability measure at `0 : Fin 2`. -/
noncomputable def binaryDiracZeroProb : ProbabilityMeasure (Fin 2) :=
  ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩

lemma binaryDiracZeroProb_def : (binaryDiracZeroProb : Measure (Fin 2)) = Measure.dirac 0 := rfl

/-- The uniform probability measure $\frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ on `Fin 2`. -/
noncomputable def binaryUniformProb : ProbabilityMeasure (Fin 2) :=
  ProbabilityMeasure.convexComb (show (2⁻¹ : ℝ≥0∞) + (2⁻¹ : ℝ≥0∞) = 1 by
      rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])
    binaryDiracZeroProb ⟨Measure.dirac 1, Measure.dirac.isProbabilityMeasure⟩

lemma binaryUniformProb_def :
    (binaryUniformProb : Measure (Fin 2)) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 := by
  let δ1 : ProbabilityMeasure (Fin 2) := ⟨Measure.dirac 1, Measure.dirac.isProbabilityMeasure⟩
  change (ProbabilityMeasure.convexComb _ binaryDiracZeroProb δ1 : Measure (Fin 2)) = _
  rw [ProbabilityMeasure.toMeasure_convexComb, binaryDiracZeroProb_def]; rfl

@[simp, grind =] theorem binaryShannonEntropy_binaryUniformProb :
    binaryShannonEntropy binaryUniformProb = Real.log 2 := by
  rw [binaryShannonEntropy_def, show ((binaryUniformProb : Measure (Fin 2)) {0}).toReal = 2⁻¹ by
      simp [binaryUniformProb_def], show ((binaryUniformProb : Measure (Fin 2)) {1}).toReal = 2⁻¹ by
      simp [binaryUniformProb_def], Real.negMulLog, Real.log_inv]; ring

@[simp, grind =] theorem binaryShannonEntropy_binaryDiracZeroProb :
    binaryShannonEntropy binaryDiracZeroProb = 0 := by
  simp [binaryShannonEntropy_def, binaryDiracZeroProb_def]

/-- At zero potential, the Fenchel rate of `binaryUniformProb` vanishes. -/
theorem fenchelRate_binaryGibbsPressure_zero_uniform :
    fenchelRate binaryGibbsPressure 0 binaryUniformProb = 0 := by
  rw [fenchelRate_eq_zero_iff_fenchelEntropy_eq, fenchelEntropy_binaryGibbsPressure,
    binaryShannonEntropy_binaryUniformProb, binaryGibbsPressure_zero]; simp

/-- At zero potential, the Fenchel rate of `binaryDiracZeroProb` equals $\log 2$. -/
theorem fenchelRate_binaryGibbsPressure_zero_diracZero :
    fenchelRate binaryGibbsPressure 0 binaryDiracZeroProb = ((Real.log 2 : ℝ) : EReal) := by
  rw [fenchelRate_eq_of_fenchelEntropy_eq (fenchelEntropy_binaryGibbsPressure _),
    binaryShannonEntropy_binaryDiracZeroProb, binaryGibbsPressure_zero]; simp

/-- Strict positivity of the Fenchel rate at `binaryDiracZeroProb`. -/
theorem fenchelRate_binaryGibbsPressure_zero_diracZero_pos :
    (0 : EReal) < fenchelRate binaryGibbsPressure 0 binaryDiracZeroProb := by
  rw [fenchelRate_binaryGibbsPressure_zero_diracZero, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
  exact Real.log_pos one_lt_two

/-- Non-vacuity witness: `binaryUniformProb` is an equilibrium state on `Set.univ`. -/
theorem isEquilibriumStateOn_binaryUniformProb :
    IsEquilibriumStateOn Set.univ binaryShannonEntropy 0 binaryUniformProb :=
  ⟨mem_univ _, fun μ _ ↦ by
    simp only [probFreeEnergy_zero, binaryShannonEntropy_binaryUniformProb]
    exact EReal.coe_le_coe_iff.mp <| by
      rw [← fenchelEntropy_binaryGibbsPressure μ, ← binaryGibbsPressure_zero]
      simpa using fenchelEntropy_le binaryGibbsPressure 0 μ⟩

/-- Separating witness: `binaryDiracZeroProb` is not an equilibrium state on `Set.univ`. -/
theorem not_isEquilibriumStateOn_binaryDiracZeroProb :
    ¬ IsEquilibriumStateOn Set.univ binaryShannonEntropy 0 binaryDiracZeroProb := fun h ↦ by
  have hle : probFreeEnergy binaryShannonEntropy 0 binaryUniformProb ≤
      probFreeEnergy binaryShannonEntropy 0 binaryDiracZeroProb := h.2 (mem_univ binaryUniformProb)
  rw [probFreeEnergy_zero, probFreeEnergy_zero, binaryShannonEntropy_binaryUniformProb,
    binaryShannonEntropy_binaryDiracZeroProb] at hle
  exact not_lt_of_ge hle (Real.log_pos one_lt_two)
end BinaryWitness

end Dynamics
