module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Keller–Osserman Transforms and Quasilinear $\varphi$-Laplacian Fluxes

General analytical foundations for coercive quasilinear differential inequalities driven by a
$\varphi$-Laplacian operator $\mathrm{div}(\|\nabla u\|^{-1}\varphi(\|\nabla u\|)\nabla u)$ with
gradient-dependent nonlinearity $b(x) f(u) l(\|\nabla u\|)$:

* Structural classes `EllipticPDE.IsPhiLaplacianFlux` and `EllipticPDE.IsC1PhiLaplacianFlux`, odd
  scalar extension `EllipticPDE.oddPhiExtension`, radial vector flux `EllipticPDE.phiFluxVector` on
  normed and inner-product spaces with continuity and Cauchy–Schwarz monotonicity, and standard
  prototype fluxes ($p$-Laplacian, mean curvature, exponentially harmonic, $(p,q)$-Laplacian).
* Almost-monotonicity via `EllipticPDE.IsCIncreasingOn`, equivalence with `MonotoneOn` at $C = 1$,
  supremum characterization on compact intervals, oscillating non-monotone witness, and integral
  upper bounds.
* Keller–Osserman integral transforms `EllipticPDE.kellerOssermanK`, `EllipticPDE.preLegendreH`,
  `EllipticPDE.potentialF`, right-inverse `EllipticPDE.kellerOssermanKInv`, integration-by-parts
  identity $K = H$ when $l \equiv 1$, integrability conditions `EllipticPDE.SatisfiesKOZero` and
  `EllipticPDE.SatisfiesKOInfty`, and exact exponent criteria $\omega + q < p - 1$ vs.
  $\omega + q > p - 1$ for power nonlinearities.

## Main declarations

* `EllipticPDE.IsPhiLaplacianFlux`, `EllipticPDE.IsC1PhiLaplacianFlux`
* `EllipticPDE.oddPhiExtension`, `EllipticPDE.phiFluxVector`
* `EllipticPDE.inner_phiFluxVector_sub_nonneg`, `EllipticPDE.inner_phiFluxVector_sub_pos_of_ne`
* `EllipticPDE.pLaplacianFlux`, `EllipticPDE.meanCurvatureFlux`,
  `EllipticPDE.expHarmonicFlux`, `EllipticPDE.pqLaplacianFlux`
* `EllipticPDE.IsCIncreasingOn`, `EllipticPDE.isCIncreasingOn_one_iff_monotoneOn`,
  `EllipticPDE.integral_le_mul_of_isCIncreasingOn`
* `EllipticPDE.IsAdmissibleKORate`, `EllipticPDE.kellerOssermanK`, `EllipticPDE.preLegendreH`,
  `EllipticPDE.potentialF`, `EllipticPDE.kellerOssermanKInfty`, `EllipticPDE.kellerOssermanKInv`
* `EllipticPDE.kellerOssermanK_const_one_eq_preLegendreH`
* `EllipticPDE.SatisfiesKOZero`, `EllipticPDE.SatisfiesKOInfty`
* `EllipticPDE.satisfiesKOZero_pLaplacian_pow_iff`,
  `EllipticPDE.satisfiesKOInfty_pLaplacian_pow_iff`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace MeasureTheory NNReal Topology

namespace EllipticPDE

/-! ### 1. $\varphi$-Laplacian Fluxes, Odd Extension, and Vector Monotonicity -/

/-- A continuous scalar flux profile $\varphi \colon \mathbb{R} \to \mathbb{R}$ for the
quasilinear $\varphi$-Laplacian: continuous on $[0, \infty)$, vanishing at $0$, and strictly
positive on $(0, \infty)$. -/
def IsPhiLaplacianFlux (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Ici 0) ∧ φ 0 = 0 ∧ ∀ t : ℝ, 0 < t → 0 < φ t

theorem isPhiLaplacianFlux_def (φ : ℝ → ℝ) :
    IsPhiLaplacianFlux φ = (ContinuousOn φ (Ici 0) ∧ φ 0 = 0 ∧ ∀ t : ℝ, 0 < t → 0 < φ t) := by
  rfl

@[simp]
theorem isPhiLaplacianFlux_iff {φ : ℝ → ℝ} :
    IsPhiLaplacianFlux φ ↔ ContinuousOn φ (Ici 0) ∧ φ 0 = 0 ∧ ∀ t : ℝ, 0 < t → 0 < φ t := by
  rfl

theorem IsPhiLaplacianFlux.nonneg {φ : ℝ → ℝ} (hφ : IsPhiLaplacianFlux φ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ φ t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [hφ.2.1]
  · exact le_of_lt (hφ.2.2 t hpos)

/-- A $C^1$ strictly increasing $\varphi$-Laplacian flux profile: satisfies `IsPhiLaplacianFlux`,
is $C^1$ on $(0, \infty)$, and has strictly positive derivative on $(0, \infty)$. -/
def IsC1PhiLaplacianFlux (φ : ℝ → ℝ) : Prop :=
  IsPhiLaplacianFlux φ ∧ ContDiffOn ℝ 1 φ (Ioi 0) ∧ ∀ t : ℝ, 0 < t → 0 < deriv φ t

theorem isC1PhiLaplacianFlux_def (φ : ℝ → ℝ) :
    IsC1PhiLaplacianFlux φ =
      (IsPhiLaplacianFlux φ ∧ ContDiffOn ℝ 1 φ (Ioi 0) ∧ ∀ t : ℝ, 0 < t → 0 < deriv φ t) := by
  rfl

@[simp]
theorem isC1PhiLaplacianFlux_iff {φ : ℝ → ℝ} :
    IsC1PhiLaplacianFlux φ ↔
      IsPhiLaplacianFlux φ ∧ ContDiffOn ℝ 1 φ (Ioi 0) ∧ ∀ t : ℝ, 0 < t → 0 < deriv φ t := by
  rfl

/-- Positive derivative on $(0, \infty)$ together with continuity on $[0, \infty)$ implies that
any `IsC1PhiLaplacianFlux` is strictly increasing on $[0, \infty)$. -/
theorem IsC1PhiLaplacianFlux.strictMonoOn {φ : ℝ → ℝ} (hφ : IsC1PhiLaplacianFlux φ) :
    StrictMonoOn φ (Ici 0) := by
  have hdiff : DifferentiableOn ℝ φ (Ioi 0) :=
    hφ.2.1.differentiableOn one_ne_zero
  intro a ha b hb hab
  have hcont : ContinuousOn φ (Icc a b) :=
    hφ.1.1.mono (fun x hx ↦ le_trans ha hx.1)
  have hd : DifferentiableOn ℝ φ (Ioo a b) :=
    hdiff.mono (fun x hx ↦ lt_of_le_of_lt ha hx.1)
  obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope φ hab hcont hd
  have hc_pos : 0 < c := lt_of_le_of_lt ha hc.1
  have hpos : 0 < deriv φ c := hφ.2.2 c hc_pos
  rw [hderiv, div_pos_iff_of_pos_right (sub_pos.mpr hab)] at hpos
  linarith

/-- Odd extension of a scalar flux $\varphi$ from $[0, \infty)$ to all of $\mathbb{R}$, setting
$\tilde\varphi(s) = -\varphi(-s)$ for $s < 0$. -/
def oddPhiExtension (φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  if 0 ≤ s then φ s else -φ (-s)

theorem oddPhiExtension_def (φ : ℝ → ℝ) (s : ℝ) :
    oddPhiExtension φ s = if 0 ≤ s then φ s else -φ (-s) := by
  rfl

@[simp]
theorem oddPhiExtension_of_nonneg (φ : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    oddPhiExtension φ s = φ s := by
  simp [oddPhiExtension, hs]

theorem oddPhiExtension_of_neg (φ : ℝ → ℝ) {s : ℝ} (hs : s < 0) :
    oddPhiExtension φ s = -φ (-s) := by
  simp [oddPhiExtension, not_le.mpr hs]

theorem oddPhiExtension_zero {φ : ℝ → ℝ} (h0 : φ 0 = 0) :
    oddPhiExtension φ 0 = 0 := by
  simp [oddPhiExtension, h0]

theorem oddPhiExtension_neg {φ : ℝ → ℝ} (h0 : φ 0 = 0) (s : ℝ) :
    oddPhiExtension φ (-s) = -oddPhiExtension φ s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hns : 0 ≤ -s := by linarith
    rw [oddPhiExtension_of_nonneg φ hns, oddPhiExtension_of_neg φ hs, neg_neg]
  · simp [oddPhiExtension, h0]
  · have hns : -s < 0 := by linarith
    rw [oddPhiExtension_of_neg φ hns, oddPhiExtension_of_nonneg φ (le_of_lt hs), neg_neg]

theorem continuous_oddPhiExtension {φ : ℝ → ℝ} (hφ : IsPhiLaplacianFlux φ) :
    Continuous (oddPhiExtension φ) := by
  rw [continuous_iff_continuousAt]
  intro s
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hns : 0 < -s := by linarith
    have hc : ContinuousWithinAt φ (Ici 0) (-s) := hφ.1 (-s) (le_of_lt hns)
    have hcont : ContinuousAt (fun x : ℝ ↦ -φ (-x)) s :=
      ((hc.continuousAt (Ici_mem_nhds hns)).comp continuous_neg.continuousAt).neg
    refine hcont.congr ?_
    filter_upwards [Iio_mem_nhds hs] with x hx
    exact (oddPhiExtension_of_neg φ hx).symm
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hc0 : ContinuousWithinAt φ (Ici 0) 0 := hφ.1 0 (le_refl 0)
    rw [Metric.continuousWithinAt_iff] at hc0
    obtain ⟨δ, hδ, hclose⟩ := hc0 ε hε
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    rw [oddPhiExtension_zero hφ.2.1, Real.dist_eq, sub_zero]
    have habs : dist |x| 0 < δ := by simpa [Real.dist_eq] using hx
    have hval := hclose (abs_nonneg x) habs
    rw [hφ.2.1, Real.dist_eq, sub_zero] at hval
    rcases le_or_gt 0 x with hnn | hneg
    · rw [oddPhiExtension_of_nonneg φ hnn]
      simpa [abs_of_nonneg hnn] using hval
    · rw [oddPhiExtension_of_neg φ hneg, abs_neg]
      simpa [abs_of_neg hneg] using hval
  · have hc : ContinuousWithinAt φ (Ici 0) s := hφ.1 s (le_of_lt hs)
    have hcont : ContinuousAt φ s := hc.continuousAt (Ici_mem_nhds hs)
    refine hcont.congr ?_
    filter_upwards [Ioi_mem_nhds hs] with x hx
    exact (oddPhiExtension_of_nonneg φ (le_of_lt hx)).symm

/-- Strict monotonicity of the odd extension on all of $\mathbb{R}$ when $\varphi$ is strictly
increasing on $[0, \infty)$ with $\varphi(0) = 0$. -/
theorem strictMono_oddPhiExtension {φ : ℝ → ℝ} (h0 : φ 0 = 0) (hmono : StrictMonoOn φ (Ici 0)) :
    StrictMono (oddPhiExtension φ) := by
  intro a b hab
  have hpos : ∀ t > 0, 0 < φ t := fun t ht ↦ by
    simpa [h0] using hmono (le_refl (0 : ℝ)) (le_of_lt ht) ht
  by_cases ha : 0 ≤ a
  · have hb : 0 ≤ b := le_trans ha (le_of_lt hab)
    rw [oddPhiExtension_of_nonneg φ ha, oddPhiExtension_of_nonneg φ hb]
    exact hmono ha hb hab
  · push Not at ha
    by_cases hb : 0 ≤ b
    · rw [oddPhiExtension_of_neg φ ha, oddPhiExtension_of_nonneg φ hb]
      have hna : 0 < φ (-a) := hpos (-a) (by linarith)
      rcases eq_or_lt_of_le hb with rfl | hbpos
      · linarith
      · linarith [hpos b hbpos]
    · push Not at hb
      rw [oddPhiExtension_of_neg φ ha, oddPhiExtension_of_neg φ hb]
      have hlt : -b < -a := by linarith
      have hval := hmono (by linarith : (0 : ℝ) ≤ -b) (by linarith : (0 : ℝ) ≤ -a) hlt
      linarith

/-- Radial vector flux $\Phi_\varphi(v) = \|v\|^{-1}\varphi(\|v\|) v$ (extended by $0$ at $v = 0$)
associated with a scalar profile $\varphi$ on a real normed space. -/
def phiFluxVector {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (φ : ℝ → ℝ) (v : V) : V :=
  if ‖v‖ = 0 then 0 else (φ ‖v‖ / ‖v‖) • v

theorem phiFluxVector_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (φ : ℝ → ℝ) (v : V) :
    phiFluxVector φ v = if ‖v‖ = 0 then 0 else (φ ‖v‖ / ‖v‖) • v := by
  rfl

@[simp]
theorem phiFluxVector_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (φ : ℝ → ℝ) :
    phiFluxVector φ (0 : V) = 0 := by
  simp [phiFluxVector]

theorem phiFluxVector_of_ne_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (φ : ℝ → ℝ) {v : V} (hv : v ≠ 0) :
    phiFluxVector φ v = (φ ‖v‖ / ‖v‖) • v := by
  simp [phiFluxVector, norm_eq_zero.not.mpr hv]

theorem norm_phiFluxVector {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {φ : ℝ → ℝ} (hφ : IsPhiLaplacianFlux φ) (v : V) :
    ‖phiFluxVector φ v‖ = φ ‖v‖ := by
  by_cases hv : v = 0
  · subst hv
    simp [hφ.2.1]
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hnn : 0 ≤ φ ‖v‖ := hφ.nonneg (le_of_lt hn)
    rw [phiFluxVector_of_ne_zero φ hv, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hnn (le_of_lt hn)), div_mul_cancel₀ _ (ne_of_gt hn)]

theorem inner_phiFluxVector_self {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : ℝ → ℝ) (v : V) :
    ⟪phiFluxVector φ v, v⟫_ℝ = φ ‖v‖ * ‖v‖ := by
  by_cases hv : v = 0
  · subst hv
    simp
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    rw [phiFluxVector_of_ne_zero φ hv, real_inner_smul_left, real_inner_self_eq_norm_mul_norm]
    field_simp [hn]

/-- Continuity of the vector flux $v \mapsto \Phi_\varphi(v)$ across the origin on any normed
vector space whenever $\varphi$ satisfies `IsPhiLaplacianFlux`. -/
theorem continuous_phiFluxVector {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {φ : ℝ → ℝ} (hφ : IsPhiLaplacianFlux φ) :
    Continuous (phiFluxVector φ : V → V) := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : v = 0
  · subst hv
    rw [Metric.continuousAt_iff]
    intro ε hε
    have h0 : ContinuousWithinAt φ (Ici 0) 0 := hφ.1 0 (le_refl 0)
    rw [Metric.continuousWithinAt_iff] at h0
    obtain ⟨δ, hδ, hclose⟩ := h0 ε hε
    refine ⟨δ, hδ, fun w hw ↦ ?_⟩
    rw [phiFluxVector_zero, dist_zero_right, norm_phiFluxVector hφ]
    have hnw : dist ‖w‖ 0 < δ := by simpa using hw
    have hval := hclose (norm_nonneg w) hnw
    rw [hφ.2.1, Real.dist_eq, sub_zero, abs_of_nonneg (hφ.nonneg (norm_nonneg w))] at hval
    exact hval
  · have hopen : {w : V | w ≠ 0} ∈ 𝓝 v := isOpen_ne.mem_nhds hv
    have hcont_away : ContinuousAt (fun w : V ↦ (φ ‖w‖ / ‖w‖) • w) v := by
      have hφ_at : ContinuousAt (fun w : V ↦ φ ‖w‖) v := by
        have hwithin : ContinuousWithinAt φ (Ici 0) ‖v‖ := hφ.1 ‖v‖ (norm_nonneg v)
        have hnhds : Ici (0 : ℝ) ∈ 𝓝 ‖v‖ := Ici_mem_nhds (norm_pos_iff.mpr hv)
        exact (hwithin.continuousAt hnhds).comp continuous_norm.continuousAt
      exact ((hφ_at.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hv))).smul
        continuousAt_id
    refine hcont_away.congr ?_
    filter_upwards [hopen] with w hw
    exact (phiFluxVector_of_ne_zero φ hw).symm

/-- Monotonicity of the $\varphi$-Laplacian vector flux on any real inner-product space when
$\varphi$ is nondecreasing and nonnegative on $[0, \infty)$. -/
theorem inner_phiFluxVector_sub_nonneg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {φ : ℝ → ℝ} (hnn : ∀ t ≥ 0, 0 ≤ φ t) (hmono : MonotoneOn φ (Ici 0))
    (u v : V) :
    0 ≤ ⟪phiFluxVector φ u - phiFluxVector φ v, u - v⟫_ℝ := by
  by_cases hu : u = 0
  · subst hu
    simp only [phiFluxVector_zero, zero_sub, inner_neg_left, inner_neg_right, neg_neg,
      inner_phiFluxVector_self]
    exact mul_nonneg (hnn ‖v‖ (norm_nonneg v)) (norm_nonneg v)
  · by_cases hv : v = 0
    · subst hv
      simp only [phiFluxVector_zero, sub_zero, inner_phiFluxVector_self]
      exact mul_nonneg (hnn ‖u‖ (norm_nonneg u)) (norm_nonneg u)
    · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hcs : ⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
      have hexp :
          ⟪phiFluxVector φ u - phiFluxVector φ v, u - v⟫_ℝ =
            (φ ‖u‖ - φ ‖v‖) * (‖u‖ - ‖v‖) +
              (φ ‖u‖ / ‖u‖ + φ ‖v‖ / ‖v‖) * (‖u‖ * ‖v‖ - ⟪u, v⟫_ℝ) := by
        rw [phiFluxVector_of_ne_zero φ hu, phiFluxVector_of_ne_zero φ hv]
        rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_mul_norm, real_inner_self_eq_norm_mul_norm, real_inner_comm v u]
        have hnu' : ‖u‖ ≠ 0 := ne_of_gt hnu
        have hnv' : ‖v‖ ≠ 0 := ne_of_gt hnv
        field_simp [hnu', hnv']
        ring
      rw [hexp]
      have hterm1 : 0 ≤ (φ ‖u‖ - φ ‖v‖) * (‖u‖ - ‖v‖) := by
        rcases le_total ‖u‖ ‖v‖ with huv | hvu
        · exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (hmono (le_of_lt hnu) (le_of_lt hnv) huv))
            (sub_nonpos.mpr huv)
        · exact mul_nonneg
            (sub_nonneg.mpr (hmono (le_of_lt hnv) (le_of_lt hnu) hvu))
            (sub_nonneg.mpr hvu)
      have hterm2 : 0 ≤ (φ ‖u‖ / ‖u‖ + φ ‖v‖ / ‖v‖) * (‖u‖ * ‖v‖ - ⟪u, v⟫_ℝ) := by
        refine mul_nonneg ?_ (sub_nonneg.mpr hcs)
        exact add_nonneg (div_nonneg (hnn ‖u‖ (le_of_lt hnu)) (le_of_lt hnu))
          (div_nonneg (hnn ‖v‖ (le_of_lt hnv)) (le_of_lt hnv))
      linarith

/-- Strict monotonicity of the $\varphi$-Laplacian vector flux on any real inner-product space when
$\varphi$ is strictly increasing on $[0, \infty)$ with $\varphi(0) = 0$. -/
theorem inner_phiFluxVector_sub_pos_of_ne {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {φ : ℝ → ℝ} (h0 : φ 0 = 0) (hmono : StrictMonoOn φ (Ici 0))
    {u v : V} (huv : u ≠ v) :
    0 < ⟪phiFluxVector φ u - phiFluxVector φ v, u - v⟫_ℝ := by
  have hpos : ∀ t > 0, 0 < φ t := fun t ht ↦ by
    simpa [h0] using hmono (le_refl (0 : ℝ)) (le_of_lt ht) ht
  by_cases hu : u = 0
  · subst hu
    have hv : v ≠ 0 := Ne.symm huv
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    simp only [phiFluxVector_zero, zero_sub, inner_neg_left, inner_neg_right, neg_neg,
      inner_phiFluxVector_self]
    exact mul_pos (hpos ‖v‖ hnv) hnv
  · by_cases hv : v = 0
    · subst hv
      have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
      simp only [phiFluxVector_zero, sub_zero, inner_phiFluxVector_self]
      exact mul_pos (hpos ‖u‖ hnu) hnu
    · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hexp :
          ⟪phiFluxVector φ u - phiFluxVector φ v, u - v⟫_ℝ =
            (φ ‖u‖ - φ ‖v‖) * (‖u‖ - ‖v‖) +
              (φ ‖u‖ / ‖u‖ + φ ‖v‖ / ‖v‖) * (‖u‖ * ‖v‖ - ⟪u, v⟫_ℝ) := by
        rw [phiFluxVector_of_ne_zero φ hu, phiFluxVector_of_ne_zero φ hv]
        rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_mul_norm, real_inner_self_eq_norm_mul_norm, real_inner_comm v u]
        field_simp [ne_of_gt hnu, ne_of_gt hnv]
        ring
      rw [hexp]
      have hcs : ⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
      have hsum_pos : 0 < φ ‖u‖ / ‖u‖ + φ ‖v‖ / ‖v‖ :=
        add_pos (div_pos (hpos ‖u‖ hnu) hnu) (div_pos (hpos ‖v‖ hnv) hnv)
      by_cases hnorm : ‖u‖ = ‖v‖
      · have hstrict_cs : ⟪u, v⟫_ℝ < ‖u‖ * ‖v‖ := by
          by_contra hge
          push Not at hge
          have heq_cs : ⟪u, v⟫_ℝ = ‖u‖ * ‖v‖ := le_antisymm hcs hge
          have hsub_sq : ‖u - v‖ ^ 2 = 0 := by
            rw [norm_sub_sq_real]
            nlinarith [hnorm, heq_cs]
          exact huv (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub_sq)))
        have hzero : (φ ‖u‖ - φ ‖v‖) * (‖u‖ - ‖v‖) = 0 := by
          rw [hnorm]
          ring
        rw [hzero, zero_add]
        exact mul_pos hsum_pos (sub_pos.mpr hstrict_cs)
      · have hterm1 : 0 < (φ ‖u‖ - φ ‖v‖) * (‖u‖ - ‖v‖) := by
          rcases lt_or_gt_of_ne hnorm with hlt | hgt
          · exact mul_pos_of_neg_of_neg
              (sub_neg.mpr (hmono (le_of_lt hnu) (le_of_lt hnv) hlt))
              (sub_neg.mpr hlt)
          · exact mul_pos
              (sub_pos.mpr (hmono (le_of_lt hnv) (le_of_lt hnu) hgt))
              (sub_pos.mpr hgt)
        have hterm2 : 0 ≤ (φ ‖u‖ / ‖u‖ + φ ‖v‖ / ‖v‖) * (‖u‖ * ‖v‖ - ⟪u, v⟫_ℝ) :=
          mul_nonneg (le_of_lt hsum_pos) (sub_nonneg.mpr hcs)
        linarith

/-! ### 2. Canonical Prototype Fluxes -/

/-- The $p$-Laplacian scalar flux $\varphi_p(t) = (\max(t, 0))^{p - 1}$ for $p > 1$. -/
def pLaplacianFlux (p t : ℝ) : ℝ :=
  max t 0 ^ (p - 1)

theorem pLaplacianFlux_def (p t : ℝ) : pLaplacianFlux p t = max t 0 ^ (p - 1) := by
  rfl

@[simp]
theorem pLaplacianFlux_of_nonneg (p : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    pLaplacianFlux p t = t ^ (p - 1) := by
  simp [pLaplacianFlux, max_eq_left ht]

theorem pLaplacianFlux_zero {p : ℝ} (hp : 1 < p) : pLaplacianFlux p 0 = 0 := by
  simp [pLaplacianFlux, Real.zero_rpow (by linarith : p - 1 ≠ 0)]

theorem isC1PhiLaplacianFlux_pLaplacianFlux {p : ℝ} (hp : 1 < p) :
    IsC1PhiLaplacianFlux (pLaplacianFlux p) := by
  refine ⟨⟨?_, pLaplacianFlux_zero hp, fun t ht ↦ ?_⟩, ?_, fun t ht ↦ ?_⟩
  · refine ContinuousOn.rpow_const (continuous_id.max continuous_const).continuousOn ?_
    intro x _
    right
    linarith
  · rw [pLaplacianFlux_of_nonneg p (le_of_lt ht)]
    exact Real.rpow_pos_of_pos ht (p - 1)
  · have hcongr : EqOn (fun t : ℝ ↦ t ^ (p - 1)) (pLaplacianFlux p) (Ioi 0) :=
      fun t (ht : 0 < t) ↦ (pLaplacianFlux_of_nonneg p (le_of_lt ht)).symm
    refine (ContDiffOn.rpow_const_of_ne contDiffOn_id (fun x (hx : 0 < x) ↦ ne_of_gt hx)).congr
      hcongr.symm
  · have heq : pLaplacianFlux p =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ (p - 1) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact pLaplacianFlux_of_nonneg p (le_of_lt hs)
    rw [heq.deriv_eq, (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl (ne_of_gt ht))).deriv]
    exact mul_pos (by linarith) (Real.rpow_pos_of_pos ht (p - 1 - 1))

/-- The mean curvature scalar flux $\varphi_{\mathrm{MC}}(t) = t / \sqrt{1 + t^2}$. -/
def meanCurvatureFlux (t : ℝ) : ℝ :=
  t / Real.sqrt (1 + t ^ 2)

theorem meanCurvatureFlux_def (t : ℝ) : meanCurvatureFlux t = t / Real.sqrt (1 + t ^ 2) := by
  rfl

@[simp]
theorem meanCurvatureFlux_zero : meanCurvatureFlux 0 = 0 := by
  simp [meanCurvatureFlux]

theorem hasDerivAt_meanCurvatureFlux (t : ℝ) :
    HasDerivAt meanCurvatureFlux (1 / (Real.sqrt (1 + t ^ 2) * (1 + t ^ 2))) t := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsq : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2))
      ((2 * t) / (2 * Real.sqrt (1 + t ^ 2))) t :=
    hsq.sqrt (ne_of_gt hpos)
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / Real.sqrt (1 + s ^ 2))
      ((1 * Real.sqrt (1 + t ^ 2) - t * ((2 * t) / (2 * Real.sqrt (1 + t ^ 2)))) /
        Real.sqrt (1 + t ^ 2) ^ 2) t :=
    (hasDerivAt_id' t).div hsqrt (ne_of_gt (Real.sqrt_pos.mpr hpos))
  unfold meanCurvatureFlux
  refine hdiv.congr_deriv ?_
  have hne : Real.sqrt (1 + t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hsq_eq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  rw [hsq_eq]
  field_simp [hne]
  linarith [hsq_eq]

theorem isC1PhiLaplacianFlux_meanCurvatureFlux :
    IsC1PhiLaplacianFlux meanCurvatureFlux := by
  have hcd : ContDiff ℝ 1 meanCurvatureFlux := by
    refine contDiff_id.div ?_ (fun x ↦ ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
    exact ContDiff.sqrt (contDiff_const.add (contDiff_id.pow 2)) (fun x ↦ by positivity)
  refine ⟨⟨hcd.continuous.continuousOn, meanCurvatureFlux_zero, fun t ht ↦ ?_⟩,
    hcd.contDiffOn, fun t _ ↦ ?_⟩
  · exact div_pos ht (Real.sqrt_pos.mpr (by positivity))
  · rw [(hasDerivAt_meanCurvatureFlux t).deriv]
    positivity

/-- The exponentially harmonic scalar flux $\varphi(t) = t \exp(t^2)$. -/
def expHarmonicFlux (t : ℝ) : ℝ :=
  t * Real.exp (t ^ 2)

theorem expHarmonicFlux_def (t : ℝ) : expHarmonicFlux t = t * Real.exp (t ^ 2) := by
  rfl

@[simp]
theorem expHarmonicFlux_zero : expHarmonicFlux 0 = 0 := by
  simp [expHarmonicFlux]

theorem isC1PhiLaplacianFlux_expHarmonicFlux :
    IsC1PhiLaplacianFlux expHarmonicFlux := by
  have hcd : ContDiff ℝ 1 expHarmonicFlux :=
    contDiff_id.mul (Real.contDiff_exp.comp (contDiff_id.pow 2))
  refine ⟨⟨hcd.continuous.continuousOn, expHarmonicFlux_zero, fun t ht ↦ ?_⟩,
    hcd.contDiffOn, fun t _ ↦ ?_⟩
  · exact mul_pos ht (Real.exp_pos _)
  · have hd : HasDerivAt expHarmonicFlux ((1 + 2 * t ^ 2) * Real.exp (t ^ 2)) t := by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (s ^ 2)) (Real.exp (t ^ 2) * (2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).exp
      have hmul : HasDerivAt (fun s : ℝ ↦ s * Real.exp (s ^ 2))
          (1 * Real.exp (t ^ 2) + t * (Real.exp (t ^ 2) * (2 * t))) t :=
        (hasDerivAt_id' t).mul hexp
      unfold expHarmonicFlux
      exact hmul.congr_deriv (by ring)
    rw [hd.deriv]
    exact mul_pos (by positivity) (Real.exp_pos _)

/-- The $(p, q)$-Laplacian scalar flux $\varphi_{p,q}(t) = (\max(t,0))^{p-1} + (\max(t,0))^{q-1}$
for $1 < q < p$. -/
def pqLaplacianFlux (p q t : ℝ) : ℝ :=
  pLaplacianFlux p t + pLaplacianFlux q t

theorem pqLaplacianFlux_def (p q t : ℝ) :
    pqLaplacianFlux p q t = pLaplacianFlux p t + pLaplacianFlux q t := by
  rfl

theorem isC1PhiLaplacianFlux_pqLaplacianFlux {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    IsC1PhiLaplacianFlux (pqLaplacianFlux p q) := by
  have hp : 1 < p := lt_trans hq hqp
  have hp1 := isC1PhiLaplacianFlux_pLaplacianFlux hp
  have hq1 := isC1PhiLaplacianFlux_pLaplacianFlux hq
  refine ⟨⟨hp1.1.1.add hq1.1.1, ?_, fun t ht ↦ add_pos (hp1.1.2.2 t ht) (hq1.1.2.2 t ht)⟩,
    hp1.2.1.add hq1.2.1, fun t ht ↦ ?_⟩
  · rw [pqLaplacianFlux_def, pLaplacianFlux_zero hp, pLaplacianFlux_zero hq, add_zero]
  · have hdp : DifferentiableAt ℝ (pLaplacianFlux p) t :=
      (hp1.2.1.differentiableOn one_ne_zero t ht).differentiableAt (Ioi_mem_nhds ht)
    have hdq : DifferentiableAt ℝ (pLaplacianFlux q) t :=
      (hq1.2.1.differentiableOn one_ne_zero t ht).differentiableAt (Ioi_mem_nhds ht)
    have hd : HasDerivAt (pqLaplacianFlux p q)
        (deriv (pLaplacianFlux p) t + deriv (pLaplacianFlux q) t) t :=
      hdp.hasDerivAt.add hdq.hasDerivAt
    rw [hd.deriv]
    exact add_pos (hp1.2.2 t ht) (hq1.2.2 t ht)

/-! ### 3. $C$-Increasing Functions and Integral Estimates -/

/-- A function $h \colon \mathbb{R} \to \mathbb{R}$ is **$C$-increasing** on $s \subseteq
\mathbb{R}$ if $C \ge 1$ and $h(x) \le C h(y)$ whenever $x, y \in s$ satisfy $x \le y$. -/
def IsCIncreasingOn (C : ℝ) (s : Set ℝ) (h : ℝ → ℝ) : Prop :=
  1 ≤ C ∧ ∀ x ∈ s, ∀ y ∈ s, x ≤ y → h x ≤ C * h y

theorem isCIncreasingOn_def (C : ℝ) (s : Set ℝ) (h : ℝ → ℝ) :
    IsCIncreasingOn C s h = (1 ≤ C ∧ ∀ x ∈ s, ∀ y ∈ s, x ≤ y → h x ≤ C * h y) := by
  rfl

@[simp]
theorem isCIncreasingOn_iff {C : ℝ} {s : Set ℝ} {h : ℝ → ℝ} :
    IsCIncreasingOn C s h ↔ 1 ≤ C ∧ ∀ x ∈ s, ∀ y ∈ s, x ≤ y → h x ≤ C * h y := by
  rfl

/-- $1$-increasing on $s$ is equivalent to `MonotoneOn h s`. -/
theorem isCIncreasingOn_one_iff_monotoneOn {s : Set ℝ} {h : ℝ → ℝ} :
    IsCIncreasingOn 1 s h ↔ MonotoneOn h s := by
  simp [IsCIncreasingOn, MonotoneOn]

theorem IsCIncreasingOn.mono_set {C : ℝ} {s s' : Set ℝ} {h : ℝ → ℝ}
    (hh : IsCIncreasingOn C s h) (hsub : s' ⊆ s) :
    IsCIncreasingOn C s' h :=
  ⟨hh.1, fun x hx y hy hxy ↦ hh.2 x (hsub hx) y (hsub hy) hxy⟩

/-- Equivalence between `IsCIncreasingOn C (Icc a b) h` and the running-supremum inequality
$\sup_{a \le s \le t} h(s) \le C h(t)$ for continuous functions on $[a, b]$. -/
theorem isCIncreasingOn_Icc_iff_sSup {C a b : ℝ} {h : ℝ → ℝ} (hcont : ContinuousOn h (Icc a b)) :
    IsCIncreasingOn C (Icc a b) h ↔
      1 ≤ C ∧ ∀ t ∈ Icc a b, sSup (h '' Icc a t) ≤ C * h t := by
  constructor
  · rintro ⟨hC, hinc⟩
    refine ⟨hC, fun t ht ↦ ?_⟩
    have hne : (h '' Icc a t).Nonempty := ⟨h t, t, ⟨ht.1, le_refl t⟩, rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hinc s ⟨hs.1, le_trans hs.2 ht.2⟩ t ht hs.2
  · rintro ⟨hC, hsup⟩
    refine ⟨hC, fun s hs t ht hst ↦ ?_⟩
    have hbdd : BddAbove (h '' Icc a t) :=
      (isCompact_Icc.image_of_continuousOn
        (hcont.mono (fun x hx ↦ ⟨hx.1, le_trans hx.2 ht.2⟩))).bddAbove
    exact le_trans (le_csSup hbdd ⟨s, ⟨hs.1, hst⟩, rfl⟩) (hsup t ht)

/-- An oscillating function ($h(t) = 2 + \sin t$) that is $3$-increasing on all of $\mathbb{R}$
while failing to be monotone on $[0, 2\pi]$. -/
theorem isCIncreasingOn_two_add_sin_and_not_monotoneOn :
    IsCIncreasingOn 3 univ (fun t : ℝ ↦ 2 + Real.sin t) ∧
      ¬ MonotoneOn (fun t : ℝ ↦ 2 + Real.sin t) (Icc 0 (2 * Real.pi)) := by
  constructor
  · refine ⟨by norm_num, fun x _ y _ _ ↦ ?_⟩
    have hx : Real.sin x ≤ 1 := Real.sin_le_one x
    have hy : -1 ≤ Real.sin y := Real.neg_one_le_sin y
    linarith
  · intro hmono
    have h0 : (Real.pi / 2 : ℝ) ∈ Icc 0 (2 * Real.pi) := by
      constructor <;> linarith [Real.pi_pos]
    have h1 : (3 * Real.pi / 2 : ℝ) ∈ Icc 0 (2 * Real.pi) := by
      constructor <;> linarith [Real.pi_pos]
    have hle : Real.pi / 2 ≤ 3 * Real.pi / 2 := by linarith [Real.pi_pos]
    have hval := hmono h0 h1 hle
    have hs1 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
    have hs2 : Real.sin (3 * Real.pi / 2) = -1 := by
      have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    linarith

/-- Upper integral estimate for a continuous $C$-increasing function on $(0, \eta_0)$:
for $0 \le \sigma \le \tau < \eta_0$ with $\tau > 0$,
$\int_\sigma^\tau f(s)\, ds \le C (\tau - \sigma) f(\tau)$. -/
theorem integral_le_mul_of_isCIncreasingOn {C η₀ : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ico 0 η₀)) (hf_inc : IsCIncreasingOn C (Ioo 0 η₀) f)
    {σ τ : ℝ} (hσ : 0 ≤ σ) (hστ : σ ≤ τ) (hτ_pos : 0 < τ) (hτ : τ < η₀) :
    ∫ s in σ..τ, f s ≤ C * (τ - σ) * f τ := by
  rcases eq_or_lt_of_le hστ with rfl | hlt
  · simp
  · have hsub : Icc σ τ ⊆ Ico 0 η₀ := fun s hs ↦ ⟨le_trans hσ hs.1, lt_of_le_of_lt hs.2 hτ⟩
    have hint : IntegrableOn f (Ioc σ τ) :=
      (hf_cont.mono hsub).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hconst : IntegrableOn (fun _ : ℝ ↦ C * f τ) (Ioc σ τ) :=
      continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hbound : ∫ s in Ioc σ τ, f s ≤ ∫ s in Ioc σ τ, C * f τ :=
      setIntegral_mono_on hint hconst measurableSet_Ioc fun s hs ↦
        hf_inc.2 s ⟨lt_of_le_of_lt hσ hs.1, lt_of_le_of_lt hs.2 hτ⟩ τ ⟨hτ_pos, hτ⟩ hs.2
    rw [intervalIntegral.integral_of_le (le_of_lt hlt)]
    have hconst_val : ∫ s in Ioc σ τ, C * f τ = C * (τ - σ) * f τ := by
      rw [← intervalIntegral.integral_of_le (le_of_lt hlt), intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    linarith

/-! ### 4. Keller–Osserman Transforms, Pre-Legendre Identity, and Power Exponents -/

/-- Admissibility of $(\varphi, l)$ for defining the Keller–Osserman transform $K$:
$\varphi$ is a $C^1$ flux profile, $l$ is continuous on $[0, \infty)$ and positive on $(0, \infty)$,
and $s \varphi'(s) / l(s)$ is integrable on $(0, \delta]$ for some $\delta > 0$. -/
def IsAdmissibleKORate (φ l : ℝ → ℝ) : Prop :=
  IsC1PhiLaplacianFlux φ ∧ ContinuousOn l (Ici 0) ∧ (∀ t : ℝ, 0 < t → 0 < l t) ∧
    ∃ δ : ℝ, 0 < δ ∧ IntegrableOn (fun s : ℝ ↦ s * deriv φ s / l s) (Ioc 0 δ)

theorem isAdmissibleKORate_def (φ l : ℝ → ℝ) :
    IsAdmissibleKORate φ l =
      (IsC1PhiLaplacianFlux φ ∧ ContinuousOn l (Ici 0) ∧ (∀ t : ℝ, 0 < t → 0 < l t) ∧
        ∃ δ : ℝ, 0 < δ ∧ IntegrableOn (fun s : ℝ ↦ s * deriv φ s / l s) (Ioc 0 δ)) := by
  rfl

@[simp]
theorem isAdmissibleKORate_iff {φ l : ℝ → ℝ} :
    IsAdmissibleKORate φ l ↔
      IsC1PhiLaplacianFlux φ ∧ ContinuousOn l (Ici 0) ∧ (∀ t : ℝ, 0 < t → 0 < l t) ∧
        ∃ δ : ℝ, 0 < δ ∧ IntegrableOn (fun s : ℝ ↦ s * deriv φ s / l s) (Ioc 0 δ) := by
  rfl

/-- Integrability of $s \varphi'(s) / l(s)$ on $(0, t]$ for every $t \in \mathbb{R}$ under
`IsAdmissibleKORate`. -/
theorem IsAdmissibleKORate.integrableOn_Ioc {φ l : ℝ → ℝ} (h : IsAdmissibleKORate φ l)
    (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ s * deriv φ s / l s) (Ioc 0 t) := by
  obtain ⟨hφ, hl_cont, hl_pos, δ, hδ, hint_δ⟩ := h
  rcases le_or_gt t δ with htδ | hδt
  · exact hint_δ.mono_set (Ioc_subset_Ioc_right htδ)
  · have hsub : Ioc 0 t = Ioc 0 δ ∪ Ioc δ t :=
      (Ioc_union_Ioc_eq_Ioc (le_of_lt hδ) (le_of_lt hδt)).symm
    rw [hsub]
    refine hint_δ.union ?_
    have hderiv_cont : ContinuousOn (deriv φ) (Ioi 0) :=
      hφ.2.1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
    have hcont_tail : ContinuousOn (fun s : ℝ ↦ s * deriv φ s / l s) (Icc δ t) := by
      refine ((continuousOn_id.mul
        (hderiv_cont.mono fun x (hx : x ∈ Icc δ t) ↦ lt_of_lt_of_le hδ hx.1)).div
        (hl_cont.mono fun x (hx : x ∈ Icc δ t) ↦ le_trans (le_of_lt hδ) hx.1) ?_)
      intro x hx
      exact ne_of_gt (hl_pos x (lt_of_lt_of_le hδ hx.1))
    exact hcont_tail.integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- The Keller–Osserman gradient transform $K_{\varphi, l}(t) = \int_0^t s \varphi'(s) / l(s)\, ds$
for $t \ge 0$ (and $0$ for $t \le 0$). -/
def kellerOssermanK (φ l : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 < t then ∫ s in (0 : ℝ)..t, s * deriv φ s / l s else 0

theorem kellerOssermanK_def (φ l : ℝ → ℝ) (t : ℝ) :
    kellerOssermanK φ l t = if 0 < t then ∫ s in (0 : ℝ)..t, s * deriv φ s / l s else 0 := by
  rfl

@[simp]
theorem kellerOssermanK_zero (φ l : ℝ → ℝ) : kellerOssermanK φ l 0 = 0 := by
  simp [kellerOssermanK]

theorem kellerOssermanK_of_nonneg (φ l : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    kellerOssermanK φ l t = ∫ s in (0 : ℝ)..t, s * deriv φ s / l s := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [kellerOssermanK]
  · simp [kellerOssermanK, hpos]

/-- The pre-Legendre transform $H_\varphi(t) = t \varphi(t) - \int_0^t \varphi(s)\, ds$. -/
def preLegendreH (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  t * φ t - ∫ s in (0 : ℝ)..t, φ s

theorem preLegendreH_def (φ : ℝ → ℝ) (t : ℝ) :
    preLegendreH φ t = t * φ t - ∫ s in (0 : ℝ)..t, φ s := by
  rfl

@[simp]
theorem preLegendreH_zero (φ : ℝ → ℝ) : preLegendreH φ 0 = 0 := by
  simp [preLegendreH]

/-- The reaction primitive $F_{f, T}(t) = \int_T^t f(s)\, ds$. -/
def potentialF (f : ℝ → ℝ) (T t : ℝ) : ℝ :=
  ∫ s in T..t, f s

theorem potentialF_def (f : ℝ → ℝ) (T t : ℝ) : potentialF f T t = ∫ s in T..t, f s := by
  rfl

@[simp]
theorem potentialF_self (f : ℝ → ℝ) (T : ℝ) : potentialF f T T = 0 := by
  simp [potentialF]

/-- Integration-by-parts identity: for any $C^1$ $\varphi$-Laplacian flux profile $\varphi$
(without requiring differentiability at $0$), $s \varphi'(s)$ is integrable on $(0, t]$ and
$K_{\varphi, 1}(t) = H_\varphi(t) = t \varphi(t) - \int_0^t \varphi(s)\, ds$ for all $t \ge 0$. -/
theorem kellerOssermanK_const_one_eq_preLegendreH {φ : ℝ → ℝ} (hφ : IsC1PhiLaplacianFlux φ)
    {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ s * deriv φ s) (Ioc 0 t) ∧
      kellerOssermanK φ (fun _ ↦ 1) t = preLegendreH φ t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hF_cont : ContinuousOn (fun s : ℝ ↦ s * φ s) (Icc 0 t) :=
      continuousOn_id.mul (hφ.1.1.mono fun x (hx : x ∈ Icc 0 t) ↦ hx.1)
    have hderiv : ∀ x ∈ Ioo 0 t,
        HasDerivAt (fun s : ℝ ↦ s * φ s) (φ x + x * deriv φ x) x := by
      intro x hx
      have hd : DifferentiableAt ℝ φ x :=
        (hφ.2.1.differentiableOn one_ne_zero x hx.1).differentiableAt (Ioi_mem_nhds hx.1)
      have hmul : HasDerivAt (fun s : ℝ ↦ s * φ s) (1 * φ x + x * deriv φ x) x :=
        (hasDerivAt_id' x).mul hd.hasDerivAt
      exact hmul.congr_deriv (by ring)
    have hnn : ∀ x ∈ Ioo 0 t, 0 ≤ φ x + x * deriv φ x := fun x hx ↦
      add_nonneg (le_of_lt (hφ.1.2.2 x hx.1))
        (mul_nonneg (le_of_lt hx.1) (le_of_lt (hφ.2.2 x hx.1)))
    have hftc := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg
      (le_of_lt ht_pos) hF_cont hderiv hnn
    have hsum_int : IntegrableOn (fun x : ℝ ↦ φ x + x * deriv φ x) (Ioc 0 t) := by
      by_contra hnot
      have hII : ¬ IntervalIntegrable (fun x : ℝ ↦ φ x + x * deriv φ x) volume 0 t := by
        rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ht_pos)]
      rw [intervalIntegral.integral_undef hII] at hftc
      have hpos_rhs : 0 < t * φ t - 0 * φ 0 := by
        simp only [zero_mul, sub_zero]
        exact mul_pos ht_pos (hφ.1.2.2 t ht_pos)
      linarith
    have hφ_int : IntegrableOn φ (Ioc 0 t) :=
      (hφ.1.1.mono fun x (hx : x ∈ Icc 0 t) ↦ hx.1).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hsderiv_int : IntegrableOn (fun s : ℝ ↦ s * deriv φ s) (Ioc 0 t) := by
      have hsub := hsum_int.sub hφ_int
      refine hsub.congr_fun (fun s _ ↦ ?_) measurableSet_Ioc
      simp only [Pi.sub_apply]
      ring
    refine ⟨hsderiv_int, ?_⟩
    have hII_φ : IntervalIntegrable φ volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ht_pos)).mpr hφ_int
    have hII_sd : IntervalIntegrable (fun s : ℝ ↦ s * deriv φ s) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ht_pos)).mpr hsderiv_int
    rw [kellerOssermanK_of_nonneg _ _ (le_of_lt ht_pos), preLegendreH_def]
    simp only [div_one]
    rw [intervalIntegral.integral_add hII_φ hII_sd, zero_mul, sub_zero] at hftc
    linarith

/-- Strict monotonicity of $K_{\varphi, l}$ on $[0, \infty)$ under `IsAdmissibleKORate`. -/
theorem IsAdmissibleKORate.strictMonoOn_kellerOssermanK {φ l : ℝ → ℝ}
    (h : IsAdmissibleKORate φ l) :
    StrictMonoOn (kellerOssermanK φ l) (Ici 0) := by
  intro a (ha : 0 ≤ a) b (hb : 0 ≤ b) hab
  rw [kellerOssermanK_of_nonneg φ l ha, kellerOssermanK_of_nonneg φ l hb]
  have hint_a : IntervalIntegrable (fun s : ℝ ↦ s * deriv φ s / l s) volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mpr (h.integrableOn_Ioc a)
  set m := (a + b) / 2
  have hm_pos : 0 < m := by dsimp [m]; linarith
  have ham : a ≤ m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have hint_am : IntervalIntegrable (fun s : ℝ ↦ s * deriv φ s / l s) volume a m := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ham]
    exact (h.integrableOn_Ioc m).mono_set (Ioc_subset_Ioc_left ha)
  have hderiv_cont : ContinuousOn (deriv φ) (Ioi 0) :=
    h.1.2.1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hcont_mb : ContinuousOn (fun s : ℝ ↦ s * deriv φ s / l s) (Icc m b) := by
    refine ((continuousOn_id.mul
      (hderiv_cont.mono fun x (hx : x ∈ Icc m b) ↦ lt_of_lt_of_le hm_pos hx.1)).div
      (h.2.1.mono fun x (hx : x ∈ Icc m b) ↦ le_trans (le_of_lt hm_pos) hx.1) ?_)
    intro x hx
    exact ne_of_gt (h.2.2.1 x (lt_of_lt_of_le hm_pos hx.1))
  have hint_mb : IntervalIntegrable (fun s : ℝ ↦ s * deriv φ s / l s) volume m b :=
    hcont_mb.intervalIntegrable_of_Icc (le_of_lt hmb)
  have hnn_am : 0 ≤ ∫ s in a..m, s * deriv φ s / l s := by
    refine intervalIntegral.integral_nonneg ham fun s hs ↦ ?_
    rcases eq_or_lt_of_le (le_trans ha hs.1) with h0 | hs_pos
    · simp [← h0]
    · exact div_nonneg (mul_nonneg (le_of_lt hs_pos) (le_of_lt (h.1.2.2 s hs_pos)))
        (le_of_lt (h.2.2.1 s hs_pos))
  have hpos_mb : 0 < ∫ s in m..b, s * deriv φ s / l s := by
    refine intervalIntegral.integral_pos hmb hcont_mb (fun s hs ↦ ?_) ?_
    · have hs_pos : 0 < s := lt_of_lt_of_le hm_pos (le_of_lt hs.1)
      exact div_nonneg (mul_nonneg (le_of_lt hs_pos) (le_of_lt (h.1.2.2 s hs_pos)))
        (le_of_lt (h.2.2.1 s hs_pos))
    · refine ⟨b, right_mem_Icc.mpr (le_of_lt hmb), ?_⟩
      have hb_pos : 0 < b := lt_trans hm_pos hmb
      exact div_pos (mul_pos hb_pos (h.1.2.2 b hb_pos)) (h.2.2.1 b hb_pos)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_a (hint_am.trans hint_mb),
    ← intervalIntegral.integral_add_adjacent_intervals hint_am hint_mb]
  linarith

/-- Extended-real asymptotic ceiling $K_\infty = \int_0^\infty s \varphi'(s) / l(s)\, ds \in
(0, \infty]$ of the Keller–Osserman transform. -/
def kellerOssermanKInfty (φ l : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s * deriv φ s / l s)

theorem kellerOssermanKInfty_def (φ l : ℝ → ℝ) :
    kellerOssermanKInfty φ l = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s * deriv φ s / l s) := by
  rfl

/-- Right-inverse $K_{\varphi, l}^{-1}(y) = \inf \{t \ge 0 \mid K_{\varphi, l}(t) \ge y\}$ of the
Keller–Osserman transform on $[0, K_\infty)$. -/
def kellerOssermanKInv (φ l : ℝ → ℝ) (y : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ y ≤ kellerOssermanK φ l t}

theorem kellerOssermanKInv_def (φ l : ℝ → ℝ) (y : ℝ) :
    kellerOssermanKInv φ l y = sInf {t : ℝ | 0 ≤ t ∧ y ≤ kellerOssermanK φ l t} := by
  rfl

/-- Exact left-inverse property $K_{\varphi, l}^{-1}(K_{\varphi, l}(t)) = t$ on $[0, \infty)$
whenever $K_{\varphi, l}$ is strictly increasing on $[0, \infty)$. -/
theorem kellerOssermanKInv_comp_self {φ l : ℝ → ℝ}
    (hmono : StrictMonoOn (kellerOssermanK φ l) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    kellerOssermanKInv φ l (kellerOssermanK φ l t) = t := by
  rw [kellerOssermanKInv_def]
  have hset : {s : ℝ | 0 ≤ s ∧ kellerOssermanK φ l t ≤ kellerOssermanK φ l s} = Ici t := by
    ext s
    constructor
    · rintro ⟨hs, hle⟩
      change t ≤ s
      by_contra hlt
      push Not at hlt
      exact not_lt_of_ge hle (hmono hs ht hlt)
    · intro (hts : t ≤ s)
      exact ⟨le_trans ht hts, hmono.monotoneOn ht (le_trans ht hts) hts⟩
  rw [hset, csInf_Ici]

/-- The Keller–Osserman condition $(\mathrm{KO}_0)$ near zero:
$1 / (K_{\varphi, l}^{-1} \circ F_{f, 0}) \in L^1(0^+)$ with positive $F_{f, 0}$ in $(0, \delta)$.
-/
def SatisfiesKOZero (φ f l : ℝ → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    (∀ t ∈ Ioo 0 δ, 0 < potentialF f 0 t ∧
      ENNReal.ofReal (potentialF f 0 t) < kellerOssermanKInfty φ l) ∧
    IntegrableOn (fun t : ℝ ↦ (kellerOssermanKInv φ l (potentialF f 0 t))⁻¹) (Ioc 0 δ)

theorem satisfiesKOZero_def (φ f l : ℝ → ℝ) :
    SatisfiesKOZero φ f l =
      (∃ δ : ℝ, 0 < δ ∧
        (∀ t ∈ Ioo 0 δ, 0 < potentialF f 0 t ∧
          ENNReal.ofReal (potentialF f 0 t) < kellerOssermanKInfty φ l) ∧
        IntegrableOn (fun t : ℝ ↦ (kellerOssermanKInv φ l (potentialF f 0 t))⁻¹) (Ioc 0 δ)) := by
  rfl

@[simp]
theorem satisfiesKOZero_iff {φ f l : ℝ → ℝ} :
    SatisfiesKOZero φ f l ↔
      ∃ δ : ℝ, 0 < δ ∧
        (∀ t ∈ Ioo 0 δ, 0 < potentialF f 0 t ∧
          ENNReal.ofReal (potentialF f 0 t) < kellerOssermanKInfty φ l) ∧
        IntegrableOn (fun t : ℝ ↦ (kellerOssermanKInv φ l (potentialF f 0 t))⁻¹) (Ioc 0 δ) := by
  rfl

/-- The Keller–Osserman condition $(\mathrm{KO}_\infty)$ at infinity with basepoint $T \ge 0$:
$K_\infty = \infty$ and $1 / (K_{\varphi, l}^{-1} \circ F_{f, T}) \in L^1(\infty)$. -/
def SatisfiesKOInfty (φ f l : ℝ → ℝ) (T : ℝ) : Prop :=
  kellerOssermanKInfty φ l = ⊤ ∧
    ∃ A : ℝ, max T 0 ≤ A ∧ (∀ t : ℝ, A < t → 0 < potentialF f T t) ∧
      IntegrableOn (fun t : ℝ ↦ (kellerOssermanKInv φ l (potentialF f T t))⁻¹) (Ioi A)

theorem satisfiesKOInfty_def (φ f l : ℝ → ℝ) (T : ℝ) :
    SatisfiesKOInfty φ f l T =
      (kellerOssermanKInfty φ l = ⊤ ∧
        ∃ A : ℝ, max T 0 ≤ A ∧ (∀ t : ℝ, A < t → 0 < potentialF f T t) ∧
          IntegrableOn (fun t : ℝ ↦ (kellerOssermanKInv φ l (potentialF f T t))⁻¹) (Ioi A)) := by
  rfl

@[simp]
theorem satisfiesKOInfty_iff {φ f l : ℝ → ℝ} {T : ℝ} :
    SatisfiesKOInfty φ f l T ↔
      kellerOssermanKInfty φ l = ⊤ ∧
        ∃ A : ℝ, max T 0 ≤ A ∧ (∀ t : ℝ, A < t → 0 < potentialF f T t) ∧
          IntegrableOn (fun t : ℝ ↦ (kellerOssermanKInv φ l (potentialF f T t))⁻¹) (Ioi A) := by
  rfl

private lemma integrableOn_Ioc_rpow_iff_local {δ r : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ ↦ t ^ r) (Ioc 0 δ) ↔ -1 < r := by
  constructor
  · intro hint_ioc
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · have hsub : ∀ ε ∈ Ioo 0 δ, Real.log δ - Real.log ε ≤ ∫ t in (0 : ℝ)..δ, t ^ (-1 : ℝ) := by
        intro ε hε
        have hi1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-1 : ℝ)) volume 0 ε :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hε.1)).mpr
            (hint_ioc.mono_set (Ioc_subset_Ioc_right (le_of_lt hε.2)))
        have hi2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-1 : ℝ)) volume ε δ :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hε.2)).mpr
            (hint_ioc.mono_set (Ioc_subset_Ioc_left (le_of_lt hε.1)))
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        have hpos1 : 0 ≤ ∫ t in (0 : ℝ)..ε, t ^ (-1 : ℝ) :=
          intervalIntegral.integral_nonneg (le_of_lt hε.1) fun x hx ↦ by
            rcases eq_or_lt_of_le hx.1 with rfl | hxpos
            · simp
            · exact le_of_lt (Real.rpow_pos_of_pos hxpos (-1))
        have heq2 : ∫ t in ε..δ, t ^ (-1 : ℝ) = Real.log δ - Real.log ε := by
          have hlog : ∀ x ∈ uIcc ε δ, HasDerivAt Real.log (x ^ (-1 : ℝ)) x := by
            intro x hx
            rw [uIcc_of_le (le_of_lt hε.2)] at hx
            have hxpos : 0 < x := lt_of_lt_of_le hε.1 hx.1
            simpa [Real.rpow_neg_one] using Real.hasDerivAt_log (ne_of_gt hxpos)
          exact intervalIntegral.integral_eq_sub_of_hasDerivAt hlog hi2
        linarith
      set M := max (∫ t in (0 : ℝ)..δ, t ^ (-1 : ℝ)) 0 + 1
      set ε := min (δ / 2) (δ * Real.exp (-M))
      have hε_pos : 0 < ε := lt_min (by linarith) (mul_pos hδ (Real.exp_pos _))
      have hε_lt : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hε_le : ε ≤ δ * Real.exp (-M) := min_le_right _ _
      have hlog_le : Real.log ε ≤ Real.log δ - M := by
        have h1 := Real.log_le_log hε_pos hε_le
        rw [Real.log_mul (ne_of_gt hδ) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h1
        linarith
      have hval := hsub ε ⟨hε_pos, hε_lt⟩
      have hM : ∫ t in (0 : ℝ)..δ, t ^ (-1 : ℝ) < M := by
        simp only [M]
        linarith [le_max_left (∫ t in (0 : ℝ)..δ, t ^ (-1 : ℝ)) 0]
      linarith
    · have hsub : ∀ ε ∈ Ioo 0 δ,
          (δ ^ (r + 1) - ε ^ (r + 1)) / (r + 1) ≤ ∫ t in (0 : ℝ)..δ, t ^ r := by
        intro ε hε
        have hi1 : IntervalIntegrable (fun t : ℝ ↦ t ^ r) volume 0 ε :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hε.1)).mpr
            (hint_ioc.mono_set (Ioc_subset_Ioc_right (le_of_lt hε.2)))
        have hi2 : IntervalIntegrable (fun t : ℝ ↦ t ^ r) volume ε δ :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hε.2)).mpr
            (hint_ioc.mono_set (Ioc_subset_Ioc_left (le_of_lt hε.1)))
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        have hpos1 : 0 ≤ ∫ t in (0 : ℝ)..ε, t ^ r :=
          intervalIntegral.integral_nonneg (le_of_lt hε.1) fun x hx ↦ by
            rcases eq_or_lt_of_le hx.1 with rfl | hxpos
            · rw [Real.zero_rpow (by linarith : r ≠ 0)]
            · exact le_of_lt (Real.rpow_pos_of_pos hxpos r)
        have h0not : (0 : ℝ) ∉ uIcc ε δ := by
          rw [uIcc_of_le (le_of_lt hε.2)]
          intro hmem
          linarith [hmem.1, hε.1]
        rw [integral_rpow (Or.inr ⟨by linarith, h0not⟩)]
        linarith
      have hr1_neg : r + 1 < 0 := by linarith
      have hneg_pos : 0 < -(r + 1) := by linarith
      set M := max (∫ t in (0 : ℝ)..δ, t ^ r) 0 + 1
      set K := M * (-(r + 1)) + δ ^ (r + 1) + 1
      have hK_pos : 1 < K := by
        have hM_pos : 0 < M := by
          simp only [M]
          linarith [le_max_right (∫ t in (0 : ℝ)..δ, t ^ r) 0]
        have h1 : 0 < M * (-(r + 1)) := mul_pos hM_pos hneg_pos
        have h2 : 0 < δ ^ (r + 1) := Real.rpow_pos_of_pos hδ _
        linarith
      set ε := min (δ / 2) (K ^ (1 / (r + 1)))
      have hε_pos : 0 < ε :=
        lt_min (by linarith) (Real.rpow_pos_of_pos (by linarith) _)
      have hε_lt : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hε_le : ε ≤ K ^ (1 / (r + 1)) := min_le_right _ _
      have hpow_ge : K ≤ ε ^ (r + 1) := by
        have h1 : (K ^ (1 / (r + 1))) ^ (r + 1) ≤ ε ^ (r + 1) :=
          Real.rpow_le_rpow_of_nonpos hε_pos hε_le (le_of_lt hr1_neg)
        rw [← Real.rpow_mul (by linarith : 0 ≤ K), one_div_mul_cancel (ne_of_lt hr1_neg),
          Real.rpow_one] at h1
        exact h1
      have hval := hsub ε ⟨hε_pos, hε_lt⟩
      have hmul_le : ε ^ (r + 1) - δ ^ (r + 1) ≤ (∫ t in (0 : ℝ)..δ, t ^ r) * (-(r + 1)) := by
        have h1 := mul_le_mul_of_nonneg_right hval (le_of_lt hneg_pos)
        have hne : r + 1 ≠ 0 := ne_of_lt hr1_neg
        have h2 : (δ ^ (r + 1) - ε ^ (r + 1)) / (r + 1) * (-(r + 1)) =
            ε ^ (r + 1) - δ ^ (r + 1) := by
          field_simp [hne]
          ring
        linarith
      have hM_gt : ∫ t in (0 : ℝ)..δ, t ^ r < M := by
        simp only [M]
        linarith [le_max_left (∫ t in (0 : ℝ)..δ, t ^ r) 0]
      have hprod_lt : (∫ t in (0 : ℝ)..δ, t ^ r) * (-(r + 1)) < M * (-(r + 1)) :=
        mul_lt_mul_of_pos_right hM_gt hneg_pos
      linarith
  · intro hr
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hδ)).mp
      (intervalIntegral.intervalIntegrable_rpow' hr)

private lemma pLaplacian_koIntegrand_eq {p q s : ℝ} (hs_pos : 0 < s) :
    s * deriv (pLaplacianFlux p) s / max s 0 ^ q = (p - 1) * s ^ (p - q - 1) := by
  have heq : pLaplacianFlux p =ᶠ[𝓝 s] fun u : ℝ ↦ u ^ (p - 1) := by
    filter_upwards [Ioi_mem_nhds hs_pos] with u hu
    exact pLaplacianFlux_of_nonneg p (le_of_lt hu)
  rw [heq.deriv_eq, (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl (ne_of_gt hs_pos))).deriv,
    max_eq_left (le_of_lt hs_pos)]
  have h1 : s * ((p - 1) * s ^ (p - 1 - 1)) = (p - 1) * s ^ (p - 1) := by
    calc s * ((p - 1) * s ^ (p - 1 - 1))
        = (p - 1) * (s ^ (1 : ℝ) * s ^ (p - 2)) := by
          rw [Real.rpow_one]
          ring_nf
      _ = (p - 1) * s ^ (p - 1) := by
          rw [← Real.rpow_add hs_pos]
          ring_nf
  rw [h1, mul_div_assoc, ← Real.rpow_sub hs_pos]
  ring_nf

/-- Explicit evaluation of $K_{\varphi_p, t^q}(t) = \frac{p - 1}{p - q} t^{p - q}$ for $q < p$
and $t \ge 0$. -/
theorem kellerOssermanK_pLaplacian_pow {p q : ℝ} (hq : q < p)
    {t : ℝ} (ht : 0 ≤ t) :
    kellerOssermanK (pLaplacianFlux p) (fun s : ℝ ↦ max s 0 ^ q) t =
      ((p - 1) / (p - q)) * t ^ (p - q) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [Real.zero_rpow (by linarith : p - q ≠ 0)]
  · rw [kellerOssermanK_of_nonneg _ _ (le_of_lt ht_pos)]
    have hcongr : EqOn
        (fun s : ℝ ↦ s * deriv (pLaplacianFlux p) s / max s 0 ^ q)
        (fun s : ℝ ↦ (p - 1) * s ^ (p - q - 1)) (Ioc 0 t) :=
      fun _ hs ↦ pLaplacian_koIntegrand_eq hs.1
    rw [intervalIntegral.integral_of_le (le_of_lt ht_pos), setIntegral_congr_fun measurableSet_Ioc
      hcongr, ← intervalIntegral.integral_of_le (le_of_lt ht_pos),
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < p - q - 1))]
    have h0 : (0 : ℝ) ^ (p - q - 1 + 1) = 0 := Real.zero_rpow (by linarith)
    rw [h0, sub_zero]
    ring_nf

private lemma kellerOssermanKInfty_pLaplacian_pow_eq_top {p q : ℝ} (hp : 1 < p) (hq : q < p) :
    kellerOssermanKInfty (pLaplacianFlux p) (fun s : ℝ ↦ max s 0 ^ q) = ⊤ := by
  have hp1 : 0 < p - 1 := by linarith
  rw [kellerOssermanKInfty_def]
  by_contra hne
  have hlt_top : ∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal (s * deriv (pLaplacianFlux p) s / max s 0 ^ q) < ⊤ :=
    lt_top_iff_ne_top.mpr hne
  have hsub : ∫⁻ s in Ioi (1 : ℝ),
      ENNReal.ofReal ((p - 1) * s ^ (p - q - 1)) ≤
      ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (s * deriv (pLaplacianFlux p) s / max s 0 ^ q) := by
    refine le_trans ?_ (lintegral_mono_set (Ioi_subset_Ioi zero_le_one))
    refine setLIntegral_mono' measurableSet_Ioi fun s (hs : 1 < s) ↦ ?_
    rw [pLaplacian_koIntegrand_eq (lt_trans zero_lt_one hs)]
  have hlt2 : ∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal ((p - 1) * s ^ (p - q - 1)) < ⊤ :=
    lt_of_le_of_lt hsub hlt_top
  have hint_rpow : IntegrableOn (fun s : ℝ ↦ (p - 1) * s ^ (p - q - 1)) (Ioi 1) := by
    refine ⟨(continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
      fun x (hx : 1 < x) ↦ Or.inl (ne_of_gt (lt_trans zero_lt_one hx)))).aestronglyMeasurable
      measurableSet_Ioi, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun s (hs : 1 < s) ↦ ?_) hlt2
    rw [Real.eNorm_eq_ofReal (mul_nonneg (le_of_lt hp1) (Real.rpow_nonneg (by linarith) _))]
  have hint_pure : IntegrableOn (fun s : ℝ ↦ s ^ (p - q - 1)) (Ioi 1) := by
    refine IntegrableOn.congr_fun (Integrable.const_mul hint_rpow (p - 1)⁻¹) ?_ measurableSet_Ioi
    intro s _
    dsimp only
    field_simp [ne_of_gt hp1]
  rw [integrableOn_Ioi_rpow_iff zero_lt_one] at hint_pure
  linarith

private lemma potentialF_pow_eval {ω t : ℝ} (hω : 0 ≤ ω) (ht : 0 ≤ t) :
    potentialF (fun s : ℝ ↦ max s 0 ^ ω) 0 t = t ^ (ω + 1) / (ω + 1) := by
  have hω1 : 0 < ω + 1 := by linarith
  rw [potentialF_def]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [Real.zero_rpow (ne_of_gt hω1)]
  · have hcongr : EqOn (fun s : ℝ ↦ max s 0 ^ ω) (fun s : ℝ ↦ s ^ ω) (Ioc 0 t) :=
      fun s hs ↦ by simp [max_eq_left (le_of_lt hs.1)]
    rw [intervalIntegral.integral_of_le (le_of_lt ht_pos),
      setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le (le_of_lt ht_pos),
      integral_rpow (Or.inl (by linarith : -1 < ω)),
      Real.zero_rpow (ne_of_gt hω1), sub_zero]

private lemma koInv_pow_eval {p q ω t : ℝ} (hp : 1 < p) (hq : q < p) (hω : 0 ≤ ω) (ht : 0 < t) :
    (kellerOssermanKInv (pLaplacianFlux p) (fun s : ℝ ↦ max s 0 ^ q)
      (potentialF (fun s : ℝ ↦ max s 0 ^ ω) 0 t))⁻¹ =
      (((p - q) / (p - 1)) / (ω + 1)) ^ (-(1 / (p - q))) * t ^ (-(ω + 1) / (p - q)) := by
  have hpq : 0 < p - q := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hω1 : 0 < ω + 1 := by linarith
  have hmonoK : StrictMonoOn
      (kellerOssermanK (pLaplacianFlux p) (fun s : ℝ ↦ max s 0 ^ q)) (Ici 0) := by
    intro a (ha : 0 ≤ a) b (hb : 0 ≤ b) hab
    rw [kellerOssermanK_pLaplacian_pow hq ha, kellerOssermanK_pLaplacian_pow hq hb]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha hab hpq) (div_pos hp1 hpq)
  have hKInv_eval : ∀ y : ℝ, 0 ≤ y →
      kellerOssermanKInv (pLaplacianFlux p) (fun s : ℝ ↦ max s 0 ^ q) y =
        (((p - q) / (p - 1)) * y) ^ (1 / (p - q)) := by
    intro y hy
    set x := (((p - q) / (p - 1)) * y) ^ (1 / (p - q))
    have hx_nn : 0 ≤ x := Real.rpow_nonneg (mul_nonneg (div_nonneg (le_of_lt hpq)
      (le_of_lt hp1)) hy) _
    have hKx : kellerOssermanK (pLaplacianFlux p) (fun s : ℝ ↦ max s 0 ^ q) x = y := by
      rw [kellerOssermanK_pLaplacian_pow hq hx_nn]
      dsimp [x]
      rw [← Real.rpow_mul (mul_nonneg (div_nonneg (le_of_lt hpq) (le_of_lt hp1)) hy),
        one_div_mul_cancel (ne_of_gt hpq), Real.rpow_one]
      field_simp [ne_of_gt hp1, ne_of_gt hpq]
    rw [← hKx, kellerOssermanKInv_comp_self hmonoK hx_nn]
  rw [potentialF_pow_eval hω (le_of_lt ht)]
  have hy : 0 ≤ t ^ (ω + 1) / (ω + 1) :=
    div_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (le_of_lt hω1)
  rw [hKInv_eval _ hy, ← Real.rpow_neg (mul_nonneg (div_nonneg (le_of_lt hpq) (le_of_lt hp1)) hy)]
  have hmul : (p - q) / (p - 1) * (t ^ (ω + 1) / (ω + 1)) =
      (((p - q) / (p - 1)) / (ω + 1)) * t ^ (ω + 1) := by ring
  rw [hmul, Real.mul_rpow (le_of_lt (div_pos (div_pos hpq hp1) hω1))
    (Real.rpow_nonneg (le_of_lt ht) _), ← Real.rpow_mul (le_of_lt ht)]
  ring_nf

/-- Power-law characterization of $(\mathrm{KO}_0)$ for $\Delta_p u \ge u^\omega |\nabla u|^q$
($p > 1$, $0 \le q < p$, $\omega \ge 0$): $(\mathrm{KO}_0)$ holds if and only if
$\omega + q < p - 1$. -/
theorem satisfiesKOZero_pLaplacian_pow_iff {p q ω : ℝ}
    (hp : 1 < p) (hq : q < p) (hω : 0 ≤ ω) :
    SatisfiesKOZero (pLaplacianFlux p) (fun s : ℝ ↦ max s 0 ^ ω) (fun s : ℝ ↦ max s 0 ^ q) ↔
      ω + q < p - 1 := by
  have hpq : 0 < p - q := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hω1 : 0 < ω + 1 := by linarith
  set c := (((p - q) / (p - 1)) / (ω + 1)) ^ (-(1 / (p - q)))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos (div_pos hpq hp1) hω1) _
  constructor
  · rintro ⟨δ, hδ, _, hint⟩
    have hint_pow : IntegrableOn (fun t : ℝ ↦ c * t ^ (-(ω + 1) / (p - q))) (Ioc 0 δ) :=
      hint.congr_fun (fun t ht ↦ koInv_pow_eval hp hq hω ht.1) measurableSet_Ioc
    have hint_pure : IntegrableOn (fun t : ℝ ↦ t ^ (-(ω + 1) / (p - q))) (Ioc 0 δ) := by
      refine IntegrableOn.congr_fun (Integrable.const_mul hint_pow c⁻¹) ?_ measurableSet_Ioc
      intro t _
      dsimp only
      field_simp [ne_of_gt hc_pos]
    rw [integrableOn_Ioc_rpow_iff_local hδ, lt_div_iff₀ hpq] at hint_pure
    linarith
  · intro hlt
    refine ⟨1, zero_lt_one, fun t ht ↦ ?_, ?_⟩
    · rw [potentialF_pow_eval hω (le_of_lt ht.1), kellerOssermanKInfty_pLaplacian_pow_eq_top hp hq]
      exact ⟨div_pos (Real.rpow_pos_of_pos ht.1 _) hω1, ENNReal.ofReal_lt_top⟩
    · have hexp : -1 < -(ω + 1) / (p - q) := by
        rw [lt_div_iff₀ hpq]
        linarith
      have hint_pure : IntegrableOn (fun t : ℝ ↦ c * t ^ (-(ω + 1) / (p - q))) (Ioc 0 1) :=
        ((integrableOn_Ioc_rpow_iff_local zero_lt_one).mpr hexp).const_mul c
      exact hint_pure.congr_fun
        (fun t ht ↦ (koInv_pow_eval hp hq hω ht.1).symm) measurableSet_Ioc

/-- Power-law characterization of $(\mathrm{KO}_\infty)$ for $\Delta_p u \ge u^\omega |\nabla u|^q$
($p > 1$, $q < p$, $\omega \ge 0$) at basepoint $T = 0$: $(\mathrm{KO}_\infty)$ holds if and only
if $\omega + q > p - 1$. -/
theorem satisfiesKOInfty_pLaplacian_pow_iff {p q ω : ℝ}
    (hp : 1 < p) (hq : q < p) (hω : 0 ≤ ω) :
    SatisfiesKOInfty (pLaplacianFlux p) (fun s : ℝ ↦ max s 0 ^ ω) (fun s : ℝ ↦ max s 0 ^ q) 0 ↔
      p - 1 < ω + q := by
  have hpq : 0 < p - q := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hω1 : 0 < ω + 1 := by linarith
  set c := (((p - q) / (p - 1)) / (ω + 1)) ^ (-(1 / (p - q)))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos (div_pos hpq hp1) hω1) _
  constructor
  · rintro ⟨_, A, _, _, hint⟩
    set B := max A 1
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right A 1)
    have hint_B : IntegrableOn (fun t : ℝ ↦ c * t ^ (-(ω + 1) / (p - q))) (Ioi B) :=
      (hint.mono_set (Ioi_subset_Ioi (le_max_left A 1))).congr_fun
        (fun t (ht : B < t) ↦ koInv_pow_eval hp hq hω (lt_trans hB_pos ht)) measurableSet_Ioi
    have hint_pure : IntegrableOn (fun t : ℝ ↦ t ^ (-(ω + 1) / (p - q))) (Ioi B) := by
      refine IntegrableOn.congr_fun (Integrable.const_mul hint_B c⁻¹) ?_ measurableSet_Ioi
      intro t _
      dsimp only
      field_simp [ne_of_gt hc_pos]
    rw [integrableOn_Ioi_rpow_iff hB_pos, div_lt_iff₀ hpq] at hint_pure
    linarith
  · intro hgt
    refine ⟨kellerOssermanKInfty_pLaplacian_pow_eq_top hp hq, 1, by simp, fun t ht ↦ ?_, ?_⟩
    · rw [potentialF_pow_eval hω (le_of_lt (lt_trans zero_lt_one ht))]
      exact div_pos (Real.rpow_pos_of_pos (lt_trans zero_lt_one ht) _) hω1
    · have hexp : -(ω + 1) / (p - q) < -1 := by
        rw [div_lt_iff₀ hpq]
        linarith
      have hint_pure : IntegrableOn (fun t : ℝ ↦ c * t ^ (-(ω + 1) / (p - q))) (Ioi 1) :=
        ((integrableOn_Ioi_rpow_iff zero_lt_one).mpr hexp).const_mul c
      exact hint_pure.congr_fun
        (fun t (ht : 1 < t) ↦ (koInv_pow_eval hp hq hω (lt_trans zero_lt_one ht)).symm)
        measurableSet_Ioi

end EllipticPDE

end

