module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Pointwise Convergence and Divergence-Set Dimensions of Dispersive Propagators

Frequency-side Sobolev spaces $H^s(\mathbb{R}^n)$ on `EuclideanSpace ℝ (Fin n)`, Gaussian-
regularized radial-phase dispersive propagators, canonical pointwise representatives and divergence
sets with maximal Hausdorff dimension $\mathfrak{d}_{\psi, n}(s)$, higher-dimensional Carleson
exponent/threshold sequences, external literature statements, and base cases in Lean with
standard Lean axioms & witnesses.

## Main declarations

* `PaperLib.DispersiveDivergence.dispersiveSobolevWeightMeasure`,
  `PaperLib.DispersiveDivergence.DispersiveSobolevSpace`,
  `PaperLib.DispersiveDivergence.dispersiveGaussianCutoff`,
  `PaperLib.DispersiveDivergence.smoothRadialDispersiveOp`,
  `PaperLib.DispersiveDivergence.HasRadialDispersiveCanonicalSol`,
  `PaperLib.DispersiveDivergence.radialDispersiveCanonicalSol`,
  `PaperLib.DispersiveDivergence.radialDispersiveTimeDomain`,
  `PaperLib.DispersiveDivergence.radialDispersiveDivergenceSet`,
  `PaperLib.DispersiveDivergence.radialDispersiveDivergenceDim`
* `PaperLib.DispersiveDivergence.schrodingerCarlesonUpper`,
  `PaperLib.DispersiveDivergence.schrodingerFractalAlpha1`,
  `PaperLib.DispersiveDivergence.schrodingerFractalAlpha2`,
  `PaperLib.DispersiveDivergence.schrodingerFractalAlpha3`,
  `PaperLib.DispersiveDivergence.schrodingerFractalThresh1`,
  `PaperLib.DispersiveDivergence.schrodingerFractalThresh2`,
  `PaperLib.DispersiveDivergence.schrodingerFractalThresh1_zero`,
  `PaperLib.DispersiveDivergence.schrodingerFractalThresh1_pos`,
  `PaperLib.DispersiveDivergence.schrodingerFractalThresh2_pos`,
  `PaperLib.DispersiveDivergence.schrodingerFractalThresh1_mono`,
  `PaperLib.DispersiveDivergence.schrodingerFractalThresh1_not_mono_tail`,
  `PaperLib.DispersiveDivergence.schrodingerFractalThresh2_even_end`,
  `PaperLib.DispersiveDivergence.schrodingerFractalThresh2_odd_lt`,
  `PaperLib.DispersiveDivergence.schrodinger_dim_five_cases`
* `PaperLib.DispersiveDivergence.DuZhangSchrodingerUpperStatement`,
  `PaperLib.DispersiveDivergence.SchrodingerSubquarterLowerAt`,
  `PaperLib.DispersiveDivergence.SchrodingerSubquarterLowerAt.congr_dim`,
  `PaperLib.DispersiveDivergence.EceizabarrenaPonceVanegasLowerStatement`,
  `PaperLib.DispersiveDivergence.WaveConeDivergenceUpperStatement`
* `PaperLib.DispersiveDivergence.radialDispersiveDivergenceDim_le_finrank`,
  `PaperLib.DispersiveDivergence.radialDispersiveDivergenceSet_zero`,
  `PaperLib.DispersiveDivergence.radialDispersiveDivergenceDim_eq_zero_of_lt`,
  `radialDispersiveDivergenceDim_le_schrodingerCarlesonUpper_bourgainEndpoint`
  (in `PaperLib.DispersiveDivergence`),
  `PaperLib.DispersiveDivergence.exists_zero_mem_radialDispersiveDivergenceSet_of_lt`

## References

* X. Du, L. Guth, and X. Li, *A sharp Schrödinger maximal estimate in $\mathbb{R}^2$*,
  Ann. of Math. **186** (2017), no. 2, 607–640, DOI `10.4007/annals.2017.186.2.5`.
* X. Du and R. Zhang, *Sharp $L^2$ estimates of the Schrödinger maximal function in higher
  dimensions*, Ann. of Math. **189** (2019), no. 3, 837–861, DOI `10.4007/annals.2019.189.3.4`.
* J. A. Barceló, J. Bennett, A. Carbery, and K. M. Rogers, *On the dimension of divergence sets
  of dispersive equations*, Math. Ann. **349** (2011), no. 3, 599–622,
  DOI `10.1007/s00208-010-0529-z`.
* D. Eceizabarrena and F. Ponce-Vanegas, *Pointwise convergence over fractals for dispersive
  equations with homogeneous symbol*, J. Math. Anal. Appl. **515** (2022), no. 1, 126385,
  DOI `10.1016/j.jmaa.2022.126385`.
* D. Eceizabarrena and F. Ponce-Vanegas, *Counterexamples for the fractal Schrödinger convergence
  problem with an intermediate space trick*, Commun. Pure Appl. Anal. **21** (2022), no. 11,
  3777–3812, DOI `10.3934/cpaa.2022122`.
* S. Ham, H. Ko, and S. Lee, *Dimension of divergence set of the wave equation*,
  Nonlinear Anal. **215** (2022), 112631, DOI `10.1016/j.na.2021.112631`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace

namespace PaperLib.DispersiveDivergence

/-! ### Frequency-side Sobolev spaces, canonical solutions, and divergence dimensions -/

/-- Frequency-side weighted Sobolev measure $(1 + \|\xi\|^2)^s (2\pi)^{-n}\, d\xi$ on
`EuclideanSpace ℝ (Fin n)`. -/
@[expose]
def dispersiveSobolevWeightMeasure (n : ℕ) (s : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.withDensity (fun ξ ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n))

theorem dispersiveSobolevWeightMeasure_def (n : ℕ) (s : ℝ) :
    dispersiveSobolevWeightMeasure n s =
      volume.withDensity (fun ξ ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n)) := rfl

/-- Frequency-side inhomogeneous Sobolev Hilbert space $H^s(\mathbb{R}^n)$. -/
abbrev DispersiveSobolevSpace (n : ℕ) (s : ℝ) := Lp ℂ 2 (dispersiveSobolevWeightMeasure n s)

/-- Gaussian frequency cutoff $\exp(-\|\xi\|^2 / N^2)$ on `EuclideanSpace ℝ (Fin n)`. -/
@[expose]
def dispersiveGaussianCutoff {n : ℕ} (N : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-(‖ξ‖ ^ 2 / ((N : ℝ) ^ 2)))

theorem dispersiveGaussianCutoff_def {n : ℕ} (N : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    dispersiveGaussianCutoff N ξ = Real.exp (-(‖ξ‖ ^ 2 / ((N : ℝ) ^ 2))) := rfl

@[grind =]
theorem dispersiveGaussianCutoff_apply {n : ℕ} (N : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    dispersiveGaussianCutoff N ξ = Real.exp (-(‖ξ‖ ^ 2 / ((N : ℝ) ^ 2))) := rfl

/-- Gaussian-regularized radial-phase dispersive operator
$(2\pi)^{-n} \int e^{-\|\xi\|^2/N^2} e^{i(\langle x,\xi\rangle + t\psi(\|\xi\|))} f(\xi) d\xi$. -/
@[expose]
def smoothRadialDispersiveOp {n : ℕ} {s : ℝ} (ψ : ℝ → ℝ) (N : ℕ) (t : ℝ)
    (f : DispersiveSobolevSpace n s) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((2 * Real.pi) ^ n : ℝ)⁻¹ •
    ∫ ξ : EuclideanSpace ℝ (Fin n),
      (dispersiveGaussianCutoff N ξ : ℂ) *
        Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) * f ξ

theorem smoothRadialDispersiveOp_def {n : ℕ} {s : ℝ} (ψ : ℝ → ℝ) (N : ℕ) (t : ℝ)
    (f : DispersiveSobolevSpace n s) (x : EuclideanSpace ℝ (Fin n)) :
    smoothRadialDispersiveOp ψ N t f x =
      ((2 * Real.pi) ^ n : ℝ)⁻¹ •
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          (dispersiveGaussianCutoff N ξ : ℂ) *
            Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) * f ξ := rfl

@[grind =]
theorem smoothRadialDispersiveOp_apply {n : ℕ} {s : ℝ} (ψ : ℝ → ℝ) (N : ℕ) (t : ℝ)
    (f : DispersiveSobolevSpace n s) (x : EuclideanSpace ℝ (Fin n)) :
    smoothRadialDispersiveOp ψ N t f x =
      ((2 * Real.pi) ^ n : ℝ)⁻¹ •
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          (dispersiveGaussianCutoff N ξ : ℂ) *
            Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) * f ξ := rfl

/-- Regularized dispersive evolution $S^{N+1}_{\psi, t} f(x)$ converges to `v` as $N \to \infty$. -/
@[expose]
def HasRadialDispersiveCanonicalSol {n : ℕ} {s : ℝ} (ψ : ℝ → ℝ)
    (f : DispersiveSobolevSpace n s) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (v : ℂ) : Prop :=
  Tendsto (fun N : ℕ ↦ smoothRadialDispersiveOp ψ (N + 1) t f x) atTop (𝓝 v)

theorem hasRadialDispersiveCanonicalSol_def {n : ℕ} {s : ℝ} (ψ : ℝ → ℝ)
    (f : DispersiveSobolevSpace n s) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (v : ℂ) :
    HasRadialDispersiveCanonicalSol ψ f t x v =
      Tendsto (fun N : ℕ ↦ smoothRadialDispersiveOp ψ (N + 1) t f x) atTop (𝓝 v) := rfl

@[simp, grind =]
theorem hasRadialDispersiveCanonicalSol_iff {n : ℕ} {s : ℝ} {ψ : ℝ → ℝ}
    {f : DispersiveSobolevSpace n s} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} {v : ℂ} :
    HasRadialDispersiveCanonicalSol ψ f t x v ↔
      Tendsto (fun N : ℕ ↦ smoothRadialDispersiveOp ψ (N + 1) t f x) atTop (𝓝 v) := Iff.rfl

/-- Canonical pointwise representative $\lim_{N \to \infty} S^{N+1}_{\psi, t} f(x)$. -/
@[expose]
def radialDispersiveCanonicalSol {n : ℕ} {s : ℝ} (ψ : ℝ → ℝ)
    (f : DispersiveSobolevSpace n s) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  limUnder atTop (fun N : ℕ ↦ smoothRadialDispersiveOp ψ (N + 1) t f x)

theorem radialDispersiveCanonicalSol_def {n : ℕ} {s : ℝ} (ψ : ℝ → ℝ)
    (f : DispersiveSobolevSpace n s) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    radialDispersiveCanonicalSol ψ f t x =
      limUnder atTop (fun N : ℕ ↦ smoothRadialDispersiveOp ψ (N + 1) t f x) := rfl

@[grind =]
theorem radialDispersiveCanonicalSol_apply {n : ℕ} {s : ℝ} (ψ : ℝ → ℝ)
    (f : DispersiveSobolevSpace n s) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    radialDispersiveCanonicalSol ψ f t x =
      limUnder atTop (fun N : ℕ ↦ smoothRadialDispersiveOp ψ (N + 1) t f x) := rfl

/-- Times $t \in \mathbb{R}$ at which `radialDispersiveCanonicalSol ψ f t x` exists. -/
@[expose]
def radialDispersiveTimeDomain {n : ℕ} {s : ℝ} (ψ : ℝ → ℝ)
    (f : DispersiveSobolevSpace n s) (x : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  {t : ℝ | ∃ v : ℂ, HasRadialDispersiveCanonicalSol ψ f t x v}

theorem radialDispersiveTimeDomain_def {n : ℕ} {s : ℝ} (ψ : ℝ → ℝ)
    (f : DispersiveSobolevSpace n s) (x : EuclideanSpace ℝ (Fin n)) :
    radialDispersiveTimeDomain ψ f x =
      {t : ℝ | ∃ v : ℂ, HasRadialDispersiveCanonicalSol ψ f t x v} := rfl

@[grind =]
theorem mem_radialDispersiveTimeDomain_iff {n : ℕ} {s : ℝ} {ψ : ℝ → ℝ}
    {f : DispersiveSobolevSpace n s} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    t ∈ radialDispersiveTimeDomain ψ f x ↔
      ∃ v : ℂ, HasRadialDispersiveCanonicalSol ψ f t x v := Iff.rfl

/-- Divergence set $\mathcal{D}_\psi(f)$ where pointwise convergence as $t \to 0$ fails. -/
@[expose]
def radialDispersiveDivergenceSet {n : ℕ} {s : ℝ} (ψ : ℝ → ℝ)
    (f : DispersiveSobolevSpace n s) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ¬ (∃ v : ℂ, HasRadialDispersiveCanonicalSol ψ f 0 x v ∧
    (𝓝 (0 : ℝ) ⊓ 𝓟 (radialDispersiveTimeDomain ψ f x \ {0})).NeBot ∧
    Tendsto (fun t ↦ radialDispersiveCanonicalSol ψ f t x)
      (𝓝 0 ⊓ 𝓟 (radialDispersiveTimeDomain ψ f x)) (𝓝 v))}

theorem radialDispersiveDivergenceSet_def {n : ℕ} {s : ℝ} (ψ : ℝ → ℝ)
    (f : DispersiveSobolevSpace n s) :
    radialDispersiveDivergenceSet ψ f =
      {x | ¬ (∃ v : ℂ, HasRadialDispersiveCanonicalSol ψ f 0 x v ∧
        (𝓝 (0 : ℝ) ⊓ 𝓟 (radialDispersiveTimeDomain ψ f x \ {0})).NeBot ∧
        Tendsto (fun t ↦ radialDispersiveCanonicalSol ψ f t x)
          (𝓝 0 ⊓ 𝓟 (radialDispersiveTimeDomain ψ f x)) (𝓝 v))} := rfl

@[grind =]
theorem mem_radialDispersiveDivergenceSet_iff {n : ℕ} {s : ℝ} {ψ : ℝ → ℝ}
    {f : DispersiveSobolevSpace n s} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ radialDispersiveDivergenceSet ψ f ↔
      ¬ (∃ v : ℂ, HasRadialDispersiveCanonicalSol ψ f 0 x v ∧
        (𝓝 (0 : ℝ) ⊓ 𝓟 (radialDispersiveTimeDomain ψ f x \ {0})).NeBot ∧
        Tendsto (fun t ↦ radialDispersiveCanonicalSol ψ f t x)
          (𝓝 0 ⊓ 𝓟 (radialDispersiveTimeDomain ψ f x)) (𝓝 v)) := Iff.rfl

/-- Maximal Hausdorff dimension $\mathfrak{d}_{\psi, n}(s)$ over $f \in H^s(\mathbb{R}^n)$. -/
@[expose]
def radialDispersiveDivergenceDim (ψ : ℝ → ℝ) (n : ℕ) (s : ℝ) : ℝ≥0∞ :=
  ⨆ f : DispersiveSobolevSpace n s, dimH (radialDispersiveDivergenceSet ψ f)

theorem radialDispersiveDivergenceDim_def (ψ : ℝ → ℝ) (n : ℕ) (s : ℝ) :
    radialDispersiveDivergenceDim ψ n s =
      ⨆ f : DispersiveSobolevSpace n s, dimH (radialDispersiveDivergenceSet ψ f) := rfl

@[grind =]
theorem radialDispersiveDivergenceDim_apply (ψ : ℝ → ℝ) (n : ℕ) (s : ℝ) :
    radialDispersiveDivergenceDim ψ n s =
      ⨆ f : DispersiveSobolevSpace n s, dimH (radialDispersiveDivergenceSet ψ f) := rfl

/-! ### Exponent and threshold sequences for higher-dimensional Carleson's problem -/

/-- Upper dimension bound $n + 1 - 2(n + 1)s / n$ for Carleson's problem in dimension $n$. -/
@[expose]
def schrodingerCarlesonUpper (n : ℕ) (s : ℝ) : ℝ :=
  (n : ℝ) + 1 - 2 * ((n : ℝ) + 1) * s / (n : ℝ)

theorem schrodingerCarlesonUpper_def (n : ℕ) :
    schrodingerCarlesonUpper n =
      fun s : ℝ ↦ (n : ℝ) + 1 - 2 * ((n : ℝ) + 1) * s / (n : ℝ) := rfl

@[grind =]
theorem schrodingerCarlesonUpper_apply (n : ℕ) (s : ℝ) :
    schrodingerCarlesonUpper n s = (n : ℝ) + 1 - 2 * ((n : ℝ) + 1) * s / (n : ℝ) := rfl

/-- First auxiliary lower-bound sequence $n - \frac{2(n - m + 1)s - n}{n - m - 1}$. -/
@[expose]
def schrodingerFractalAlpha1 (n m : ℕ) (s : ℝ) : ℝ :=
  (n : ℝ) - (2 * ((n : ℝ) - (m : ℝ) + 1) * s - (n : ℝ)) / ((n : ℝ) - (m : ℝ) - 1)

theorem schrodingerFractalAlpha1_def (n m : ℕ) :
    schrodingerFractalAlpha1 n m = fun s : ℝ ↦
      (n : ℝ) - (2 * ((n : ℝ) - (m : ℝ) + 1) * s - (n : ℝ)) / ((n : ℝ) - (m : ℝ) - 1) := rfl

@[grind =]
theorem schrodingerFractalAlpha1_apply (n m : ℕ) (s : ℝ) :
    schrodingerFractalAlpha1 n m s =
      (n : ℝ) - (2 * ((n : ℝ) - (m : ℝ) + 1) * s - (n : ℝ)) / ((n : ℝ) - (m : ℝ) - 1) := rfl

/-- Second auxiliary lower-bound sequence $n + 1 - \frac{2(n - m + 1)s}{n - m}$. -/
@[expose]
def schrodingerFractalAlpha2 (n m : ℕ) (s : ℝ) : ℝ :=
  (n : ℝ) + 1 - 2 * ((n : ℝ) - (m : ℝ) + 1) * s / ((n : ℝ) - (m : ℝ))

theorem schrodingerFractalAlpha2_def (n m : ℕ) :
    schrodingerFractalAlpha2 n m = fun s : ℝ ↦
      (n : ℝ) + 1 - 2 * ((n : ℝ) - (m : ℝ) + 1) * s / ((n : ℝ) - (m : ℝ)) := rfl

@[grind =]
theorem schrodingerFractalAlpha2_apply (n m : ℕ) (s : ℝ) :
    schrodingerFractalAlpha2 n m s =
      (n : ℝ) + 1 - 2 * ((n : ℝ) - (m : ℝ) + 1) * s / ((n : ℝ) - (m : ℝ)) := rfl

/-- Third auxiliary lower-bound sequence $n - \frac{(n - m - 1)(2s - 1)}{n - m - 2}$. -/
@[expose]
def schrodingerFractalAlpha3 (n m : ℕ) (s : ℝ) : ℝ :=
  (n : ℝ) - ((n : ℝ) - (m : ℝ) - 1) * (2 * s - 1) / ((n : ℝ) - (m : ℝ) - 2)

theorem schrodingerFractalAlpha3_def (n m : ℕ) :
    schrodingerFractalAlpha3 n m = fun s : ℝ ↦
      (n : ℝ) - ((n : ℝ) - (m : ℝ) - 1) * (2 * s - 1) / ((n : ℝ) - (m : ℝ) - 2) := rfl

@[grind =]
theorem schrodingerFractalAlpha3_apply (n m : ℕ) (s : ℝ) :
    schrodingerFractalAlpha3 n m s =
      (n : ℝ) - ((n : ℝ) - (m : ℝ) - 1) * (2 * s - 1) / ((n : ℝ) - (m : ℝ) - 2) := rfl

/-- First regularity threshold sequence $\frac{(m + 1)(n - m)}{2(n - m + 1)}$. -/
@[expose]
def schrodingerFractalThresh1 (n m : ℕ) : ℝ :=
  ((m : ℝ) + 1) * ((n : ℝ) - (m : ℝ)) / (2 * ((n : ℝ) - (m : ℝ) + 1))

theorem schrodingerFractalThresh1_def :
    schrodingerFractalThresh1 = fun n m : ℕ ↦
      ((m : ℝ) + 1) * ((n : ℝ) - (m : ℝ)) / (2 * ((n : ℝ) - (m : ℝ) + 1)) := rfl

@[grind =]
theorem schrodingerFractalThresh1_apply (n m : ℕ) :
    schrodingerFractalThresh1 n m =
      ((m : ℝ) + 1) * ((n : ℝ) - (m : ℝ)) / (2 * ((n : ℝ) - (m : ℝ) + 1)) := rfl

/-- Second regularity threshold sequence $\frac{m(n - m) - 2m - 1}{2(n - m - 3)}$. -/
@[expose]
def schrodingerFractalThresh2 (n m : ℕ) : ℝ :=
  ((m : ℝ) * ((n : ℝ) - (m : ℝ)) - 2 * (m : ℝ) - 1) / (2 * ((n : ℝ) - (m : ℝ) - 3))

theorem schrodingerFractalThresh2_def :
    schrodingerFractalThresh2 = fun n m : ℕ ↦
      ((m : ℝ) * ((n : ℝ) - (m : ℝ)) - 2 * (m : ℝ) - 1) / (2 * ((n : ℝ) - (m : ℝ) - 3)) := rfl

@[grind =]
theorem schrodingerFractalThresh2_apply (n m : ℕ) :
    schrodingerFractalThresh2 n m =
      ((m : ℝ) * ((n : ℝ) - (m : ℝ)) - 2 * (m : ℝ) - 1) /
        (2 * ((n : ℝ) - (m : ℝ) - 3)) := rfl

/-- At `m = 0`, `schrodingerFractalThresh1 n 0` equals the Bourgain critical exponent
`n / (2 * (n + 1))`. -/
theorem schrodingerFractalThresh1_zero (n : ℕ) :
    schrodingerFractalThresh1 n 0 = (n : ℝ) / (2 * ((n : ℝ) + 1)) := by
  rw [schrodingerFractalThresh1_apply]; simp

/-- Positivity of `schrodingerFractalThresh1 n m` whenever $m < n$. -/
theorem schrodingerFractalThresh1_pos {n m : ℕ} (hmn : m < n) :
    0 < schrodingerFractalThresh1 n m := by
  rw [schrodingerFractalThresh1_apply]
  have hdiff : (0 : ℝ) < (n : ℝ) - (m : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hmn)
  positivity

/-- Positivity of `schrodingerFractalThresh2 n m` whenever $3 \le m$ and $m + 3 < n$. -/
theorem schrodingerFractalThresh2_pos {n m : ℕ} (hm : 3 ≤ m) (hmn : m + 3 < n) :
    0 < schrodingerFractalThresh2 n m := by
  rw [schrodingerFractalThresh2_apply]
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hdiff : (3 : ℝ) < (n : ℝ) - (m : ℝ) := by
    have hlt : ((m + 3 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
    push_cast at hlt; linarith
  refine div_pos ?_ (by linarith); nlinarith

private lemma schrodingerFractalThresh1_step_le {n m : ℕ} (hm : 2 * (m + 1) ≤ n) :
    schrodingerFractalThresh1 n m ≤ schrodingerFractalThresh1 n (m + 1) := by
  rw [schrodingerFractalThresh1_apply, schrodingerFractalThresh1_apply]
  have hmn : (2 * (m : ℝ) + 2 ≤ (n : ℝ)) := by exact_mod_cast hm
  have hdiff1 : (0 : ℝ) < (n : ℝ) - (m : ℝ) + 1 := by linarith
  have hdiff2 : (0 : ℝ) < (n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast
  have hsq : ((m : ℝ) + 2) ≤ ((n : ℝ) - (m : ℝ)) ^ 2 := by nlinarith
  nlinarith

/-- Monotonicity of `schrodingerFractalThresh1 n` on the lower-bound range $2 m_2 \le n$. -/
theorem schrodingerFractalThresh1_mono {n m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (hmn : 2 * m₂ ≤ n) :
    schrodingerFractalThresh1 n m₁ ≤ schrodingerFractalThresh1 n m₂ := by
  induction hm with
  | refl => exact le_rfl
  | @step k _hk ih => exact (ih (by omega)).trans (schrodingerFractalThresh1_step_le (by omega))

/-- Sharpness witness for `schrodingerFractalThresh1_mono`: at $n = 5$, `5 / 4 < 4 / 3`. -/
theorem schrodingerFractalThresh1_not_mono_tail :
    schrodingerFractalThresh1 5 4 < schrodingerFractalThresh1 5 3 := by
  rw [schrodingerFractalThresh1_apply, schrodingerFractalThresh1_apply]; norm_num

/-- In even dimensions $n = 2k$ ($k \ge 6$), `schrodingerFractalThresh2 (2 * k) (k - 1) = n / 4`. -/
theorem schrodingerFractalThresh2_even_end {k : ℕ} (hk : 6 ≤ k) :
    schrodingerFractalThresh2 (2 * k) (k - 1) = (2 * k : ℝ) / 4 := by
  rw [schrodingerFractalThresh2_apply, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hkr : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  push_cast; rw [div_eq_div_iff (by linarith) (by norm_num)]; ring

/-- In odd dimensions $n = 2k + 1$ ($k \ge 7$),
`schrodingerFractalThresh2 (2 * k + 1) (k - 1) < n / 4`. -/
theorem schrodingerFractalThresh2_odd_lt {k : ℕ} (hk : 7 ≤ k) :
    schrodingerFractalThresh2 (2 * k + 1) (k - 1) < (2 * k + 1 : ℝ) / 4 := by
  rw [schrodingerFractalThresh2_apply, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hkr : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  push_cast; rw [div_lt_div_iff₀ (by linarith) (by positivity)]; nlinarith

/-- Exhaustive five-case partition of spatial dimensions $n \ge 2$ in the
Eceizabarrena–Ponce-Vanegas fractal-dimension lower bound. -/
theorem schrodinger_dim_five_cases {n : ℕ} (hn : 2 ≤ n) :
    (n = 2 ∨ n = 3) ∨ n ∈ ({4, 5, 6, 7} : Set ℕ) ∨ n ∈ ({8, 9, 10, 11, 13} : Set ℕ) ∨
      (12 ≤ n ∧ Even n) ∨ (15 ≤ n ∧ Odd n) := by
  rcases Nat.even_or_odd n with hev | hod
  · by_cases h12 : 12 ≤ n
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h12, hev⟩)))
    · rcases hev with ⟨k, rfl⟩
      have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp
  · by_cases h15 : 15 ≤ n
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h15, hod⟩)))
    · rcases hod with ⟨k, rfl⟩
      have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-! ### Canonical external harmonic-analytic literature statements -/

/-- Du–Guth–Li (2017) and Du–Zhang (2019) optimal upper bound for the Schrödinger divergence
dimension in $s \in [n/(2(n+1)), n/4)$. -/
@[expose]
def DuZhangSchrodingerUpperStatement : Prop :=
  ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ s ∈ Set.Ico ((n : ℝ) / (2 * ((n : ℝ) + 1))) ((n : ℝ) / 4),
    radialDispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n s ≤
      ENNReal.ofReal (schrodingerCarlesonUpper n s)

theorem duZhangSchrodingerUpperStatement_def :
    DuZhangSchrodingerUpperStatement =
      (∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ s ∈ Set.Ico ((n : ℝ) / (2 * ((n : ℝ) + 1))) ((n : ℝ) / 4),
        radialDispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n s ≤
          ENNReal.ofReal (schrodingerCarlesonUpper n s)) := rfl

@[grind =]
theorem duZhangSchrodingerUpperStatement_iff :
    DuZhangSchrodingerUpperStatement ↔
      ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ s ∈ Set.Ico ((n : ℝ) / (2 * ((n : ℝ) + 1))) ((n : ℝ) / 4),
        radialDispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n s ≤
          ENNReal.ofReal (schrodingerCarlesonUpper n s) := Iff.rfl

/-- Five-case Eceizabarrena–Ponce-Vanegas sub-quarter lower bound at fixed dimension $n \ge 2$ for
a dispersion phase $\psi : \mathbb{R} \to \mathbb{R}$. -/
@[expose]
def SchrodingerSubquarterLowerAt (ψ : ℝ → ℝ) (n : ℕ) : Prop :=
  (n = 2 ∨ n = 3 → ∀ s ∈ Set.Icc ((n : ℝ) / (2 * ((n : ℝ) + 1))) ((n : ℝ) / 4),
    ENNReal.ofReal (schrodingerFractalAlpha1 n 0 s) ≤ radialDispersiveDivergenceDim ψ n s) ∧
  (n ∈ ({4, 5, 6, 7} : Set ℕ) →
    (∀ m ∈ Finset.Icc 1 ((n - 1) / 3),
      ∀ s ∈ Set.Icc (schrodingerFractalThresh1 n (m - 1)) (schrodingerFractalThresh1 n m),
        ENNReal.ofReal (max (schrodingerFractalAlpha1 n (m - 1) s)
            (schrodingerFractalAlpha2 n m s)) ≤ radialDispersiveDivergenceDim ψ n s) ∧
    (∀ s ∈ Set.Icc (schrodingerFractalThresh1 n ((n - 1) / 3)) ((n : ℝ) / 4),
      ENNReal.ofReal (schrodingerFractalAlpha1 n ((n - 1) / 3) s) ≤
        radialDispersiveDivergenceDim ψ n s)) ∧
  (n ∈ ({8, 9, 10, 11, 13} : Set ℕ) →
    (∀ m ∈ Finset.Icc 1 ((n - 1) / 3),
      ∀ s ∈ Set.Icc (schrodingerFractalThresh1 n (m - 1)) (schrodingerFractalThresh1 n m),
        ENNReal.ofReal (max (schrodingerFractalAlpha1 n (m - 1) s)
            (schrodingerFractalAlpha2 n m s)) ≤ radialDispersiveDivergenceDim ψ n s) ∧
    (∀ s ∈ Set.Icc (schrodingerFractalThresh1 n ((n - 1) / 3))
        (schrodingerFractalThresh2 n ((n - 1) / 3 + 1)),
      ENNReal.ofReal (max (schrodingerFractalAlpha1 n ((n - 1) / 3) s)
          (schrodingerFractalAlpha3 n ((n - 1) / 3 + 1) s)) ≤
        radialDispersiveDivergenceDim ψ n s) ∧
    (∀ s ∈ Set.Icc (schrodingerFractalThresh2 n ((n - 1) / 3 + 1)) ((n : ℝ) / 4),
      ENNReal.ofReal (schrodingerFractalAlpha1 n ((n - 1) / 3 + 1) s) ≤
        radialDispersiveDivergenceDim ψ n s)) ∧
  (12 ≤ n ∧ Even n →
    (∀ m ∈ Finset.Icc 1 ((n - 1) / 3),
      ∀ s ∈ Set.Icc (schrodingerFractalThresh1 n (m - 1)) (schrodingerFractalThresh1 n m),
        ENNReal.ofReal (max (schrodingerFractalAlpha1 n (m - 1) s)
            (schrodingerFractalAlpha2 n m s)) ≤ radialDispersiveDivergenceDim ψ n s) ∧
    (∀ s ∈ Set.Icc (schrodingerFractalThresh1 n ((n - 1) / 3))
        (schrodingerFractalThresh2 n ((n - 1) / 3 + 1)),
      ENNReal.ofReal (max (schrodingerFractalAlpha1 n ((n - 1) / 3) s)
          (schrodingerFractalAlpha3 n ((n - 1) / 3 + 1) s)) ≤
        radialDispersiveDivergenceDim ψ n s) ∧
    (∀ m ∈ Finset.Icc ((n - 1) / 3 + 2) (n / 2 - 1),
      ∀ s ∈ Set.Icc (schrodingerFractalThresh2 n (m - 1)) (schrodingerFractalThresh2 n m),
        ENNReal.ofReal (max (schrodingerFractalAlpha1 n (m - 1) s)
            (schrodingerFractalAlpha3 n m s)) ≤ radialDispersiveDivergenceDim ψ n s)) ∧
  (15 ≤ n ∧ Odd n →
    (∀ m ∈ Finset.Icc 1 ((n - 1) / 3),
      ∀ s ∈ Set.Icc (schrodingerFractalThresh1 n (m - 1)) (schrodingerFractalThresh1 n m),
        ENNReal.ofReal (max (schrodingerFractalAlpha1 n (m - 1) s)
            (schrodingerFractalAlpha2 n m s)) ≤ radialDispersiveDivergenceDim ψ n s) ∧
    (∀ s ∈ Set.Icc (schrodingerFractalThresh1 n ((n - 1) / 3))
        (schrodingerFractalThresh2 n ((n - 1) / 3 + 1)),
      ENNReal.ofReal (max (schrodingerFractalAlpha1 n ((n - 1) / 3) s)
          (schrodingerFractalAlpha3 n ((n - 1) / 3 + 1) s)) ≤
        radialDispersiveDivergenceDim ψ n s) ∧
    (∀ m ∈ Finset.Icc ((n - 1) / 3 + 2) (n / 2 - 1),
      ∀ s ∈ Set.Icc (schrodingerFractalThresh2 n (m - 1)) (schrodingerFractalThresh2 n m),
        ENNReal.ofReal (max (schrodingerFractalAlpha1 n (m - 1) s)
            (schrodingerFractalAlpha3 n m s)) ≤ radialDispersiveDivergenceDim ψ n s) ∧
    (∀ s ∈ Set.Icc (schrodingerFractalThresh2 n (n / 2 - 1)) ((n : ℝ) / 4),
      ENNReal.ofReal (schrodingerFractalAlpha1 n (n / 2 - 1) s) ≤
        radialDispersiveDivergenceDim ψ n s))

theorem schrodingerSubquarterLowerAt_def (ψ : ℝ → ℝ) (n : ℕ) :
    SchrodingerSubquarterLowerAt ψ n =
      ((n = 2 ∨ n = 3 → ∀ s ∈ Set.Icc ((n : ℝ) / (2 * ((n : ℝ) + 1))) ((n : ℝ) / 4),
        ENNReal.ofReal (schrodingerFractalAlpha1 n 0 s) ≤ radialDispersiveDivergenceDim ψ n s) ∧
      (n ∈ ({4, 5, 6, 7} : Set ℕ) →
        (∀ m ∈ Finset.Icc 1 ((n - 1) / 3),
          ∀ s ∈ Set.Icc (schrodingerFractalThresh1 n (m - 1)) (schrodingerFractalThresh1 n m),
            ENNReal.ofReal (max (schrodingerFractalAlpha1 n (m - 1) s)
                (schrodingerFractalAlpha2 n m s)) ≤ radialDispersiveDivergenceDim ψ n s) ∧
        (∀ s ∈ Set.Icc (schrodingerFractalThresh1 n ((n - 1) / 3)) ((n : ℝ) / 4),
          ENNReal.ofReal (schrodingerFractalAlpha1 n ((n - 1) / 3) s) ≤
            radialDispersiveDivergenceDim ψ n s)) ∧
      (n ∈ ({8, 9, 10, 11, 13} : Set ℕ) →
        (∀ m ∈ Finset.Icc 1 ((n - 1) / 3),
          ∀ s ∈ Set.Icc (schrodingerFractalThresh1 n (m - 1)) (schrodingerFractalThresh1 n m),
            ENNReal.ofReal (max (schrodingerFractalAlpha1 n (m - 1) s)
                (schrodingerFractalAlpha2 n m s)) ≤ radialDispersiveDivergenceDim ψ n s) ∧
        (∀ s ∈ Set.Icc (schrodingerFractalThresh1 n ((n - 1) / 3))
            (schrodingerFractalThresh2 n ((n - 1) / 3 + 1)),
          ENNReal.ofReal (max (schrodingerFractalAlpha1 n ((n - 1) / 3) s)
              (schrodingerFractalAlpha3 n ((n - 1) / 3 + 1) s)) ≤
            radialDispersiveDivergenceDim ψ n s) ∧
        (∀ s ∈ Set.Icc (schrodingerFractalThresh2 n ((n - 1) / 3 + 1)) ((n : ℝ) / 4),
          ENNReal.ofReal (schrodingerFractalAlpha1 n ((n - 1) / 3 + 1) s) ≤
            radialDispersiveDivergenceDim ψ n s)) ∧
      (12 ≤ n ∧ Even n →
        (∀ m ∈ Finset.Icc 1 ((n - 1) / 3),
          ∀ s ∈ Set.Icc (schrodingerFractalThresh1 n (m - 1)) (schrodingerFractalThresh1 n m),
            ENNReal.ofReal (max (schrodingerFractalAlpha1 n (m - 1) s)
                (schrodingerFractalAlpha2 n m s)) ≤ radialDispersiveDivergenceDim ψ n s) ∧
        (∀ s ∈ Set.Icc (schrodingerFractalThresh1 n ((n - 1) / 3))
            (schrodingerFractalThresh2 n ((n - 1) / 3 + 1)),
          ENNReal.ofReal (max (schrodingerFractalAlpha1 n ((n - 1) / 3) s)
              (schrodingerFractalAlpha3 n ((n - 1) / 3 + 1) s)) ≤
            radialDispersiveDivergenceDim ψ n s) ∧
        (∀ m ∈ Finset.Icc ((n - 1) / 3 + 2) (n / 2 - 1),
          ∀ s ∈ Set.Icc (schrodingerFractalThresh2 n (m - 1)) (schrodingerFractalThresh2 n m),
            ENNReal.ofReal (max (schrodingerFractalAlpha1 n (m - 1) s)
                (schrodingerFractalAlpha3 n m s)) ≤ radialDispersiveDivergenceDim ψ n s)) ∧
      (15 ≤ n ∧ Odd n →
        (∀ m ∈ Finset.Icc 1 ((n - 1) / 3),
          ∀ s ∈ Set.Icc (schrodingerFractalThresh1 n (m - 1)) (schrodingerFractalThresh1 n m),
            ENNReal.ofReal (max (schrodingerFractalAlpha1 n (m - 1) s)
                (schrodingerFractalAlpha2 n m s)) ≤ radialDispersiveDivergenceDim ψ n s) ∧
        (∀ s ∈ Set.Icc (schrodingerFractalThresh1 n ((n - 1) / 3))
            (schrodingerFractalThresh2 n ((n - 1) / 3 + 1)),
          ENNReal.ofReal (max (schrodingerFractalAlpha1 n ((n - 1) / 3) s)
              (schrodingerFractalAlpha3 n ((n - 1) / 3 + 1) s)) ≤
            radialDispersiveDivergenceDim ψ n s) ∧
        (∀ m ∈ Finset.Icc ((n - 1) / 3 + 2) (n / 2 - 1),
          ∀ s ∈ Set.Icc (schrodingerFractalThresh2 n (m - 1)) (schrodingerFractalThresh2 n m),
            ENNReal.ofReal (max (schrodingerFractalAlpha1 n (m - 1) s)
                (schrodingerFractalAlpha3 n m s)) ≤ radialDispersiveDivergenceDim ψ n s) ∧
        (∀ s ∈ Set.Icc (schrodingerFractalThresh2 n (n / 2 - 1)) ((n : ℝ) / 4),
          ENNReal.ofReal (schrodingerFractalAlpha1 n (n / 2 - 1) s) ≤
            radialDispersiveDivergenceDim ψ n s))) := rfl

@[grind =]
theorem schrodingerSubquarterLowerAt_iff {ψ : ℝ → ℝ} {n : ℕ} :
    SchrodingerSubquarterLowerAt ψ n ↔
      (n = 2 ∨ n = 3 → ∀ s ∈ Set.Icc ((n : ℝ) / (2 * ((n : ℝ) + 1))) ((n : ℝ) / 4),
        ENNReal.ofReal (schrodingerFractalAlpha1 n 0 s) ≤ radialDispersiveDivergenceDim ψ n s) ∧
      (n ∈ ({4, 5, 6, 7} : Set ℕ) →
        (∀ m ∈ Finset.Icc 1 ((n - 1) / 3),
          ∀ s ∈ Set.Icc (schrodingerFractalThresh1 n (m - 1)) (schrodingerFractalThresh1 n m),
            ENNReal.ofReal (max (schrodingerFractalAlpha1 n (m - 1) s)
                (schrodingerFractalAlpha2 n m s)) ≤ radialDispersiveDivergenceDim ψ n s) ∧
        (∀ s ∈ Set.Icc (schrodingerFractalThresh1 n ((n - 1) / 3)) ((n : ℝ) / 4),
          ENNReal.ofReal (schrodingerFractalAlpha1 n ((n - 1) / 3) s) ≤
            radialDispersiveDivergenceDim ψ n s)) ∧
      (n ∈ ({8, 9, 10, 11, 13} : Set ℕ) →
        (∀ m ∈ Finset.Icc 1 ((n - 1) / 3),
          ∀ s ∈ Set.Icc (schrodingerFractalThresh1 n (m - 1)) (schrodingerFractalThresh1 n m),
            ENNReal.ofReal (max (schrodingerFractalAlpha1 n (m - 1) s)
                (schrodingerFractalAlpha2 n m s)) ≤ radialDispersiveDivergenceDim ψ n s) ∧
        (∀ s ∈ Set.Icc (schrodingerFractalThresh1 n ((n - 1) / 3))
            (schrodingerFractalThresh2 n ((n - 1) / 3 + 1)),
          ENNReal.ofReal (max (schrodingerFractalAlpha1 n ((n - 1) / 3) s)
              (schrodingerFractalAlpha3 n ((n - 1) / 3 + 1) s)) ≤
            radialDispersiveDivergenceDim ψ n s) ∧
        (∀ s ∈ Set.Icc (schrodingerFractalThresh2 n ((n - 1) / 3 + 1)) ((n : ℝ) / 4),
          ENNReal.ofReal (schrodingerFractalAlpha1 n ((n - 1) / 3 + 1) s) ≤
            radialDispersiveDivergenceDim ψ n s)) ∧
      (12 ≤ n ∧ Even n →
        (∀ m ∈ Finset.Icc 1 ((n - 1) / 3),
          ∀ s ∈ Set.Icc (schrodingerFractalThresh1 n (m - 1)) (schrodingerFractalThresh1 n m),
            ENNReal.ofReal (max (schrodingerFractalAlpha1 n (m - 1) s)
                (schrodingerFractalAlpha2 n m s)) ≤ radialDispersiveDivergenceDim ψ n s) ∧
        (∀ s ∈ Set.Icc (schrodingerFractalThresh1 n ((n - 1) / 3))
            (schrodingerFractalThresh2 n ((n - 1) / 3 + 1)),
          ENNReal.ofReal (max (schrodingerFractalAlpha1 n ((n - 1) / 3) s)
              (schrodingerFractalAlpha3 n ((n - 1) / 3 + 1) s)) ≤
            radialDispersiveDivergenceDim ψ n s) ∧
        (∀ m ∈ Finset.Icc ((n - 1) / 3 + 2) (n / 2 - 1),
          ∀ s ∈ Set.Icc (schrodingerFractalThresh2 n (m - 1)) (schrodingerFractalThresh2 n m),
            ENNReal.ofReal (max (schrodingerFractalAlpha1 n (m - 1) s)
                (schrodingerFractalAlpha3 n m s)) ≤ radialDispersiveDivergenceDim ψ n s)) ∧
      (15 ≤ n ∧ Odd n →
        (∀ m ∈ Finset.Icc 1 ((n - 1) / 3),
          ∀ s ∈ Set.Icc (schrodingerFractalThresh1 n (m - 1)) (schrodingerFractalThresh1 n m),
            ENNReal.ofReal (max (schrodingerFractalAlpha1 n (m - 1) s)
                (schrodingerFractalAlpha2 n m s)) ≤ radialDispersiveDivergenceDim ψ n s) ∧
        (∀ s ∈ Set.Icc (schrodingerFractalThresh1 n ((n - 1) / 3))
            (schrodingerFractalThresh2 n ((n - 1) / 3 + 1)),
          ENNReal.ofReal (max (schrodingerFractalAlpha1 n ((n - 1) / 3) s)
              (schrodingerFractalAlpha3 n ((n - 1) / 3 + 1) s)) ≤
            radialDispersiveDivergenceDim ψ n s) ∧
        (∀ m ∈ Finset.Icc ((n - 1) / 3 + 2) (n / 2 - 1),
          ∀ s ∈ Set.Icc (schrodingerFractalThresh2 n (m - 1)) (schrodingerFractalThresh2 n m),
            ENNReal.ofReal (max (schrodingerFractalAlpha1 n (m - 1) s)
                (schrodingerFractalAlpha3 n m s)) ≤ radialDispersiveDivergenceDim ψ n s) ∧
        (∀ s ∈ Set.Icc (schrodingerFractalThresh2 n (n / 2 - 1)) ((n : ℝ) / 4),
          ENNReal.ofReal (schrodingerFractalAlpha1 n (n / 2 - 1) s) ≤
            radialDispersiveDivergenceDim ψ n s)) := Iff.rfl

private lemma congr_t1Band {ψ₁ ψ₂ : ℝ → ℝ} {n : ℕ} (hn : 4 ≤ n)
    (heq : ∀ {s : ℝ}, 0 < s →
      radialDispersiveDivergenceDim ψ₁ n s = radialDispersiveDivergenceDim ψ₂ n s)
    (h : ∀ m ∈ Finset.Icc 1 ((n - 1) / 3),
      ∀ s ∈ Set.Icc (schrodingerFractalThresh1 n (m - 1)) (schrodingerFractalThresh1 n m),
        ENNReal.ofReal (max (schrodingerFractalAlpha1 n (m - 1) s)
            (schrodingerFractalAlpha2 n m s)) ≤ radialDispersiveDivergenceDim ψ₂ n s) :
    ∀ m ∈ Finset.Icc 1 ((n - 1) / 3),
      ∀ s ∈ Set.Icc (schrodingerFractalThresh1 n (m - 1)) (schrodingerFractalThresh1 n m),
        ENNReal.ofReal (max (schrodingerFractalAlpha1 n (m - 1) s)
            (schrodingerFractalAlpha2 n m s)) ≤ radialDispersiveDivergenceDim ψ₁ n s :=
  fun m hm s hs ↦ by
    have hm_le : m ≤ (n - 1) / 3 := (Finset.mem_Icc.mp hm).2
    rw [heq ((schrodingerFractalThresh1_pos (by omega : m - 1 < n)).trans_le hs.1)]
    exact h m hm s hs

private lemma congr_bridge {ψ₁ ψ₂ : ℝ → ℝ} {n : ℕ} (hn : 8 ≤ n)
    (heq : ∀ {s : ℝ}, 0 < s →
      radialDispersiveDivergenceDim ψ₁ n s = radialDispersiveDivergenceDim ψ₂ n s)
    (h : ∀ s ∈ Set.Icc (schrodingerFractalThresh1 n ((n - 1) / 3))
        (schrodingerFractalThresh2 n ((n - 1) / 3 + 1)),
      ENNReal.ofReal (max (schrodingerFractalAlpha1 n ((n - 1) / 3) s)
          (schrodingerFractalAlpha3 n ((n - 1) / 3 + 1) s)) ≤
        radialDispersiveDivergenceDim ψ₂ n s) :
    ∀ s ∈ Set.Icc (schrodingerFractalThresh1 n ((n - 1) / 3))
        (schrodingerFractalThresh2 n ((n - 1) / 3 + 1)),
      ENNReal.ofReal (max (schrodingerFractalAlpha1 n ((n - 1) / 3) s)
          (schrodingerFractalAlpha3 n ((n - 1) / 3 + 1) s)) ≤
        radialDispersiveDivergenceDim ψ₁ n s := fun s hs ↦ by
  rw [heq ((schrodingerFractalThresh1_pos (by omega : (n - 1) / 3 < n)).trans_le hs.1)]
  exact h s hs

private lemma congr_t2Band {ψ₁ ψ₂ : ℝ → ℝ} {n : ℕ} (hn : 12 ≤ n)
    (heq : ∀ {s : ℝ}, 0 < s →
      radialDispersiveDivergenceDim ψ₁ n s = radialDispersiveDivergenceDim ψ₂ n s)
    (h : ∀ m ∈ Finset.Icc ((n - 1) / 3 + 2) (n / 2 - 1),
      ∀ s ∈ Set.Icc (schrodingerFractalThresh2 n (m - 1)) (schrodingerFractalThresh2 n m),
        ENNReal.ofReal (max (schrodingerFractalAlpha1 n (m - 1) s)
            (schrodingerFractalAlpha3 n m s)) ≤ radialDispersiveDivergenceDim ψ₂ n s) :
    ∀ m ∈ Finset.Icc ((n - 1) / 3 + 2) (n / 2 - 1),
      ∀ s ∈ Set.Icc (schrodingerFractalThresh2 n (m - 1)) (schrodingerFractalThresh2 n m),
        ENNReal.ofReal (max (schrodingerFractalAlpha1 n (m - 1) s)
            (schrodingerFractalAlpha3 n m s)) ≤ radialDispersiveDivergenceDim ψ₁ n s :=
  fun m hm s hs ↦ by
    obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hm
    rw [heq ((schrodingerFractalThresh2_pos (by omega) (by omega)).trans_le hs.1)]
    exact h m hm s hs

/-- Transference of `SchrodingerSubquarterLowerAt` across phases having equal divergence dimensions
for all $s > 0$. -/
theorem SchrodingerSubquarterLowerAt.congr_dim {ψ₁ ψ₂ : ℝ → ℝ} {n : ℕ}
    (heq : ∀ {s : ℝ}, 0 < s →
      radialDispersiveDivergenceDim ψ₁ n s = radialDispersiveDivergenceDim ψ₂ n s)
    (h : SchrodingerSubquarterLowerAt ψ₂ n) : SchrodingerSubquarterLowerAt ψ₁ n := by
  rw [schrodingerSubquarterLowerAt_iff] at h ⊢
  obtain ⟨h23, h47, h813, heven, hodd⟩ := h
  refine ⟨fun hn s hs ↦ ?_, fun hn ↦ ?_, fun hn ↦ ?_, fun hn ↦ ?_, fun hn ↦ ?_⟩
  · have hn0 : (0 : ℝ) < (n : ℝ) := by rcases hn with rfl | rfl <;> norm_num
    rw [heq (lt_of_lt_of_le (div_pos hn0 (by positivity)) hs.1)]; exact h23 hn s hs
  · have hn4 : 4 ≤ n := by rcases hn with rfl | rfl | rfl | rfl <;> norm_num
    refine ⟨congr_t1Band hn4 heq (h47 hn).1, fun s hs ↦ ?_⟩
    rw [heq ((schrodingerFractalThresh1_pos (by omega : (n - 1) / 3 < n)).trans_le hs.1)]
    exact (h47 hn).2 s hs
  · have hn8 : 8 ≤ n := by rcases hn with rfl | rfl | rfl | rfl | rfl <;> norm_num
    refine ⟨congr_t1Band (by omega) heq (h813 hn).1, congr_bridge hn8 heq (h813 hn).2.1,
      fun s hs ↦ ?_⟩
    rw [heq ((schrodingerFractalThresh2_pos (by omega) (by omega)).trans_le hs.1)]
    exact (h813 hn).2.2 s hs
  · exact ⟨congr_t1Band (by omega) heq (heven hn).1, congr_bridge (by omega) heq (heven hn).2.1,
      congr_t2Band hn.1 heq (heven hn).2.2⟩
  · refine ⟨congr_t1Band (by omega) heq (hodd hn).1, congr_bridge (by omega) heq (hodd hn).2.1,
      congr_t2Band (by omega) heq (hodd hn).2.2.1, fun s hs ↦ ?_⟩
    rw [heq ((schrodingerFractalThresh2_pos (by omega) (by omega)).trans_le hs.1)]
    exact (hodd hn).2.2.2 s hs

/-- Eceizabarrena–Ponce-Vanegas (2022) lower bound for the Schrödinger divergence dimension in the
sub-quarter regime $s \in [n/(2(n+1)), n/4]$ across all $n \ge 2$. -/
@[expose]
def EceizabarrenaPonceVanegasLowerStatement : Prop :=
  ∀ ⦃n : ℕ⦄, 2 ≤ n → SchrodingerSubquarterLowerAt (fun r : ℝ ↦ r ^ 2) n

theorem eceizabarrenaPonceVanegasLowerStatement_def :
    EceizabarrenaPonceVanegasLowerStatement =
      (∀ ⦃n : ℕ⦄, 2 ≤ n → SchrodingerSubquarterLowerAt (fun r : ℝ ↦ r ^ 2) n) := rfl

@[grind =]
theorem eceizabarrenaPonceVanegasLowerStatement_iff :
    EceizabarrenaPonceVanegasLowerStatement ↔
      ∀ ⦃n : ℕ⦄, 2 ≤ n → SchrodingerSubquarterLowerAt (fun r : ℝ ↦ r ^ 2) n := Iff.rfl

/-- Barceló–Bennett–Carbery–Rogers (2011) and Ham–Ko–Lee (2022) cone-decoupling divergence-set
dimension upper bounds for the wave propagator ($r \mapsto r$) in dimensions $n \ge 2$. -/
@[expose]
def WaveConeDivergenceUpperStatement : Prop :=
  (∀ s ∈ Set.Ico (1 / 2 : ℝ) (3 / 4),
    radialDispersiveDivergenceDim id 2 s ≤ ENNReal.ofReal (4 - 4 * s)) ∧
  (∀ s ∈ Set.Ioc (3 / 4 : ℝ) 1,
    radialDispersiveDivergenceDim id 2 s ≤ ENNReal.ofReal (2 - 2 * s)) ∧
  (∀ s ∈ Set.Icc (1 / 2 : ℝ) 1,
    radialDispersiveDivergenceDim id 3 s ≤ ENNReal.ofReal (5 - 4 * s)) ∧
  (∀ s ∈ Set.Icc (1 : ℝ) (3 / 2),
    radialDispersiveDivergenceDim id 3 s ≤ ENNReal.ofReal (3 - 2 * s)) ∧
  (∀ ⦃n : ℕ⦄, 4 ≤ n →
    (∀ s ∈ Set.Icc (((n : ℝ) + 1) / 4) ((n : ℝ) / 2),
      radialDispersiveDivergenceDim id n s ≤ ENNReal.ofReal ((n : ℝ) - 2 * s)) ∧
    (∀ s ∈ Set.Ioc (1 / 2 : ℝ) ((n : ℝ) / 4),
      radialDispersiveDivergenceDim id n s ≤
        ENNReal.ofReal ((((n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) - 2)) -
          2 * ((n : ℝ) - 1) * s / ((n : ℝ) - 2))) ∧
    (∀ s ∈ Set.Icc ((n : ℝ) / 4) (((n : ℝ) + 1) / 4),
      radialDispersiveDivergenceDim id n s ≤ ENNReal.ofReal ((3 * (n : ℝ) + 1) / 2 - 4 * s)))

theorem waveConeDivergenceUpperStatement_def :
    WaveConeDivergenceUpperStatement =
      ((∀ s ∈ Set.Ico (1 / 2 : ℝ) (3 / 4),
        radialDispersiveDivergenceDim id 2 s ≤ ENNReal.ofReal (4 - 4 * s)) ∧
      (∀ s ∈ Set.Ioc (3 / 4 : ℝ) 1,
        radialDispersiveDivergenceDim id 2 s ≤ ENNReal.ofReal (2 - 2 * s)) ∧
      (∀ s ∈ Set.Icc (1 / 2 : ℝ) 1,
        radialDispersiveDivergenceDim id 3 s ≤ ENNReal.ofReal (5 - 4 * s)) ∧
      (∀ s ∈ Set.Icc (1 : ℝ) (3 / 2),
        radialDispersiveDivergenceDim id 3 s ≤ ENNReal.ofReal (3 - 2 * s)) ∧
      (∀ ⦃n : ℕ⦄, 4 ≤ n →
        (∀ s ∈ Set.Icc (((n : ℝ) + 1) / 4) ((n : ℝ) / 2),
          radialDispersiveDivergenceDim id n s ≤ ENNReal.ofReal ((n : ℝ) - 2 * s)) ∧
        (∀ s ∈ Set.Ioc (1 / 2 : ℝ) ((n : ℝ) / 4),
          radialDispersiveDivergenceDim id n s ≤
            ENNReal.ofReal ((((n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) - 2)) -
              2 * ((n : ℝ) - 1) * s / ((n : ℝ) - 2))) ∧
        (∀ s ∈ Set.Icc ((n : ℝ) / 4) (((n : ℝ) + 1) / 4),
          radialDispersiveDivergenceDim id n s ≤
            ENNReal.ofReal ((3 * (n : ℝ) + 1) / 2 - 4 * s)))) := rfl

@[grind =]
theorem waveConeDivergenceUpperStatement_iff :
    WaveConeDivergenceUpperStatement ↔
      (∀ s ∈ Set.Ico (1 / 2 : ℝ) (3 / 4),
        radialDispersiveDivergenceDim id 2 s ≤ ENNReal.ofReal (4 - 4 * s)) ∧
      (∀ s ∈ Set.Ioc (3 / 4 : ℝ) 1,
        radialDispersiveDivergenceDim id 2 s ≤ ENNReal.ofReal (2 - 2 * s)) ∧
      (∀ s ∈ Set.Icc (1 / 2 : ℝ) 1,
        radialDispersiveDivergenceDim id 3 s ≤ ENNReal.ofReal (5 - 4 * s)) ∧
      (∀ s ∈ Set.Icc (1 : ℝ) (3 / 2),
        radialDispersiveDivergenceDim id 3 s ≤ ENNReal.ofReal (3 - 2 * s)) ∧
      (∀ ⦃n : ℕ⦄, 4 ≤ n →
        (∀ s ∈ Set.Icc (((n : ℝ) + 1) / 4) ((n : ℝ) / 2),
          radialDispersiveDivergenceDim id n s ≤ ENNReal.ofReal ((n : ℝ) - 2 * s)) ∧
        (∀ s ∈ Set.Ioc (1 / 2 : ℝ) ((n : ℝ) / 4),
          radialDispersiveDivergenceDim id n s ≤
            ENNReal.ofReal ((((n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) - 2)) -
              2 * ((n : ℝ) - 1) * s / ((n : ℝ) - 2))) ∧
        (∀ s ∈ Set.Icc ((n : ℝ) / 4) (((n : ℝ) + 1) / 4),
          radialDispersiveDivergenceDim id n s ≤
            ENNReal.ofReal ((3 * (n : ℝ) + 1) / 2 - 4 * s))) := Iff.rfl

/-! ### Unconditional bounds under standard Lean axioms, base cases, and sharpness witnesses -/

private lemma continuous_sobolevWeightReal (n : ℕ) (s : ℝ) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖ξ‖ ^ 2) ^ s) :=
  (continuous_const.add (continuous_norm.pow 2)).rpow_const fun x ↦
    Or.inl (show (1 : ℝ) + ‖x‖ ^ 2 ≠ 0 by positivity)

private lemma sobolevDensityReal_pos (n : ℕ) (s : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    0 < (1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n :=
  div_pos (Real.rpow_pos_of_pos (by positivity) s) (pow_pos (mul_pos two_pos Real.pi_pos) n)

private lemma measurable_dispersiveSobolevDensity (n : ℕ) (s : ℝ) :
    Measurable fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n) :=
  ((continuous_sobolevWeightReal n s).measurable.div_const _).ennreal_ofReal

private lemma dispersiveSobolevWeightMeasure_ae_eq_iff {n : ℕ} {s : ℝ} {α : Type}
    {f g : EuclideanSpace ℝ (Fin n) → α} :
    f =ᵐ[dispersiveSobolevWeightMeasure n s] g ↔ f =ᵐ[volume] g := by
  simp only [Filter.EventuallyEq, dispersiveSobolevWeightMeasure_def,
    ae_withDensity_iff (measurable_dispersiveSobolevDensity n s)]
  exact ⟨fun h ↦ h.mono fun ξ hξ ↦ hξ (ENNReal.ofReal_pos.mpr (sobolevDensityReal_pos n s ξ)).ne',
    fun h ↦ h.mono fun _ hξ _ ↦ hξ⟩

private lemma memLp_dispersiveSobolevWeightMeasure_iff {n : ℕ} {s : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℂ} :
    MemLp f 2 (dispersiveSobolevWeightMeasure n s) ↔
      AEStronglyMeasurable f volume ∧
        Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          (1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n * ‖f ξ‖ ^ 2) volume := by
  have hae : ∀ {h : EuclideanSpace ℝ (Fin n) → ℂ},
      AEStronglyMeasurable h (dispersiveSobolevWeightMeasure n s) ↔
        AEStronglyMeasurable h volume := fun {h} ↦
    ⟨fun ⟨g, hg, hfg⟩ ↦ ⟨g, hg, dispersiveSobolevWeightMeasure_ae_eq_iff.mp hfg⟩,
     fun ⟨g, hg, hfg⟩ ↦ ⟨g, hg, dispersiveSobolevWeightMeasure_ae_eq_iff.mpr hfg⟩⟩
  constructor
  · intro hf
    have hsq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
    rw [dispersiveSobolevWeightMeasure_def, integrable_withDensity_iff
      (measurable_dispersiveSobolevDensity n s) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hsq
    refine ⟨hae.mp hf.aestronglyMeasurable, hsq.congr (ae_of_all _ fun ξ ↦ ?_)⟩
    dsimp only; rw [ENNReal.toReal_ofReal (sobolevDensityReal_pos n s ξ).le, mul_comm]
  · rintro ⟨hmeas, hint⟩
    refine (memLp_two_iff_integrable_sq_norm (hae.mpr hmeas)).mpr ?_
    rw [dispersiveSobolevWeightMeasure_def, integrable_withDensity_iff
      (measurable_dispersiveSobolevDensity n s) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hint.congr (ae_of_all _ fun ξ ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (sobolevDensityReal_pos n s ξ).le, mul_comm]

private lemma integrable_rexp_neg_mul_sq_norm_euc {n : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-a * ‖ξ‖ ^ 2)) volume := by
  have hcomp : Integrable (fun v : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-a * (v i) ^ 2)) volume :=
    Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq ha
  have heq : (fun v : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-a * (v i) ^ 2)) =
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-a * ‖ξ‖ ^ 2)) ∘
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)) := by
    ext v; simp only [Function.comp_apply, ← Real.exp_sum, ← Finset.mul_sum]
    congr 2; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [heq] at hcomp
  exact ((PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding).mp hcomp

private lemma integrable_sobolevWeight_neg {n : ℕ} {s : ℝ} (hs : (n : ℝ) / 2 < s) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖ξ‖ ^ 2) ^ (-s)) volume := by
  have hnr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < 2 * s := by
    rw [finrank_euclideanSpace_fin]; linarith
  have h := integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin n)) (μ := volume) hnr
  simpa only [show -(2 * s) / 2 = -s by ring] using h

/-- Universal ambient-dimension upper bound on `radialDispersiveDivergenceDim`. -/
theorem radialDispersiveDivergenceDim_le_finrank (ψ : ℝ → ℝ) (n : ℕ) (s : ℝ) :
    radialDispersiveDivergenceDim ψ n s ≤ (n : ℝ≥0∞) :=
  iSup_le fun _ ↦ (dimH_mono (subset_univ _)).trans_eq <| by
    rw [Real.dimH_univ_eq_finrank (EuclideanSpace ℝ (Fin n)), finrank_euclideanSpace_fin]

/-- Zero Sobolev data have empty divergence set. -/
theorem radialDispersiveDivergenceSet_zero (ψ : ℝ → ℝ) (n : ℕ) (s : ℝ) :
    radialDispersiveDivergenceSet ψ (0 : DispersiveSobolevSpace n s) = ∅ := by
  ext x
  simp only [mem_radialDispersiveDivergenceSet_iff, mem_empty_iff_false, iff_false, not_not]
  have hzero' : ∀ N : ℕ, ∀ t : ℝ,
      smoothRadialDispersiveOp ψ N t (0 : DispersiveSobolevSpace n s) x = 0 := fun N t ↦ by
    rw [smoothRadialDispersiveOp_def]
    have hint : (∫ ξ : EuclideanSpace ℝ (Fin n),
        (dispersiveGaussianCutoff N ξ : ℂ) *
          Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) *
          (0 : DispersiveSobolevSpace n s) ξ) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [dispersiveSobolevWeightMeasure_ae_eq_iff.mp
        (Lp.coeFn_zero ℂ 2 (dispersiveSobolevWeightMeasure n s))] with ξ hξ
      simp only [Pi.zero_apply] at hξ ⊢; rw [hξ, mul_zero]
    rw [hint, smul_zero]
  have hhas : ∀ t : ℝ, HasRadialDispersiveCanonicalSol ψ (0 : DispersiveSobolevSpace n s) t x 0 :=
    fun t ↦ by simpa only [hasRadialDispersiveCanonicalSol_iff, hzero'] using tendsto_const_nhds
  have hdom : radialDispersiveTimeDomain ψ (0 : DispersiveSobolevSpace n s) x = univ :=
    eq_univ_iff_forall.mpr fun t ↦ ⟨0, hhas t⟩
  have hcan : ∀ t : ℝ, radialDispersiveCanonicalSol ψ (0 : DispersiveSobolevSpace n s) t x = 0 :=
    fun t ↦ (hhas t).limUnder_eq
  refine ⟨0, hhas 0, ?_, ?_⟩
  · rw [hdom, ← compl_eq_univ_sdiff]; exact mem_closure_iff_nhdsWithin_neBot.mp (by simp)
  · simp only [hcan]; exact tendsto_const_nhds

/-- **Supercritical Sobolev embedding**: for every measurable phase $\psi$ and regularity
$s > n / 2$, `radialDispersiveDivergenceDim ψ n s = 0`. -/
theorem radialDispersiveDivergenceDim_eq_zero_of_lt (ψ : ℝ → ℝ) (hψ : Measurable ψ)
    {n : ℕ} {s : ℝ} (hs : (n : ℝ) / 2 < s) :
    radialDispersiveDivergenceDim ψ n s = 0 := by
  refine le_antisymm (iSup_le fun f ↦ ?_) bot_le
  have hf_meas : AEStronglyMeasurable (f : EuclideanSpace ℝ (Fin n) → ℂ) volume :=
    (memLp_dispersiveSobolevWeightMeasure_iff.mp (Lp.memLp f)).1
  have hf_sq : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n * ‖f ξ‖ ^ 2) volume :=
    (memLp_dispersiveSobolevWeightMeasure_iff.mp (Lp.memLp f)).2
  have hf_int : Integrable (f : EuclideanSpace ℝ (Fin n) → ℂ) volume := by
    refine (((integrable_sobolevWeight_neg hs).const_mul ((2 * Real.pi) ^ n)).add hf_sq).mono'
      hf_meas (ae_of_all _ fun ξ ↦ ?_)
    let w := (1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n
    have hw : 0 < w := sobolevDensityReal_pos n s ξ
    have _hsq : 0 ≤ (Real.sqrt w⁻¹ * 1 - Real.sqrt w * ‖f ξ‖) ^ 2 := sq_nonneg _
    have h1 : Real.sqrt w⁻¹ * Real.sqrt w = 1 := by
      rw [← Real.sqrt_mul (inv_nonneg.mpr hw.le), inv_mul_cancel₀ hw.ne', Real.sqrt_one]
    have h2 : (Real.sqrt w⁻¹ * 1) ^ 2 = w⁻¹ := by rw [mul_one, Real.sq_sqrt (inv_nonneg.mpr hw.le)]
    have h3 : (Real.sqrt w * ‖f ξ‖) ^ 2 = w * ‖f ξ‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hw.le]
    have hmul : ‖f ξ‖ ≤ w⁻¹ + w * ‖f ξ‖ ^ 2 := by nlinarith
    have hinv : w⁻¹ = (2 * Real.pi) ^ n * (1 + ‖ξ‖ ^ 2) ^ (-s) := by
      dsimp only [w]; rw [inv_div, div_eq_mul_inv, Real.rpow_neg (by positivity), mul_comm]
    simpa only [Pi.add_apply, hinv] using hmul
  let g_int : ℝ → EuclideanSpace ℝ (Fin n) → ℂ := fun t x ↦
    ∫ ξ : EuclideanSpace ℝ (Fin n),
      Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) * f ξ
  have hint_exp : ∀ t x, Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) * f ξ) volume := fun t x ↦ by
    refine hf_int.norm.mono' ?_ (ae_of_all _ fun ξ ↦ by
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul])
    exact (Complex.continuous_exp.measurable.comp <| measurable_const.mul <|
      Complex.continuous_ofReal.measurable.comp <|
        (continuous_const.inner continuous_id).measurable.add
          (measurable_const.mul (hψ.comp continuous_norm.measurable))).aestronglyMeasurable.mul
      hf_meas
  have hhas : ∀ t x,
      HasRadialDispersiveCanonicalSol ψ f t x (((2 * Real.pi) ^ n : ℝ)⁻¹ • g_int t x) :=
    fun t x ↦ by
      rw [hasRadialDispersiveCanonicalSol_iff]; simp_rw [smoothRadialDispersiveOp_apply]
      refine tendsto_const_nhds.smul <| tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖f ξ‖)
        (fun N ↦ ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (Continuous.neg ((continuous_norm.pow 2).div_const
            (((N + 1 : ℕ) : ℝ) ^ 2))))).measurable.aestronglyMeasurable.mul
            (hint_exp t x).aestronglyMeasurable).congr (ae_of_all _ fun ξ ↦ by
              simp only [Pi.mul_apply, Function.comp_apply, dispersiveGaussianCutoff_apply,
                mul_assoc, Pi.neg_apply, Pi.pow_apply]))
        hf_int.norm (fun N ↦ ae_of_all _ fun ξ ↦ by
          have hle1 : dispersiveGaussianCutoff (N + 1) ξ ≤ 1 := by
            rw [dispersiveGaussianCutoff_apply, Real.exp_le_one_iff]
            linarith [show (0 : ℝ) ≤ ‖ξ‖ ^ 2 / (((N + 1 : ℕ) : ℝ) ^ 2) by positivity]
          rw [norm_mul, norm_mul, Complex.norm_real, dispersiveGaussianCutoff_apply,
            Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm Complex.I,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact mul_le_of_le_one_left (norm_nonneg _) hle1) ?_
      filter_upwards with ξ
      have h0 : Tendsto (fun N : ℕ ↦ -(‖ξ‖ ^ 2 / (((N + 1 : ℕ) : ℝ) ^ 2))) atTop (𝓝 0) := by
        refine (((tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul (‖ξ‖ ^ 2)).neg.congr
          fun N ↦ ?_).trans (by simp)
        push_cast; rw [one_div, inv_pow, div_eq_mul_inv]
      have h1 : Tendsto (fun N : ℕ ↦ (dispersiveGaussianCutoff (N + 1) ξ : ℂ))
          atTop (𝓝 ((1 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 1).comp <| by
          simpa only [Function.comp_def, dispersiveGaussianCutoff_apply, Real.exp_zero] using
            (Real.continuous_exp.tendsto 0).comp h0
      simpa only [Complex.ofReal_one, one_mul] using
        (h1.mul_const (Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)))).mul_const
          (f ξ)
  have hcont : ∀ x : EuclideanSpace ℝ (Fin n),
      Continuous (fun t : ℝ ↦ ((2 * Real.pi) ^ n : ℝ)⁻¹ • g_int t x) := fun x ↦ by
    dsimp only [g_int]
    refine Continuous.const_smul (M := ℝ) ?_ _
    refine continuous_of_dominated (bound := fun ξ ↦ ‖f ξ‖)
      (fun t ↦ (hint_exp t x).aestronglyMeasurable) (fun t ↦ ae_of_all _ fun ξ ↦ by
        rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]) hf_int.norm ?_
    filter_upwards with ξ
    exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.add (continuous_id.mul continuous_const))))).mul continuous_const
  have hdiv : radialDispersiveDivergenceSet ψ f = ∅ := by
    ext x
    simp only [mem_radialDispersiveDivergenceSet_iff, mem_empty_iff_false, iff_false, not_not]
    have hdom : radialDispersiveTimeDomain ψ f x = univ :=
      eq_univ_iff_forall.mpr fun t ↦ ⟨_, hhas t x⟩
    have hcan : ∀ t, radialDispersiveCanonicalSol ψ f t x = ((2 * Real.pi) ^ n : ℝ)⁻¹ • g_int t x :=
      fun t ↦ (hhas t x).limUnder_eq
    refine ⟨_, hhas 0 x, ?_, ?_⟩
    · rw [hdom, ← compl_eq_univ_sdiff]; exact mem_closure_iff_nhdsWithin_neBot.mp (by simp)
    · simp_rw [hdom, principal_univ, inf_top_eq, hcan]; exact (hcont x).tendsto 0
  rw [hdiv, dimH_empty]

/-- Unconditional Bourgain endpoint $s = \frac{n}{2(n + 1)}$ for `schrodingerCarlesonUpper`. -/
theorem radialDispersiveDivergenceDim_le_schrodingerCarlesonUpper_bourgainEndpoint
    (ψ : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    radialDispersiveDivergenceDim ψ n ((n : ℝ) / (2 * ((n : ℝ) + 1))) ≤
      ENNReal.ofReal (schrodingerCarlesonUpper n ((n : ℝ) / (2 * ((n : ℝ) + 1)))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hval : schrodingerCarlesonUpper n ((n : ℝ) / (2 * ((n : ℝ) + 1))) = (n : ℝ) := by
    rw [schrodingerCarlesonUpper_apply]
    field_simp [hn_pos.ne', show (n : ℝ) + 1 ≠ 0 by positivity]; ring
  rw [hval, ENNReal.ofReal_natCast]
  exact radialDispersiveDivergenceDim_le_finrank ψ n _

/-- **Sharpness witness for $s < n / 2$**: for every $n \ge 1$, $s < n / 2$, and phase $\psi$,
there exists $f \in H^s(\mathbb{R}^n)$ with `0 ∈ radialDispersiveDivergenceSet ψ f`. -/
theorem exists_zero_mem_radialDispersiveDivergenceSet_of_lt {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs : s < (n : ℝ) / 2) (ψ : ℝ → ℝ) :
    ∃ f : DispersiveSobolevSpace n s,
      (0 : EuclideanSpace ℝ (Fin n)) ∈ radialDispersiveDivergenceSet ψ f := by
  let β : ℝ := s / 4 + 3 * (n : ℝ) / 8
  have _hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h2β_lt : 2 * β < (n : ℝ) := by dsimp only [β]; linarith
  have hsob_gt : (n : ℝ) / 2 < 2 * β - s := by dsimp only [β]; linarith
  let g : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (-β) : ℝ) : ℂ)
  have hg_mem : MemLp g 2 (dispersiveSobolevWeightMeasure n s) := by
    refine memLp_dispersiveSobolevWeightMeasure_iff.mpr
      ⟨(Complex.continuous_ofReal.comp
          (continuous_sobolevWeightReal n (-β))).measurable.aestronglyMeasurable, ?_⟩
    refine ((integrable_sobolevWeight_neg hsob_gt).const_mul ((2 * Real.pi : ℝ) ^ n)⁻¹).congr
      (ae_of_all _ fun ξ ↦ ?_)
    have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    dsimp only [g]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
      ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (-β)) 2, ← Real.rpow_mul hpos.le, div_eq_mul_inv]
    calc ((2 * Real.pi : ℝ) ^ n)⁻¹ * (1 + ‖ξ‖ ^ 2) ^ (-(2 * β - s))
        = ((2 * Real.pi : ℝ) ^ n)⁻¹ *
            ((1 + ‖ξ‖ ^ 2) ^ s * (1 + ‖ξ‖ ^ 2) ^ (-β * ((2 : ℕ) : ℝ))) := by
          rw [← Real.rpow_add hpos]; congr 2; push_cast; ring
      _ = (1 + ‖ξ‖ ^ 2) ^ s * ((2 * Real.pi : ℝ) ^ n)⁻¹ *
            (1 + ‖ξ‖ ^ 2) ^ (-β * ((2 : ℕ) : ℝ)) := by ring
  let f : DispersiveSobolevSpace n s := hg_mem.toLp g
  refine ⟨f, ?_⟩
  rw [mem_radialDispersiveDivergenceSet_iff]
  rintro ⟨v, hv, -, -⟩
  have hf_ae : (f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] g :=
    dispersiveSobolevWeightMeasure_ae_eq_iff.mp (MemLp.coeFn_toLp hg_mem)
  have h_re_tend : Tendsto (fun N : ℕ ↦
      (smoothRadialDispersiveOp ψ (N + 1) 0 f (0 : EuclideanSpace ℝ (Fin n))).re)
      atTop (𝓝 v.re) := (Complex.continuous_re.tendsto v).comp hv
  let K_const : ℝ := ((2 * Real.pi) ^ n)⁻¹ * Real.exp (-(n : ℝ)) *
    min (((n : ℝ) + 1) ^ (-β)) ((n : ℝ) ^ (-β) / 2 ^ (-2 * β)) * (2 : ℝ) ^ (-(n : ℝ))
  have hK_pos : 0 < K_const := by positivity
  have h_re_lb : ∀ N : ℕ, 1 ≤ N → K_const * (N : ℝ) ^ ((n : ℝ) - 2 * β) ≤
      (smoothRadialDispersiveOp ψ (N + 1) 0 f (0 : EuclideanSpace ℝ (Fin n))).re := fun N hN ↦ by
    let M : ℝ := (N : ℝ) + 1
    have hM_pos : 0 < M := by positivity
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let Q : Set (EuclideanSpace ℝ (Fin n)) := {ξ | ∀ i : Fin n, ξ i ∈ Icc (M / 2) M}
    have hQ_meas : MeasurableSet Q := by
      have heq : Q = ⋂ i : Fin n, (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ξ i) ⁻¹' Icc (M / 2) M := by
        ext ξ; simp [Q]
      rw [heq]; exact MeasurableSet.iInter fun i ↦
        measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ i).measurable
    have hQ_vol : volume Q = ENNReal.ofReal ((M / 2) ^ n) := by
      have hpre : (@WithLp.toLp 2 (Fin n → ℝ)) ⁻¹' Q =
          Set.univ.pi fun _ : Fin n ↦ Icc (M / 2) M := by
        ext v
        simp only [mem_preimage, mem_ofPred_eq, pi_univ_Icc, mem_Icc, Q]
        exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩⟩
      rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage hQ_meas.nullMeasurableSet, hpre,
        volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.volume_Icc,
        show M - M / 2 = M / 2 by ring, ← ENNReal.ofReal_pow (by positivity)]
    let h_real : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦
      dispersiveGaussianCutoff (N + 1) ξ * (1 + ‖ξ‖ ^ 2) ^ (-β)
    have hint_real : Integrable h_real volume := by
      let k : ℕ := Nat.ceil (max (-β) 0) + 1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk_ge : -β ≤ (k : ℝ) := (le_max_left _ _).trans
        ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
      let C : ℝ := 1 + 2 * (k : ℝ) * M ^ 2
      have hdom : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          C ^ k * Real.exp (-(1 / (2 * M ^ 2)) * ‖ξ‖ ^ 2)) volume :=
        (integrable_rexp_neg_mul_sq_norm_euc (by positivity)).const_mul _
      refine hdom.mono' ((Real.continuous_exp.comp
        (((continuous_norm.pow 2).div_const _).neg)).measurable.mul
          (continuous_sobolevWeightReal n (-β)).measurable).aestronglyMeasurable
        (ae_of_all _ fun ξ ↦ ?_)
      dsimp only [h_real, dispersiveGaussianCutoff_apply]
      have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hpos.le _))]
      have hpow_k : (1 + ‖ξ‖ ^ 2) ^ (-β) ≤ (1 + ‖ξ‖ ^ 2) ^ k :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ξ‖]) hk_ge).trans_eq
          (Real.rpow_natCast _ k)
      have hlin : 1 + ‖ξ‖ ^ 2 ≤ C * Real.exp (‖ξ‖ ^ 2 / (2 * (k : ℝ) * M ^ 2)) :=
        (show 1 + ‖ξ‖ ^ 2 ≤ C * (1 + ‖ξ‖ ^ 2 / (2 * (k : ℝ) * M ^ 2)) by
          have : 2 * (k : ℝ) * M ^ 2 * (‖ξ‖ ^ 2 / (2 * (k : ℝ) * M ^ 2)) = ‖ξ‖ ^ 2 := by
            field_simp [hk_pos.ne', hM_pos.ne']
          dsimp only [C]; nlinarith [show 0 ≤ ‖ξ‖ ^ 2 / (2 * (k : ℝ) * M ^ 2) by positivity]).trans
          (mul_le_mul_of_nonneg_left
            (by linarith [Real.add_one_le_exp (‖ξ‖ ^ 2 / (2 * (k : ℝ) * M ^ 2))]) (by positivity))
      have hrp : (1 + ‖ξ‖ ^ 2) ^ k ≤ C ^ k * Real.exp (‖ξ‖ ^ 2 / (2 * M ^ 2)) :=
        (pow_le_pow_left₀ hpos.le hlin k).trans_eq <| by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; field_simp [hk_pos.ne']
      calc Real.exp (-(‖ξ‖ ^ 2 / (((N + 1 : ℕ) : ℝ) ^ 2))) * (1 + ‖ξ‖ ^ 2) ^ (-β)
          ≤ Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) * (C ^ k * Real.exp (‖ξ‖ ^ 2 / (2 * M ^ 2))) :=
            mul_le_mul (le_of_eq (by congr 2; dsimp only [M]; push_cast; ring))
              (hpow_k.trans hrp) (Real.rpow_nonneg hpos.le _) (Real.exp_pos _).le
        _ = C ^ k * Real.exp (-(1 / (2 * M ^ 2)) * ‖ξ‖ ^ 2) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring_nf
    have hsmooth_eq : (smoothRadialDispersiveOp ψ (N + 1) 0 f
        (0 : EuclideanSpace ℝ (Fin n))).re = ((2 * Real.pi) ^ n)⁻¹ * ∫ ξ, h_real ξ := by
      rw [smoothRadialDispersiveOp_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      congr 1
      have hcongr : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
            Complex.exp (Complex.I * ((⟪(0 : EuclideanSpace ℝ (Fin n)), ξ⟫_ℝ +
              0 * ψ ‖ξ‖ : ℝ) : ℂ)) * f ξ) =ᵐ[volume] fun ξ ↦ (h_real ξ : ℂ) := by
        filter_upwards [hf_ae] with ξ hξ; rw [hξ]; simp [g, h_real]
      rw [integral_congr_ae hcongr, integral_complex_ofReal, Complex.ofReal_re]
    rw [hsmooth_eq]
    have hQ_norm_le : ∀ ξ ∈ Q, ‖ξ‖ ^ 2 ≤ (n : ℝ) * M ^ 2 := fun ξ hξ ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin n, ‖ξ i‖ ^ 2
          ≤ ∑ _ : Fin n, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hi := hξ i; rw [Real.norm_eq_abs, sq_abs]
            exact sq_le_sq' (by linarith [hi.1, hM_pos]) hi.2
        _ = (n : ℝ) * M ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hQ_norm_ge : ∀ ξ ∈ Q, (n : ℝ) * (M / 2) ^ 2 ≤ ‖ξ‖ ^ 2 := fun ξ hξ ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      calc (n : ℝ) * (M / 2) ^ 2
          = ∑ _ : Fin n, (M / 2) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin n, ‖ξ i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hi := hξ i; rw [Real.norm_eq_abs, sq_abs]; nlinarith [hi.1, hM_pos]
    let c₀ : ℝ := Real.exp (-(n : ℝ)) *
      min (((n : ℝ) + 1) ^ (-β)) ((n : ℝ) ^ (-β) / 2 ^ (-2 * β)) * M ^ (-2 * β)
    have hc_le : ∀ ξ ∈ Q, c₀ ≤ h_real ξ := fun ξ hξ ↦ by
      have hexp_ge : Real.exp (-(n : ℝ)) ≤ dispersiveGaussianCutoff (N + 1) ξ := by
        rw [dispersiveGaussianCutoff_apply, Real.exp_le_exp,
          show (((N + 1 : ℕ) : ℝ) ^ 2) = M ^ 2 by dsimp only [M]; push_cast; ring,
          neg_le_neg_iff, div_le_iff₀ (sq_pos_of_pos hM_pos)]
        exact hQ_norm_le ξ hξ
      have hw_ge : min (((n : ℝ) + 1) ^ (-β)) ((n : ℝ) ^ (-β) / 2 ^ (-2 * β)) * M ^ (-2 * β) ≤
          (1 + ‖ξ‖ ^ 2) ^ (-β) := by
        rcases le_or_gt 0 β with hβ0 | hβ0
        · have h1M : (1 : ℝ) ≤ M ^ 2 := by
            have : (1 : ℝ) ≤ M := by dsimp only [M]; linarith [Nat.cast_nonneg (α := ℝ) N]
            nlinarith
          have hpow : (((n : ℝ) + 1) * M ^ 2) ^ (-β) ≤ (1 + ‖ξ‖ ^ 2) ^ (-β) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [hQ_norm_le ξ hξ])
              (neg_nonpos.mpr hβ0)
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast M 2,
            ← Real.rpow_mul hM_pos.le, show ((2 : ℕ) : ℝ) * -β = -2 * β by push_cast; ring] at hpow
          exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
            (Real.rpow_nonneg hM_pos.le _)).trans hpow
        · have hpow : ((n : ℝ) * (M / 2) ^ 2) ^ (-β) ≤ (1 + ‖ξ‖ ^ 2) ^ (-β) :=
            Real.rpow_le_rpow (by positivity) (by linarith [hQ_norm_ge ξ hξ]) (by linarith)
          rw [Real.mul_rpow (by positivity) (by positivity), div_pow,
            Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast M 2,
            ← Real.rpow_mul hM_pos.le, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul zero_le_two,
            show ((2 : ℕ) : ℝ) * -β = -2 * β by push_cast; ring] at hpow
          calc min (((n : ℝ) + 1) ^ (-β)) ((n : ℝ) ^ (-β) / 2 ^ (-2 * β)) * M ^ (-2 * β)
              ≤ ((n : ℝ) ^ (-β) / 2 ^ (-2 * β)) * M ^ (-2 * β) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hM_pos.le _)
            _ = (n : ℝ) ^ (-β) * (M ^ (-2 * β) / 2 ^ (-2 * β)) := by ring
            _ ≤ (1 + ‖ξ‖ ^ 2) ^ (-β) := hpow
      simpa only [c₀, h_real, mul_assoc] using
        mul_le_mul hexp_ge hw_ge (by positivity) (Real.exp_pos _).le
    have hint_ge : c₀ * (M / 2) ^ n ≤ ∫ ξ, h_real ξ := by
      have hset : c₀ * (M / 2) ^ n ≤ ∫ ξ in Q, h_real ξ := by
        have hconst : ∫ _ in Q, c₀ = c₀ * (M / 2) ^ n := by
          rw [setIntegral_const, Measure.real, hQ_vol, ENNReal.toReal_ofReal (by positivity),
            smul_eq_mul, mul_comm]
        rw [← hconst]; exact setIntegral_mono_on
          (integrableOn_const (hs := by rw [hQ_vol]; exact ENNReal.ofReal_ne_top))
          hint_real.integrableOn hQ_meas hc_le
      exact hset.trans (setIntegral_le_integral hint_real (ae_of_all _ fun ξ ↦
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _)))
    have hpow_ge : (2 : ℝ) ^ (-(n : ℝ)) * (N : ℝ) ^ ((n : ℝ) - 2 * β) ≤
        M ^ (-2 * β) * (M / 2) ^ n := by
      have hM_split : M ^ (-2 * β) * (M / 2) ^ n =
          (2 : ℝ) ^ (-(n : ℝ)) * M ^ ((n : ℝ) - 2 * β) := by
        rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast M n, ← Real.rpow_natCast (2 : ℝ) n,
          ← Real.rpow_neg zero_le_two]
        calc M ^ (-2 * β) * (M ^ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ)))
            = (2 : ℝ) ^ (-(n : ℝ)) * (M ^ (n : ℝ) * M ^ (-2 * β)) := by ring
          _ = (2 : ℝ) ^ (-(n : ℝ)) * M ^ ((n : ℝ) - 2 * β) := by
            rw [← Real.rpow_add hM_pos]; ring_nf
      rw [hM_split]; exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hN_pos.le (by dsimp only [M]; linarith) (sub_nonneg.mpr h2β_lt.le))
        (Real.rpow_nonneg zero_le_two _)
    calc K_const * (N : ℝ) ^ ((n : ℝ) - 2 * β)
        = ((2 * Real.pi) ^ n)⁻¹ * (Real.exp (-(n : ℝ)) *
            min (((n : ℝ) + 1) ^ (-β)) ((n : ℝ) ^ (-β) / 2 ^ (-2 * β))) *
            ((2 : ℝ) ^ (-(n : ℝ)) * (N : ℝ) ^ ((n : ℝ) - 2 * β)) := by dsimp only [K_const]; ring
      _ ≤ ((2 * Real.pi) ^ n)⁻¹ * (Real.exp (-(n : ℝ)) *
            min (((n : ℝ) + 1) ^ (-β)) ((n : ℝ) ^ (-β) / 2 ^ (-2 * β))) *
            (M ^ (-2 * β) * (M / 2) ^ n) := mul_le_mul_of_nonneg_left hpow_ge (by positivity)
      _ = ((2 * Real.pi) ^ n)⁻¹ * (c₀ * (M / 2) ^ n) := by dsimp only [c₀]; ring
      _ ≤ ((2 * Real.pi) ^ n)⁻¹ * ∫ ξ, h_real ξ := mul_le_mul_of_nonneg_left hint_ge (by positivity)
  have h_top : Tendsto (fun N : ℕ ↦ K_const * (N : ℝ) ^ ((n : ℝ) - 2 * β)) atTop atTop :=
    ((tendsto_rpow_atTop (sub_pos.mpr h2β_lt)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      hK_pos
  obtain ⟨N, hN1, hN_gt⟩ := ((eventually_ge_atTop 1).and
    (h_top.eventually (eventually_gt_atTop (v.re + 1)))).and
      (h_re_tend.eventually (gt_mem_nhds (by linarith : v.re < v.re + 1))) |>.exists
  linarith [h_re_lb N hN1.1, hN1.2, hN_gt]

end PaperLib.DispersiveDivergence

end
