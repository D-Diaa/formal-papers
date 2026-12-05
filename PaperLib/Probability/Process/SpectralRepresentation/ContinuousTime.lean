module

public import PaperLib.Analysis.Bochner.LevyInversion
public import PaperLib.Analysis.Bochner.MatrixSpectralDensity
public import PaperLib.Probability.Process.SpectralRepresentation.OrthogonallyScattered
public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Bochner.CharFun.Bochner

import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Continuous-Parameter Cramér–Rozanov Spectral Representation and Lévy–Rozanov Inversion

Hilbert-space and harmonic-analytic spectral representation of multivariate continuous-parameter
(`t : ℝ`) wide-sense stationary processes in `L²(Ω, P; ℂ)`, continuous-parameter Lévy–Rozanov
interval inversion, and probability-space base-case and continuity-sharpness witnesses.

## Main declarations (in `PaperLib.ProbabilityTheory`)

* `IsMultiWideSenseStationaryCont`, `stationaryContCorrMatrix`,
  `IsMultiWideSenseStationaryCont.isPosDefKernel_stationaryContCorrMatrix`,
  `IsMultiWideSenseStationaryCont.continuous_toLp`,
  `continuous_stationaryContCorrMatrix_apply`
* `bochnerRealMeasure`, `charFun_bochnerRealMeasure`, `integral_exp_bochnerRealMeasure`,
  `eq_bochnerRealMeasure`, `expCharLp`, `span_expCharLp_closure_eq_top`
* `contSpectralControlMeasure`, `contCramerRozanovMeasure`, `contSpectralDistMatrix`,
  `contCramerRozanovMeasure_stochIntegral_expCharLp_ae`,
  `stationaryContCorrMatrix_eq_integral_contSpectralDistMatrix`,
  `integral_mul_conj_contCramerRozanovMeasure`
* `tendsto_contLevyRozanov_interval_general`, `tendsto_contLevyRozanov_interval`,
  `harmonicOscillatorCont`, `contSpectralControlMeasure_harmonicOscillatorCont`,
  `discontinuousSpikeKernel`,
  `not_exists_isFiniteMeasure_integral_exp_discontinuousSpikeKernel`
-/

public section

open Complex ComplexConjugate Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ENNReal InnerProductSpace intervalIntegral Matrix NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Part 1: Multivariate Continuous-Parameter Wide-Sense Stationary Processes -/

section WideSenseStationaryCont
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A `q`-dimensional continuous-parameter complex process `Y : Fin q → ℝ → Ω → ℂ` is **wide-sense
stationary** under `P` when each variable lies in `L²(P)`, first and second cross-moments are
shift-invariant, and each diagonal autocovariance `τ ↦ ∫ ω, Y k τ ω * conj (Y k 0 ω) ∂P` is
continuous on `ℝ`. -/
def IsMultiWideSenseStationaryCont {q : ℕ} (Y : Fin q → ℝ → Ω → ℂ) (P : Measure Ω) : Prop :=
  (∀ k t, MemLp (Y k t) 2 P) ∧ (∀ k t τ, ∫ ω, Y k (t + τ) ω ∂P = ∫ ω, Y k t ω ∂P) ∧
    (∀ k r t τ, ∫ ω, Y k (τ + t) ω * conj (Y r t ω) ∂P = ∫ ω, Y k τ ω * conj (Y r 0 ω) ∂P) ∧
    (∀ k, Continuous fun τ : ℝ ↦ ∫ ω, Y k τ ω * conj (Y k 0 ω) ∂P)

theorem isMultiWideSenseStationaryCont_def {q : ℕ} (Y : Fin q → ℝ → Ω → ℂ) (P : Measure Ω) :
    IsMultiWideSenseStationaryCont Y P =
      ((∀ k t, MemLp (Y k t) 2 P) ∧ (∀ k t τ, ∫ ω, Y k (t + τ) ω ∂P = ∫ ω, Y k t ω ∂P) ∧
        (∀ k r t τ, ∫ ω, Y k (τ + t) ω * conj (Y r t ω) ∂P = ∫ ω, Y k τ ω * conj (Y r 0 ω) ∂P) ∧
        (∀ k, Continuous fun τ : ℝ ↦ ∫ ω, Y k τ ω * conj (Y k 0 ω) ∂P)) := by rfl

@[grind =] theorem isMultiWideSenseStationaryCont_iff {q : ℕ} {Y : Fin q → ℝ → Ω → ℂ}
    {P : Measure Ω} : IsMultiWideSenseStationaryCont Y P ↔
      (∀ k t, MemLp (Y k t) 2 P) ∧ (∀ k t τ, ∫ ω, Y k (t + τ) ω ∂P = ∫ ω, Y k t ω ∂P) ∧
        (∀ k r t τ, ∫ ω, Y k (τ + t) ω * conj (Y r t ω) ∂P = ∫ ω, Y k τ ω * conj (Y r 0 ω) ∂P) ∧
        (∀ k, Continuous fun τ : ℝ ↦ ∫ ω, Y k τ ω * conj (Y k 0 ω) ∂P) := by exact Iff.rfl

/-- Real-valued `q`-dimensional continuous-parameter wide-sense stationarity predicate. -/
def IsMultiWideSenseStationaryContReal {q : ℕ} (Y : Fin q → ℝ → Ω → ℝ) (P : Measure Ω) : Prop :=
  (∀ k t, MemLp (Y k t) 2 P) ∧ (∀ k t τ, ∫ ω, Y k (t + τ) ω ∂P = ∫ ω, Y k t ω ∂P) ∧
    (∀ k r t τ, ∫ ω, Y k (τ + t) ω * Y r t ω ∂P = ∫ ω, Y k τ ω * Y r 0 ω ∂P) ∧
    (∀ k, Continuous fun τ : ℝ ↦ ∫ ω, Y k τ ω * Y k 0 ω ∂P)

theorem isMultiWideSenseStationaryContReal_def {q : ℕ} (Y : Fin q → ℝ → Ω → ℝ) (P : Measure Ω) :
    IsMultiWideSenseStationaryContReal Y P =
      ((∀ k t, MemLp (Y k t) 2 P) ∧ (∀ k t τ, ∫ ω, Y k (t + τ) ω ∂P = ∫ ω, Y k t ω ∂P) ∧
        (∀ k r t τ, ∫ ω, Y k (τ + t) ω * Y r t ω ∂P = ∫ ω, Y k τ ω * Y r 0 ω ∂P) ∧
        (∀ k, Continuous fun τ : ℝ ↦ ∫ ω, Y k τ ω * Y k 0 ω ∂P)) := by rfl

@[grind =] theorem isMultiWideSenseStationaryContReal_iff {q : ℕ} {Y : Fin q → ℝ → Ω → ℝ}
    {P : Measure Ω} : IsMultiWideSenseStationaryContReal Y P ↔
      (∀ k t, MemLp (Y k t) 2 P) ∧ (∀ k t τ, ∫ ω, Y k (t + τ) ω ∂P = ∫ ω, Y k t ω ∂P) ∧
        (∀ k r t τ, ∫ ω, Y k (τ + t) ω * Y r t ω ∂P = ∫ ω, Y k τ ω * Y r 0 ω ∂P) ∧
        (∀ k, Continuous fun τ : ℝ ↦ ∫ ω, Y k τ ω * Y k 0 ω ∂P) := by exact Iff.rfl

/-- Complexification of a real multivariate continuous-parameter wide-sense stationary process. -/
theorem IsMultiWideSenseStationaryContReal.toComplex {q : ℕ} {Y : Fin q → ℝ → Ω → ℝ}
    {P : Measure Ω} (hY : IsMultiWideSenseStationaryContReal Y P) :
    IsMultiWideSenseStationaryCont (fun k t ω ↦ (Y k t ω : ℂ)) P := by
  rcases hY with ⟨hmem, hmean, hcov, hcont⟩
  refine ⟨fun k t ↦ (hmem k t).continuousLinearMap_comp Complex.ofRealCLM,
    fun k t τ ↦ by rw [integral_complex_ofReal, integral_complex_ofReal, hmean k t τ],
    fun k r t τ ↦ by simp_rw [conj_ofReal, ← ofReal_mul, integral_complex_ofReal, hcov k r t τ],
    fun k ↦ ?_⟩
  simp_rw [conj_ofReal, ← ofReal_mul, integral_complex_ofReal]
  exact Complex.continuous_ofReal.comp (hcont k)

/-- Continuous-lag correlation matrix `stationaryContCorrMatrix Y P τ` with `(k, r)`-entry
`∫ ω, Y k τ ω * conj (Y r 0 ω) ∂P`. -/
noncomputable def stationaryContCorrMatrix {q : ℕ} (Y : Fin q → ℝ → Ω → ℂ) (P : Measure Ω)
    (τ : ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun k r ↦ ∫ ω, Y k τ ω * conj (Y r 0 ω) ∂P

theorem stationaryContCorrMatrix_def {q : ℕ} (Y : Fin q → ℝ → Ω → ℂ) (P : Measure Ω) (τ : ℝ) :
    stationaryContCorrMatrix Y P τ = Matrix.of fun k r ↦ ∫ ω, Y k τ ω * conj (Y r 0 ω) ∂P := by rfl

@[simp, grind =] theorem stationaryContCorrMatrix_apply {q : ℕ} (Y : Fin q → ℝ → Ω → ℂ)
    (P : Measure Ω) (τ : ℝ) (k r : Fin q) :
    stationaryContCorrMatrix Y P τ k r = ∫ ω, Y k τ ω * conj (Y r 0 ω) ∂P := by rfl

namespace IsMultiWideSenseStationaryCont
variable {q : ℕ} {Y : Fin q → ℝ → Ω → ℂ} {P : Measure Ω}

/-- Componentwise `L²(P)` membership of a continuous-parameter wide-sense stationary process. -/
theorem memLp (hY : IsMultiWideSenseStationaryCont Y P) (k : Fin q) (t : ℝ) : MemLp (Y k t) 2 P :=
  hY.1 k t

/-- Shift invariance of the first moment. -/
theorem integral_add (hY : IsMultiWideSenseStationaryCont Y P) (k : Fin q) (t τ : ℝ) :
    ∫ ω, Y k (t + τ) ω ∂P = ∫ ω, Y k t ω ∂P := hY.2.1 k t τ

/-- Shift invariance of the second-order cross-moment. -/
theorem integral_mul_conj_add (hY : IsMultiWideSenseStationaryCont Y P) (k r : Fin q) (t τ : ℝ) :
    ∫ ω, Y k (τ + t) ω * conj (Y r t ω) ∂P = ∫ ω, Y k τ ω * conj (Y r 0 ω) ∂P := hY.2.2.1 k r t τ

/-- Continuity of the diagonal autocovariance function `τ ↦ ∫ ω, Y k τ ω * conj (Y k 0 ω) ∂P`. -/
theorem continuous_diag (hY : IsMultiWideSenseStationaryCont Y P) (k : Fin q) :
    Continuous fun τ : ℝ ↦ ∫ ω, Y k τ ω * conj (Y k 0 ω) ∂P := hY.2.2.2 k

/-- Integrability of `ω ↦ Y k t ω * conj (Y r s ω)` for any two components and times. -/
theorem integrable_mul_conj (hY : IsMultiWideSenseStationaryCont Y P) (k r : Fin q) (t s : ℝ) :
    Integrable (fun ω ↦ Y k t ω * conj (Y r s ω)) P := by
  refine (L2.integrable_inner (𝕜 := ℂ) ((hY.memLp r s).toLp (Y r s))
    ((hY.memLp k t).toLp (Y k t))).congr ?_
  filter_upwards [MemLp.coeFn_toLp (hY.memLp k t), MemLp.coeFn_toLp (hY.memLp r s)] with ω hk hr
  simp [hk, hr]

/-- Lag-difference cross-correlation identity `∫ Y_k(t) conj(Y_r(s)) = B_{kr}(t - s)`. -/
theorem integral_mul_conj_eq_stationaryContCorrMatrix (hY : IsMultiWideSenseStationaryCont Y P)
    (k r : Fin q) (t s : ℝ) :
    (∫ ω, Y k t ω * conj (Y r s ω) ∂P) = stationaryContCorrMatrix Y P (t - s) k r := by
  conv_lhs => rw [show t = (t - s) + s by ring]
  exact hY.integral_mul_conj_add k r s (t - s)

/-- `L²(P)` inner-product representation `⟪(Y r s).toLp, (Y k t).toLp⟫_ℂ = B_{kr}(t - s)`. -/
theorem inner_toLp (hY : IsMultiWideSenseStationaryCont Y P) (k r : Fin q) (s t : ℝ) :
    ⟪(hY.memLp r s).toLp (Y r s), (hY.memLp k t).toLp (Y k t)⟫_ℂ =
      stationaryContCorrMatrix Y P (t - s) k r := by
  rw [L2.inner_def, ← hY.integral_mul_conj_eq_stationaryContCorrMatrix k r t s]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (hY.memLp r s), MemLp.coeFn_toLp (hY.memLp k t)] with ω hs ht
  simp [hs, ht]

/-- **Positive definiteness of the continuous-parameter correlation matrix kernel.** -/
theorem isPosDefKernel_stationaryContCorrMatrix (hY : IsMultiWideSenseStationaryCont Y P) :
    Matrix.IsPosDefKernel (stationaryContCorrMatrix Y P) := by
  rw [Matrix.isPosDefKernel_iff]; intro m a s
  let Z : Fin q → Fin m → Lp ℂ 2 P := fun k j ↦ (hY.memLp k (s j)).toLp (Y k (s j))
  have hcov : ∀ k r j l, stationaryContCorrMatrix Y P (s j - s l) k r = ⟪Z r l, Z k j⟫_ℂ :=
    fun k r j l ↦ (hY.inner_toLp k r (s l) (s j)).symm
  rw [show (∑ k, ∑ r, ∑ j, ∑ l,
        a k j * conj (a r l) * stationaryContCorrMatrix Y P (s j - s l) k r) =
      ⟪∑ r, ∑ l, a r l • Z r l, ∑ k, ∑ j, a k j • Z k j⟫_ℂ by
    simp_rw [hcov]; rw [sum_inner]; simp_rw [inner_sum]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [inner_smul_right, sum_inner, inner_smul_left, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact Complex.nonneg_iff.mpr
    ⟨inner_self_nonneg (𝕜 := ℂ), by simpa using (inner_self_im (𝕜 := ℂ) _).symm⟩

/-- Squared `L²(P)` increment formula for `Z_k(t) - Z_k(s)`. -/
theorem norm_sub_toLp_sq (hY : IsMultiWideSenseStationaryCont Y P) (k : Fin q) (t s : ℝ) :
    ‖(hY.memLp k t).toLp (Y k t) - (hY.memLp k s).toLp (Y k s)‖ ^ 2 =
      2 * (stationaryContCorrMatrix Y P 0 k k).re -
        2 * (stationaryContCorrMatrix Y P (t - s) k k).re := by
  let Zt := (hY.memLp k t).toLp (Y k t); let Zs := (hY.memLp k s).toLp (Y k s)
  rw [norm_sub_sq (𝕜 := ℂ)]
  have h0 : ∀ u : ℝ, ‖(hY.memLp k u).toLp (Y k u)‖ ^ 2 = (stationaryContCorrMatrix Y P 0 k k).re :=
    fun u ↦ by rw [norm_sq_eq_re_inner (𝕜 := ℂ), hY.inner_toLp k k u u, sub_self,
      RCLike.re_to_complex]
  have hcross : RCLike.re ⟪Zt, Zs⟫_ℂ = (stationaryContCorrMatrix Y P (t - s) k k).re := by
    rw [RCLike.re_to_complex, (inner_conj_symm Zt Zs).symm, Complex.conj_re, hY.inner_toLp k k s t]
  linarith [h0 t, h0 s]

/-- **Mean-square (`Lp ℂ 2 P`) continuity** of `t ↦ (hY.memLp k t).toLp (Y k t)`. -/
theorem continuous_toLp (hY : IsMultiWideSenseStationaryCont Y P) (k : Fin q) :
    Continuous fun t : ℝ ↦ (hY.memLp k t).toLp (Y k t) := by
  rw [continuous_iff_continuousAt]; intro s; rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hg : Continuous fun t : ℝ ↦ Real.sqrt (2 * (stationaryContCorrMatrix Y P 0 k k).re -
      2 * (stationaryContCorrMatrix Y P (t - s) k k).re) :=
    Real.continuous_sqrt.comp <| continuous_const.sub <|
      continuous_const.mul ((Complex.continuous_re.comp (hY.continuous_diag k)).comp
        (continuous_id.sub continuous_const))
  have hlim := (hg.continuousAt (x := s)).tendsto
  rw [show Real.sqrt (2 * (stationaryContCorrMatrix Y P 0 k k).re -
    2 * (stationaryContCorrMatrix Y P (s - s) k k).re) = 0 by simp] at hlim
  exact hlim.congr fun t ↦ by rw [← hY.norm_sub_toLp_sq k t s, Real.sqrt_sq (norm_nonneg _)]

end IsMultiWideSenseStationaryCont

/-- **Continuity of all entries of `stationaryContCorrMatrix`** on `ℝ`. -/
theorem continuous_stationaryContCorrMatrix_apply {q : ℕ} {Y : Fin q → ℝ → Ω → ℂ} {P : Measure Ω}
    (hY : IsMultiWideSenseStationaryCont Y P) (k r : Fin q) :
    Continuous fun τ : ℝ ↦ stationaryContCorrMatrix Y P τ k r := by
  rw [show (fun τ : ℝ ↦ stationaryContCorrMatrix Y P τ k r) =
      fun τ : ℝ ↦ ⟪(hY.memLp r 0).toLp (Y r 0), (hY.memLp k τ).toLp (Y k τ)⟫_ℂ by
    ext τ; rw [hY.inner_toLp k r 0 τ, sub_zero]]
  exact continuous_const.inner (hY.continuous_toLp k)

end WideSenseStationaryCont

/-! ### Part 2: Bochner Representing Measure on `ℝ` and Exponential `L²(μ)` Density -/

section BochnerReal
private theorem norm_exp_I_mul_real (lam t : ℝ) :
    ‖Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))‖ = 1 := by
  rw [show Complex.I * (lam : ℂ) * (t : ℂ) = (((lam * t : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- The **Bochner representing measure** on `ℝ` (`φ τ = ∫ lam, exp(i lam τ) dμ(lam)`), rescaled
from `TauCeti.bochnerMeasure φ` via `(-2π) • ·`. -/
noncomputable def bochnerRealMeasure (φ : ℝ → ℂ) : Measure ℝ :=
  (TauCeti.bochnerMeasure φ).map ((-2 * Real.pi) • ·)

theorem bochnerRealMeasure_def (φ : ℝ → ℂ) :
    bochnerRealMeasure φ = (TauCeti.bochnerMeasure φ).map ((-2 * Real.pi) • ·) := by rfl

/-- `bochnerRealMeasure φ` is a finite Borel measure on `ℝ`. -/
instance isFiniteMeasure_bochnerRealMeasure (φ : ℝ → ℂ) :
    IsFiniteMeasure (bochnerRealMeasure φ) := by rw [bochnerRealMeasure_def]; infer_instance

/-- **Characteristic function of `bochnerRealMeasure`**: `charFun (bochnerRealMeasure φ) = φ`. -/
theorem charFun_bochnerRealMeasure {φ : ℝ → ℂ} (hcont : Continuous φ)
    (hpd : TauCeti.IsPositiveDefiniteSub φ) : charFun (bochnerRealMeasure φ) = φ :=
  TauCeti.charFun_map_neg_two_pi_smul_bochnerMeasure hcont hpd

/-- **Bochner integral representation on `ℝ`** for continuous positive-definite `φ : ℝ → ℂ`. -/
theorem integral_exp_bochnerRealMeasure {φ : ℝ → ℂ} (hcont : Continuous φ)
    (hpd : TauCeti.IsPositiveDefiniteSub φ) (τ : ℝ) :
    (∫ lam : ℝ, Complex.exp (Complex.I * (lam : ℂ) * (τ : ℂ)) ∂bochnerRealMeasure φ) = φ τ := by
  have hcf := congrFun (charFun_bochnerRealMeasure hcont hpd) τ; rw [charFun_apply_real] at hcf
  exact (integral_congr_ae (Eventually.of_forall fun _ ↦ congrArg Complex.exp (by ring))).trans hcf

/-- **Uniqueness of `bochnerRealMeasure`** via `Measure.ext_of_charFun`. -/
theorem eq_bochnerRealMeasure {φ : ℝ → ℂ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hrep : ∀ τ : ℝ, φ τ = ∫ lam : ℝ, Complex.exp (Complex.I * (lam : ℂ) * (τ : ℂ)) ∂μ) :
    μ = bochnerRealMeasure φ := by
  have hcf_μ : charFun μ = φ := by
    ext τ; rw [charFun_apply_real, hrep τ]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ congrArg Complex.exp (by ring))
  exact Measure.ext_of_charFun (hcf_μ.trans (charFun_bochnerRealMeasure
    (hcf_μ ▸ TauCeti.continuous_charFun_of_opensMeasurableSpace)
    (hcf_μ ▸ TauCeti.isPositiveDefiniteSub_charFun)).symm)

/-- The exponential character `lam ↦ exp(i lam t)` at `t : ℝ` as an element of `Lp ℂ 2 μ`. -/
noncomputable def expCharLp (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) : Lp ℂ 2 μ :=
  (MemLp.of_bound (by fun_prop : Continuous fun lam : ℝ ↦
      Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))).aestronglyMeasurable 1
    (Eventually.of_forall fun lam ↦ by
      rw [show Complex.I * (lam : ℂ) * (t : ℂ) = (((lam * t : ℝ) : ℂ) * Complex.I) by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I])).toLp
    (fun lam : ℝ ↦ Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)))

/-- Definitional unfolding of `expCharLp`. -/
theorem expCharLp_def (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    expCharLp μ t =
      (MemLp.of_bound (by fun_prop : Continuous fun lam : ℝ ↦
          Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))).aestronglyMeasurable 1
        (Eventually.of_forall fun lam ↦ by
          rw [show Complex.I * (lam : ℂ) * (t : ℂ) = (((lam * t : ℝ) : ℂ) * Complex.I) by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I])).toLp
        (fun lam : ℝ ↦ Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) := by rfl

/-- Almost-everywhere evaluation of `expCharLp`. -/
theorem coeFn_expCharLp (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    (expCharLp μ t : ℝ → ℂ) =ᵐ[μ] fun lam : ℝ ↦ Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) :=
  MemLp.coeFn_toLp _

private theorem ae_eq_zero_of_forall_integral_exp_mul_real_eq_zero {μ : Measure ℝ}
    {h : ℝ → ℝ} (hh : Integrable h μ)
    (hfourier : ∀ t : ℝ,
      ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) * (h x : ℂ) ∂μ = 0) :
    h =ᵐ[μ] 0 := by
  let hp : ℝ → ℝ := fun x ↦ max (h x) 0; let hm : ℝ → ℝ := fun x ↦ max (-h x) 0
  have hhp : Integrable hp μ := hh.pos_part; have hhm : Integrable hm μ := hh.neg.pos_part
  have hhp_nn : ∀ x, 0 ≤ hp x := fun _ ↦ le_max_right _ _
  have hhm_nn : ∀ x, 0 ≤ hm x := fun _ ↦ le_max_right _ _
  have hdec : ∀ x, h x = hp x - hm x := fun x ↦ by
    dsimp only [hp, hm]; rcases le_total 0 (h x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
  have hfin : ∀ {u : ℝ → ℝ}, Integrable u μ → (∀ x, 0 ≤ u x) →
      IsFiniteMeasure (μ.withDensity (ENNReal.ofReal ∘ u)) := fun {u} hu hunn ↦
    isFiniteMeasure_withDensity <| by
      change (∫⁻ x, ENNReal.ofReal (u x) ∂μ) ≠ ∞
      rw [← ofReal_integral_eq_lintegral_ofReal hu (Eventually.of_forall hunn)]
      exact ENNReal.ofReal_ne_top
  let _ := hfin hhp hhp_nn; let _ := hfin hhm hhm_nn
  have hcf : ∀ {u : ℝ → ℝ}, Integrable u μ → (∀ x, 0 ≤ u x) → ∀ t : ℝ,
      charFun (μ.withDensity (ENNReal.ofReal ∘ u)) t =
        ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) * (u x : ℂ) ∂μ :=
    fun {u} hu hunn t ↦ by
      rw [charFun_apply_real, integral_withDensity_eq_integral_toReal_smul₀
        (ENNReal.measurable_ofReal.comp_aemeasurable hu.1.aemeasurable)
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only [Function.comp_apply]
        rw [ENNReal.toReal_ofReal (hunn x), Complex.real_smul, mul_comm])
  have hexp : ∀ t x : ℝ, ‖Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)‖ ≤ 1 := fun _ _ ↦ by
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hmeas : μ.withDensity (ENNReal.ofReal ∘ hp) = μ.withDensity (ENNReal.ofReal ∘ hm) :=
    Measure.ext_of_charFun <| funext fun t ↦ by
      rw [hcf hhp hhp_nn t, hcf hhm hhm_nn t]
      have hip : Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) * (hp x : ℂ))
          μ := (hhp.ofReal).bdd_mul (by fun_prop) (Eventually.of_forall (hexp t))
      have him : Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) * (hm x : ℂ))
          μ := (hhm.ofReal).bdd_mul (by fun_prop) (Eventually.of_forall (hexp t))
      refine sub_eq_zero.mp ?_; rw [← integral_sub hip him, ← hfourier t]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [hdec x, Complex.ofReal_sub, mul_sub])
  have hset : ∀ {u : ℝ → ℝ}, Integrable u μ → (∀ x, 0 ≤ u x) →
      ∀ {s : Set ℝ}, MeasurableSet s →
      (∫ x in s, u x ∂μ) = (μ.withDensity (ENNReal.ofReal ∘ u)).real s :=
    fun {u} hu hunn {s} hs ↦ by
      rw [withDensity_real_apply_eq_integral
        (ENNReal.measurable_ofReal.comp_aemeasurable hu.1.aemeasurable).restrict
        (Eventually.of_forall fun _ _ ↦ ENNReal.ofReal_lt_top) hs.nullMeasurableSet]
      exact setIntegral_congr_fun hs fun x _ ↦ (ENNReal.toReal_ofReal (hunn x)).symm
  refine hh.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ ?_
  rw [show (∫ x in s, h x ∂μ) = (∫ x in s, hp x ∂μ) - ∫ x in s, hm x ∂μ by
    rw [← integral_sub hhp.integrableOn hhm.integrableOn]
    exact setIntegral_congr_fun hs fun x _ ↦ hdec x,
    hset hhp hhp_nn hs, hset hhm hhm_nn hs, hmeas, sub_self]

/-- **Exponential character density in `Lp ℂ 2 μ`.** For **every** finite Borel measure `μ` on `ℝ`,
the `ℂ`-linear span of `{expCharLp μ t : t ∈ ℝ}` is dense in `Lp ℂ 2 μ`. -/
theorem span_expCharLp_closure_eq_top (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (Submodule.span ℂ (Set.range (expCharLp μ))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]; intro g hg
  have horth : ∀ s : ℝ, ⟪expCharLp μ s, g⟫_ℂ = 0 := fun s ↦
    inner_eq_zero_symm.mp <| (Submodule.mem_orthogonal' _ g).mp hg (expCharLp μ s)
      (Submodule.subset_span ⟨s, rfl⟩)
  have hg_int : Integrable (⇑g) μ := (Lp.memLp g).integrable one_le_two
  have hfour_g : ∀ t : ℝ, ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) * g x ∂μ = 0 := by
    intro t; have h0 := horth (-t); rw [L2.inner_def] at h0; rw [← h0]
    refine integral_congr_ae ?_; filter_upwards [coeFn_expCharLp μ (-t)] with x hx
    change Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) * g x = ⟪(expCharLp μ (-t)) x, g x⟫_ℂ
    rw [RCLike.inner_apply, hx, ← Complex.exp_conj, mul_comm (g x)]
    exact congrArg (· * g x) (congrArg Complex.exp (by simp [conj_ofReal]; ring))
  have hfour_conj : ∀ t : ℝ,
      ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) * conj (g x) ∂μ = 0 := by
    intro t; have h0 := congrArg conj (hfour_g (-t)); rw [map_zero, ← integral_conj] at h0
    rw [← h0]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) * conj (g x) =
      conj (Complex.exp (((-t : ℝ) : ℂ) * (x : ℂ) * Complex.I) * g x)
    rw [map_mul, ← Complex.exp_conj]
    exact congrArg (· * conj (g x)) (congrArg Complex.exp (by simp [conj_ofReal]))
  have hexp_bdd : ∀ t x : ℝ, ‖Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)‖ ≤ 1 := fun _ _ ↦ by
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hint_g : ∀ t : ℝ,
      Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) * g x) μ :=
    fun t ↦ hg_int.bdd_mul (by fun_prop) (Eventually.of_forall (hexp_bdd t))
  have hint_c : ∀ t : ℝ,
      Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) * conj (g x)) μ :=
    fun t ↦ (Complex.conjCLE.toContinuousLinearMap.integrable_comp hg_int).bdd_mul (by fun_prop)
      (Eventually.of_forall (hexp_bdd t))
  have hre : (fun x : ℝ ↦ (g x).re) =ᵐ[μ] 0 :=
    ae_eq_zero_of_forall_integral_exp_mul_real_eq_zero (Complex.reCLM.integrable_comp hg_int)
      fun t ↦ by
        rw [show (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) * ((g x).re : ℂ)) =
            fun x : ℝ ↦ (2 : ℂ)⁻¹ * (Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) * g x +
              Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) * conj (g x)) by
          ext x; rw [Complex.re_eq_add_conj]; ring,
          integral_const_mul, integral_add (hint_g t) (hint_c t), hfour_g t, hfour_conj t,
          add_zero, mul_zero]
  have him : (fun x : ℝ ↦ (g x).im) =ᵐ[μ] 0 :=
    ae_eq_zero_of_forall_integral_exp_mul_real_eq_zero (Complex.imCLM.integrable_comp hg_int)
      fun t ↦ by
        rw [show (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) * ((g x).im : ℂ)) =
            fun x : ℝ ↦ (2 * Complex.I)⁻¹ * (Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) * g x -
              Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) * conj (g x)) by
          ext x; rw [Complex.im_eq_sub_conj]
          field_simp [mul_ne_zero two_ne_zero Complex.I_ne_zero],
          integral_const_mul, integral_sub (hint_g t) (hint_c t), hfour_g t, hfour_conj t,
          sub_zero, mul_zero]
  ext1; filter_upwards [hre, him, Lp.coeFn_zero ℂ 2 μ] with x hre him hz
  rw [hz, Pi.zero_apply]; exact Complex.ext hre him
end BochnerReal

/-! ### Part 3: Continuous-Parameter Cramér–Rozanov Spectral Representation -/

section CramerRozanovCont
variable {q : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Y : Fin q → ℝ → Ω → ℂ} {P : Measure Ω}

/-- Diagonal Bochner spectral control measure `μ_k` on `ℝ` of component `k : Fin q` of `Y`. -/
noncomputable def contSpectralControlMeasure (hY : IsMultiWideSenseStationaryCont Y P)
    (k : Fin q) : Measure ℝ :=
  bochnerRealMeasure fun τ ↦ ⟪(hY.memLp k 0).toLp (Y k 0), (hY.memLp k τ).toLp (Y k τ)⟫_ℂ

theorem contSpectralControlMeasure_def (hY : IsMultiWideSenseStationaryCont Y P) (k : Fin q) :
    contSpectralControlMeasure hY k = bochnerRealMeasure
      fun τ ↦ ⟪(hY.memLp k 0).toLp (Y k 0), (hY.memLp k τ).toLp (Y k τ)⟫_ℂ := by rfl

/-- `contSpectralControlMeasure hY k` equals `bochnerRealMeasure` of `τ ↦ B_{kk}(τ)`. -/
theorem contSpectralControlMeasure_eq_bochnerRealMeasure
    (hY : IsMultiWideSenseStationaryCont Y P) (k : Fin q) :
    contSpectralControlMeasure hY k =
      bochnerRealMeasure fun τ ↦ stationaryContCorrMatrix Y P τ k k := by
  rw [contSpectralControlMeasure_def]; congr 1; ext τ; rw [hY.inner_toLp k k 0 τ, sub_zero]

/-- `contSpectralControlMeasure hY k` is a finite Borel measure on `ℝ`. -/
instance isFiniteMeasure_contSpectralControlMeasure (hY : IsMultiWideSenseStationaryCont Y P)
    (k : Fin q) : IsFiniteMeasure (contSpectralControlMeasure hY k) := by
  rw [contSpectralControlMeasure_def]; infer_instance

private theorem inner_expCharLp (μ : Measure ℝ) [IsFiniteMeasure μ] (s t : ℝ) :
    ⟪expCharLp μ s, expCharLp μ t⟫_ℂ =
      ∫ lam : ℝ, Complex.exp (Complex.I * (lam : ℂ) * ((t - s : ℝ) : ℂ)) ∂μ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_expCharLp μ s, coeFn_expCharLp μ t] with lam hs ht
  rw [hs, ht, RCLike.inner_apply, ← Complex.exp_conj, ← Complex.exp_add]
  exact congrArg Complex.exp (by simp [conj_ofReal]; ring)

/-- Isometric Gram identity between `(Y k t).toLp` in `L²(P)` and `expCharLp`. -/
theorem inner_stationaryCont_eq_inner_expCharLp
    (hY : IsMultiWideSenseStationaryCont Y P) (k : Fin q) (t s : ℝ) :
    ⟪(hY.memLp k t).toLp (Y k t), (hY.memLp k s).toLp (Y k s)⟫_ℂ =
      ⟪expCharLp (contSpectralControlMeasure hY k) t,
        expCharLp (contSpectralControlMeasure hY k) s⟫_ℂ := by
  rw [hY.inner_toLp k k t s, inner_expCharLp, contSpectralControlMeasure_eq_bochnerRealMeasure,
    integral_exp_bochnerRealMeasure (continuous_stationaryContCorrMatrix_apply hY k k)
      (hY.isPosDefKernel_stationaryContCorrMatrix.isPositiveDefiniteSub_diag k) (s - t)]

/-- **Continuous-parameter Cramér–Rozanov random spectral measure** `Φ_k` on `ℝ`, constructed via
Kolmogorov's isometric extension on `expCharLp`. -/
noncomputable def contCramerRozanovMeasure (hY : IsMultiWideSenseStationaryCont Y P)
    (k : Fin q) : OrthogonallyScatteredMeasure ℝ (contSpectralControlMeasure hY k) P :=
  OrthogonallyScatteredMeasure.ofSpanDense
    (span_expCharLp_closure_eq_top (contSpectralControlMeasure hY k))
    (inner_stationaryCont_eq_inner_expCharLp hY k)

theorem contCramerRozanovMeasure_def (hY : IsMultiWideSenseStationaryCont Y P) (k : Fin q) :
    contCramerRozanovMeasure hY k = OrthogonallyScatteredMeasure.ofSpanDense
      (span_expCharLp_closure_eq_top (contSpectralControlMeasure hY k))
      (inner_stationaryCont_eq_inner_expCharLp hY k) := by rfl

@[simp] theorem contCramerRozanovMeasure_stochIntegral_expCharLp_eq
    (hY : IsMultiWideSenseStationaryCont Y P) (k : Fin q) (t : ℝ) :
    (contCramerRozanovMeasure hY k).stochIntegral
      (expCharLp (contSpectralControlMeasure hY k) t) = (hY.memLp k t).toLp (Y k t) := by
  rw [contCramerRozanovMeasure_def, OrthogonallyScatteredMeasure.ofSpanDense_stochIntegral_apply]

/-- **Continuous-parameter Cramér–Rozanov harmonic spectral representation** (`P`-a.e.). -/
theorem contCramerRozanovMeasure_stochIntegral_expCharLp_ae
    (hY : IsMultiWideSenseStationaryCont Y P) (k : Fin q) (t : ℝ) :
    ∀ᵐ ω ∂P, (contCramerRozanovMeasure hY k).stochIntegral
      (expCharLp (contSpectralControlMeasure hY k) t) ω = Y k t ω := by
  rw [contCramerRozanovMeasure_stochIntegral_expCharLp_eq]; exact MemLp.coeFn_toLp (hY.memLp k t)

/-- Autocovariance in `L²(P)` of the scalar linear combination `Y k + c • Y r` at lag `τ : ℝ`. -/
noncomputable def contLinearCombAutocorr (hY : IsMultiWideSenseStationaryCont Y P)
    (k r : Fin q) (c : ℂ) (τ : ℝ) : ℂ :=
  ⟪(hY.memLp k 0).toLp (Y k 0) + c • (hY.memLp r 0).toLp (Y r 0),
    (hY.memLp k τ).toLp (Y k τ) + c • (hY.memLp r τ).toLp (Y r τ)⟫_ℂ

theorem contLinearCombAutocorr_def (hY : IsMultiWideSenseStationaryCont Y P)
    (k r : Fin q) (c : ℂ) (τ : ℝ) :
    contLinearCombAutocorr hY k r c τ =
      ⟪(hY.memLp k 0).toLp (Y k 0) + c • (hY.memLp r 0).toLp (Y r 0),
        (hY.memLp k τ).toLp (Y k τ) + c • (hY.memLp r τ).toLp (Y r τ)⟫_ℂ := by rfl

private theorem contLinearCombAutocorr_eq_formula (hY : IsMultiWideSenseStationaryCont Y P)
    (k r : Fin q) (c : ℂ) (τ : ℝ) :
    contLinearCombAutocorr hY k r c τ =
      stationaryContCorrMatrix Y P τ k k + conj c * stationaryContCorrMatrix Y P τ k r +
        c * stationaryContCorrMatrix Y P τ r k +
        (c * conj c) * stationaryContCorrMatrix Y P τ r r := by
  rw [contLinearCombAutocorr_def, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    hY.inner_toLp k k 0 τ, hY.inner_toLp r k 0 τ, hY.inner_toLp k r 0 τ, hY.inner_toLp r r 0 τ,
    sub_zero]; ring

private theorem continuous_contLinearCombAutocorr (hY : IsMultiWideSenseStationaryCont Y P)
    (k r : Fin q) (c : ℂ) : Continuous (contLinearCombAutocorr hY k r c) := by
  rw [funext (contLinearCombAutocorr_def hY k r c)]
  exact continuous_const.inner ((hY.continuous_toLp k).add ((hY.continuous_toLp r).const_smul c))

private theorem inner_contLinearComb_toLp_eq (hY : IsMultiWideSenseStationaryCont Y P)
    (k r : Fin q) (c : ℂ) (t s : ℝ) :
    ⟪(hY.memLp k s).toLp (Y k s) + c • (hY.memLp r s).toLp (Y r s),
      (hY.memLp k t).toLp (Y k t) + c • (hY.memLp r t).toLp (Y r t)⟫_ℂ =
        contLinearCombAutocorr hY k r c (t - s) := by
  rw [contLinearCombAutocorr_eq_formula, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    hY.inner_toLp k k s t, hY.inner_toLp r k s t, hY.inner_toLp k r s t, hY.inner_toLp r r s t]
  ring

private theorem isPositiveDefiniteSub_contLinearCombAutocorr
    (hY : IsMultiWideSenseStationaryCont Y P) (k r : Fin q) (c : ℂ) :
    TauCeti.IsPositiveDefiniteSub (contLinearCombAutocorr hY k r c) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]; intro m a s
  let Z : Fin m → Lp ℂ 2 P :=
    fun j ↦ (hY.memLp k (s j)).toLp (Y k (s j)) + c • (hY.memLp r (s j)).toLp (Y r (s j))
  rw [show (∑ j, ∑ l, a j * conj (a l) * contLinearCombAutocorr hY k r c (s j - s l)) =
      ⟪∑ l, a l • Z l, ∑ j, a j • Z j⟫_ℂ by
    rw [sum_inner, Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [inner_sum, inner_smul_left, inner_smul_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [Z]; rw [inner_contLinearComb_toLp_eq hY k r c (s j) (s l)]; ring]
  exact Complex.nonneg_iff.mpr
    ⟨inner_self_nonneg (𝕜 := ℂ), by simpa using (inner_self_im (𝕜 := ℂ) _).symm⟩

/-- **Cross-spectral distribution matrix (`contSpectralDistMatrix`)** on `ℝ`, combining the four
polarized Bochner measures of `Y k + c • Y r` (`c ∈ {1, -1, I, -I}`). -/
noncomputable def contSpectralDistMatrix (hY : IsMultiWideSenseStationaryCont Y P)
    (k r : Fin q) : VectorMeasure ℝ ℂ :=
  polarizedComplexMeasure (bochnerRealMeasure (contLinearCombAutocorr hY k r 1))
    (bochnerRealMeasure (contLinearCombAutocorr hY k r (-1)))
    (bochnerRealMeasure (contLinearCombAutocorr hY k r Complex.I))
    (bochnerRealMeasure (contLinearCombAutocorr hY k r (-Complex.I)))

theorem contSpectralDistMatrix_def (hY : IsMultiWideSenseStationaryCont Y P) (k r : Fin q) :
    contSpectralDistMatrix hY k r =
      polarizedComplexMeasure (bochnerRealMeasure (contLinearCombAutocorr hY k r 1))
        (bochnerRealMeasure (contLinearCombAutocorr hY k r (-1)))
        (bochnerRealMeasure (contLinearCombAutocorr hY k r Complex.I))
        (bochnerRealMeasure (contLinearCombAutocorr hY k r (-Complex.I))) := by rfl

/-- The total variation of `contSpectralDistMatrix hY k r` is a finite measure on `ℝ`. -/
instance isFiniteMeasure_variation_contSpectralDistMatrix
    (hY : IsMultiWideSenseStationaryCont Y P) (k r : Fin q) :
    IsFiniteMeasure (contSpectralDistMatrix hY k r).variation := by
  rw [contSpectralDistMatrix_def]; infer_instance

private theorem polarization_stationaryContCorrMatrix (hY : IsMultiWideSenseStationaryCont Y P)
    (k r : Fin q) (τ : ℝ) :
    4⁻¹ * (contLinearCombAutocorr hY k r 1 τ - contLinearCombAutocorr hY k r (-1) τ +
      Complex.I * contLinearCombAutocorr hY k r Complex.I τ -
      Complex.I * contLinearCombAutocorr hY k r (-Complex.I) τ) =
        stationaryContCorrMatrix Y P τ k r := by
  simp only [contLinearCombAutocorr_eq_formula, map_one, map_neg, conj_I, mul_neg, neg_mul, neg_neg]
  linear_combination
    (2⁻¹ * (stationaryContCorrMatrix Y P τ r k - stationaryContCorrMatrix Y P τ k r)) *
      Complex.I_mul_I

private theorem polarized_integral_exp_eq_stationaryContCorrMatrix
    (hY : IsMultiWideSenseStationaryCont Y P) (k r : Fin q) (τ : ℝ) :
    let J := fun c ↦ ∫ lam : ℝ, Complex.exp (Complex.I * (lam : ℂ) * (τ : ℂ))
      ∂bochnerRealMeasure (contLinearCombAutocorr hY k r c)
    4⁻¹ * (J 1 - J (-1) + Complex.I * J Complex.I - Complex.I * J (-Complex.I)) =
      stationaryContCorrMatrix Y P τ k r := by
  have hi := fun c ↦ integral_exp_bochnerRealMeasure (continuous_contLinearCombAutocorr hY k r c)
    (isPositiveDefiniteSub_contLinearCombAutocorr hY k r c) τ
  dsimp only
  rw [hi 1, hi (-1), hi Complex.I, hi (-Complex.I), polarization_stationaryContCorrMatrix hY k r τ]

/-- **Continuous-parameter correlation integral representation** via `contSpectralDistMatrix`. -/
theorem stationaryContCorrMatrix_eq_integral_contSpectralDistMatrix
    (hY : IsMultiWideSenseStationaryCont Y P) (k r : Fin q) (τ : ℝ) :
    stationaryContCorrMatrix Y P τ k r =
      ∫ᵛ lam, Complex.exp (Complex.I * (lam : ℂ) * (τ : ℂ))
        ∂[ContinuousLinearMap.mul ℝ ℂ; contSpectralDistMatrix hY k r] := by
  rw [contSpectralDistMatrix_def,
    integral_polarizedComplexMeasure _ _ _ _ (by fun_prop)
      ⟨1, fun lam ↦ (norm_exp_I_mul_real lam τ).le⟩]
  exact (polarized_integral_exp_eq_stationaryContCorrMatrix hY k r τ).symm

private noncomputable def lpMonoCLM {μ ν : Measure ℝ} (hle : μ ≤ ν) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).mono_measure hle).toLp f
      map_add' := fun f g ↦ by
        ext1; exact (MemLp.coeFn_toLp _).trans <|
          ((Measure.absolutelyContinuous_of_le hle).ae_eq (Lp.coeFn_add f g)).trans
            ((Lp.coeFn_add _ _).trans ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _))).symm
      map_smul' := fun c f ↦ by
        ext1; exact (MemLp.coeFn_toLp _).trans <|
          ((Measure.absolutelyContinuous_of_le hle).ae_eq (Lp.coeFn_smul c f)).trans
            ((Lp.coeFn_smul c _).trans ((MemLp.coeFn_toLp _).const_smul c)).symm }
    1 fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure (⇑f) hle)

private theorem lpMonoCLM_toLp {μ ν : Measure ℝ} (hle : μ ≤ ν) {g : ℝ → ℂ}
    (hgν : MemLp g 2 ν) (hgμ : MemLp g 2 μ) : lpMonoCLM hle (hgν.toLp g) = hgμ.toLp g := by
  ext1; exact (MemLp.coeFn_toLp ((Lp.memLp (hgν.toLp g)).mono_measure hle)).trans
    (((Measure.absolutelyContinuous_of_le hle).ae_eq (MemLp.coeFn_toLp hgν)).trans
      (MemLp.coeFn_toLp hgμ).symm)

private theorem norm_sum_smul_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : Finset ℝ) (w : ℝ → ℂ) (Z : ℝ → E) :
    ‖∑ t ∈ S, w t • Z t‖ ^ 2 = (∑ s ∈ S, ∑ t ∈ S, conj (w s) * w t * ⟪Z s, Z t⟫_ℂ).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]; congr 1; rw [sum_inner]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [inner_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [inner_smul_left, inner_smul_right, mul_assoc]

/-- **Domination of linear-combination Bochner measures** for `‖c‖ ≤ 1`. -/
theorem bochnerRealMeasure_contLinearCombAutocorr_le
    (hY : IsMultiWideSenseStationaryCont Y P) (k r : Fin q) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    bochnerRealMeasure (contLinearCombAutocorr hY k r c) ≤
      (2 : ℝ≥0) • (contSpectralControlMeasure hY k + contSpectralControlMeasure hY r) := by
  let σc := bochnerRealMeasure (contLinearCombAutocorr hY k r c)
  let σk := contSpectralControlMeasure hY k; let σr := contSpectralControlMeasure hY r
  let σ : Measure ℝ := (2 : ℝ≥0) • (σk + σr); let ν : Measure ℝ := σc + σ
  have hle_c : σc ≤ ν := Measure.le_add_right le_rfl
  have hle_σ : σ ≤ ν := Measure.le_add_left le_rfl
  let Rc := lpMonoCLM hle_c; let Rσ := lpMonoCLM hle_σ
  have hspan_le : ∀ f ∈ Submodule.span ℂ (Set.range (expCharLp ν)), ‖Rc f‖ ^ 2 ≤ ‖Rσ f‖ ^ 2 := by
    intro f hf; rw [← Finsupp.range_linearCombination, LinearMap.mem_range] at hf
    rcases hf with ⟨w, rfl⟩; let S := w.support
    have hlin : ∀ {μ : Measure ℝ} [IsFiniteMeasure μ] (hle : μ ≤ ν),
        lpMonoCLM hle (Finsupp.linearCombination ℂ (expCharLp ν) w) =
          ∑ t ∈ S, w t • expCharLp μ t := fun hle ↦ by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by
        rw [map_smul]; exact congrArg _ (lpMonoCLM_toLp hle _ _)
    let Zk : ℝ → Lp ℂ 2 P := fun t ↦ (hY.memLp k t).toLp (Y k t)
    let Zr : ℝ → Lp ℂ 2 P := fun t ↦ (hY.memLp r t).toLp (Y r t)
    have hLHS : ‖∑ t ∈ S, w t • expCharLp σc t‖ ^ 2 =
        ‖∑ t ∈ S, w t • (Zk t + c • Zr t)‖ ^ 2 := by
      rw [norm_sum_smul_sq S w (expCharLp σc), norm_sum_smul_sq S w]; congr 1
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      rw [inner_expCharLp σc s t,
        show σc = bochnerRealMeasure (contLinearCombAutocorr hY k r c) from rfl,
        integral_exp_bochnerRealMeasure (continuous_contLinearCombAutocorr hY k r c)
          (isPositiveDefiniteSub_contLinearCombAutocorr hY k r c) (t - s),
        inner_contLinearComb_toLp_eq hY k r c t s]
    have hRHS : ‖∑ t ∈ S, w t • expCharLp σ t‖ ^ 2 =
        2 * (‖∑ t ∈ S, w t • Zk t‖ ^ 2 + ‖∑ t ∈ S, w t • Zr t‖ ^ 2) := by
      rw [norm_sum_smul_sq S w (expCharLp σ), norm_sum_smul_sq S w Zk, norm_sum_smul_sq S w Zr]
      have hint : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (τ : ℝ),
          Integrable (fun lam : ℝ ↦ Complex.exp (Complex.I * (lam : ℂ) * (τ : ℂ))) μ :=
        fun μ _ τ ↦ Integrable.of_bound (by fun_prop) 1
          (Eventually.of_forall fun lam ↦ (norm_exp_I_mul_real lam τ).le)
      have hdiag : ∀ j s t, ∫ lam : ℝ, Complex.exp (Complex.I * (lam : ℂ) * ((t - s : ℝ) : ℂ))
          ∂contSpectralControlMeasure hY j = ⟪(hY.memLp j s).toLp (Y j s),
            (hY.memLp j t).toLp (Y j t)⟫_ℂ := fun j s t ↦ by
        rw [contSpectralControlMeasure_eq_bochnerRealMeasure hY j,
          integral_exp_bochnerRealMeasure (continuous_stationaryContCorrMatrix_apply hY j j)
            (hY.isPosDefKernel_stationaryContCorrMatrix.isPositiveDefiniteSub_diag j) (t - s),
          ← hY.inner_toLp j j s t]
      have hterm : ∀ s t : ℝ, ⟪expCharLp σ s, expCharLp σ t⟫_ℂ =
          (2 : ℂ) * (⟪Zk s, Zk t⟫_ℂ + ⟪Zr s, Zr t⟫_ℂ) := fun s t ↦ by
        rw [inner_expCharLp σ s t, show σ = (2 : ℝ≥0) • (σk + σr) from rfl,
          integral_smul_nnreal_measure, integral_add_measure (hint σk (t - s)) (hint σr (t - s)),
          NNReal.smul_def, Complex.real_smul, NNReal.coe_ofNat, Complex.ofReal_ofNat,
          hdiag k s t, hdiag r s t]
      rw [show (∑ s ∈ S, ∑ t ∈ S, conj (w s) * w t * ⟪expCharLp σ s, expCharLp σ t⟫_ℂ) =
          (2 : ℂ) * ((∑ s ∈ S, ∑ t ∈ S, conj (w s) * w t * ⟪Zk s, Zk t⟫_ℂ) +
            (∑ s ∈ S, ∑ t ∈ S, conj (w s) * w t * ⟪Zr s, Zr t⟫_ℂ)) by
        simp_rw [hterm, mul_left_comm _ (2 : ℂ), ← Finset.mul_sum, mul_add, Finset.sum_add_distrib]
        ring]; simp
    dsimp only [Rc, Rσ]; rw [hlin hle_c, hlin hle_σ, hLHS, hRHS]
    let Ak : Lp ℂ 2 P := ∑ t ∈ S, w t • Zk t; let Ar : Lp ℂ 2 P := ∑ t ∈ S, w t • Zr t
    rw [show (∑ t ∈ S, w t • (Zk t + c • Zr t)) = Ak + c • Ar by
      simp only [Ak, Ar, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
      exact congrArg (Ak + ·) (Finset.sum_congr rfl fun t _ ↦ smul_comm (w t) c (Zr t))]
    have htri : ‖Ak + c • Ar‖ ≤ ‖Ak‖ + ‖Ar‖ := (norm_add_le Ak (c • Ar)).trans <| by
      rw [norm_smul]; gcongr; exact mul_le_of_le_one_left (norm_nonneg _) hc
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
      (by nlinarith [sq_nonneg (‖Ak‖ - ‖Ar‖)])
  have hall_le : ∀ f : Lp ℂ 2 ν, ‖Rc f‖ ^ 2 ≤ ‖Rσ f‖ ^ 2 := fun f ↦ by
    have htop : f ∈ (Submodule.span ℂ (Set.range (expCharLp ν))).topologicalClosure := by
      rw [span_expCharLp_closure_eq_top ν]; trivial
    have hfcl : f ∈ closure (Submodule.span ℂ (Set.range (expCharLp ν)) : Set (Lp ℂ 2 ν)) := by
      rwa [← Submodule.topologicalClosure_coe]
    exact closure_minimal (fun y hy ↦ hspan_le y hy)
      (isClosed_le (Rc.continuous.norm.pow 2) (Rσ.continuous.norm.pow 2)) hfcl
  refine Measure.le_iff.mpr fun A hA ↦ ?_
  let indν := indicatorConstLp 2 hA (measure_ne_top ν A) (1 : ℂ)
  have hsq : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
      ‖indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ)‖ ^ 2 = μ.real A := fun μ _ ↦ by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_indicatorConstLp_one_indicatorConstLp_one hA hA
      (measure_ne_top μ A) (measure_ne_top μ A), Set.inter_self, RCLike.ofReal_re, measureReal_def]
  have hineq := hall_le indν
  rw [show Rc indν = indicatorConstLp 2 hA (measure_ne_top σc A) (1 : ℂ) by
      dsimp only [Rc, indν]; rw [indicatorConstLp, indicatorConstLp]
      exact lpMonoCLM_toLp hle_c _ _,
    show Rσ indν = indicatorConstLp 2 hA (measure_ne_top σ A) (1 : ℂ) by
      dsimp only [Rσ, indν]; rw [indicatorConstLp, indicatorConstLp]
      exact lpMonoCLM_toLp hle_σ _ _,
    hsq σc, hsq σ] at hineq
  rw [← ofReal_measureReal (measure_ne_top σc A), ← ofReal_measureReal (measure_ne_top σ A)]
  exact ENNReal.ofReal_le_ofReal hineq

/-- **Cross-orthogonality and cross-spectral expectation**:
`∫ ω, (Φ_k(Δ₁)) ω * conj ((Φ_r(Δ₂)) ω) ∂P = contSpectralDistMatrix hY k r (Δ₁ ∩ Δ₂)`. -/
theorem integral_mul_conj_contCramerRozanovMeasure
    (hY : IsMultiWideSenseStationaryCont Y P) (k r : Fin q) {Δ₁ Δ₂ : Set ℝ}
    (hΔ₁ : MeasurableSet Δ₁) (hΔ₂ : MeasurableSet Δ₂) :
    (∫ ω, ((contCramerRozanovMeasure hY k).toVectorMeasure Δ₁) ω *
      conj (((contCramerRozanovMeasure hY r).toVectorMeasure Δ₂) ω) ∂P) =
        contSpectralDistMatrix hY k r (Δ₁ ∩ Δ₂) := by
  let μk := contSpectralControlMeasure hY k; let μr := contSpectralControlMeasure hY r
  let e : ℝ → ℝ → ℂ := fun t lam ↦ Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))
  have he_mem : ∀ t : ℝ, MemLp (e t) 2 (μk + μr) := fun t ↦
    MemLp.of_bound (by dsimp [e]; fun_prop) 1 <|
      Eventually.of_forall fun lam ↦ (norm_exp_I_mul_real lam t).le
  have he_dense :
      (Submodule.span ℂ (Set.range fun t : ℝ ↦ (he_mem t).toLp (e t))).topologicalClosure = ⊤ := by
    rw [show (fun t : ℝ ↦ (he_mem t).toLp (e t)) = expCharLp (μk + μr) by
      ext1 t; ext1; exact (MemLp.coeFn_toLp _).trans (coeFn_expCharLp _ t).symm]
    exact span_expCharLp_closure_eq_top (μk + μr)
  have hb := fun c (hc : ‖c‖ ≤ 1) ↦ bochnerRealMeasure_contLinearCombAutocorr_le hY k r hc
  rw [contSpectralDistMatrix_def]
  refine OrthogonallyScatteredMeasure.integral_mul_conj_toVectorMeasure_eq_polarized
    (contCramerRozanovMeasure hY k) (contCramerRozanovMeasure hY r)
    (hb 1 (by simp)) (hb (-1) (by simp)) (hb Complex.I (by simp)) (hb (-Complex.I) (by simp))
    he_mem he_dense (fun t s ↦ ?_) hΔ₁ hΔ₂
  have hfk : ((he_mem t).mono_measure (Measure.le_add_right le_rfl)).toLp (e t) =
      expCharLp μk t := by ext1; exact (MemLp.coeFn_toLp _).trans (coeFn_expCharLp μk t).symm
  have hfr : ((he_mem s).mono_measure (Measure.le_add_left le_rfl)).toLp (e s) =
      expCharLp μr s := by ext1; exact (MemLp.coeFn_toLp _).trans (coeFn_expCharLp μr s).symm
  rw [hfk, hfr, contCramerRozanovMeasure_stochIntegral_expCharLp_eq,
    contCramerRozanovMeasure_stochIntegral_expCharLp_eq]
  have hLHS : (∫ ω, ((hY.memLp k t).toLp (Y k t)) ω *
      conj (((hY.memLp r s).toLp (Y r s)) ω) ∂P) = stationaryContCorrMatrix Y P (t - s) k r := by
    rw [← hY.integral_mul_conj_eq_stationaryContCorrMatrix k r t s]; refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (hY.memLp k t), MemLp.coeFn_toLp (hY.memLp r s)] with ω ht hs
    simp [ht, hs]
  rw [hLHS, show (fun lam : ℝ ↦ e t lam * conj (e s lam)) =
      fun lam : ℝ ↦ Complex.exp (Complex.I * (lam : ℂ) * ((t - s : ℝ) : ℂ)) by
    ext lam; dsimp only [e]; rw [← Complex.exp_conj, ← Complex.exp_add]
    exact congrArg Complex.exp (by simp [conj_ofReal]; ring)]
  exact (polarized_integral_exp_eq_stationaryContCorrMatrix hY k r (t - s)).symm

/-- Disjoint Borel frequency sets have orthogonal Cramér–Rozanov spectral increments. -/
theorem integral_mul_conj_contCramerRozanovMeasure_of_disjoint
    (hY : IsMultiWideSenseStationaryCont Y P) (k r : Fin q) {Δ₁ Δ₂ : Set ℝ}
    (hΔ₁ : MeasurableSet Δ₁) (hΔ₂ : MeasurableSet Δ₂) (hdisj : Disjoint Δ₁ Δ₂) :
    (∫ ω, ((contCramerRozanovMeasure hY k).toVectorMeasure Δ₁) ω *
      conj (((contCramerRozanovMeasure hY r).toVectorMeasure Δ₂) ω) ∂P) = 0 := by
  rw [integral_mul_conj_contCramerRozanovMeasure hY k r hΔ₁ hΔ₂, hdisj.inter_eq,
    VectorMeasure.empty]

@[simp] theorem integral_mul_conj_contCramerRozanovMeasure_self
    (hY : IsMultiWideSenseStationaryCont Y P) (k r : Fin q) {Δ : Set ℝ} (hΔ : MeasurableSet Δ) :
    (∫ ω, ((contCramerRozanovMeasure hY k).toVectorMeasure Δ) ω *
      conj (((contCramerRozanovMeasure hY r).toVectorMeasure Δ) ω) ∂P) =
        contSpectralDistMatrix hY k r Δ := by
  rw [integral_mul_conj_contCramerRozanovMeasure hY k r hΔ hΔ, Set.inter_self]

@[simp] theorem contSpectralDistMatrix_diag_apply
    (hY : IsMultiWideSenseStationaryCont Y P) (k : Fin q) {Δ : Set ℝ} (hΔ : MeasurableSet Δ) :
    contSpectralDistMatrix hY k k Δ = ((contSpectralControlMeasure hY k).real Δ : ℂ) := by
  rw [← integral_mul_conj_contCramerRozanovMeasure_self hY k k hΔ,
    OrthogonallyScatteredMeasure.integral_mul_conj_toVectorMeasure_self _ hΔ]

end CramerRozanovCont

/-! ### Part 4: Continuous-Parameter Lévy–Rozanov Interval Inversion -/

section ContLevyRozanovInversion

private theorem levyFreqMultiplier_eq_contKernel_ae (lam₁ lam₂ : ℝ) :
    ∀ᵐ τ : ℝ ∂volume, ((Complex.exp (-Complex.I * (lam₂ : ℂ) * (τ : ℂ)) -
        Complex.exp (-Complex.I * (lam₁ : ℂ) * (τ : ℂ))) / (-Complex.I * (τ : ℂ))) =
      levyFreqMultiplier lam₁ lam₂ τ := by
  filter_upwards [volume.ae_ne (0 : ℝ)] with τ hτ
  rw [levyFreqMultiplier_of_ne_zero lam₁ lam₂ hτ,
    show -((τ : ℂ) * (lam₁ : ℂ) * Complex.I) = -Complex.I * (lam₁ : ℂ) * (τ : ℂ) by ring,
    show -((τ : ℂ) * (lam₂ : ℂ) * Complex.I) = -Complex.I * (lam₂ : ℂ) * (τ : ℂ) by ring]
  field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hτ]; ring

/-- **General continuous-parameter Lévy–Rozanov interval inversion formula** (including endpoint
atoms) for `lam₁ < lam₂` as `a → ∞`. -/
theorem tendsto_contLevyRozanov_interval_general {q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Y : Fin q → ℝ → Ω → ℂ} {P : Measure Ω} (hY : IsMultiWideSenseStationaryCont Y P)
    (k r : Fin q) {lam₁ lam₂ : ℝ} (hlam : lam₁ < lam₂) :
    Tendsto (fun a : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ τ in -a..a,
        ((Complex.exp (-Complex.I * (lam₂ : ℂ) * (τ : ℂ)) -
            Complex.exp (-Complex.I * (lam₁ : ℂ) * (τ : ℂ))) / (-Complex.I * (τ : ℂ))) *
          stationaryContCorrMatrix Y P τ k r)
      atTop (𝓝 (contSpectralDistMatrix hY k r (Set.Ioo lam₁ lam₂) +
        2⁻¹ * contSpectralDistMatrix hY k r {lam₁} +
        2⁻¹ * contSpectralDistMatrix hY k r {lam₂})) := by
  let ν : ℂ → Measure ℝ := fun c ↦ bochnerRealMeasure (contLinearCombAutocorr hY k r c)
  have hcf : ∀ c : ℂ, charFun (ν c) = contLinearCombAutocorr hY k r c := fun c ↦
    charFun_bochnerRealMeasure (continuous_contLinearCombAutocorr hY k r c)
      (isPositiveDefiniteSub_contLinearCombAutocorr hY k r c)
  have hident : ∀ a : ℝ, (2 * Real.pi : ℂ)⁻¹ * ∫ τ in -a..a,
        ((Complex.exp (-Complex.I * (lam₂ : ℂ) * (τ : ℂ)) -
            Complex.exp (-Complex.I * (lam₁ : ℂ) * (τ : ℂ))) / (-Complex.I * (τ : ℂ))) *
          stationaryContCorrMatrix Y P τ k r =
      (4 : ℂ)⁻¹ * (levyInversionIntegral (ν 1) lam₁ lam₂ a -
        levyInversionIntegral (ν (-1)) lam₁ lam₂ a +
        Complex.I * levyInversionIntegral (ν Complex.I) lam₁ lam₂ a -
        Complex.I * levyInversionIntegral (ν (-Complex.I)) lam₁ lam₂ a) := fun a ↦ by
    have hae : ∀ᵐ τ : ℝ ∂volume, τ ∈ Set.uIoc (-a) a →
        ((Complex.exp (-Complex.I * (lam₂ : ℂ) * (τ : ℂ)) -
            Complex.exp (-Complex.I * (lam₁ : ℂ) * (τ : ℂ))) / (-Complex.I * (τ : ℂ))) *
          stationaryContCorrMatrix Y P τ k r =
        levyFreqMultiplier lam₁ lam₂ τ * stationaryContCorrMatrix Y P τ k r := by
      filter_upwards [levyFreqMultiplier_eq_contKernel_ae lam₁ lam₂] with τ hτ _; rw [hτ]
    rw [intervalIntegral.integral_congr_ae hae]
    let g := fun c τ ↦ levyFreqMultiplier lam₁ lam₂ τ * charFun (ν c) τ
    simp_rw [show ∀ τ : ℝ, levyFreqMultiplier lam₁ lam₂ τ * stationaryContCorrMatrix Y P τ k r =
        (4 : ℂ)⁻¹ * ((g 1 τ - g (-1) τ) + (Complex.I * g Complex.I τ -
          Complex.I * g (-Complex.I) τ)) from fun τ ↦ by
      dsimp only [g]; rw [hcf 1, hcf (-1), hcf Complex.I, hcf (-Complex.I),
        ← polarization_stationaryContCorrMatrix hY k r τ]; ring]
    have hi : ∀ c : ℂ, IntervalIntegrable (g c) volume (-a) a := fun _ ↦
      ((continuous_levyFreqMultiplier lam₁ lam₂).mul
        TauCeti.continuous_charFun_of_opensMeasurableSpace).intervalIntegrable (-a) a
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hi 1).sub (hi (-1)))
        (((hi Complex.I).const_mul _).sub ((hi (-Complex.I)).const_mul _)),
      intervalIntegral.integral_sub (hi 1) (hi (-1)),
      intervalIntegral.integral_sub ((hi Complex.I).const_mul _) ((hi (-Complex.I)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [g, levyInversionIntegral_def, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  simp_rw [hident]
  let L : ℂ → ℂ := fun c ↦
    (((ν c).real (Set.Ioo lam₁ lam₂) + 2⁻¹ * (ν c).real {lam₁} + 2⁻¹ * (ν c).real {lam₂} : ℝ) : ℂ)
  have hlim : ∀ c : ℂ, Tendsto (levyInversionIntegral (ν c) lam₁ lam₂) atTop (𝓝 (L c)) :=
    fun c ↦ tendsto_levyInversionIntegral_atTop (ν c) hlam
  have hcomb := ((((hlim 1).sub (hlim (-1))).add ((hlim Complex.I).const_mul Complex.I)).sub
    ((hlim (-Complex.I)).const_mul Complex.I)).const_mul (4 : ℂ)⁻¹
  rwa [show (4 : ℂ)⁻¹ * (L 1 - L (-1) + Complex.I * L Complex.I - Complex.I * L (-Complex.I)) =
      contSpectralDistMatrix hY k r (Set.Ioo lam₁ lam₂) +
        2⁻¹ * contSpectralDistMatrix hY k r {lam₁} + 2⁻¹ * contSpectralDistMatrix hY k r {lam₂} by
    rw [contSpectralDistMatrix_def,
      polarizedComplexMeasure_apply_of_measurableSet _ _ _ _ measurableSet_Ioo,
      polarizedComplexMeasure_apply_of_measurableSet _ _ _ _ (measurableSet_singleton lam₁),
      polarizedComplexMeasure_apply_of_measurableSet _ _ _ _ (measurableSet_singleton lam₂)]
    dsimp only [L, ν]; push_cast; ring] at hcomb

/-- **Continuous-parameter Lévy–Rozanov interval inversion at continuity points**
(`contSpectralDistMatrix hY k r {lam₁} = 0`, `contSpectralDistMatrix hY k r {lam₂} = 0`). -/
theorem tendsto_contLevyRozanov_interval {q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Y : Fin q → ℝ → Ω → ℂ} {P : Measure Ω} (hY : IsMultiWideSenseStationaryCont Y P)
    (k r : Fin q) {lam₁ lam₂ : ℝ} (hlam : lam₁ < lam₂)
    (hlam₁ : contSpectralDistMatrix hY k r {lam₁} = 0)
    (hlam₂ : contSpectralDistMatrix hY k r {lam₂} = 0) :
    Tendsto (fun a : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ τ in -a..a,
        ((Complex.exp (-Complex.I * (lam₂ : ℂ) * (τ : ℂ)) -
            Complex.exp (-Complex.I * (lam₁ : ℂ) * (τ : ℂ))) / (-Complex.I * (τ : ℂ))) *
          stationaryContCorrMatrix Y P τ k r)
      atTop (𝓝 (contSpectralDistMatrix hY k r (Set.Ioo lam₁ lam₂))) := by
  simpa [hlam₁, hlam₂] using tendsto_contLevyRozanov_interval_general hY k r hlam

end ContLevyRozanovInversion

/-! ### Part 5: Harmonic Oscillator Base-Case and Continuity-Sharpness Witnesses -/

section Witnesses

/-- Concrete `1`-dimensional continuous-parameter harmonic oscillator at frequency `lam₀ : ℝ` on
`(AddCircle (2π), haarAddCircle)` (`Y 0 t ω = exp(i * lam₀ * t) * fourier 1 ω`). -/
noncomputable def harmonicOscillatorCont (lam₀ : ℝ) : Fin 1 → ℝ → AddCircle (2 * Real.pi) → ℂ :=
  fun _ t ω ↦ Complex.exp (Complex.I * (lam₀ : ℂ) * (t : ℂ)) * @fourier (2 * Real.pi) 1 ω

theorem harmonicOscillatorCont_def (lam₀ : ℝ) (k : Fin 1) (t : ℝ) (ω : AddCircle (2 * Real.pi)) :
    harmonicOscillatorCont lam₀ k t ω =
      Complex.exp (Complex.I * (lam₀ : ℂ) * (t : ℂ)) * @fourier (2 * Real.pi) 1 ω := by rfl

@[simp] theorem integral_harmonicOscillatorCont (lam₀ : ℝ) (k : Fin 1) (t : ℝ) :
    (∫ ω, harmonicOscillatorCont lam₀ k t ω
      ∂@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) = 0 := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have h0 := orthonormal_iff_ite.mp (@orthonormal_fourier (2 * Real.pi) _) 0 1
  rw [ContinuousMap.inner_toLp (@AddCircle.haarAddCircle (2 * Real.pi) _) (fourier 0)
    (fourier 1)] at h0
  simp_rw [harmonicOscillatorCont_def]; rw [integral_const_mul,
    show (∫ ω, @fourier (2 * Real.pi) 1 ω ∂@AddCircle.haarAddCircle (2 * Real.pi) _) = 0 by
      simpa [fourier_zero] using h0, mul_zero]

/-- Cross-correlation of `harmonicOscillatorCont lam₀` equals `exp(i * lam₀ * (t - s))`. -/
theorem integral_mul_conj_harmonicOscillatorCont (lam₀ : ℝ) (k r : Fin 1) (t s : ℝ) :
    (∫ ω, harmonicOscillatorCont lam₀ k t ω * conj (harmonicOscillatorCont lam₀ r s ω)
      ∂@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) =
        Complex.exp (Complex.I * (lam₀ : ℂ) * ((t - s : ℝ) : ℂ)) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have horth := orthonormal_iff_ite.mp (@orthonormal_fourier (2 * Real.pi) _) 1 1
  rw [ContinuousMap.inner_toLp (@AddCircle.haarAddCircle (2 * Real.pi) _) (fourier 1)
    (fourier 1)] at horth
  have hexp : Complex.exp (Complex.I * (lam₀ : ℂ) * (t : ℂ)) *
      Complex.exp (conj (Complex.I * (lam₀ : ℂ) * (s : ℂ))) =
      Complex.exp (Complex.I * (lam₀ : ℂ) * ((t - s : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; exact congrArg Complex.exp (by simp [conj_ofReal]; ring)
  rw [show (fun ω ↦ harmonicOscillatorCont lam₀ k t ω * conj (harmonicOscillatorCont lam₀ r s ω)) =
      fun ω ↦ Complex.exp (Complex.I * (lam₀ : ℂ) * ((t - s : ℝ) : ℂ)) *
        (@fourier (2 * Real.pi) 1 ω * conj (@fourier (2 * Real.pi) 1 ω)) by
    ext ω; rw [harmonicOscillatorCont_def, harmonicOscillatorCont_def, map_mul, ← Complex.exp_conj,
      mul_mul_mul_comm, hexp],
    integral_const_mul, show (∫ ω, @fourier (2 * Real.pi) 1 ω *
      conj (@fourier (2 * Real.pi) 1 ω) ∂@AddCircle.haarAddCircle (2 * Real.pi) _) = 1 by
      simpa [mul_comm] using horth, mul_one]

/-- `harmonicOscillatorCont lam₀` satisfies `IsMultiWideSenseStationaryCont`. -/
theorem isMultiWideSenseStationaryCont_harmonicOscillatorCont (lam₀ : ℝ) :
    IsMultiWideSenseStationaryCont (harmonicOscillatorCont lam₀)
      (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  refine ⟨fun k t ↦ MemLp.of_bound
      (continuous_const.mul (@fourier (2 * Real.pi) 1).continuous).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [harmonicOscillatorCont_def, norm_mul, norm_exp_I_mul_real, fourier_apply,
          Circle.norm_coe, mul_one]),
    fun k t τ ↦ by simp,
    fun k r t τ ↦ by rw [integral_mul_conj_harmonicOscillatorCont,
      integral_mul_conj_harmonicOscillatorCont]; simp [add_sub_cancel_right],
    fun k ↦ by simp_rw [integral_mul_conj_harmonicOscillatorCont, sub_zero]; fun_prop⟩

/-- Correlation matrix of `harmonicOscillatorCont lam₀` at lag `τ : ℝ` is `exp(i * lam₀ * τ)`. -/
theorem stationaryContCorrMatrix_harmonicOscillatorCont (lam₀ τ : ℝ) (k r : Fin 1) :
    stationaryContCorrMatrix (harmonicOscillatorCont lam₀)
      (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) τ k r =
        Complex.exp (Complex.I * (lam₀ : ℂ) * (τ : ℂ)) := by
  rw [stationaryContCorrMatrix_apply, integral_mul_conj_harmonicOscillatorCont, sub_zero]

/-- **Pure-point Dirac spectral measure of the continuous-time harmonic oscillator.** -/
theorem contSpectralControlMeasure_harmonicOscillatorCont (lam₀ : ℝ) :
    contSpectralControlMeasure (isMultiWideSenseStationaryCont_harmonicOscillatorCont lam₀) 0 =
      Measure.dirac lam₀ := by
  symm; rw [contSpectralControlMeasure_eq_bochnerRealMeasure]
  exact eq_bochnerRealMeasure fun τ ↦ by
    rw [stationaryContCorrMatrix_harmonicOscillatorCont, integral_dirac]

/-- The discontinuous Kronecker spike kernel `τ ↦ if τ = 0 then 1 else 0` on `ℝ`. -/
noncomputable def discontinuousSpikeKernel (τ : ℝ) : ℂ := if τ = 0 then 1 else 0

theorem discontinuousSpikeKernel_def (τ : ℝ) :
    discontinuousSpikeKernel τ = if τ = 0 then 1 else 0 := by rfl

@[simp, grind =] theorem discontinuousSpikeKernel_zero : discontinuousSpikeKernel 0 = 1 := by
  simp [discontinuousSpikeKernel_def]

/-- `discontinuousSpikeKernel τ = 0` for `τ ≠ 0`. -/
theorem discontinuousSpikeKernel_of_ne_zero {τ : ℝ} (hτ : τ ≠ 0) :
    discontinuousSpikeKernel τ = 0 := by simp [discontinuousSpikeKernel_def, hτ]

/-- `discontinuousSpikeKernel` is positive definite on `ℝ` (`TauCeti.IsPositiveDefiniteSub`). -/
theorem isPositiveDefiniteSub_discontinuousSpikeKernel :
    TauCeti.IsPositiveDefiniteSub discontinuousSpikeKernel := by
  classical
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]; intro n c v
  let A : Finset (Fin n) := Finset.univ
  have hinner : ∀ i : Fin n, (∑ j ∈ A, c i * conj (c j) * discontinuousSpikeKernel (v i - v j)) =
      ∑ j ∈ A.filter (fun j ↦ v j = v i), c i * conj (c j) := fun i ↦ by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [discontinuousSpikeKernel_def]; by_cases hv : v j = v i <;> simp [hv, sub_eq_zero, Ne.symm]
  have hfib : (∑ i ∈ A, ∑ j ∈ A, c i * conj (c j) * discontinuousSpikeKernel (v i - v j)) =
      ∑ x ∈ A.image v, (((‖∑ i ∈ A.filter (fun i ↦ v i = x), c i‖ ^ 2 : ℝ) : ℂ)) := by
    simp_rw [hinner]; rw [← Finset.sum_fiberwise_of_maps_to
      (fun i _ ↦ Finset.mem_image_of_mem v (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [Finset.mul_sum, (Finset.mem_filter.mp hi).2]
  change 0 ≤ ∑ i ∈ A, ∑ j ∈ A, c i * conj (c j) * discontinuousSpikeKernel (v i - v j)
  rw [hfib, ← Complex.ofReal_sum]; exact Complex.nonneg_iff.mpr
    ⟨by rw [Complex.ofReal_re]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
      (Complex.ofReal_im _).symm⟩

/-- `discontinuousSpikeKernel` is discontinuous at `0`. -/
theorem not_continuous_discontinuousSpikeKernel : ¬ Continuous discontinuousSpikeKernel := by
  intro hcont
  have hlim1 := (hcont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  rw [discontinuousSpikeKernel_zero] at hlim1
  have hlim0 : Tendsto (fun n : ℕ ↦ discontinuousSpikeKernel (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simp_rw [show ∀ n : ℕ, discontinuousSpikeKernel (1 / ((n : ℝ) + 1)) = 0 from fun _ ↦
      discontinuousSpikeKernel_of_ne_zero (one_div_ne_zero (by positivity))]
    exact tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique hlim1 hlim0)

/-- **Sharpness of autocovariance continuity**: `discontinuousSpikeKernel` is positive definite yet
admits **no** finite Borel measure `μ` on `ℝ` representing `τ ↦ ∫ lam, exp(i lam τ) ∂μ`. -/
theorem not_exists_isFiniteMeasure_integral_exp_discontinuousSpikeKernel :
    ¬ ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      ∀ τ : ℝ, discontinuousSpikeKernel τ =
        ∫ lam : ℝ, Complex.exp (Complex.I * (lam : ℂ) * (τ : ℂ)) ∂μ := by
  rintro ⟨μ, hfin, hrep⟩; let _ : IsFiniteMeasure μ := hfin
  have hcf : discontinuousSpikeKernel = charFun μ := by
    ext τ; rw [hrep τ, charFun_apply_real]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ congrArg Complex.exp (by ring))
  exact not_continuous_discontinuousSpikeKernel
    (hcf.symm ▸ TauCeti.continuous_charFun_of_opensMeasurableSpace)

end Witnesses
end PaperLib.ProbabilityTheory
