module

public import PaperLib.Probability.RandomWalk.PositiveMatrixWalk.Transfer

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Asymptotic Variance, Strict Positivity, and Transpose Invariance

Proves normalized second-moment convergence $n^{-1} \mathbb{E}[S_n(x, 0)^2] \to \sigma^2(\nu, M)$,
strict positivity $\sigma(\nu, M) > 0$ under the uniform expansion hypothesis (H5), and transpose
invariance $\sigma^2(\nu, M^\top) = \sigma^2(\nu, M)$ unconditionally under standard Lean axioms.

## Main results

- `PaperLib.ProbabilityTheory.posMatrixWalk_secondMoment_convergence`: square-integrability of
  $S_n(x, 0)$ and normalized second-moment convergence $n^{-1} \mathbb{E}[S_n(x, 0)^2] \to
  \sigma^2(\nu, M)$ under (H1), (H3), and (H4).
- `PaperLib.ProbabilityTheory.posMatrixWalkStdDev_pos_of_expansion`: strict positivity
  $0 < \sigma(\nu, M)$ under (H1), (H3), (H4), and (H5).
- `PaperLib.ProbabilityTheory.posMatrixWalkVariance_transpose`,
  `PaperLib.ProbabilityTheory.posMatrixWalkStdDev_transpose`: transpose invariance of the
  asymptotic variance $\sigma^2(\nu, M^\top) = \sigma^2(\nu, M)$ and standard deviation
  $\sigma(\nu, M^\top) = \sigma(\nu, M)$ under (H1), (H3), and (H4).

## Implementation notes

Using the Neumann-series solution $\theta$ to Poisson's equation $\theta - P\theta = g$ from
`PaperLib.Probability.RandomWalk.PositiveMatrixWalk.Transfer`, the cocycle decomposes as a
martingale difference plus coboundary:
$S_n(x, 0) + \theta(X_n) - \theta(x) = \sum_{k=0}^{n-1} D(X_k, e_k)$.
Martingale $L^2$-orthogonality gives $\mathbb{E}[M_n^2] = \sum_{k=0}^{n-1} (P^k \psi)(x)$ with
$\psi(x) = \mathbb{E}[D(x, Y)^2]$, and geometric contraction of $P^k \psi$ yields
$n^{-1} \mathbb{E}[S_n(x, 0)^2] \to \sigma^2(\nu, M)$.
Strict positivity $\sigma(\nu, M) > 0$ follows via the continuous resolvent-like potential
$G(x) = \sum_{k=0}^\infty 2^{-k} (P^{k+1} \psi)(x)$ on the compact simplex $\Delta_{p-1}$:
if $\sigma^2(\nu, M) = 0$, a minimizer $x_0 \in \Delta_{p-1}$ has $G(x_0) = 0$, yielding an
orbit along the expansion set (H5) on which $\theta$ decreases by at least $\delta$ per step,
contradicting boundedness of $\theta$.

## References

- Y. Guivarc'h and É. Le Page, *Spectral gap properties for linear random walks and Pareto's
  asymptotics for affine stochastic recursions*,
  Ann. Inst. Henri Poincaré Probab. Stat. **52** (2016), 503–574,
  DOI: `10.1214/15-aihp668`.
- C. Pham, *Conditioned limit theorems for products of positive random matrices*,
  ALEA Lat. Am. J. Probab. Math. Stat. **15** (2018), 67–100,
  DOI: `10.30757/alea.v15-04`.
- P. Bougerol and J. Lacroix, *Products of Random Matrices with Applications to Schrödinger
  Operators*, Progress in Probability and Statistics **8**, Birkhäuser, Boston (1985),
  DOI: `10.1007/978-1-4684-9172-2`.

## Tags

random matrices, martingale variance, Poisson equation, strict positivity, transpose invariance
-/

public section

open Matrix Convexity MeasureTheory Filter Set
open scoped Topology

namespace PaperLib.ProbabilityTheory

section MartingaleVariance

variable {p : ℕ} [NeZero p] {E : Type*} [MeasurableSpace E]

private noncomputable def posMatrixMartDiff (ν : Measure E)
    (mat : E → Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ) (y : E) : ℝ :=
  posMatrixCocycle x (mat y) + posMatrixPoisson ν mat (projActRight x (mat y)) -
    posMatrixPoisson ν mat x

private noncomputable def posMatrixMartVar (ν : Measure E)
    (mat : E → Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ) : ℝ :=
  ∫ y, (posMatrixMartDiff ν mat x y) ^ 2 ∂ν

private theorem integral_posMatrixMartDiff {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    (hH4 : IsCriticalPosMatrixLaw ν mat) {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) :
    ∫ y, posMatrixMartDiff ν mat x y ∂ν = 0 := by
  obtain ⟨_, _, hae⟩ := isUniformlyBoundedPosMatrixLaw_iff.1 hH3
  have h1 := integrable_posMatrixCocycle hmat hH1 hH3 hx
  have h2 : Integrable (fun y ↦ posMatrixPoisson ν mat (projActRight x (mat y))) ν := by
    have hm : Measurable (fun y ↦ posMatrixPoisson ν mat (projActRight x (mat y))) :=
      (measurable_posMatrixPoisson hmat hH1 hH3 hH4).comp
        (measurable_projActRight.comp (measurable_const.prodMk hmat))
    refine Integrable.mono'
      (integrable_const ((Real.log δ⁻¹ + ∫ y, |Real.log (matScaleNorm (mat y))| ∂ν) +
        (2 * Real.log δ⁻¹) * (1 - (δ⁻¹ - 1) / (δ⁻¹ + 1))⁻¹))
      hm.aestronglyMeasurable ?_
    filter_upwards [hae] with y hy
    rw [Real.norm_eq_abs]
    exact abs_posMatrixPoisson_le hmat hH1 hH3 hH4
      (projActRight_mem_stdSimplex hx hy.isAllowableMatrix)
  simp only [posMatrixMartDiff]
  have h12 : Integrable (fun y ↦
      posMatrixCocycle x (mat y) + posMatrixPoisson ν mat (projActRight x (mat y))) ν :=
    h1.add h2
  rw [integral_sub h12 (integrable_const _), integral_add h1 h2, integral_const]
  simp only [probReal_univ, one_smul]
  have hp := posMatrixPoisson_eq_drift_add_op hmat hH1 hH3 hH4 hx
  rw [posMatrixDrift_def, posMatrixOp_def] at hp
  linarith

private theorem measurable_posMatrixMartDiff_uncurry {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    (hH4 : IsCriticalPosMatrixLaw ν mat) :
    Measurable (fun q : (Fin p → ℝ) × E ↦ posMatrixMartDiff ν mat q.1 q.2) := by
  have hm_θ := measurable_posMatrixPoisson hmat hH1 hH3 hH4
  exact ((measurable_posMatrixCocycle.comp
      (measurable_fst.prodMk (hmat.comp measurable_snd))).add
    (hm_θ.comp (measurable_projActRight.comp
      (measurable_fst.prodMk (hmat.comp measurable_snd))))).sub
    (hm_θ.comp measurable_fst)

private theorem measurable_posMatrixMartVar {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    (hH4 : IsCriticalPosMatrixLaw ν mat) :
    Measurable (posMatrixMartVar ν mat) := by
  have hm_D := measurable_posMatrixMartDiff_uncurry hmat hH1 hH3 hH4
  exact (hm_D.pow_const 2).stronglyMeasurable.integral_prod_right.measurable

private theorem abs_posMatrixMartDiff_le {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    (hH4 : IsCriticalPosMatrixLaw ν mat) {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    {y : E} (hy : IsBoundedPositiveMatrix δ⁻¹ (mat y)) :
    |posMatrixMartDiff ν mat x y| ≤
      (Real.log δ⁻¹ + 2 * ((Real.log δ⁻¹ + ∫ z, |Real.log (matScaleNorm (mat z))| ∂ν) +
        (2 * Real.log δ⁻¹) * (1 - (δ⁻¹ - 1) / (δ⁻¹ + 1))⁻¹)) +
        |Real.log (matScaleNorm (mat y))| := by
  have hxy := projActRight_mem_stdSimplex hx hy.isAllowableMatrix
  have h1 := abs_posMatrixCocycle_le_log_add_log_matScaleNorm hy hx
  have h2 := abs_posMatrixPoisson_le hmat hH1 hH3 hH4 hxy
  have h3 := abs_posMatrixPoisson_le hmat hH1 hH3 hH4 hx
  have hnn := Real.log_nonneg (one_le_matScaleNorm hy.isAllowableMatrix)
  rw [posMatrixMartDiff, abs_of_nonneg hnn]
  have htri : |posMatrixCocycle x (mat y) + posMatrixPoisson ν mat (projActRight x (mat y)) -
      posMatrixPoisson ν mat x| ≤ |posMatrixCocycle x (mat y)| +
      |posMatrixPoisson ν mat (projActRight x (mat y))| + |posMatrixPoisson ν mat x| :=
    (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

private theorem integrable_sq_posMatrixMartDiff {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    (hH4 : IsCriticalPosMatrixLaw ν mat) {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) :
    Integrable (fun y ↦ (posMatrixMartDiff ν mat x y) ^ 2) ν := by
  obtain ⟨_, _, hae⟩ := isUniformlyBoundedPosMatrixLaw_iff.1 hH3
  have hm_θ := measurable_posMatrixPoisson hmat hH1 hH3 hH4
  have hm : Measurable (fun y ↦ (posMatrixMartDiff ν mat x y) ^ 2) :=
    (((measurable_posMatrixCocycle.comp (measurable_const.prodMk hmat)).add
      (hm_θ.comp (measurable_projActRight.comp (measurable_const.prodMk hmat)))).sub
      measurable_const).pow_const 2
  set K := Real.log δ⁻¹ + 2 * ((Real.log δ⁻¹ + ∫ z, |Real.log (matScaleNorm (mat z))| ∂ν) +
    (2 * Real.log δ⁻¹) * (1 - (δ⁻¹ - 1) / (δ⁻¹ + 1))⁻¹)
  have hdom : Integrable (fun y ↦ 2 * K ^ 2 + 2 * |Real.log (matScaleNorm (mat y))| ^ 2) ν :=
    (integrable_const _).add ((integrable_sq_abs_log_matScaleNorm hmat hH1).const_mul 2)
  refine Integrable.mono' hdom hm.aestronglyMeasurable ?_
  filter_upwards [hae] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hle := abs_posMatrixMartDiff_le hmat hH1 hH3 hH4 hx hy
  have hsq : (posMatrixMartDiff ν mat x y) ^ 2 ≤
      (K + |Real.log (matScaleNorm (mat y))|) ^ 2 := by
    rw [← sq_abs (posMatrixMartDiff ν mat x y)]
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  nlinarith [sq_nonneg (K - |Real.log (matScaleNorm (mat y))|)]

private theorem abs_posMatrixMartVar_le {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    (hH4 : IsCriticalPosMatrixLaw ν mat) {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) :
    |posMatrixMartVar ν mat x| ≤
      2 * (Real.log δ⁻¹ + 2 * ((Real.log δ⁻¹ + ∫ z, |Real.log (matScaleNorm (mat z))| ∂ν) +
        (2 * Real.log δ⁻¹) * (1 - (δ⁻¹ - 1) / (δ⁻¹ + 1))⁻¹)) ^ 2 +
        2 * ∫ y, |Real.log (matScaleNorm (mat y))| ^ 2 ∂ν := by
  obtain ⟨_, _, hae⟩ := isUniformlyBoundedPosMatrixLaw_iff.1 hH3
  set K := Real.log δ⁻¹ + 2 * ((Real.log δ⁻¹ + ∫ z, |Real.log (matScaleNorm (mat z))| ∂ν) +
    (2 * Real.log δ⁻¹) * (1 - (δ⁻¹ - 1) / (δ⁻¹ + 1))⁻¹)
  have hnn : 0 ≤ posMatrixMartVar ν mat x := integral_nonneg fun _ ↦ sq_nonneg _
  rw [abs_of_nonneg hnn, posMatrixMartVar]
  have hdom : Integrable (fun y ↦ 2 * K ^ 2 + 2 * |Real.log (matScaleNorm (mat y))| ^ 2) ν :=
    (integrable_const _).add ((integrable_sq_abs_log_matScaleNorm hmat hH1).const_mul 2)
  have hle : ∫ y, (posMatrixMartDiff ν mat x y) ^ 2 ∂ν ≤
      ∫ y, (2 * K ^ 2 + 2 * |Real.log (matScaleNorm (mat y))| ^ 2) ∂ν := by
    refine integral_mono_ae (integrable_sq_posMatrixMartDiff hmat hH1 hH3 hH4 hx) hdom ?_
    filter_upwards [hae] with y hy
    have h1 := abs_posMatrixMartDiff_le hmat hH1 hH3 hH4 hx hy
    have hsq : (posMatrixMartDiff ν mat x y) ^ 2 ≤
        (K + |Real.log (matScaleNorm (mat y))|) ^ 2 := by
      rw [← sq_abs (posMatrixMartDiff ν mat x y)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [sq_nonneg (K - |Real.log (matScaleNorm (mat y))|)]
  refine hle.trans_eq ?_
  rw [integral_add (integrable_const _)
    ((integrable_sq_abs_log_matScaleNorm hmat hH1).const_mul 2), integral_const,
    integral_const_mul]
  simp

private theorem abs_posMatrixMartVar_sub_le {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    (hH4 : IsCriticalPosMatrixLaw ν mat) :
    ∃ L ≥ 0, ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      ∀ y ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      (∀ i, 0 < x i) → (∀ i, 0 < y i) →
        |posMatrixMartVar ν mat x - posMatrixMartVar ν mat y| ≤ L * hilbertProjDist x y := by
  obtain ⟨hδ, hδ1, hae⟩ := isUniformlyBoundedPosMatrixLaw_iff.1 hH3
  have hB1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).2 hδ1
  set q := (δ⁻¹ - 1) / (δ⁻¹ + 1)
  have hq_nn : 0 ≤ q := div_nonneg (by linarith) (by linarith)
  have hq_lt : q < 1 := (div_lt_one (by linarith)).2 (by linarith)
  set K := Real.log δ⁻¹ + 2 * ((Real.log δ⁻¹ + ∫ z, |Real.log (matScaleNorm (mat z))| ∂ν) +
    (2 * Real.log δ⁻¹) * (1 - q)⁻¹)
  have hK_nn : 0 ≤ K := by
    have hlog := Real.log_nonneg hB1
    have hint := integral_nonneg (μ := ν) fun z ↦ abs_nonneg (Real.log (matScaleNorm (mat z)))
    have hinv : 0 ≤ (1 - q)⁻¹ := inv_nonneg.2 (by linarith)
    positivity
  set M1 := 1 + (1 - q)⁻¹ * (q + 1)
  have hM1_nn : 0 ≤ M1 := by have : 0 ≤ (1 - q)⁻¹ := inv_nonneg.2 (by linarith); positivity
  set M2 := 2 * (K + ∫ z, |Real.log (matScaleNorm (mat z))| ∂ν)
  have hM2_nn : 0 ≤ M2 := mul_nonneg (by norm_num)
    (add_nonneg hK_nn (integral_nonneg fun _ ↦ abs_nonneg _))
  refine ⟨M1 * M2, mul_nonneg hM1_nn hM2_nn, fun x hx y hy hx_pos hy_pos ↦ ?_⟩
  have hix := integrable_sq_posMatrixMartDiff hmat hH1 hH3 hH4 hx
  have hiy := integrable_sq_posMatrixMartDiff hmat hH1 hH3 hH4 hy
  rw [posMatrixMartVar, posMatrixMartVar, ← integral_sub hix hiy]
  have h1 := norm_integral_le_integral_norm (μ := ν)
    (fun z ↦ (posMatrixMartDiff ν mat x z) ^ 2 - (posMatrixMartDiff ν mat y z) ^ 2)
  have hdom : Integrable (fun z ↦
      M1 * (2 * (K + |Real.log (matScaleNorm (mat z))|)) * hilbertProjDist x y) ν :=
    (((integrable_const K).add (integrable_abs_log_matScaleNorm hmat hH1)).const_mul 2
      |>.const_mul M1).mul_const _
  have h2 : ∫ z, ‖(posMatrixMartDiff ν mat x z) ^ 2 - (posMatrixMartDiff ν mat y z) ^ 2‖ ∂ν ≤
      ∫ z, M1 * (2 * (K + |Real.log (matScaleNorm (mat z))|)) * hilbertProjDist x y ∂ν := by
    refine integral_mono_ae (hix.sub hiy).norm hdom ?_
    filter_upwards [hae] with z hz
    rw [Real.norm_eq_abs,
      show (posMatrixMartDiff ν mat x z) ^ 2 - (posMatrixMartDiff ν mat y z) ^ 2 =
        (posMatrixMartDiff ν mat x z - posMatrixMartDiff ν mat y z) *
          (posMatrixMartDiff ν mat x z + posMatrixMartDiff ν mat y z) by ring, abs_mul]
    have hdiff : |posMatrixMartDiff ν mat x z - posMatrixMartDiff ν mat y z| ≤
        M1 * hilbertProjDist x y := by
      have hrew : posMatrixMartDiff ν mat x z - posMatrixMartDiff ν mat y z =
          (posMatrixCocycle x (mat z) - posMatrixCocycle y (mat z)) +
          (posMatrixPoisson ν mat (projActRight x (mat z)) -
            posMatrixPoisson ν mat (projActRight y (mat z))) -
          (posMatrixPoisson ν mat x - posMatrixPoisson ν mat y) := by
        simp only [posMatrixMartDiff]; ring
      rw [hrew]
      have hc := abs_posMatrixCocycle_sub_le_hilbertProjDist hz.isAllowableMatrix hx hy
        hx_pos hy_pos
      have hθ1 := abs_posMatrixPoisson_sub_le hmat hH1 hH3 hH4
        (projActRight_mem_stdSimplex hx hz.isAllowableMatrix)
        (projActRight_mem_stdSimplex hy hz.isAllowableMatrix)
        (projActRight_pos_of_mem_stdSimplex hz hx)
        (projActRight_pos_of_mem_stdSimplex hz hy)
      have hbk := hilbertProjDist_projActRight_le hz hx_pos hy_pos
      have hθ2 := abs_posMatrixPoisson_sub_le hmat hH1 hH3 hH4 hx hy hx_pos hy_pos
      have hinv_nn : 0 ≤ (1 - q)⁻¹ := inv_nonneg.2 (by linarith)
      have htri : ∀ a b c : ℝ, |a + b - c| ≤ |a| + |b| + |c| := fun a b c ↦
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have hθ1' : |posMatrixPoisson ν mat (projActRight x (mat z)) -
          posMatrixPoisson ν mat (projActRight y (mat z))| ≤
          (1 - q)⁻¹ * (q * hilbertProjDist x y) :=
        hθ1.trans (mul_le_mul_of_nonneg_left hbk hinv_nn)
      calc |posMatrixCocycle x (mat z) - posMatrixCocycle y (mat z) +
              (posMatrixPoisson ν mat (projActRight x (mat z)) -
                posMatrixPoisson ν mat (projActRight y (mat z))) -
              (posMatrixPoisson ν mat x - posMatrixPoisson ν mat y)|
          ≤ |posMatrixCocycle x (mat z) - posMatrixCocycle y (mat z)| +
              |posMatrixPoisson ν mat (projActRight x (mat z)) -
                posMatrixPoisson ν mat (projActRight y (mat z))| +
              |posMatrixPoisson ν mat x - posMatrixPoisson ν mat y| := htri _ _ _
        _ ≤ hilbertProjDist x y + (1 - q)⁻¹ * (q * hilbertProjDist x y) +
              (1 - q)⁻¹ * hilbertProjDist x y := by linarith [hc, hθ1', hθ2]
        _ = M1 * hilbertProjDist x y := by ring
    have hsum : |posMatrixMartDiff ν mat x z + posMatrixMartDiff ν mat y z| ≤
        2 * (K + |Real.log (matScaleNorm (mat z))|) := by
      have hx' := abs_posMatrixMartDiff_le hmat hH1 hH3 hH4 hx hz
      have hy' := abs_posMatrixMartDiff_le hmat hH1 hH3 hH4 hy hz
      linarith [abs_add_le (posMatrixMartDiff ν mat x z) (posMatrixMartDiff ν mat y z)]
    calc |posMatrixMartDiff ν mat x z - posMatrixMartDiff ν mat y z| *
            |posMatrixMartDiff ν mat x z + posMatrixMartDiff ν mat y z|
        ≤ (M1 * hilbertProjDist x y) * (2 * (K + |Real.log (matScaleNorm (mat z))|)) :=
          mul_le_mul hdiff hsum (abs_nonneg _)
            (mul_nonneg hM1_nn (hilbertProjDist_nonneg hx_pos hy_pos))
      _ = M1 * (2 * (K + |Real.log (matScaleNorm (mat z))|)) * hilbertProjDist x y := by ring
  rw [← Real.norm_eq_abs]
  refine (h1.trans h2).trans_eq ?_
  rw [integral_mul_const, integral_const_mul, integral_const_mul,
    integral_add (integrable_const K) (integrable_abs_log_matScaleNorm hmat hH1), integral_const]
  simp [M2]

private theorem integral_martDiff_cross_zero {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    (hH4 : IsCriticalPosMatrixLaw ν mat) {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    {j k : ℕ} (hjk : j < k) :
    ∫ e, posMatrixMartDiff ν mat (posMatrixProjChain mat x j e) (e j) *
      posMatrixMartDiff ν mat (posMatrixProjChain mat x k e) (e k) ∂(iidSeqMeasure ν) = 0 := by
  let μk : Measure (Fin k → E) := Measure.infinitePi (fun _ : Fin k ↦ ν)
  let proj_j : (Fin k → E) → Fin p → ℝ := fun u ↦
    projActRight x (matProdFin mat (fun i : Fin j ↦ u ⟨i.1, lt_trans i.2 hjk⟩))
  let D1 : (Fin k → E) → ℝ := fun u ↦ posMatrixMartDiff ν mat (proj_j u) (u ⟨j, hjk⟩)
  let F : (Fin k → E) × E → ℝ := fun q ↦
    D1 q.1 * posMatrixMartDiff ν mat (projActRight x (matProdFin mat q.1)) q.2
  have hm_D := measurable_posMatrixMartDiff_uncurry hmat hH1 hH3 hH4
  have hm_proj_j : Measurable proj_j :=
    measurable_projActRight.comp (measurable_const.prodMk
      ((measurable_matProdFin hmat j).comp
        (Measurable.of_eval fun i : Fin j ↦
          measurable_pi_apply (⟨i.1, lt_trans i.2 hjk⟩ : Fin k))))
  have hm_D1 : Measurable D1 :=
    hm_D.comp (hm_proj_j.prodMk (measurable_pi_apply (⟨j, hjk⟩ : Fin k)))
  have hm_F : Measurable F :=
    (hm_D1.comp measurable_fst).mul
      (hm_D.comp ((measurable_projActRight.comp
        (measurable_const.prodMk ((measurable_matProdFin hmat k).comp measurable_fst))).prodMk
        measurable_snd))
  obtain ⟨_, _, hae⟩ := isUniformlyBoundedPosMatrixLaw_iff.1 hH3
  have hae_prod := ae_prod_of_ae (ae_infinitePi_fin_bounded hH3 k) hae
  set K := Real.log δ⁻¹ + 2 * ((Real.log δ⁻¹ + ∫ z, |Real.log (matScaleNorm (mat z))| ∂ν) +
    (2 * Real.log δ⁻¹) * (1 - (δ⁻¹ - 1) / (δ⁻¹ + 1))⁻¹)
  have hint_sc_j :
      Integrable (fun u : Fin k → E ↦ |Real.log (matScaleNorm (mat (u ⟨j, hjk⟩)))|) μk := by
    have hm_sc : Measurable (fun y : E ↦ |Real.log (matScaleNorm (mat y))|) :=
      continuous_abs.measurable.comp (Real.measurable_log.comp (measurable_matScaleNorm.comp hmat))
    have hmap : μk.map (fun u : Fin k → E ↦ u ⟨j, hjk⟩) = ν :=
      Measure.infinitePi_map_eval _ (⟨j, hjk⟩ : Fin k)
    exact (integrable_map_measure hm_sc.aestronglyMeasurable
      (measurable_pi_apply (⟨j, hjk⟩ : Fin k)).aemeasurable).1
      (by rw [hmap]; exact integrable_abs_log_matScaleNorm hmat hH1)
  have hint_sc2 : Integrable (fun y : E ↦ |Real.log (matScaleNorm (mat y))|) ν :=
    integrable_abs_log_matScaleNorm hmat hH1
  have hdom : Integrable (fun q : (Fin k → E) × E ↦
      (K + |Real.log (matScaleNorm (mat (q.1 ⟨j, hjk⟩)))|) *
        (K + |Real.log (matScaleNorm (mat q.2))|)) (μk.prod ν) :=
    ((integrable_const K).add hint_sc_j).mul_prod ((integrable_const K).add hint_sc2)
  have hF_int : Integrable F (μk.prod ν) := by
    refine Integrable.mono' hdom hm_F.aestronglyMeasurable ?_
    filter_upwards [hae_prod] with q ⟨h1, h2⟩
    rw [Real.norm_eq_abs, abs_mul]
    have hxj := projActRight_mem_stdSimplex hx
      (matProdFin_isAllowableMatrix fun i ↦ (h1 ⟨i.1, lt_trans i.2 hjk⟩).isAllowableMatrix)
    have hxk := projActRight_mem_stdSimplex hx
      (matProdFin_isAllowableMatrix fun i ↦ (h1 i).isAllowableMatrix)
    have hb1 := abs_posMatrixMartDiff_le hmat hH1 hH3 hH4 hxj (h1 ⟨j, hjk⟩)
    have hb2 := abs_posMatrixMartDiff_le hmat hH1 hH3 hH4 hxk h2
    exact mul_le_mul hb1 hb2 (abs_nonneg _) (le_trans (abs_nonneg _) hb1)
  have hcongr : (fun e : ℕ → E ↦
      posMatrixMartDiff ν mat (posMatrixProjChain mat x j e) (e j) *
        posMatrixMartDiff ν mat (posMatrixProjChain mat x k e) (e k)) =
      fun e ↦ F (fun i : Fin k ↦ e (i : ℕ), e k) := by
    ext e
    dsimp only [F, D1, proj_j]
    rw [posMatrixProjChain_def, posMatrixProjChain_def, matProdFin_eq_matProdRange,
      matProdFin_eq_matProdRange]
  have hm_pre : Measurable (fun (e : ℕ → E) (i : Fin k) ↦ e (i : ℕ)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
  have hm_pair : Measurable (fun e : ℕ → E ↦ (fun i : Fin k ↦ e (i : ℕ), e k)) :=
    hm_pre.prodMk (measurable_pi_apply k)
  rw [hcongr, ← integral_map hm_pair.aemeasurable hm_F.aestronglyMeasurable,
    iidSeqMeasure_map_prefix_snoc ν k, integral_prod F hF_int]
  have hzero : (fun u : Fin k → E ↦ ∫ y, F (u, y) ∂ν) =ᵐ[μk] fun _ ↦ (0 : ℝ) := by
    filter_upwards [ae_infinitePi_fin_bounded hH3 k] with u hu
    dsimp only [F]
    rw [integral_const_mul]
    have hxk := projActRight_mem_stdSimplex hx
      (matProdFin_isAllowableMatrix fun i ↦ (hu i).isAllowableMatrix)
    rw [integral_posMatrixMartDiff hmat hH1 hH3 hH4 hxk, mul_zero]
  rw [integral_congr_ae hzero, integral_zero]

private theorem integral_sq_martDiff_eq {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    (hH4 : IsCriticalPosMatrixLaw ν mat) {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) (k : ℕ) :
    ∫ e, (posMatrixMartDiff ν mat (posMatrixProjChain mat x k e) (e k)) ^ 2 ∂(iidSeqMeasure ν) =
      posMatrixOpIter ν mat k (posMatrixMartVar ν mat) x := by
  let μk : Measure (Fin k → E) := Measure.infinitePi (fun _ : Fin k ↦ ν)
  let F : (Fin k → E) × E → ℝ := fun q ↦
    (posMatrixMartDiff ν mat (projActRight x (matProdFin mat q.1)) q.2) ^ 2
  have hm_D := measurable_posMatrixMartDiff_uncurry hmat hH1 hH3 hH4
  have hm_F : Measurable F :=
    (hm_D.comp ((measurable_projActRight.comp
      (measurable_const.prodMk ((measurable_matProdFin hmat k).comp measurable_fst))).prodMk
      measurable_snd)).pow_const 2
  obtain ⟨_, _, hae⟩ := isUniformlyBoundedPosMatrixLaw_iff.1 hH3
  have hae_prod := ae_prod_of_ae (ae_infinitePi_fin_bounded hH3 k) hae
  set K := Real.log δ⁻¹ + 2 * ((Real.log δ⁻¹ + ∫ z, |Real.log (matScaleNorm (mat z))| ∂ν) +
    (2 * Real.log δ⁻¹) * (1 - (δ⁻¹ - 1) / (δ⁻¹ + 1))⁻¹)
  have hdom : Integrable (fun q : (Fin k → E) × E ↦
      2 * K ^ 2 + 2 * |Real.log (matScaleNorm (mat q.2))| ^ 2) (μk.prod ν) :=
    (integrable_const _).add
      (((integrable_sq_abs_log_matScaleNorm hmat hH1).const_mul 2).comp_snd μk)
  have hF_int : Integrable F (μk.prod ν) := by
    refine Integrable.mono' hdom hm_F.aestronglyMeasurable ?_
    filter_upwards [hae_prod] with q ⟨h1, h2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hxk := projActRight_mem_stdSimplex hx
      (matProdFin_isAllowableMatrix fun i ↦ (h1 i).isAllowableMatrix)
    have hle := abs_posMatrixMartDiff_le hmat hH1 hH3 hH4 hxk h2
    have hsq : (posMatrixMartDiff ν mat (projActRight x (matProdFin mat q.1)) q.2) ^ 2 ≤
        (K + |Real.log (matScaleNorm (mat q.2))|) ^ 2 := by
      rw [← sq_abs (posMatrixMartDiff ν mat _ q.2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    nlinarith [sq_nonneg (K - |Real.log (matScaleNorm (mat q.2))|)]
  have hcongr : (fun e : ℕ → E ↦
      (posMatrixMartDiff ν mat (posMatrixProjChain mat x k e) (e k)) ^ 2) =
      fun e ↦ F (fun i : Fin k ↦ e (i : ℕ), e k) := by
    ext e; dsimp only [F]; rw [posMatrixProjChain_def, matProdFin_eq_matProdRange]
  have hm_pre : Measurable (fun (e : ℕ → E) (i : Fin k) ↦ e (i : ℕ)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
  have hm_pair : Measurable (fun e : ℕ → E ↦ (fun i : Fin k ↦ e (i : ℕ), e k)) :=
    hm_pre.prodMk (measurable_pi_apply k)
  rw [hcongr, ← integral_map hm_pair.aemeasurable hm_F.aestronglyMeasurable,
    iidSeqMeasure_map_prefix_snoc ν k, integral_prod F hF_int,
    posMatrixOpIter_eq_integral_fin hmat k (measurable_posMatrixMartVar hmat hH1 hH3 hH4)]
  rfl

private theorem exists_martVar_limit {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    (hH4 : IsCriticalPosMatrixLaw ν mat) :
    (∃ Lψ ≥ 0, ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      ∀ n : ℕ, 1 ≤ n →
        |posMatrixOpIter ν mat n (posMatrixMartVar ν mat) x - posMatrixWalkVariance ν mat| ≤
          Lψ * (2 * Real.log δ⁻¹) * ((δ⁻¹ - 1) / (δ⁻¹ + 1)) ^ (n - 1)) ∧
    ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      (∀ n : ℕ, Integrable (fun e ↦ (posMatrixWalk mat x 0 n e) ^ 2) (iidSeqMeasure ν)) ∧
      Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ e, (posMatrixWalk mat x 0 n e) ^ 2 ∂(iidSeqMeasure ν))
        atTop (𝓝 (posMatrixWalkVariance ν mat)) := by
  obtain ⟨hδ, hδ1, _⟩ := isUniformlyBoundedPosMatrixLaw_iff.1 hH3
  have hB1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).2 hδ1
  set q := (δ⁻¹ - 1) / (δ⁻¹ + 1)
  have hq_nn : 0 ≤ q := div_nonneg (by linarith) (by linarith)
  have hq_lt : q < 1 := (div_lt_one (by linarith)).2 (by linarith)
  obtain ⟨Lψ, hLψ_nn, hLψ⟩ := abs_posMatrixMartVar_sub_le hmat hH1 hH3 hH4
  obtain ⟨v, hv⟩ := exists_limit_posMatrixOpIter hmat hH3
    (measurable_posMatrixMartVar hmat hH1 hH3 hH4) hLψ_nn
    (fun z hz ↦ abs_posMatrixMartVar_le hmat hH1 hH3 hH4 hz) hLψ
  set Cθ := (Real.log δ⁻¹ + ∫ y, |Real.log (matScaleNorm (mat y))| ∂ν) +
    (2 * Real.log δ⁻¹) * (1 - q)⁻¹
  have hCθ_nn : 0 ≤ Cθ := add_nonneg
    (add_nonneg (Real.log_nonneg hB1) (integral_nonneg fun _ ↦ abs_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hB1)) (inv_nonneg.2 (by linarith)))
  have htend_v : ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ e, (posMatrixWalk mat x 0 n e) ^ 2 ∂(iidSeqMeasure ν))
        atTop (𝓝 v) := by
    intro x hx
    let M : ℕ → (ℕ → E) → ℝ := fun n e ↦
      posMatrixWalk mat x 0 n e + posMatrixPoisson ν mat (posMatrixProjChain mat x n e) -
        posMatrixPoisson ν mat x
    have hM_eq : ∀ n, ∫ e, (M n e) ^ 2 ∂(iidSeqMeasure ν) =
        ∑ k ∈ Finset.range n, posMatrixOpIter ν mat k (posMatrixMartVar ν mat) x := by
      intro n
      have htel : M n =ᵐ[iidSeqMeasure ν] fun e ↦
          ∑ k ∈ Finset.range n, posMatrixMartDiff ν mat (posMatrixProjChain mat x k e) (e k) := by
        filter_upwards [iidSeqMeasure_ae_bounded hH3] with e he
        dsimp only [M]
        rw [posMatrixWalk_zero_eq_sum_cocycle hx e fun k _ ↦ (he k).isAllowableMatrix]
        have hstep : ∀ k, posMatrixProjChain mat x (k + 1) e =
            projActRight (posMatrixProjChain mat x k e) (mat (e k)) := fun k ↦ by
          have hAllow := matProdRange_isAllowableMatrix (M := fun i ↦ mat (e i)) (a := 0) (b := k)
            fun i _ _ ↦ (he i).isAllowableMatrix
          rw [posMatrixProjChain_def, posMatrixProjChain_def,
            matProdRange_succ_right _ (Nat.zero_le k), ← projActRight_mul hx hAllow]
        have hsum_θ : ∑ k ∈ Finset.range n,
            (posMatrixPoisson ν mat (projActRight (posMatrixProjChain mat x k e) (mat (e k))) -
              posMatrixPoisson ν mat (posMatrixProjChain mat x k e)) =
            posMatrixPoisson ν mat (posMatrixProjChain mat x n e) - posMatrixPoisson ν mat x := by
          simp_rw [← hstep]
          have h0 : posMatrixProjChain mat x 0 e = x := by
            rw [posMatrixProjChain_def, matProdRange_self, projActRight_def, Matrix.vecMul_one,
              vecL1Norm_eq_one_of_mem_stdSimplex hx, inv_one, one_smul]
          rw [Finset.sum_range_sub
                (fun k ↦ posMatrixPoisson ν mat (posMatrixProjChain mat x k e)) n, h0]
        simp only [posMatrixMartDiff, add_sub_assoc]
        rw [Finset.sum_add_distrib, hsum_θ]
      have hsq_congr : (fun e ↦ (M n e) ^ 2) =ᵐ[iidSeqMeasure ν] fun e ↦
          ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
            posMatrixMartDiff ν mat (posMatrixProjChain mat x j e) (e j) *
              posMatrixMartDiff ν mat (posMatrixProjChain mat x k e) (e k) := by
        filter_upwards [htel] with e he
        rw [he, sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
      have hint_pair : ∀ j k : ℕ, Integrable (fun e ↦
          posMatrixMartDiff ν mat (posMatrixProjChain mat x j e) (e j) *
            posMatrixMartDiff ν mat (posMatrixProjChain mat x k e) (e k)) (iidSeqMeasure ν) := by
        intro j k
        have hm_θ := measurable_posMatrixPoisson hmat hH1 hH3 hH4
        have hm_d : ∀ m : ℕ, Measurable (fun e : ℕ → E ↦
            posMatrixMartDiff ν mat (posMatrixProjChain mat x m e) (e m)) := fun m ↦ by
          have hprod : Measurable (fun e : ℕ → E ↦ matProdRange (fun i ↦ mat (e i)) 0 m) :=
            (measurable_matProdRange (p := p) 0 m).comp
              (Measurable.of_eval fun i ↦ hmat.comp (measurable_pi_apply i))
          have hm_X : Measurable (fun e : ℕ → E ↦ posMatrixProjChain mat x m e) := by
            simp_rw [posMatrixProjChain_def]
            exact measurable_projActRight.comp (measurable_const.prodMk hprod)
          exact ((measurable_posMatrixCocycle.comp
              (hm_X.prodMk (hmat.comp (measurable_pi_apply m)))).add
            (hm_θ.comp (measurable_projActRight.comp
              (hm_X.prodMk (hmat.comp (measurable_pi_apply m)))))).sub
            (hm_θ.comp hm_X)
        set K := Real.log δ⁻¹ + 2 * Cθ
        have hdom_m : ∀ m : ℕ, Integrable (fun e : ℕ → E ↦
            2 * K ^ 2 + 2 * |Real.log (matScaleNorm (mat (e m)))| ^ 2)
            (iidSeqMeasure ν) := fun m ↦ by
          have hm_sc : Measurable (fun y : E ↦ |Real.log (matScaleNorm (mat y))| ^ 2) :=
            (continuous_abs.measurable.comp
              (Real.measurable_log.comp (measurable_matScaleNorm.comp hmat))).pow_const 2
          have hmap : (iidSeqMeasure ν).map (fun e : ℕ → E ↦ e m) = ν := by
            rw [iidSeqMeasure_def]; exact Measure.infinitePi_map_eval _ m
          have hsc : Integrable (fun e : ℕ → E ↦ |Real.log (matScaleNorm (mat (e m)))| ^ 2)
              (iidSeqMeasure ν) :=
            (integrable_map_measure hm_sc.aestronglyMeasurable
              (measurable_pi_apply m).aemeasurable).1
              (by rw [hmap]; exact integrable_sq_abs_log_matScaleNorm hmat hH1)
          exact (integrable_const _).add (hsc.const_mul 2)
        refine Integrable.mono' ((hdom_m j).add (hdom_m k))
          ((hm_d j).mul (hm_d k)).aestronglyMeasurable ?_
        filter_upwards [iidSeqMeasure_ae_bounded hH3] with e he
        rw [Real.norm_eq_abs, abs_mul]
        have hAllow_j := matProdRange_isAllowableMatrix (M := fun i ↦ mat (e i)) (a := 0) (b := j)
          fun i _ _ ↦ (he i).isAllowableMatrix
        have hAllow_k := matProdRange_isAllowableMatrix (M := fun i ↦ mat (e i)) (a := 0) (b := k)
          fun i _ _ ↦ (he i).isAllowableMatrix
        have hbj := abs_posMatrixMartDiff_le hmat hH1 hH3 hH4
          (projActRight_mem_stdSimplex hx hAllow_j) (he j)
        have hbk := abs_posMatrixMartDiff_le hmat hH1 hH3 hH4
          (projActRight_mem_stdSimplex hx hAllow_k) (he k)
        set a := |posMatrixMartDiff ν mat (posMatrixProjChain mat x j e) (e j)|
        set b := |posMatrixMartDiff ν mat (posMatrixProjChain mat x k e) (e k)|
        have hbj' : a ≤ K + |Real.log (matScaleNorm (mat (e j)))| := by
          dsimp only [a, K, Cθ, q]; rw [posMatrixProjChain_def]; exact hbj
        have hbk' : b ≤ K + |Real.log (matScaleNorm (mat (e k)))| := by
          dsimp only [b, K, Cθ, q]; rw [posMatrixProjChain_def]; exact hbk
        have ha2 : a ^ 2 ≤ 2 * K ^ 2 + 2 * |Real.log (matScaleNorm (mat (e j)))| ^ 2 := by
          have h1 : a ^ 2 ≤ (K + |Real.log (matScaleNorm (mat (e j)))|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hbj' 2
          nlinarith [sq_nonneg (K - |Real.log (matScaleNorm (mat (e j)))|)]
        have hb2 : b ^ 2 ≤ 2 * K ^ 2 + 2 * |Real.log (matScaleNorm (mat (e k)))| ^ 2 := by
          have h1 : b ^ 2 ≤ (K + |Real.log (matScaleNorm (mat (e k)))|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hbk' 2
          nlinarith [sq_nonneg (K - |Real.log (matScaleNorm (mat (e k)))|)]
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (a - b)]
      have hint_inner : ∀ j : ℕ, Integrable (fun e ↦ ∑ k ∈ Finset.range n,
          posMatrixMartDiff ν mat (posMatrixProjChain mat x j e) (e j) *
            posMatrixMartDiff ν mat (posMatrixProjChain mat x k e) (e k))
          (iidSeqMeasure ν) := fun j ↦ by
        clear htel hsq_congr
        induction n with
        | zero => simp
        | succ m ihm =>
          have hEq : (fun e ↦ ∑ k ∈ Finset.range (m + 1),
              posMatrixMartDiff ν mat (posMatrixProjChain mat x j e) (e j) *
                posMatrixMartDiff ν mat (posMatrixProjChain mat x k e) (e k)) =
              fun e ↦ (∑ k ∈ Finset.range m,
                posMatrixMartDiff ν mat (posMatrixProjChain mat x j e) (e j) *
                  posMatrixMartDiff ν mat (posMatrixProjChain mat x k e) (e k)) +
                posMatrixMartDiff ν mat (posMatrixProjChain mat x j e) (e j) *
                  posMatrixMartDiff ν mat (posMatrixProjChain mat x m e) (e m) := by
            ext e; exact Finset.sum_range_succ _ m
          rw [hEq]
          exact ihm.add (hint_pair j m)
      rw [integral_congr_ae hsq_congr, integral_sum_range n fun j _ ↦ hint_inner j]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [integral_sum_range n fun k _ ↦ hint_pair j k, Finset.sum_eq_single j]
      · simp_rw [← sq]
        exact integral_sq_martDiff_eq hmat hH1 hH3 hH4 hx j
      · intro k _ hkj
        rcases lt_or_gt_of_ne hkj with hlt | hgt
        · simp_rw [mul_comm (posMatrixMartDiff ν mat (posMatrixProjChain mat x j _) _)]
          exact integral_martDiff_cross_zero hmat hH1 hH3 hH4 hx hlt
        · exact integral_martDiff_cross_zero hmat hH1 hH3 hH4 hx hgt
      · intro hnot; exact absurd hj hnot
    have htend_M : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ e, (M n e) ^ 2 ∂(iidSeqMeasure ν))
        atTop (𝓝 v) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      set C0 := |posMatrixMartVar ν mat x - v| + Lψ * (2 * Real.log δ⁻¹) * (1 - q)⁻¹
      have hC0_nn : 0 ≤ C0 := add_nonneg (abs_nonneg _)
        (mul_nonneg (mul_nonneg hLψ_nn (mul_nonneg (by norm_num) (Real.log_nonneg hB1)))
          (inv_nonneg.2 (by linarith)))
      have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * C0) atTop (𝓝 0) := by
        simpa only [Function.comp_def, zero_mul] using
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const C0
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hinv) ε hε
      refine ⟨max N 1, fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
      have hnN : N ≤ n := le_trans (le_max_left N 1) hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      rw [Real.dist_eq, hM_eq n]
      have hrew : (n : ℝ)⁻¹ *
          (∑ k ∈ Finset.range n, posMatrixOpIter ν mat k (posMatrixMartVar ν mat) x) - v =
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
            (posMatrixOpIter ν mat k (posMatrixMartVar ν mat) x - v) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
        field_simp [hn_pos.ne']
      rw [hrew, abs_mul, abs_of_nonneg (inv_nonneg.2 hn_pos.le)]
      have hsum_bd :
          |∑ k ∈ Finset.range n,
            (posMatrixOpIter ν mat k (posMatrixMartVar ν mat) x - v)| ≤ C0 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
        rw [Finset.sum_range_succ']
        calc |∑ k ∈ Finset.range m,
                (posMatrixOpIter ν mat (k + 1) (posMatrixMartVar ν mat) x - v) +
                (posMatrixOpIter ν mat 0 (posMatrixMartVar ν mat) x - v)|
            ≤ |∑ k ∈ Finset.range m,
                (posMatrixOpIter ν mat (k + 1) (posMatrixMartVar ν mat) x - v)| +
                |posMatrixOpIter ν mat 0 (posMatrixMartVar ν mat) x - v| := abs_add_le _ _
          _ ≤ (∑ k ∈ Finset.range m,
                |posMatrixOpIter ν mat (k + 1) (posMatrixMartVar ν mat) x - v|) +
                |posMatrixMartVar ν mat x - v| := by
              rw [posMatrixOpIter_zero _ hx]
              exact add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl
          _ ≤ (∑ k ∈ Finset.range m, Lψ * (2 * Real.log δ⁻¹) * q ^ k) +
                |posMatrixMartVar ν mat x - v| := by
              refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) le_rfl
              simpa using hv x hx (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
          _ ≤ Lψ * (2 * Real.log δ⁻¹) * (1 - q)⁻¹ + |posMatrixMartVar ν mat x - v| := by
              refine add_le_add ?_ le_rfl
              rw [← Finset.mul_sum]
              have hgeom : ∑ k ∈ Finset.range m, q ^ k ≤ (1 - q)⁻¹ := by
                rw [geom_sum_eq hq_lt.ne]
                have h1q : 0 < 1 - q := by linarith
                rw [show (q ^ m - 1) / (q - 1) = (1 - q ^ m) / (1 - q) by
                  field_simp [h1q.ne', (sub_ne_zero.2 hq_lt.ne)]; ring]
                rw [div_le_iff₀ h1q, inv_mul_cancel₀ h1q.ne']
                linarith [pow_nonneg hq_nn m]
              exact mul_le_mul_of_nonneg_left hgeom
                (mul_nonneg hLψ_nn (mul_nonneg (by norm_num) (Real.log_nonneg hB1)))
          _ = C0 := add_comm _ _
      have hlt := hN n hnN
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (inv_nonneg.2 hn_pos.le) hC0_nn)] at hlt
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.2 hn_pos.le)) hlt
    have hdiff_SM : Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * ∫ e, (posMatrixWalk mat x 0 n e) ^ 2 ∂(iidSeqMeasure ν) -
          (n : ℝ)⁻¹ * ∫ e, (M n e) ^ 2 ∂(iidSeqMeasure ν)) atTop (𝓝 0) := by
      refine squeeze_zero_norm'
        (a := fun n : ℕ ↦ (n : ℝ)⁻¹ * (4 * Cθ ^ 2) +
          (2 * Cθ / Real.sqrt n) * (1 + (n : ℝ)⁻¹ * ∫ e, (M n e) ^ 2 ∂(iidSeqMeasure ν)))
        (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩) ?_
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
        have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
        have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
        have hint_S2 := integrable_sq_posMatrixWalk_zero_of_H1_H3 hmat hH1 hH3 hx n
        have hm_θ := measurable_posMatrixPoisson hmat hH1 hH3 hH4
        have hm_R : Measurable (fun e ↦
            posMatrixPoisson ν mat (posMatrixProjChain mat x n e) -
              posMatrixPoisson ν mat x) := by
          have hprod : Measurable (fun e : ℕ → E ↦ matProdRange (fun i ↦ mat (e i)) 0 n) :=
            (measurable_matProdRange (p := p) 0 n).comp
              (Measurable.of_eval fun i ↦ hmat.comp (measurable_pi_apply i))
          simp_rw [posMatrixProjChain_def]
          exact (hm_θ.comp (measurable_projActRight.comp (measurable_const.prodMk hprod))).sub
            measurable_const
        have hR_bd : ∀ᵐ e ∂(iidSeqMeasure ν),
            |posMatrixPoisson ν mat (posMatrixProjChain mat x n e) - posMatrixPoisson ν mat x| ≤
              2 * Cθ := by
          filter_upwards [iidSeqMeasure_ae_bounded hH3] with e he
          have hAllow := matProdRange_isAllowableMatrix (M := fun i ↦ mat (e i)) (a := 0) (b := n)
            fun i _ _ ↦ (he i).isAllowableMatrix
          have h1 := abs_posMatrixPoisson_le hmat hH1 hH3 hH4
            (projActRight_mem_stdSimplex hx hAllow)
          have h2 := abs_posMatrixPoisson_le hmat hH1 hH3 hH4 hx
          rw [posMatrixProjChain_def]
          exact (abs_sub _ _).trans (by linarith)
        have hint_M2 : Integrable (fun e ↦ (M n e) ^ 2) (iidSeqMeasure ν) := by
          have hm_M : Measurable (M n) := by
            have hEq : M n = fun e ↦ posMatrixWalk mat x 0 n e +
                (posMatrixPoisson ν mat (posMatrixProjChain mat x n e) -
                  posMatrixPoisson ν mat x) := by
              ext e; dsimp only [M]; ring
            rw [hEq]
            exact (measurable_posMatrixWalk hmat x 0 n).add hm_R
          refine Integrable.mono' ((hint_S2.const_mul 2).add (integrable_const (2 * (2 * Cθ) ^ 2)))
            (hm_M.pow_const 2).aestronglyMeasurable ?_
          filter_upwards [hR_bd] with e he
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          dsimp only [M, Pi.add_apply]
          set s := posMatrixWalk mat x 0 n e
          set r := posMatrixPoisson ν mat (posMatrixProjChain mat x n e) -
            posMatrixPoisson ν mat x
          have hr2 : r ^ 2 ≤ (2 * Cθ) ^ 2 := by
            rw [← sq_abs r]; exact pow_le_pow_left₀ (abs_nonneg _) he 2
          nlinarith [sq_nonneg (s - r)]
        rw [← mul_sub, ← integral_sub hint_S2 hint_M2, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (inv_nonneg.2 hn_pos.le)]
        have h1 := norm_integral_le_integral_norm (μ := iidSeqMeasure ν)
          (fun e ↦ (posMatrixWalk mat x 0 n e) ^ 2 - (M n e) ^ 2)
        have hint_rhs1 : Integrable (fun e ↦
            2 * Cθ * (Real.sqrt n + (M n e) ^ 2 / Real.sqrt n)) (iidSeqMeasure ν) :=
          ((integrable_const (Real.sqrt n)).add (hint_M2.div_const (Real.sqrt n))).const_mul _
        have hdom_rhs : Integrable (fun e ↦
            4 * Cθ ^ 2 + 2 * Cθ * (Real.sqrt n + (M n e) ^ 2 / Real.sqrt n))
            (iidSeqMeasure ν) :=
          (integrable_const _).add hint_rhs1
        have h2 : ∫ e, ‖(posMatrixWalk mat x 0 n e) ^ 2 - (M n e) ^ 2‖
            ∂(iidSeqMeasure ν) ≤
            ∫ e, (4 * Cθ ^ 2 + 2 * Cθ * (Real.sqrt n + (M n e) ^ 2 / Real.sqrt n))
              ∂(iidSeqMeasure ν) := by
          refine integral_mono_ae (hint_S2.sub hint_M2).norm hdom_rhs ?_
          filter_upwards [hR_bd] with e he
          rw [Real.norm_eq_abs]
          set r := posMatrixPoisson ν mat (posMatrixProjChain mat x n e) -
            posMatrixPoisson ν mat x
          have hrew : (posMatrixWalk mat x 0 n e) ^ 2 - (M n e) ^ 2 = r ^ 2 - 2 * r * M n e := by
            dsimp only [M, r]; ring
          rw [hrew]
          have hr2 : r ^ 2 ≤ 4 * Cθ ^ 2 := by
            have : r ^ 2 ≤ (2 * Cθ) ^ 2 := by
              rw [← sq_abs r]; exact pow_le_pow_left₀ (abs_nonneg _) he 2
            linarith
          have ham : 2 * |M n e| ≤ Real.sqrt n + (M n e) ^ 2 / Real.sqrt n := by
            rw [← mul_le_mul_iff_left₀ hsqn]
            have : (Real.sqrt n + (M n e) ^ 2 / Real.sqrt n) * Real.sqrt n =
                Real.sqrt n * Real.sqrt n + (M n e) ^ 2 := by field_simp [hsqn.ne']
            rw [this]
            nlinarith [sq_nonneg (|M n e| - Real.sqrt n), sq_abs (M n e)]
          have htri : |r ^ 2 - 2 * r * M n e| ≤ r ^ 2 + 2 * |r| * |M n e| := by
            calc |r ^ 2 - 2 * r * M n e|
                ≤ |r ^ 2| + |2 * r * M n e| := abs_sub _ _
              _ = r ^ 2 + 2 * |r| * |M n e| := by
                  rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul,
                    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hcross : 2 * |r| * |M n e| ≤
              2 * Cθ * (Real.sqrt n + (M n e) ^ 2 / Real.sqrt n) := by
            calc 2 * |r| * |M n e|
                ≤ 2 * (2 * Cθ) * |M n e| := by gcongr
              _ = 2 * Cθ * (2 * |M n e|) := by ring
              _ ≤ 2 * Cθ * (Real.sqrt n + (M n e) ^ 2 / Real.sqrt n) :=
                  mul_le_mul_of_nonneg_left ham (by positivity)
          linarith
        rw [← Real.norm_eq_abs]
        have h3 := (h1.trans h2).trans_eq (by
          rw [integral_add (integrable_const (4 * Cθ ^ 2)) hint_rhs1,
            integral_const, integral_const_mul,
            integral_add (integrable_const (Real.sqrt n)) (hint_M2.div_const (Real.sqrt n)),
            integral_const, integral_div, probReal_univ, one_smul, one_smul])
        calc (n : ℝ)⁻¹ * ‖∫ e, ((posMatrixWalk mat x 0 n e) ^ 2 - (M n e) ^ 2)
                ∂(iidSeqMeasure ν)‖
            ≤ (n : ℝ)⁻¹ * (4 * Cθ ^ 2 +
                2 * Cθ * (Real.sqrt n +
                  (∫ e, (M n e) ^ 2 ∂(iidSeqMeasure ν)) / Real.sqrt n)) :=
              mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hn_pos.le)
          _ = (n : ℝ)⁻¹ * (4 * Cθ ^ 2) +
                (2 * Cθ / Real.sqrt n) *
                  (1 + (n : ℝ)⁻¹ * ∫ e, (M n e) ^ 2 ∂(iidSeqMeasure ν)) := by
              field_simp [hn_pos.ne', hsqn.ne']
              nlinarith [hsq]
      · have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (4 * Cθ ^ 2)) atTop (𝓝 0) := by
          have ht :=
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (4 * Cθ ^ 2)
          rwa [zero_mul] at ht
        have h2 : Tendsto (fun n : ℕ ↦ 2 * Cθ / Real.sqrt n) atTop (𝓝 0) := by
          have ht := (tendsto_inv_atTop_zero.comp
            (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (2 * Cθ)
          simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using ht
        simpa using h1.add (h2.mul (tendsto_const_nhds.add htend_M))
    have := hdiff_SM.add htend_M
    simpa only [sub_add_cancel, zero_add] using this
  have hx₀ : ((StdSimplex.single (0 : Fin p) : StdSimplex ℝ (Fin p)).weights : Fin p → ℝ) ∈
      Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)) :=
    ⟨StdSimplex.single 0, rfl⟩
  have hv_eq : posMatrixWalkVariance ν mat = v := by
    rw [posMatrixWalkVariance_def]
    exact (htend_v _ hx₀).limUnder_eq
  rw [hv_eq]
  exact ⟨⟨Lψ, hLψ_nn, hv⟩, fun x hx ↦
    ⟨integrable_sq_posMatrixWalk_zero_of_H1_H3 hmat hH1 hH3 hx, htend_v x hx⟩⟩

/-- **Normalized Second-Moment Convergence under (H1), (H3), and (H4)** (proved unconditionally
under standard Lean axioms via Birkhoff projective contraction, Poisson's equation, and martingale
$L^2$ orthogonality): for every $x \in \Delta_{p-1}$, $S_n(x, 0)^2$ is $\mathbb{P}_\nu$-integrable
for all $n \in \mathbb{N}$ and $n^{-1} \mathbb{E}[S_n(x, 0)^2] \to \sigma^2(\nu, M)$. -/
theorem posMatrixWalk_secondMoment_convergence {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    (hH4 : IsCriticalPosMatrixLaw ν mat) :
    ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      (∀ n : ℕ, Integrable (fun e ↦ (posMatrixWalk mat x 0 n e) ^ 2) (iidSeqMeasure ν)) ∧
      Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ e, (posMatrixWalk mat x 0 n e) ^ 2 ∂(iidSeqMeasure ν))
        atTop (𝓝 (posMatrixWalkVariance ν mat)) :=
  (exists_martVar_limit hmat hH1 hH3 hH4).2

end MartingaleVariance

section StrictPositivity

variable {p : ℕ} [NeZero p] {E : Type*} [MeasurableSpace E]

private theorem continuousOn_posMatrixOp_of_hilbertLip {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    {f : (Fin p → ℝ) → ℝ} (hf : Measurable f) {C L : ℝ} (hL : 0 ≤ L)
    (hfb : ∀ z ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      |f z| ≤ C)
    (hflip : ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      ∀ y ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      (∀ i, 0 < x i) → (∀ i, 0 < y i) → |f x - f y| ≤ L * hilbertProjDist x y) :
    ContinuousOn (posMatrixOp ν mat f)
      (Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) := by
  let S := Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))
  obtain ⟨_, _, hae⟩ := isUniformlyBoundedPosMatrixLaw_iff.1 hH3
  rw [show posMatrixOp ν mat f = fun x ↦ ∫ y, f (projActRight x (mat y)) ∂ν from
    funext (posMatrixOp_def ν mat f)]
  refine continuousOn_of_dominated (μ := ν) (bound := fun _ ↦ max C 0) ?_ ?_
      (integrable_const _) ?_
  · intro x _
    exact (hf.comp
      (measurable_projActRight.comp (measurable_const.prodMk hmat))).aestronglyMeasurable
  · intro x hx
    filter_upwards [hae] with y hy
    rw [Real.norm_eq_abs]
    exact (hfb _ (projActRight_mem_stdSimplex hx hy.isAllowableMatrix)).trans (le_max_left _ _)
  · filter_upwards [hae] with y hy
    intro x hx
    have hu_cont : ContinuousAt (fun z : Fin p → ℝ ↦ projActRight z (mat y)) x := by
      have hvm : Continuous (fun z : Fin p → ℝ ↦ z ᵥ* mat y) :=
        continuous_pi fun j ↦ by
          simp only [Matrix.vecMul, dotProduct]
          fun_prop
      have hnorm : Continuous (fun z : Fin p → ℝ ↦ vecL1Norm (z ᵥ* mat y)) := by
        have : (fun z : Fin p → ℝ ↦ vecL1Norm (z ᵥ* mat y)) =
            fun z ↦ ∑ j : Fin p, |(z ᵥ* mat y) j| := by ext z; exact vecL1Norm_def _
        rw [this]
        fun_prop
      have hpos : vecL1Norm (x ᵥ* mat y) ≠ 0 := by
        have hpos_i := projActRight_pos_of_mem_stdSimplex hy hx 0
        intro h0
        rw [projActRight_def, h0, _root_.inv_zero, zero_smul] at hpos_i
        exact lt_irrefl 0 hpos_i
      simp_rw [projActRight_def]
      exact (hnorm.continuousAt.inv₀ hpos).smul hvm.continuousAt
    set u₀ := projActRight x (mat y)
    have hu₀_pos : ∀ i, 0 < u₀ i := projActRight_pos_of_mem_stdSimplex hy hx
    have hdist_tend : Tendsto (fun z ↦ hilbertProjDist (projActRight z (mat y)) u₀)
        (𝓝[S] x) (𝓝 0) := by
      have hratio : ∀ i : Fin p, Tendsto (fun z ↦ projActRight z (mat y) i / u₀ i)
          (𝓝[S] x) (𝓝 1) := fun i ↦ by
        have h1 : Tendsto (fun z ↦ projActRight z (mat y) i) (𝓝[S] x) (𝓝 (u₀ i)) :=
          ((continuous_apply i).continuousAt.comp hu_cont).continuousWithinAt
        simpa only [div_self (hu₀_pos i).ne'] using h1.div_const (u₀ i)
      have hsup : Tendsto (fun z ↦ Finset.sup' Finset.univ Finset.univ_nonempty
          (fun i ↦ projActRight z (mat y) i / u₀ i)) (𝓝[S] x) (𝓝 1) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hall : ∀ᶠ z in 𝓝[S] x, ∀ i : Fin p,
            |projActRight z (mat y) i / u₀ i - 1| < ε :=
          eventually_all.2 fun i ↦ by
            simpa only [Real.dist_eq] using (Metric.tendsto_nhds.1 (hratio i)) ε hε
        filter_upwards [hall] with z hz
        rw [Real.dist_eq, abs_sub_lt_iff]
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun i ↦ projActRight z (mat y) i / u₀ i)
        rw [hi₀]
        exact abs_sub_lt_iff.1 (hz i₀)
      have hinf : Tendsto (fun z ↦ Finset.inf' Finset.univ Finset.univ_nonempty
          (fun i ↦ projActRight z (mat y) i / u₀ i)) (𝓝[S] x) (𝓝 1) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hall : ∀ᶠ z in 𝓝[S] x, ∀ i : Fin p,
            |projActRight z (mat y) i / u₀ i - 1| < ε :=
          eventually_all.2 fun i ↦ by
            simpa only [Real.dist_eq] using (Metric.tendsto_nhds.1 (hratio i)) ε hε
        filter_upwards [hall] with z hz
        rw [Real.dist_eq, abs_sub_lt_iff]
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun i ↦ projActRight z (mat y) i / u₀ i)
        rw [hi₀]
        exact abs_sub_lt_iff.1 (hz i₀)
      have hlog1 : Tendsto (fun z ↦ Real.log (Finset.sup' Finset.univ Finset.univ_nonempty
          (fun i ↦ projActRight z (mat y) i / u₀ i))) (𝓝[S] x) (𝓝 0) := by
        simpa only [Function.comp_def, Real.log_one] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp hsup
      have hlog2 : Tendsto (fun z ↦ Real.log (Finset.inf' Finset.univ Finset.univ_nonempty
          (fun i ↦ projActRight z (mat y) i / u₀ i))) (𝓝[S] x) (𝓝 0) := by
        simpa only [Function.comp_def, Real.log_one] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp hinf
      simpa only [hilbertProjDist_def, sub_self] using hlog1.sub hlog2
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    have hLdist : Tendsto (fun z ↦ L * hilbertProjDist (projActRight z (mat y)) u₀)
        (𝓝[S] x) (𝓝 0) := by
      simpa only [mul_zero] using hdist_tend.const_mul L
    have hev : ∀ᶠ z in 𝓝[S] x,
        |L * hilbertProjDist (projActRight z (mat y)) u₀ - 0| < ε := by
      simpa only [Real.dist_eq] using (Metric.tendsto_nhds.1 hLdist) ε hε
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hzs
    rw [Real.dist_eq]
    have hlip := hflip _ (projActRight_mem_stdSimplex hzs hy.isAllowableMatrix) _
      (projActRight_mem_stdSimplex hx hy.isAllowableMatrix)
      (projActRight_pos_of_mem_stdSimplex hy hzs) hu₀_pos
    have hnn : 0 ≤ L * hilbertProjDist (projActRight z (mat y)) u₀ :=
      mul_nonneg hL (hilbertProjDist_nonneg (projActRight_pos_of_mem_stdSimplex hy hzs) hu₀_pos)
    rw [sub_zero, abs_of_nonneg hnn] at hz
    exact lt_of_le_of_lt hlip hz

/-- **Strict Positivity of the Asymptotic Standard Deviation under (H1), (H3), (H4), and (H5)**
(proved unconditionally under standard Lean axioms): if $\sigma^2(\nu, M) = 0$, the continuous
potential $G(x) = \sum_{k=0}^\infty 2^{-k} (P^{k+1}\psi)(x)$ vanishes at a minimizer on the
compact simplex $\Delta_{p-1}$, producing an orbit along the expansion set (H5) on which the
bounded Poisson solution $\theta$ decreases by at least $\delta$ per step. -/
theorem posMatrixWalkStdDev_pos_of_expansion {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    (hH4 : IsCriticalPosMatrixLaw ν mat) (hH5 : HasUniformPosMatrixExpansion ν mat δ) :
    0 < posMatrixWalkStdDev ν mat := by
  rw [posMatrixWalkStdDev_def, Real.sqrt_pos]
  let S := Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))
  have hS_ne : S.Nonempty := ⟨(StdSimplex.single (0 : Fin p)).weights, ⟨StdSimplex.single 0, rfl⟩⟩
  obtain ⟨hδ, hδ1, hae⟩ := isUniformlyBoundedPosMatrixLaw_iff.1 hH3
  obtain ⟨_, hμ_exp⟩ := hasUniformPosMatrixExpansion_iff.1 hH5
  have hB1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).2 hδ1
  set q := (δ⁻¹ - 1) / (δ⁻¹ + 1)
  have hq_nn : 0 ≤ q := div_nonneg (by linarith) (by linarith)
  have hq_lt : q < 1 := (div_lt_one (by linarith)).2 (by linarith)
  obtain ⟨⟨Lψ_lim, hLψ_lim_nn, hv⟩, _⟩ := exists_martVar_limit hmat hH1 hH3 hH4
  obtain ⟨Lψ, hLψ_nn, hLψ⟩ := abs_posMatrixMartVar_sub_le hmat hH1 hH3 hH4
  set Cψ := 2 * (Real.log δ⁻¹ + 2 * ((Real.log δ⁻¹ + ∫ z, |Real.log (matScaleNorm (mat z))| ∂ν) +
    (2 * Real.log δ⁻¹) * (1 - q)⁻¹)) ^ 2 + 2 * ∫ y, |Real.log (matScaleNorm (mat y))| ^ 2 ∂ν
  have hCψ_nn : 0 ≤ Cψ := by
    have h1 := integral_nonneg (μ := ν) fun y ↦ sq_nonneg |Real.log (matScaleNorm (mat y))|
    positivity
  have hψ_meas : Measurable (posMatrixMartVar ν mat) :=
    measurable_posMatrixMartVar hmat hH1 hH3 hH4
  have hψ_nn : ∀ x, 0 ≤ posMatrixMartVar ν mat x := fun x ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hψ_bd : ∀ z ∈ S, |posMatrixMartVar ν mat z| ≤ Cψ := fun z hz ↦
    abs_posMatrixMartVar_le hmat hH1 hH3 hH4 hz
  have hPψ_nn : ∀ k x, 0 ≤ posMatrixOpIter ν mat k (posMatrixMartVar ν mat) x := fun k x ↦ by
    rw [posMatrixOpIter_def]; exact integral_nonneg fun _ ↦ hψ_nn _
  have hv_nn : 0 ≤ posMatrixWalkVariance ν mat := by
    obtain ⟨x₀, hx₀⟩ := hS_ne
    have htend : Tendsto (fun n ↦ posMatrixOpIter ν mat n (posMatrixMartVar ν mat) x₀)
        atTop (𝓝 (posMatrixWalkVariance ν mat)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hgeo : Tendsto (fun n ↦ Lψ_lim * (2 * Real.log δ⁻¹) * q ^ n) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).const_mul _
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hgeo) ε hε
      refine ⟨N + 1, fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := by omega
      have h1 := hv x₀ hx₀ n hn1
      have h2 := hN (n - 1) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
        have := Real.log_nonneg hB1; positivity)] at h2
      rw [Real.dist_eq]
      exact lt_of_le_of_lt h1 h2
    exact ge_of_tendsto' htend fun n ↦ hPψ_nn n x₀
  by_contra hle0
  have hv0 : posMatrixWalkVariance ν mat = 0 := le_antisymm (not_lt.1 hle0) hv_nn
  let G : (Fin p → ℝ) → ℝ := Set.indicator S fun x ↦
    ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k * posMatrixOpIter ν mat (k + 1) (posMatrixMartVar ν mat) x
  have hG_eq : ∀ x ∈ S, G x =
      ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k * posMatrixOpIter ν mat (k + 1) (posMatrixMartVar ν mat) x :=
    fun x hx ↦ Set.indicator_of_mem hx _
  have hgeom2 : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k * Cψ) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right Cψ
  have hG_summable : ∀ x ∈ S, Summable (fun k : ℕ ↦
      (2 : ℝ)⁻¹ ^ k * posMatrixOpIter ν mat (k + 1) (posMatrixMartVar ν mat) x) := fun x hx ↦
    Summable.of_norm_bounded hgeom2 fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) k)]
      exact mul_le_mul_of_nonneg_left
        (abs_posMatrixOpIter_le hmat hH3 (k + 1) hψ_meas hψ_bd hx) (pow_nonneg (by norm_num) k)
  have hG_nn : ∀ x ∈ S, 0 ≤ G x := fun x hx ↦ by
    rw [hG_eq x hx]
    exact tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg (by norm_num) k) (hPψ_nn (k + 1) x)
  have hG_bd : ∀ x ∈ S, |G x| ≤ 2 * Cψ := fun x hx ↦ by
    rw [abs_of_nonneg (hG_nn x hx), hG_eq x hx]
    calc ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k * posMatrixOpIter ν mat (k + 1) (posMatrixMartVar ν mat) x
        ≤ ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k * Cψ :=
          (hG_summable x hx).tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left
            ((le_abs_self _).trans (abs_posMatrixOpIter_le hmat hH3 (k + 1) hψ_meas hψ_bd hx))
            (pow_nonneg (by norm_num) k)) hgeom2
      _ = 2 * Cψ := by
          rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
  have hG_cont : ContinuousOn G S := by
    refine ContinuousOn.congr (f := fun x ↦
      ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k * posMatrixOpIter ν mat (k + 1) (posMatrixMartVar ν mat) x) ?_ hG_eq
    refine continuousOn_tsum (u := fun k ↦ (2 : ℝ)⁻¹ ^ k * Cψ) (fun k ↦ ?_) hgeom2 ?_
    · have hcont_k : ContinuousOn (posMatrixOpIter ν mat (k + 1) (posMatrixMartVar ν mat)) S := by
        have hEq : Set.EqOn (posMatrixOpIter ν mat (k + 1) (posMatrixMartVar ν mat))
            (posMatrixOp ν mat (posMatrixOpIter ν mat k (posMatrixMartVar ν mat))) S :=
          fun x hx ↦ posMatrixOpIter_succ_left hmat hH3 k hψ_meas hψ_bd hx
        refine (continuousOn_posMatrixOp_of_hilbertLip hmat hH3
          (measurable_posMatrixOpIter hmat k hψ_meas)
          (mul_nonneg hLψ_nn (pow_nonneg hq_nn k))
          (fun z hz ↦ abs_posMatrixOpIter_le hmat hH3 k hψ_meas hψ_bd hz)
          (fun a ha b hb hap hbp ↦ abs_posMatrixOpIter_sub_le_of_pos hmat hH3 hψ_meas hLψ_nn
            hψ_bd hLψ ha hb hap hbp k)).congr hEq
      exact continuousOn_const.mul hcont_k
    · intro k x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) k)]
      exact mul_le_mul_of_nonneg_left
        (abs_posMatrixOpIter_le hmat hH3 (k + 1) hψ_meas hψ_bd hx) (pow_nonneg (by norm_num) k)
  have hG_meas : Measurable G := by
    refine measurable_of_tendsto_metrizable
      (f := fun N ↦ Set.indicator S fun x ↦ ∑ k ∈ Finset.range N,
        (2 : ℝ)⁻¹ ^ k * posMatrixOpIter ν mat (k + 1) (posMatrixMartVar ν mat) x)
      (fun N ↦ (Finset.measurable_sum _ fun k _ ↦
        measurable_const.mul (measurable_posMatrixOpIter hmat (k + 1) hψ_meas)).indicator
        (measurableSet_range_stdSimplex p))
      (tendsto_pi_nhds.2 fun x ↦ ?_)
    by_cases hx : x ∈ S
    · simp_rw [Set.indicator_of_mem hx, hG_eq x hx]
      exact (hG_summable x hx).hasSum.tendsto_sum_nat
    · simp_rw [Set.indicator_of_notMem hx]
      have h0 : G x = 0 := Set.indicator_of_notMem hx _
      rw [h0]
      exact tendsto_const_nhds
  obtain ⟨x₀, hx₀, hx₀_min⟩ := (isCompact_range_stdSimplex p).exists_isMinOn hS_ne hG_cont
  have hGx₀_eq0 : G x₀ = 0 := by
    have hle_n : ∀ n : ℕ, 1 ≤ n → G x₀ ≤ 2 * (Lψ_lim * (2 * Real.log δ⁻¹)) * q ^ n := by
      intro n hn
      have hG_le_int : G x₀ ≤ posMatrixOpIter ν mat n G x₀ := by
        rw [posMatrixOpIter_def]
        have h1 : G x₀ = ∫ _e, G x₀ ∂(iidSeqMeasure ν) := by simp
        rw [h1]
        refine integral_mono_ae (integrable_const _)
          (integrable_posMatrixOpIter_integrand hmat hH3 n hG_meas hG_bd hx₀) ?_
        filter_upwards [iidSeqMeasure_ae_bounded hH3] with e he
        have hAllow := matProdRange_isAllowableMatrix (M := fun k ↦ mat (e k)) (a := 0) (b := n)
          fun k _ _ ↦ (he k).isAllowableMatrix
        rw [posMatrixProjChain_def]
        exact hx₀_min (projActRight_mem_stdSimplex hx₀ hAllow)
      let u : ℕ → (ℕ → E) → ℝ := fun k e ↦
        (2 : ℝ)⁻¹ ^ k * posMatrixOpIter ν mat (k + 1) (posMatrixMartVar ν mat)
          (posMatrixProjChain mat x₀ n e)
      have hu_meas : ∀ k, Measurable (u k) := fun k ↦ by
        have hprod : Measurable (fun e : ℕ → E ↦ matProdRange (fun j ↦ mat (e j)) 0 n) :=
          (measurable_matProdRange (p := p) 0 n).comp
            (Measurable.of_eval fun j ↦ hmat.comp (measurable_pi_apply j))
        have hm_X : Measurable (fun e : ℕ → E ↦ posMatrixProjChain mat x₀ n e) := by
          simp_rw [posMatrixProjChain_def]
          exact measurable_projActRight.comp (measurable_const.prodMk hprod)
        exact measurable_const.mul ((measurable_posMatrixOpIter hmat (k + 1) hψ_meas).comp hm_X)
      have hu_bd : ∀ k, ∀ᵐ e ∂(iidSeqMeasure ν), ‖u k e‖ ≤ (2 : ℝ)⁻¹ ^ k * Cψ := fun k ↦ by
        filter_upwards [iidSeqMeasure_ae_bounded hH3] with e he
        have hAllow := matProdRange_isAllowableMatrix (M := fun j ↦ mat (e j)) (a := 0) (b := n)
          fun j _ _ ↦ (he j).isAllowableMatrix
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) k),
          posMatrixProjChain_def]
        exact mul_le_mul_of_nonneg_left
          (abs_posMatrixOpIter_le hmat hH3 (k + 1) hψ_meas hψ_bd
            (projActRight_mem_stdSimplex hx₀ hAllow))
          (pow_nonneg (by norm_num) k)
      have hu_hasSum : ∀ᵐ e ∂(iidSeqMeasure ν), HasSum (fun k ↦ u k e) (∑' k, u k e) := by
        filter_upwards [iidSeqMeasure_ae_bounded hH3] with e he
        have hAllow := matProdRange_isAllowableMatrix (M := fun j ↦ mat (e j)) (a := 0) (b := n)
          fun j _ _ ↦ (he j).isAllowableMatrix
        dsimp only [u]
        rw [posMatrixProjChain_def]
        exact (hG_summable _ (projActRight_mem_stdSimplex hx₀ hAllow)).hasSum
      have hhasSum := hasSum_integral_of_dominated_convergence (fun k _ ↦ (2 : ℝ)⁻¹ ^ k * Cψ)
        (fun k ↦ (hu_meas k).aestronglyMeasurable) hu_bd
        (Eventually.of_forall fun _ ↦ hgeom2) (integrable_const _) hu_hasSum
      have hP_eq : posMatrixOpIter ν mat n G x₀ = ∫ e, ∑' k, u k e ∂(iidSeqMeasure ν) := by
        rw [posMatrixOpIter_def]
        refine integral_congr_ae ?_
        filter_upwards [iidSeqMeasure_ae_bounded hH3] with e he
        have hAllow := matProdRange_isAllowableMatrix (M := fun j ↦ mat (e j)) (a := 0) (b := n)
          fun j _ _ ↦ (he j).isAllowableMatrix
        dsimp only [u]
        rw [posMatrixProjChain_def]
        exact hG_eq _ (projActRight_mem_stdSimplex hx₀ hAllow)
      have hterm : ∀ k, ∫ e, u k e ∂(iidSeqMeasure ν) =
          (2 : ℝ)⁻¹ ^ k * posMatrixOpIter ν mat (n + (k + 1)) (posMatrixMartVar ν mat) x₀ :=
        fun k ↦ by
          dsimp only [u]
          rw [integral_const_mul, ← posMatrixOpIter_def,
            ← posMatrixOpIter_add hmat hH3 n (k + 1) hψ_meas hψ_bd hx₀]
      have hdom_q : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k * (Lψ_lim * (2 * Real.log δ⁻¹) * q ^ n)) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
      have hsum_bd : ∑' k : ℕ, ∫ e, u k e ∂(iidSeqMeasure ν) ≤
          2 * (Lψ_lim * (2 * Real.log δ⁻¹)) * q ^ n := by
        calc ∑' k : ℕ, ∫ e, u k e ∂(iidSeqMeasure ν)
            ≤ ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k * (Lψ_lim * (2 * Real.log δ⁻¹) * q ^ n) := by
              refine hhasSum.summable.tsum_le_tsum (fun k ↦ ?_) hdom_q
              rw [hterm k]
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) k)
              have h1 := hv x₀ hx₀ (n + (k + 1)) (by omega)
              rw [hv0, sub_zero, abs_of_nonneg (hPψ_nn _ x₀)] at h1
              have hpow : q ^ (n + (k + 1) - 1) ≤ q ^ n := by
                have hEq : n + (k + 1) - 1 = n + k := by omega
                rw [hEq, pow_add]
                exact mul_le_of_le_one_right (pow_nonneg hq_nn n) (pow_le_one₀ hq_nn hq_lt.le)
              have hcoeff : 0 ≤ Lψ_lim * (2 * Real.log δ⁻¹) :=
                mul_nonneg hLψ_lim_nn (mul_nonneg (by norm_num) (Real.log_nonneg hB1))
              exact h1.trans (mul_le_mul_of_nonneg_left hpow hcoeff)
          _ = 2 * (Lψ_lim * (2 * Real.log δ⁻¹)) * q ^ n := by
              rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
              ring
      calc G x₀ ≤ posMatrixOpIter ν mat n G x₀ := hG_le_int
        _ = ∑' k : ℕ, ∫ e, u k e ∂(iidSeqMeasure ν) := by rw [hP_eq, ← hhasSum.tsum_eq]
        _ ≤ 2 * (Lψ_lim * (2 * Real.log δ⁻¹)) * q ^ n := hsum_bd
    have htend0 : Tendsto (fun n : ℕ ↦ 2 * (Lψ_lim * (2 * Real.log δ⁻¹)) * q ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).const_mul _
    exact le_antisymm
      (ge_of_tendsto htend0 (eventually_atTop.2 ⟨1, hle_n⟩)) (hG_nn x₀ hx₀)
  have hG_step_zero : ∀ x ∈ S, G x = 0 →
      ∀ᵐ y ∂ν, posMatrixMartVar ν mat (projActRight x (mat y)) = 0 ∧
        G (projActRight x (mat y)) = 0 := by
    intro x hx hGx0
    let u : ℕ → E → ℝ := fun k y ↦
      (2 : ℝ)⁻¹ ^ k * posMatrixOpIter ν mat (k + 1) (posMatrixMartVar ν mat)
        (projActRight x (mat y))
    have hu_meas : ∀ k, Measurable (u k) := fun k ↦
      measurable_const.mul ((measurable_posMatrixOpIter hmat (k + 1) hψ_meas).comp
        (measurable_projActRight.comp (measurable_const.prodMk hmat)))
    have hu_bd : ∀ k, ∀ᵐ y ∂ν, ‖u k y‖ ≤ (2 : ℝ)⁻¹ ^ k * Cψ := fun k ↦ by
      filter_upwards [hae] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) k)]
      exact mul_le_mul_of_nonneg_left
        (abs_posMatrixOpIter_le hmat hH3 (k + 1) hψ_meas hψ_bd
          (projActRight_mem_stdSimplex hx hy.isAllowableMatrix))
        (pow_nonneg (by norm_num) k)
    have hu_hasSum : ∀ᵐ y ∂ν, HasSum (fun k ↦ u k y) (∑' k, u k y) := by
      filter_upwards [hae] with y hy
      exact (hG_summable _ (projActRight_mem_stdSimplex hx hy.isAllowableMatrix)).hasSum
    have hhasSum := hasSum_integral_of_dominated_convergence (fun k _ ↦ (2 : ℝ)⁻¹ ^ k * Cψ)
      (fun k ↦ (hu_meas k).aestronglyMeasurable) hu_bd
      (Eventually.of_forall fun _ ↦ hgeom2) (integrable_const _) hu_hasSum
    have hPG_eq : posMatrixOp ν mat G x =
        ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k * posMatrixOpIter ν mat (k + 2) (posMatrixMartVar ν mat) x := by
      have h1 : posMatrixOp ν mat G x = ∫ y, ∑' k, u k y ∂ν := by
        rw [posMatrixOp_def]
        refine integral_congr_ae ?_
        filter_upwards [hae] with y hy
        exact hG_eq _ (projActRight_mem_stdSimplex hx hy.isAllowableMatrix)
      rw [h1, ← hhasSum.tsum_eq]
      congr 1; ext k
      dsimp only [u]
      rw [integral_const_mul, ← posMatrixOp_def,
        ← posMatrixOpIter_succ_left hmat hH3 (k + 1) hψ_meas hψ_bd hx]
    have hG_decomp : G x = posMatrixOp ν mat (posMatrixMartVar ν mat) x +
        (2 : ℝ)⁻¹ * posMatrixOp ν mat G x := by
      rw [hG_eq x hx, (hG_summable x hx).tsum_eq_zero_add, pow_zero, one_mul,
        posMatrixOpIter_succ_left hmat hH3 0 hψ_meas hψ_bd hx]
      have h0_eq : posMatrixOp ν mat (posMatrixOpIter ν mat 0 (posMatrixMartVar ν mat)) x =
          posMatrixOp ν mat (posMatrixMartVar ν mat) x := by
        rw [posMatrixOp_def, posMatrixOp_def]
        refine integral_congr_ae ?_
        filter_upwards [hae] with y hy
        exact posMatrixOpIter_zero _ (projActRight_mem_stdSimplex hx hy.isAllowableMatrix)
      rw [h0_eq, hPG_eq, ← tsum_mul_left]
      congr 2; ext k; rw [pow_succ']; ring
    have hint_ψ : Integrable (fun y ↦ posMatrixMartVar ν mat (projActRight x (mat y))) ν := by
      have hm : Measurable (fun y ↦ posMatrixMartVar ν mat (projActRight x (mat y))) :=
        hψ_meas.comp (measurable_projActRight.comp (measurable_const.prodMk hmat))
      refine Integrable.mono' (integrable_const Cψ) hm.aestronglyMeasurable ?_
      filter_upwards [hae] with y hy
      rw [Real.norm_eq_abs]
      exact hψ_bd _ (projActRight_mem_stdSimplex hx hy.isAllowableMatrix)
    have hint_G : Integrable (fun y ↦ G (projActRight x (mat y))) ν := by
      have hm : Measurable (fun y ↦ G (projActRight x (mat y))) :=
        hG_meas.comp (measurable_projActRight.comp (measurable_const.prodMk hmat))
      refine Integrable.mono' (integrable_const (2 * Cψ)) hm.aestronglyMeasurable ?_
      filter_upwards [hae] with y hy
      rw [Real.norm_eq_abs]
      exact hG_bd _ (projActRight_mem_stdSimplex hx hy.isAllowableMatrix)
    have hint_sum : ∫ y, (posMatrixMartVar ν mat (projActRight x (mat y)) +
        (2 : ℝ)⁻¹ * G (projActRight x (mat y))) ∂ν = 0 := by
      rw [integral_add hint_ψ (hint_G.const_mul _), integral_const_mul,
        ← posMatrixOp_def, ← posMatrixOp_def, ← hG_decomp, hGx0]
    have hnn_ae : 0 ≤ᵐ[ν] fun y ↦ posMatrixMartVar ν mat (projActRight x (mat y)) +
        (2 : ℝ)⁻¹ * G (projActRight x (mat y)) := by
      filter_upwards [hae] with y hy
      exact add_nonneg (hψ_nn _)
        (mul_nonneg (by norm_num) (hG_nn _ (projActRight_mem_stdSimplex hx hy.isAllowableMatrix)))
    have hzero_ae := (integral_eq_zero_iff_of_nonneg_ae hnn_ae
      (hint_ψ.add (hint_G.const_mul _))).1 hint_sum
    filter_upwards [hae, hzero_ae] with y hy hz
    simp only [Pi.zero_apply] at hz
    have h1 : 0 ≤ posMatrixMartVar ν mat (projActRight x (mat y)) := hψ_nn _
    have h2 : 0 ≤ G (projActRight x (mat y)) :=
      hG_nn _ (projActRight_mem_stdSimplex hx hy.isAllowableMatrix)
    exact ⟨by linarith, by linarith⟩
  -- Find x₁ ∈ S with ψ x₁ = 0 ∧ G x₁ = 0
  have hx₁_ex : ∃ x₁ ∈ S, posMatrixMartVar ν mat x₁ = 0 ∧ G x₁ = 0 := by
    have hall : ∀ᵐ y ∂ν, IsBoundedPositiveMatrix δ⁻¹ (mat y) ∧
        posMatrixMartVar ν mat (projActRight x₀ (mat y)) = 0 ∧
        G (projActRight x₀ (mat y)) = 0 :=
      hae.and (hG_step_zero x₀ hx₀ hGx₀_eq0)
    obtain ⟨y₀, hy₀, hψ1, hG1⟩ := hall.exists
    exact ⟨projActRight x₀ (mat y₀), projActRight_mem_stdSimplex hx₀ hy₀.isAllowableMatrix,
      hψ1, hG1⟩
  obtain ⟨x₁, hx₁, hψ₁, hG₁⟩ := hx₁_ex
  -- Inductive step along posMatrixExpansionSet δ
  have hstep_orbit : ∀ x ∈ S, posMatrixMartVar ν mat x = 0 → G x = 0 →
      ∃ x' ∈ S, posMatrixMartVar ν mat x' = 0 ∧ G x' = 0 ∧
        posMatrixPoisson ν mat x' ≤ posMatrixPoisson ν mat x - δ := by
    intro x hx hψx hGx
    have hD_ae : ∀ᵐ y ∂ν, posMatrixMartDiff ν mat x y = 0 := by
      have hsq_ae := (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (integrable_sq_posMatrixMartDiff hmat hH1 hH3 hH4 hx)).1 hψx
      filter_upwards [hsq_ae] with y hy
      exact sq_eq_zero_iff.1 hy
    have hgood : ∀ᵐ y ∂ν, IsBoundedPositiveMatrix δ⁻¹ (mat y) ∧
        posMatrixMartDiff ν mat x y = 0 ∧
        posMatrixMartVar ν mat (projActRight x (mat y)) = 0 ∧
        G (projActRight x (mat y)) = 0 :=
      hae.and (hD_ae.and (hG_step_zero x hx hGx))
    set A := {y : E | IsBoundedPositiveMatrix δ⁻¹ (mat y) ∧
      posMatrixMartDiff ν mat x y = 0 ∧
      posMatrixMartVar ν mat (projActRight x (mat y)) = 0 ∧
      G (projActRight x (mat y)) = 0}
    set B := {y : E | mat y ∈ posMatrixExpansionSet δ}
    have hAB_ne : (A ∩ B).Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have hsub : B ⊆ Aᶜ := fun y hyB hyA ↦ by
        have : y ∈ A ∩ B := ⟨hyA, hyB⟩
        rw [hne] at this; exact this
      have hAc : ν Aᶜ = 0 := ae_iff.1 hgood
      have hB0 : ν B = 0 := measure_mono_null hsub hAc
      have hBr0 : ν.real B = 0 := by rw [measureReal_def, hB0]; simp
      linarith
    obtain ⟨y, ⟨hy_bd, hy_D, hy_ψ, hy_G⟩, hy_exp⟩ := hAB_ne
    have hcoc_ge : δ ≤ posMatrixCocycle x (mat y) :=
      (mem_posMatrixExpansionSet_iff.1 hy_exp).2 x hx
    refine ⟨projActRight x (mat y), projActRight_mem_stdSimplex hx hy_bd.isAllowableMatrix,
      hy_ψ, hy_G, ?_⟩
    dsimp only [posMatrixMartDiff] at hy_D
    linarith
  have horbit : ∀ n : ℕ, ∃ x ∈ S, posMatrixMartVar ν mat x = 0 ∧ G x = 0 ∧
      posMatrixPoisson ν mat x ≤ posMatrixPoisson ν mat x₁ - (n : ℝ) * δ := by
    intro n
    induction n with
    | zero => exact ⟨x₁, hx₁, hψ₁, hG₁, by simp⟩
    | succ n ih =>
      obtain ⟨x, hx, hψx, hGx, hθx⟩ := ih
      obtain ⟨x', hx', hψx', hGx', hθx'⟩ := hstep_orbit x hx hψx hGx
      refine ⟨x', hx', hψx', hGx', ?_⟩
      push_cast
      linarith
  set Cθ := (Real.log δ⁻¹ + ∫ y, |Real.log (matScaleNorm (mat y))| ∂ν) +
    (2 * Real.log δ⁻¹) * (1 - q)⁻¹
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * Cθ / δ)
  obtain ⟨xn, hxn, _, _, hθn⟩ := horbit n
  have h1 := (abs_le.1 (abs_posMatrixPoisson_le hmat hH1 hH3 hH4 hxn)).1
  have h2 := (abs_le.1 (abs_posMatrixPoisson_le hmat hH1 hH3 hH4 hx₁)).2
  have hnδ : 2 * Cθ < (n : ℝ) * δ := (div_lt_iff₀ hδ).1 hn
  linarith

end StrictPositivity

section TransposeInvariance

variable {p : ℕ} [NeZero p] {E : Type*} [MeasurableSpace E]

private theorem tendsto_sq_log_matL1Norm_eq_variance {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    (hH4 : IsCriticalPosMatrixLaw ν mat) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        ∫ e, (Real.log (matL1Norm (matProdRange (fun k ↦ mat (e k)) 0 n))) ^ 2 ∂(iidSeqMeasure ν))
      atTop (𝓝 (posMatrixWalkVariance ν mat)) := by
  obtain ⟨hδ, hδ1, _⟩ := isUniformlyBoundedPosMatrixLaw_iff.1 hH3
  have hB1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).2 hδ1
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne p))
  set C := Real.log ((p : ℝ) * δ⁻¹)
  have hC_nn : 0 ≤ C := Real.log_nonneg (by nlinarith)
  let x₀ : Fin p → ℝ := (StdSimplex.single (0 : Fin p) : StdSimplex ℝ (Fin p)).weights
  have hx₀ : x₀ ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)) :=
    ⟨StdSimplex.single 0, rfl⟩
  obtain ⟨hint_S2, htend_S2⟩ := posMatrixWalk_secondMoment_convergence hmat hH1 hH3 hH4 x₀ hx₀
  have hdiff : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ *
        ∫ e, (Real.log (matL1Norm (matProdRange (fun k ↦ mat (e k)) 0 n))) ^ 2 ∂(iidSeqMeasure ν) -
      (n : ℝ)⁻¹ * ∫ e, (posMatrixWalk mat x₀ 0 n e) ^ 2 ∂(iidSeqMeasure ν)) atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun n : ℕ ↦ (n : ℝ)⁻¹ * C ^ 2 +
        (C / Real.sqrt n) * (1 + (n : ℝ)⁻¹ * ∫ e, (posMatrixWalk mat x₀ 0 n e) ^ 2
          ∂(iidSeqMeasure ν)))
      (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩) ?_
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
      have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
      have hm_L : Measurable (fun e : ℕ → E ↦
          Real.log (matL1Norm (matProdRange (fun k ↦ mat (e k)) 0 n))) :=
        (measurable_matL1Norm.comp ((measurable_matProdRange (p := p) 0 n).comp
          (Measurable.of_eval fun k ↦ hmat.comp (measurable_pi_apply k)))).log
      have hR_bd : ∀ᵐ e ∂(iidSeqMeasure ν),
          |Real.log (matL1Norm (matProdRange (fun k ↦ mat (e k)) 0 n)) -
            posMatrixWalk mat x₀ 0 n e| ≤ C := by
        filter_upwards [iidSeqMeasure_ae_bounded hH3] with e he
        rw [posMatrixWalk_def, zero_add]
        have hbounds := log_vecL1Norm_sub_log_matL1Norm_bounds hn (fun k _ ↦ he k) hx₀
        exact abs_le.2 ⟨by linarith [hbounds.2, hC_nn], by linarith [hbounds.1]⟩
      have hint_L2 : Integrable (fun e ↦
          (Real.log (matL1Norm (matProdRange (fun k ↦ mat (e k)) 0 n))) ^ 2)
          (iidSeqMeasure ν) := by
        refine Integrable.mono' (((hint_S2 n).const_mul 2).add (integrable_const (2 * C ^ 2)))
          (hm_L.pow_const 2).aestronglyMeasurable ?_
        filter_upwards [hR_bd] with e he
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        set s := posMatrixWalk mat x₀ 0 n e
        set r := Real.log (matL1Norm (matProdRange (fun k ↦ mat (e k)) 0 n)) - s
        have hEq : Real.log (matL1Norm (matProdRange (fun k ↦ mat (e k)) 0 n)) = s + r := by
          dsimp only [r]; ring
        have hr2 : r ^ 2 ≤ C ^ 2 := by
          rw [← sq_abs r]; exact pow_le_pow_left₀ (abs_nonneg _) he 2
        rw [hEq]
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (s - r)]
      rw [← mul_sub, ← integral_sub hint_L2 (hint_S2 n), Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.2 hn_pos.le)]
      have h1 := norm_integral_le_integral_norm (μ := iidSeqMeasure ν)
        (fun e ↦ (Real.log (matL1Norm (matProdRange (fun k ↦ mat (e k)) 0 n))) ^ 2 -
          (posMatrixWalk mat x₀ 0 n e) ^ 2)
      have hint_rhs1 : Integrable (fun e ↦
          C * (Real.sqrt n + (posMatrixWalk mat x₀ 0 n e) ^ 2 / Real.sqrt n))
          (iidSeqMeasure ν) :=
        ((integrable_const (Real.sqrt n)).add ((hint_S2 n).div_const (Real.sqrt n))).const_mul C
      have hdom : Integrable (fun e ↦
          C ^ 2 + C * (Real.sqrt n + (posMatrixWalk mat x₀ 0 n e) ^ 2 / Real.sqrt n))
          (iidSeqMeasure ν) :=
        (integrable_const _).add hint_rhs1
      have h2 : ∫ e, ‖(Real.log (matL1Norm (matProdRange (fun k ↦ mat (e k)) 0 n))) ^ 2 -
            (posMatrixWalk mat x₀ 0 n e) ^ 2‖ ∂(iidSeqMeasure ν) ≤
          ∫ e, (C ^ 2 + C * (Real.sqrt n + (posMatrixWalk mat x₀ 0 n e) ^ 2 / Real.sqrt n))
            ∂(iidSeqMeasure ν) := by
        refine integral_mono_ae (hint_L2.sub (hint_S2 n)).norm hdom ?_
        filter_upwards [hR_bd] with e he
        rw [Real.norm_eq_abs]
        set s := posMatrixWalk mat x₀ 0 n e
        set r := Real.log (matL1Norm (matProdRange (fun k ↦ mat (e k)) 0 n)) - s
        have hrew : (Real.log (matL1Norm (matProdRange (fun k ↦ mat (e k)) 0 n))) ^ 2 - s ^ 2 =
            r ^ 2 + 2 * r * s := by dsimp only [r]; ring
        rw [hrew]
        have hr2 : r ^ 2 ≤ C ^ 2 := by
          rw [← sq_abs r]; exact pow_le_pow_left₀ (abs_nonneg _) he 2
        have ham : 2 * |s| ≤ Real.sqrt n + s ^ 2 / Real.sqrt n := by
          rw [← mul_le_mul_iff_left₀ hsqn]
          have : (Real.sqrt n + s ^ 2 / Real.sqrt n) * Real.sqrt n =
              Real.sqrt n * Real.sqrt n + s ^ 2 := by field_simp [hsqn.ne']
          rw [this]
          nlinarith [sq_nonneg (|s| - Real.sqrt n), sq_abs s]
        have htri : |r ^ 2 + 2 * r * s| ≤ r ^ 2 + 2 * |r| * |s| := by
          calc |r ^ 2 + 2 * r * s|
              ≤ |r ^ 2| + |2 * r * s| := abs_add_le _ _
            _ = r ^ 2 + 2 * |r| * |s| := by
                rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul,
                  abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hcross : 2 * |r| * |s| ≤ C * (Real.sqrt n + s ^ 2 / Real.sqrt n) := by
          calc 2 * |r| * |s| ≤ 2 * C * |s| := by gcongr
            _ = C * (2 * |s|) := by ring
            _ ≤ C * (Real.sqrt n + s ^ 2 / Real.sqrt n) := mul_le_mul_of_nonneg_left ham hC_nn
        linarith
      rw [← Real.norm_eq_abs]
      have h3 := (h1.trans h2).trans_eq (by
        rw [integral_add (integrable_const (C ^ 2)) hint_rhs1,
          integral_const, integral_const_mul,
          integral_add (integrable_const (Real.sqrt n)) ((hint_S2 n).div_const (Real.sqrt n)),
          integral_const, integral_div, probReal_univ, one_smul, one_smul])
      calc (n : ℝ)⁻¹ * ‖∫ e,
              ((Real.log (matL1Norm (matProdRange (fun k ↦ mat (e k)) 0 n))) ^ 2 -
              (posMatrixWalk mat x₀ 0 n e) ^ 2) ∂(iidSeqMeasure ν)‖
          ≤ (n : ℝ)⁻¹ * (C ^ 2 + C * (Real.sqrt n +
              (∫ e, (posMatrixWalk mat x₀ 0 n e) ^ 2 ∂(iidSeqMeasure ν)) / Real.sqrt n)) :=
            mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hn_pos.le)
        _ = (n : ℝ)⁻¹ * C ^ 2 + (C / Real.sqrt n) *
              (1 + (n : ℝ)⁻¹ *
                ∫ e, (posMatrixWalk mat x₀ 0 n e) ^ 2 ∂(iidSeqMeasure ν)) := by
            field_simp [hn_pos.ne', hsqn.ne']
            nlinarith [hsq]
    · have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * C ^ 2) atTop (𝓝 0) := by
        have ht := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (C ^ 2)
        rwa [zero_mul] at ht
      have h2 : Tendsto (fun n : ℕ ↦ C / Real.sqrt n) atTop (𝓝 0) := by
        have ht := (tendsto_inv_atTop_zero.comp
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul C
        simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using ht
      simpa using h1.add (h2.mul (tendsto_const_nhds.add htend_S2))
  have := hdiff.add htend_S2
  simpa only [sub_add_cancel, zero_add] using this

/-- **Transpose Invariance of the Asymptotic Variance**: under (H1), (H3), and (H4), the
transposed matrix walk $y \mapsto M(y)^\top$ has the same asymptotic variance as $M$. -/
theorem posMatrixWalkVariance_transpose {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    (hH4 : IsCriticalPosMatrixLaw ν mat) :
    posMatrixWalkVariance ν (fun y ↦ (mat y)ᵀ) = posMatrixWalkVariance ν mat := by
  have hmat_t : Measurable (fun y ↦ (mat y)ᵀ) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hmat)
  have ht1 := tendsto_sq_log_matL1Norm_eq_variance hmat_t
    (hasPosMatrixLogMoment_transpose hmat hH1 hH3)
    (isUniformlyBoundedPosMatrixLaw_transpose hH3)
    (isCriticalPosMatrixLaw_transpose hmat hH4)
  have ht2 := tendsto_sq_log_matL1Norm_eq_variance hmat hH1 hH3 hH4
  have hEq : ∀ n : ℕ,
      (∫ e, (Real.log (matL1Norm (matProdRange (fun k ↦ (mat (e k))ᵀ) 0 n))) ^ 2
        ∂(iidSeqMeasure ν)) =
      ∫ e, (Real.log (matL1Norm (matProdRange (fun k ↦ mat (e k)) 0 n))) ^ 2
        ∂(iidSeqMeasure ν) := by
    intro n
    have hL1t : ∀ M : Matrix (Fin p) (Fin p) ℝ, matL1Norm Mᵀ = matL1Norm M := fun M ↦ by
      rw [matL1Norm_def, matL1Norm_def, Finset.sum_comm]; rfl
    have h1 : (fun e : ℕ → E ↦
        (Real.log (matL1Norm (matProdRange (fun k ↦ (mat (e k))ᵀ) 0 n))) ^ 2) =
        fun e ↦ (Real.log (matL1Norm (matProdFin mat (fun i : Fin n ↦ e (n - 1 - i))))) ^ 2 := by
      ext e; rw [matProdFin_transpose_rev, hL1t]
    have h2 : (fun e : ℕ → E ↦
        (Real.log (matL1Norm (matProdRange (fun k ↦ mat (e k)) 0 n))) ^ 2) =
        fun e ↦ (Real.log (matL1Norm (matProdFin mat (fun i : Fin n ↦ e (i : ℕ))))) ^ 2 := by
      ext e; rw [matProdFin_eq_matProdRange]
    have hm_out : Measurable (fun u : Fin n → E ↦
        (Real.log (matL1Norm (matProdFin mat u))) ^ 2) :=
      ((measurable_matL1Norm.comp (measurable_matProdFin hmat n)).log).pow_const 2
    have hm_rev : Measurable (fun (e : ℕ → E) (i : Fin n) ↦ e (n - 1 - i)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply _
    have hm_pre : Measurable (fun (e : ℕ → E) (i : Fin n) ↦ e (i : ℕ)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply _
    rw [h1, h2]
    have hLHS : (∫ e, (Real.log (matL1Norm (matProdFin mat (fun i : Fin n ↦ e (n - 1 - i))))) ^ 2
        ∂(iidSeqMeasure ν)) =
        ∫ u, (Real.log (matL1Norm (matProdFin mat u))) ^ 2
          ∂(Measure.infinitePi (fun _ : Fin n ↦ ν)) := by
      rw [← iidSeqMeasure_map_revPrefix ν n,
        integral_map hm_rev.aemeasurable hm_out.aestronglyMeasurable]
    have hRHS : (∫ e, (Real.log (matL1Norm (matProdFin mat (fun i : Fin n ↦ e (i : ℕ))))) ^ 2
        ∂(iidSeqMeasure ν)) =
        ∫ u, (Real.log (matL1Norm (matProdFin mat u))) ^ 2
          ∂(Measure.infinitePi (fun _ : Fin n ↦ ν)) := by
      rw [← iidSeqMeasure_map_prefix ν n,
        integral_map hm_pre.aemeasurable hm_out.aestronglyMeasurable]
    rw [hLHS, hRHS]
  simp_rw [hEq] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-- **Transpose Invariance of the Asymptotic Standard Deviation**: under (H1), (H3), and (H4),
$\sigma(\nu, M^\top) = \sigma(\nu, M)$. -/
theorem posMatrixWalkStdDev_transpose {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    (hH4 : IsCriticalPosMatrixLaw ν mat) :
    posMatrixWalkStdDev ν (fun y ↦ (mat y)ᵀ) = posMatrixWalkStdDev ν mat := by
  rw [posMatrixWalkStdDev_def, posMatrixWalkStdDev_def,
    posMatrixWalkVariance_transpose hmat hH1 hH3 hH4]

end TransposeInvariance

end PaperLib.ProbabilityTheory
